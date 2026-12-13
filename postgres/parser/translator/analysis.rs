//! Translation before execution rewrites. A call-shaped expression can carry
//! syntax that Turso's execution AST does not distinguish. Its name indexes
//! this statement's annotations. SQL identifiers cannot contain NUL.
use super::{
    ast, exact_name, extract_key_columns, function_call, non_decimal_literal_as_decimal,
    type_name_integer_typmods, type_size_of_modifiers, ParseError, ParseResult,
    PostgreSQLTranslator,
};
use pg_query::protobuf::{self as pg, node::Node};

pub use pg::{GroupingSetKind, JsonEncoding, JsonFormat, JsonFormatType, SqlValueFunctionOp};

#[derive(Debug)]
pub struct ParsedStatement {
    pub stmt: ast::Stmt,
    pub syntax: Vec<Syntax>,
    /// Relation references before binding aliases and CTEs.
    pub relations: Vec<(Option<String>, String)>,
}

#[derive(Debug)]
pub enum Syntax {
    Function {
        location: i32,
        name: Vec<String>,
        variadic: bool,
    },
    Operator(i32, Vec<String>),
    Array(i32),
    Cast(i32, ast::Type),
    Literal(i32),
    ScalarArray(Vec<String>),
    Comparison(Vec<String>),
    ArrayQuery,
    Row,
    Field(String),
    ExpandRow,
    GroupingSet(GroupingSetKind),
    Grouping,
    Json(Box<JsonConstructor>),
    JsonValue(JsonFormat),
    Subscripts {
        slice: bool,
        dimensions: usize,
    },
    BooleanTest(pg::BoolTestType),
    SqlValue(pg::SqlValueFunctionOp, i32),
    Sort(Vec<String>),
    NamedArgument(String),
    RecursiveCte(String),
    TableSample {
        relation: Box<ast::QualifiedName>,
        method: Vec<String>,
        repeatable: bool,
    },
    TableFunction {
        name: String,
        alias: Option<String>,
        columns: Vec<String>,
        definitions: Vec<Vec<(String, ast::Type)>>,
        ordinality: bool,
    },
}

#[derive(Debug)]
pub struct JsonConstructor {
    pub kind: JsonKind,
    pub output: Option<JsonOutput>,
}

#[derive(Debug)]
pub enum JsonKind {
    Object,
    Array,
}

impl JsonKind {
    pub fn label(&self) -> &'static str {
        match self {
            Self::Object => "json_object",
            Self::Array => "json_array",
        }
    }
}

#[derive(Debug)]
pub struct JsonOutput {
    pub target: ast::Type,
    pub setof: bool,
    pub format: JsonFormat,
}

impl Syntax {
    pub fn lookup<'a>(syntax: &'a [Self], name: &str) -> Option<&'a Self> {
        let i: usize = name.strip_prefix('\0')?.parse().ok()?;
        syntax.get(i)
    }
}

impl PostgreSQLTranslator {
    /// Keeps the operands and names as written for PostgreSQL parse analysis.
    /// An annotated statement is input for typing only.
    pub fn translate_for_analysis(
        mut self,
        parsed: &ParseResult,
    ) -> Result<ParsedStatement, ParseError> {
        self.analysis = Some(Default::default());
        let stmt = self.translate(parsed)?;
        Ok(ParsedStatement {
            stmt,
            syntax: self.analysis.unwrap().into_inner(),
            relations: self.analysis_relations.into_inner(),
        })
    }

    pub(super) fn preserve_syntax(&self, node: &pg::Node) -> Result<Option<ast::Expr>, ParseError> {
        use ast::{Expr, Literal};
        use pg::a_const::Val;
        use pg::AExprKind::*;
        use pg::SubLinkType::*;
        let expr = |n: &pg::Node| self.translate_expr(n);
        let list = |ns: &[pg::Node]| ns.iter().map(expr).collect::<Result<Vec<_>, _>>();
        let operand =
            |n: &Option<Box<pg::Node>>| expr(n.as_ref().expect("operand in the parse tree"));
        let Some(node) = &node.node else {
            return Ok(None);
        };
        Ok(Some(match node {
            Node::AConst(c) => match &c.val {
                Some(Val::Boolval(b)) => Expr::Literal(if b.boolval {
                    Literal::True
                } else {
                    Literal::False
                }),
                Some(Val::Fval(f)) => Expr::Literal(Literal::Numeric(
                    non_decimal_literal_as_decimal(&f.fval).unwrap_or_else(|| f.fval.clone()),
                )),
                Some(Val::Bsval(b)) => Expr::Literal(Literal::Blob(b.bsval.clone())),
                _ => return Ok(None),
            },
            Node::TypeCast(c) => {
                let t = c.type_name.as_ref().unwrap();
                self.syntax_expr(
                    Syntax::Cast(c.location, written_type(t)?),
                    vec![operand(&c.arg)?],
                )
            }
            Node::CollateClause(c) => Expr::Collate(
                Box::new(operand(&c.arg)?),
                exact_name(extract_key_columns(&c.collname)?.join("\0")),
            ),
            Node::AArrayExpr(a) => self.syntax_expr(Syntax::Array(a.location), list(&a.elements)?),
            Node::JsonObjectConstructor(o) => {
                let mut args = vec![];
                for kv in &o.exprs {
                    let Some(Node::JsonKeyValue(pair)) = &kv.node else {
                        unreachable!("expected JSON key and value")
                    };
                    args.push(operand(&pair.key)?);
                    args.push(self.json_value(pair.value.as_ref().unwrap())?);
                }
                self.json_constructor(JsonKind::Object, o.output.as_ref(), args)?
            }
            Node::JsonArrayConstructor(a) => {
                self.json_constructor(JsonKind::Array, a.output.as_ref(), list(&a.exprs)?)?
            }
            Node::JsonValueExpr(v) => self.json_value(v)?,
            Node::GroupingFunc(g) => self.syntax_expr(Syntax::Grouping, list(&g.args)?),
            Node::RowExpr(r) => self.syntax_expr(Syntax::Row, list(&r.args)?),
            Node::NullTest(n) => {
                let arg = Box::new(operand(&n.arg)?);
                if n.nulltesttype() == pg::NullTestType::IsNotNull {
                    Expr::NotNull(arg)
                } else {
                    Expr::IsNull(arg)
                }
            }
            Node::BooleanTest(b) => self.syntax_expr(
                Syntax::BooleanTest(b.booltesttype()),
                vec![operand(&b.arg)?],
            ),
            Node::SqlvalueFunction(v) => {
                self.syntax_expr(Syntax::SqlValue(v.op(), v.typmod), vec![])
            }
            Node::AExpr(a) => match a.kind() {
                AexprOp | AexprOpAny | AexprOpAll | AexprLike | AexprIlike | AexprSimilar => {
                    let name = extract_key_columns(&a.name)?;
                    let syntax = if matches!(a.kind(), AexprOpAny | AexprOpAll) {
                        Syntax::ScalarArray(name)
                    } else {
                        Syntax::Operator(a.location, name)
                    };
                    let args = a
                        .lexpr
                        .iter()
                        .chain(&a.rexpr)
                        .map(|n| expr(n))
                        .collect::<Result<_, _>>()?;
                    self.syntax_expr(syntax, args)
                }
                AexprBetweenSym | AexprNotBetweenSym => {
                    self.translate_between_expr(a, a.kind() == AexprNotBetweenSym)?
                }
                _ => return Ok(None),
            },
            Node::FuncCall(f) => {
                let name = self.syntax_name(Syntax::Function {
                    location: f.location,
                    name: extract_key_columns(&f.funcname)?,
                    variadic: f.func_variadic,
                });
                let filter_over = ast::FunctionTail {
                    filter_clause: f.agg_filter.as_deref().map(expr).transpose()?.map(Box::new),
                    over_clause: f
                        .over
                        .as_ref()
                        .map(|w| self.translate_window_def(w))
                        .transpose()?
                        .map(Box::new),
                };
                if f.agg_star {
                    Expr::FunctionCallStar {
                        name,
                        filter_over,
                        schema_expr: Default::default(),
                    }
                } else {
                    let order = self.translate_order_by(&f.agg_order)?;
                    let (order_by, within_group) = if f.agg_within_group {
                        (vec![], order)
                    } else {
                        (order, vec![])
                    };
                    Expr::FunctionCall {
                        name,
                        distinctness: f.agg_distinct.then_some(ast::Distinctness::Distinct),
                        args: list(&f.args)?.into_iter().map(Box::new).collect(),
                        order_by,
                        within_group,
                        filter_over,
                        schema_expr: Default::default(),
                    }
                }
            }
            Node::NamedArgExpr(a) => self.syntax_expr(
                Syntax::NamedArgument(a.name.clone()),
                vec![operand(&a.arg)?],
            ),
            Node::SubLink(s) => {
                let Some(Node::SelectStmt(q)) = &s.subselect.as_ref().unwrap().node else {
                    return Ok(None);
                };
                let query = Box::new(self.translate_select(q)?);
                match s.sub_link_type() {
                    ExistsSublink => Expr::Exists(query),
                    ArraySublink => {
                        self.syntax_expr(Syntax::ArrayQuery, vec![Expr::Subquery(query)])
                    }
                    AnySublink | AllSublink | RowcompareSublink => {
                        let mut name = extract_key_columns(&s.oper_name)?;
                        if name.is_empty() {
                            name.push("=".into())
                        }
                        self.syntax_expr(
                            Syntax::Comparison(name),
                            vec![operand(&s.testexpr)?, Expr::Subquery(query)],
                        )
                    }
                    _ => Expr::Subquery(query),
                }
            }
            Node::AIndirection(ind) => {
                let mut base = operand(&ind.arg)?;
                let mut parts = ind.indirection.iter().peekable();
                while let Some(step) = parts.peek() {
                    if matches!(step.node, Some(Node::AStar(_))) {
                        base = self.syntax_expr(Syntax::ExpandRow, vec![base]);
                        parts.next();
                        continue;
                    }
                    if let Some(Node::String(field)) = &step.node {
                        base = self.syntax_expr(Syntax::Field(field.sval.clone()), vec![base]);
                        parts.next();
                        continue;
                    }
                    let mut args = vec![base];
                    let mut dimensions = 0;
                    let mut slice = false;
                    while let Some(Some(Node::AIndices(i))) = parts.peek().map(|p| p.node.as_ref())
                    {
                        dimensions += 1;
                        slice |= i.is_slice;
                        for idx in i.lidx.iter().chain(&i.uidx) {
                            args.push(expr(idx)?);
                        }
                        parts.next();
                    }
                    if dimensions == 0 {
                        return Err(ParseError::not_supported("indirection step"));
                    }
                    base = self.syntax_expr(Syntax::Subscripts { slice, dimensions }, args);
                }
                base
            }
            _ => return Ok(None),
        }))
    }

    fn json_constructor(
        &self,
        kind: JsonKind,
        output: Option<&pg::JsonOutput>,
        args: Vec<ast::Expr>,
    ) -> Result<ast::Expr, ParseError> {
        let output = if let Some(out) = output {
            let target = out.type_name.as_ref().unwrap();
            Some(JsonOutput {
                target: written_type(target)?,
                setof: target.setof,
                format: out.returning.as_ref().unwrap().format.unwrap(),
            })
        } else {
            None
        };
        Ok(self.syntax_expr(
            Syntax::Json(Box::new(JsonConstructor { kind, output })),
            args,
        ))
    }

    fn json_value(&self, value: &pg::JsonValueExpr) -> Result<ast::Expr, ParseError> {
        let raw = self.translate_expr(value.raw_expr.as_ref().unwrap())?;
        Ok(self.syntax_expr(Syntax::JsonValue(value.format.unwrap()), vec![raw]))
    }

    pub(super) fn grouping_expr(&self, node: &pg::Node) -> Result<ast::Expr, ParseError> {
        let (kind, items) = match node.node.as_ref() {
            Some(Node::GroupingSet(g)) => (g.kind(), &g.content),
            // flatten_grouping_sets treats (x,y) as two keys but ROW(x,y)
            // as one composite expression.
            Some(Node::RowExpr(r)) if r.row_format() == pg::CoercionForm::CoerceImplicitCast => {
                (GroupingSetKind::GroupingSetSimple, &r.args)
            }
            _ => return self.translate_expr(node),
        };
        let args = items
            .iter()
            .map(|n| self.grouping_expr(n))
            .collect::<Result<_, _>>()?;
        Ok(self.syntax_expr(Syntax::GroupingSet(kind), args))
    }

    pub(super) fn syntax_expr(&self, syntax: Syntax, args: Vec<ast::Expr>) -> ast::Expr {
        function_call(self.syntax_name(syntax).as_str(), args)
    }

    pub(super) fn table_sample(
        &self,
        sample: &pg::RangeTableSample,
    ) -> Result<ast::SelectTable, ParseError> {
        let Some(Node::RangeVar(table)) = &sample.relation.as_ref().unwrap().node else {
            return Err(ParseError::not_supported("sampling a derived table"));
        };
        let ast::SelectTable::Table(relation, alias, _) = self.translate_range_var(table)? else {
            unreachable!("range variable must translate to a table")
        };
        let syntax = Syntax::TableSample {
            relation: Box::new(relation),
            method: extract_key_columns(&sample.method)?,
            repeatable: sample.repeatable.is_some(),
        };
        let args = sample
            .args
            .iter()
            .chain(sample.repeatable.as_deref())
            .map(|item| self.translate_expr(item).map(Box::new))
            .collect::<Result<_, _>>()?;
        Ok(ast::SelectTable::TableCall(
            ast::QualifiedName::single(self.syntax_name(syntax)),
            args,
            alias,
        ))
    }

    pub(super) fn range_call(
        &self,
        range: &pg::RangeFunction,
    ) -> Result<ast::SelectTable, ParseError> {
        let mut args = vec![];
        let mut name = None;
        let mut definitions = Vec::new();
        for item in &range.functions {
            let call = match &item.node {
                Some(Node::List(l)) => l
                    .items
                    .first()
                    .ok_or_else(|| ParseError::internal_error("empty FROM function"))?,
                _ => item,
            };
            let Some(Node::FuncCall(f)) = &call.node else {
                return Err(ParseError::not_supported("FROM expression"));
            };
            if name.is_none() {
                name = extract_key_columns(&f.funcname)?.pop();
            }
            let mut fields = range.coldeflist.as_slice();
            if let Some(Node::List(l)) = &item.node {
                if let Some(Node::List(inner)) = l.items.get(1).and_then(|n| n.node.as_ref()) {
                    if !fields.is_empty() {
                        return Err(ParseError::not_supported("two column definition lists"));
                    }
                    fields = &inner.items;
                }
            }
            let fields = fields
                .iter()
                .map(|field| {
                    let Some(Node::ColumnDef(col)) = &field.node else {
                        return Err(ParseError::internal_error("invalid record column"));
                    };
                    let ty = col
                        .type_name
                        .as_ref()
                        .ok_or_else(|| ParseError::internal_error("missing record column type"))?;
                    Ok((col.colname.clone(), written_type(ty)?))
                })
                .collect::<Result<Vec<_>, ParseError>>()?;
            // parse_clause.c transformRangeFunction expands unqualified
            // multi-argument unnest into one call per input array.
            if f.args.len() > 1
                && !f.func_variadic
                && !f.agg_distinct
                && f.agg_order.is_empty()
                && f.agg_filter.is_none()
                && f.over.is_none()
                && extract_key_columns(&f.funcname)? == ["unnest"]
            {
                if !fields.is_empty() {
                    return Err(ParseError::not_supported(
                        "column definition list for multiple unnest arguments",
                    ));
                }
                for input in &f.args {
                    args.push(Box::new(self.syntax_expr(
                        Syntax::Function {
                            location: -1,
                            name: vec!["pg_catalog".into(), "unnest".into()],
                            variadic: false,
                        },
                        vec![self.translate_expr(input)?],
                    )));
                    definitions.push(Vec::new());
                }
            } else {
                args.push(Box::new(self.translate_expr(call)?));
                definitions.push(fields);
            }
        }
        let syntax = Syntax::TableFunction {
            name: name.expect("nonempty FROM functions"),
            alias: range.alias.as_ref().map(|a| a.aliasname.clone()),
            columns: range
                .alias
                .as_ref()
                .map(|a| extract_key_columns(&a.colnames))
                .transpose()?
                .unwrap_or_default(),
            definitions,
            ordinality: range.ordinality,
        };
        Ok(ast::SelectTable::TableCall(
            ast::QualifiedName::single(self.syntax_name(syntax)),
            args,
            None,
        ))
    }

    pub(super) fn syntax_name(&self, syntax: Syntax) -> ast::Name {
        let mut annotations = self.analysis.as_ref().unwrap().borrow_mut();
        let name = exact_name(format!("\0{}", annotations.len()));
        annotations.push(syntax);
        name
    }
}

pub(super) fn written_type(t: &pg::TypeName) -> Result<ast::Type, ParseError> {
    super::check_xml_type(t)?;
    let modifiers = type_name_integer_typmods(t)?;
    if modifiers.len() > 2 {
        return Err(ParseError::not_supported("more than two type modifiers"));
    }
    Ok(ast::Type {
        name: extract_key_columns(&t.names)?.join("\0"),
        size: type_size_of_modifiers(&modifiers),
        array_dimensions: t.array_bounds.len() as u32,
    })
}

#[test]
fn analysis_keeps_names_and_operands_before_rewrites() {
    let sql = "SELECT app.f(1.5, false, ARRAY[]::varchar(4)[]) OPERATOR(pg_catalog.||) 'x'";
    let tree = PostgreSQLTranslator::new()
        .translate_for_analysis(&crate::parse(sql).unwrap())
        .unwrap();
    let ast::Stmt::Select(q) = tree.stmt else {
        panic!()
    };
    let ast::OneSelect::Select { columns, .. } = q.body.select else {
        panic!()
    };
    let ast::ResultColumn::Expr(expr, _) = &columns[0] else {
        panic!()
    };
    let ast::Expr::FunctionCall { name, args, .. } = expr.as_ref() else {
        panic!()
    };
    assert!(matches!(Syntax::lookup(&tree.syntax, name.as_str()),
            Some(Syntax::Operator(_, parts)) if parts == &["pg_catalog", "||"]));
    let ast::Expr::FunctionCall { name, args, .. } = args[0].as_ref() else {
        panic!()
    };
    assert!(
        matches!(Syntax::lookup(&tree.syntax,name.as_str()),Some(Syntax::Function{name,..}) if name==&["app","f"])
    );
    assert!(matches!(&*args[0],ast::Expr::Literal(ast::Literal::Numeric(n)) if n=="1.5"));
    assert!(matches!(&*args[1], ast::Expr::Literal(ast::Literal::False)));
    let ast::Expr::FunctionCall { name, args, .. } = &*args[2] else {
        panic!()
    };
    assert!(matches!(Syntax::lookup(&tree.syntax, name.as_str()),
            Some(Syntax::Cast(_, t)) if t.is_array() && t.size.is_some()));
    let ast::Expr::FunctionCall { name, args, .. } = &*args[0] else {
        panic!()
    };
    assert!(matches!(
        Syntax::lookup(&tree.syntax, name.as_str()),
        Some(Syntax::Array(_))
    ));
    assert!(args.is_empty());
}
