//! Translation before execution rewrites. A call-shaped expression can carry
//! syntax that Turso's execution AST does not distinguish. Its name indexes
//! this statement's annotations. SQL identifiers cannot contain NUL.
use super::{
    ast, exact_name, extract_key_columns, function_call, non_decimal_literal_as_decimal,
    type_name_integer_typmods, type_size_of_modifiers, ParseError, ParseResult,
    PostgreSQLTranslator,
};
use pg_query::protobuf::{self as pg, node::Node};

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
    Array(i32),
    Cast(i32, ast::Type),
    Literal(i32),
    NamedArgument(String),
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
            _ => return Ok(None),
        }))
    }

    pub(super) fn syntax_expr(&self, syntax: Syntax, args: Vec<ast::Expr>) -> ast::Expr {
        function_call(self.syntax_name(syntax).as_str(), args)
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
