// PostgreSQL 18.6 parse_expr.c and parse_node.c. See licenses/postgres-license.md.
use super::calls::Modifiers;
use super::*;
use ast::Operator as Op;
use turso_pg_parser::translator::analysis::SqlValueFunctionOp::*;

impl Typer<'_> {
    // Only source expressions have a position. Generated nodes have no
    // counterpart in the execution translation.
    pub(super) fn record(&self, location: i32, node: TypedExpr) -> TypedExpr {
        if location >= 0 {
            self.bindings.borrow_mut().insert(
                location,
                Binding {
                    result: node.ty,
                    kind: node.kind.clone(),
                    inputs: node.children.iter().map(|c| c.ty).collect(),
                    casts: node
                        .children
                        .iter()
                        .map(|c| matches!(c.kind, Kind::Coerce(_)))
                        .collect(),
                },
            );
        }
        node
    }

    pub(super) fn typed(&self, expr: &Expr) -> Result<TypedExpr> {
        match expr {
            Expr::Literal(value) => self.constant(value),
            Expr::TypedConst { value, ty } => Ok(self
                .node(Kind::Constant(value.clone()), i64::from(ty.id.0), vec![])?
                .with_modifier(ty.modifier.0)),
            Expr::TypedCall {
                function,
                args,
                result,
                ..
            } => self.node(
                Kind::Function {
                    oid: function.0,
                    variadic: 0,
                    direct: 0,
                    aggregate: false,
                    aggregate_level: 0,
                    window: false,
                    set: self.catalog.returns_set(function.0),
                },
                i64::from(result.0),
                self.list(args)?,
            ),
            Expr::Column { table, column, .. } => {
                let t = self
                    .context
                    .and_then(|c| c.column_type(*table, *column))
                    .ok_or(Unsupported::ColumnType)?;
                Ok(self
                    .node(
                        Kind::BoundColumn(*table, *column),
                        i64::from(t.id.0),
                        vec![],
                    )?
                    .with_modifier(t.modifier.0))
            }
            Expr::Id(n) | Expr::Name(n) => self.column(None, None, n.as_str()),
            Expr::Qualified(t, n) => self.column(None, Some(t.as_str()), n.as_str()),
            Expr::DoublyQualified(ns, t, n) => self.column(
                Some(self.namespace(ns.as_str())?),
                Some(t.as_str()),
                n.as_str(),
            ),
            Expr::Parameter(p) => {
                let index = p.index.get();
                let initial = match &p.kind {
                    ast::ParameterKind::Declared(t) => self.named_type(t)?.id.0,
                    _ => UNKNOWNOID as u32,
                };
                let oid = *self.params.borrow_mut().entry(index).or_insert(initial);
                self.node(Kind::Parameter(index), i64::from(oid), vec![])
            }
            Expr::Parenthesized(items) if items.len() == 1 => self.typed(&items[0]),
            Expr::Parenthesized(items) => self.node(Kind::Row, RECORDOID, self.list(items)?),
            Expr::Cast {
                expr,
                type_name: Some(t),
            } => self.cast(expr, t),
            Expr::Collate(e, n) => {
                let input = self.typed(e)?;
                if input.oid() != UNKNOWNOID && self.type_row(input.oid())?.collation == 0 {
                    return Err(reject(
                        "42804",
                        format!(
                            "collations are not supported by type {}",
                            self.catalog.format_type_name(input.oid())
                        ),
                    ));
                }
                let (ns, name) = if let Some((ns, name)) = n.as_str().split_once('\0') {
                    (Some(self.namespace(ns)?), name)
                } else {
                    (None, n.as_str())
                };
                let coll = self
                    .catalog
                    .collation(ns, name)
                    .ok_or_else(|| reject("42704", "collation lookup"))?;
                let modifier = input.ty.modifier;
                let mut result = self.node(Kind::Collate, input.oid(), vec![input])?;
                result.ty.modifier = modifier;
                result.explicit = true;
                result.collation = coll;
                Ok(result)
            }
            Expr::Unary(ast::UnaryOperator::Not, e) => {
                self.construct("not", 16, vec![self.boolean_argument(e, "NOT")?])
            }
            Expr::Unary(op, e) => self.operator(
                &[crate::execution::prefix_operator_name(op).unwrap().into()],
                vec![self.typed(e)?],
                false,
            ),
            Expr::Binary(l, op @ (Op::And | Op::Or), r) => {
                let (kind, name) = if *op == Op::And {
                    ("and", "AND")
                } else {
                    ("or", "OR")
                };
                self.construct(
                    kind,
                    16,
                    vec![
                        self.boolean_argument(l, name)?,
                        self.boolean_argument(r, name)?,
                    ],
                )
            }
            Expr::Binary(l, Op::Is | Op::IsNot, r) => {
                let l = self.typed(l)?;
                let r = self.typed(r)?;
                if [&l, &r].iter().any(|e| {
                    e.oid() == UNKNOWNOID && matches!(e.kind, Kind::Constant(Literal::Null))
                }) {
                    return self.construct("null test", 16, vec![l, r]);
                }
                if l.kind == Kind::Row && r.kind == Kind::Row {
                    if l.children.len() != r.children.len() {
                        return Err(reject("42601", "distinct row width"));
                    }
                    let mut comparisons = vec![];
                    for (a, b) in l.children.into_iter().zip(r.children) {
                        let cmp = self.op("=", a, b)?;
                        if cmp.oid() != 16 {
                            return Err(reject("42804", "distinct comparison"));
                        }
                        comparisons.push(cmp)
                    }
                    return self.construct("distinct", 16, comparisons);
                }
                let op = self.op("=", l, r)?;
                if op.oid() != 16 {
                    return Err(reject("42804", "distinct comparison"));
                }
                self.construct("distinct", 16, vec![op])
            }
            Expr::Binary(l, op, r) => {
                let symbol = match op {
                    Op::Concat => "||",
                    Op::ArrowRight => "->",
                    Op::ArrowRightShift => "->>",
                    Op::ArrayContains => "@>",
                    Op::ArrayOverlap => "&&",
                    _ => crate::execution::binary_operator_name(op)
                        .ok_or_else(|| Unsupported::Node(op.into()))?,
                };
                self.op(symbol, self.typed(l)?, self.typed(r)?)
            }
            Expr::IsNull(e) | Expr::NotNull(e) => {
                self.construct("null test", 16, vec![self.typed(e)?])
            }
            Expr::Case {
                base,
                when_then_pairs,
                else_expr,
            } => self.case(base.as_deref(), when_then_pairs, else_expr.as_deref()),
            Expr::FunctionCall {
                name,
                distinctness,
                args,
                order_by,
                within_group,
                filter_over,
                ..
            } => {
                let mods = Modifiers {
                    tail: Some(filter_over),
                    distinct: distinctness.is_some(),
                    order: order_by,
                    within: within_group,
                    ..Default::default()
                };
                self.call(name.as_str(), args, mods)
            }
            Expr::FunctionCallStar {
                name, filter_over, ..
            } => self.call(
                name.as_str(),
                &[],
                Modifiers {
                    tail: Some(filter_over),
                    star: true,
                    ..Default::default()
                },
            ),
            Expr::Array { elements } => self.array(elements, None),
            Expr::Subscript { base, index } => {
                self.subscript(self.typed(base)?, std::slice::from_ref(index), false, 1)
            }
            Expr::Between {
                lhs,
                not,
                start,
                end,
            } => {
                let (a, b) = if *not { ("<", ">") } else { (">=", "<=") };
                let left = self.op(a, self.typed(lhs)?, self.typed(start)?)?;
                let left = self.boolean(left)?;
                let right = self.op(b, self.typed(lhs)?, self.typed(end)?)?;
                self.construct("between", 16, vec![left, self.boolean(right)?])
            }
            Expr::InList { lhs, not, rhs } => self.in_list(self.typed(lhs)?, self.list(rhs)?, *not),
            Expr::InSelect { lhs, not, rhs } => {
                self.compare_query(&[if *not { "<>".into() } else { "=".into() }], lhs, rhs)
            }
            Expr::Exists(q) => self.construct(
                "exists",
                16,
                vec![self.query(q, true)?.into_node(self, RECORDOID)?],
            ),
            Expr::Subquery(q) => self.scalar_query(q, false),
            Expr::Like {
                lhs,
                rhs,
                not,
                op,
                escape,
            } => {
                let mut right = self.typed(rhs)?;
                if let Some(e) = escape {
                    right = self.function_call(
                        &["pg_catalog".into(), "like_escape".into()],
                        vec![right, self.typed(e)?],
                        Modifiers::default(),
                    )?
                }
                let name = match (op, not) {
                    (ast::LikeOperator::Like, true) => "!~~",
                    (ast::LikeOperator::Like, false) => "~~",
                    (ast::LikeOperator::Regexp, true) => "!~",
                    (ast::LikeOperator::Regexp, false) => "~",
                    _ => return Err(Unsupported::Node("like").into()),
                };
                self.op(name, self.typed(lhs)?, right)
            }
            Expr::Default => Err(reject("42601", "DEFAULT outside assignment")),
            _ => Err(Unsupported::Node(expr.into()).into()),
        }
    }

    fn constant(&self, value: &Literal) -> Result<TypedExpr> {
        let oid = match value {
            Literal::Null | Literal::String(_) => UNKNOWNOID,
            Literal::True | Literal::False => 16,
            Literal::Numeric(n) => match n.replace('_', "").parse::<i64>() {
                Ok(v) if i32::try_from(v).is_ok() => 23,
                Ok(_) => 20,
                Err(_) => 1700,
            },
            Literal::Blob(bits) => {
                if let Some(read) = self.read_literal {
                    read(1560, bits).map_err(Error::Rejected)?;
                }
                1560
            }
            Literal::CurrentDate => 1082,
            Literal::CurrentTime => 1266,
            Literal::CurrentTimestamp => 1184,
            _ => return Err(Unsupported::Node(value.into()).into()),
        };
        self.node(Kind::Constant(value.clone()), oid, vec![])
    }
    fn list(&self, items: &[Box<Expr>]) -> Result<Vec<TypedExpr>> {
        items.iter().map(|e| self.typed(e)).collect()
    }

    fn call(&self, name: &str, args: &[Box<Expr>], mut mods: Modifiers<'_>) -> Result<TypedExpr> {
        match Syntax::lookup(self.syntax, name) {
            Some(Syntax::Function {
                name,
                variadic,
                location,
            }) => {
                mods.variadic = *variadic;
                let mut values = vec![];
                for e in args {
                    if let Expr::FunctionCall { name, args, .. } = e.as_ref() {
                        if let Some(Syntax::NamedArgument(label)) =
                            Syntax::lookup(self.syntax, name.as_str())
                        {
                            if mods.named.contains(label) {
                                return Err(reject("42601", "repeated named argument"));
                            }
                            mods.named.push(label.clone());
                            values.push(self.typed(&args[0])?);
                            continue;
                        }
                    }
                    if !mods.named.is_empty() {
                        return Err(reject("42601", "positional argument follows named"));
                    }
                    values.push(self.typed(e)?);
                }
                let resolved = self.function_call(name, values, mods)?;
                Ok(self.record(*location, resolved))
            }
            Some(Syntax::Literal(location)) => Ok(self.record(*location, self.typed(&args[0])?)),
            Some(Syntax::Cast(location, name)) => {
                let value = self.cast(&args[0], name)?;
                Ok(self.record(*location, value))
            }
            Some(Syntax::Array(location)) => {
                let array = self.array(args, None)?;
                Ok(self.record(*location, array))
            }
            Some(Syntax::Operator(location, names)) => {
                if let [l, r] = args {
                    if let Expr::Subquery(q) = r.as_ref() {
                        if self.is_row(l) {
                            let comparison = self.compare_query(names, l, q)?;
                            return Ok(self.record(*location, comparison));
                        }
                    }
                }
                let op = self.operator(names, self.list(args)?, false)?;
                Ok(self.record(*location, op))
            }
            Some(Syntax::ScalarArray(name)) => self.operator(name, self.list(args)?, true),
            Some(Syntax::Comparison(name)) => {
                let Expr::Subquery(q) = args[1].as_ref() else {
                    unreachable!()
                };
                self.compare_query(name, &args[0], q)
            }
            Some(Syntax::ArrayQuery) => {
                let Expr::Subquery(q) = args[0].as_ref() else {
                    unreachable!()
                };
                self.scalar_query(q, true)
            }
            Some(Syntax::Row) => self.node(Kind::Row, RECORDOID, self.expression_list(args)?),
            Some(Syntax::Json(j)) => self.json(j, self.list(args)?),
            Some(Syntax::JsonValue(format)) => self.json_value(*format, self.typed(&args[0])?),
            Some(Syntax::GroupingSet(_)) => unreachable!("grouping set outside GROUP BY"),
            Some(Syntax::Grouping) => {
                if args.len() > 31 {
                    return Err(reject("54023", "GROUPING argument count"));
                }
                let inputs = self.list(args)?;
                if inputs.iter().any(TypedExpr::has_set) {
                    return Err(reject("0A000", "set in GROUPING"));
                }
                if inputs.iter().any(TypedExpr::has_window) {
                    return Err(reject("42803", "window in GROUPING"));
                }
                let aggregate_level = Self::aggregate_level(&inputs, 0)?;
                self.node(Kind::Grouping { aggregate_level }, 23, inputs)
            }
            Some(Syntax::ExpandRow) => Err(reject("0A000", "star in scalar expression")),
            Some(Syntax::Field(name)) => {
                let row = self.typed(&args[0])?;
                if let Some(field) = self.project(&row, name)? {
                    return Ok(field);
                }
                let code = if row.oid() == RECORDOID
                    || self.type_row(row.oid())?.kind == TypeKind::Composite
                {
                    "42703"
                } else {
                    "42809"
                };
                self.function_call(std::slice::from_ref(name), vec![row], Modifiers::default())
                    .map_err(|err| match err {
                        Error::Rejected(e) if matches!(e.sqlstate(), "42883" | "42725") => {
                            reject(code, "field selection")
                        }
                        other => other,
                    })
            }
            Some(Syntax::Subscripts { slice, dimensions }) => {
                self.subscript(self.typed(&args[0])?, &args[1..], *slice, *dimensions)
            }
            Some(Syntax::BooleanTest(_)) => self.construct(
                "boolean test",
                16,
                vec![self.boolean(self.typed(&args[0])?)?],
            ),
            Some(Syntax::SqlValue(op, precision)) => {
                let oid = match op {
                    SvfopCurrentDate => 1082,
                    SvfopCurrentTime | SvfopCurrentTimeN => 1266,
                    SvfopCurrentTimestamp | SvfopCurrentTimestampN => 1184,
                    SvfopLocaltime | SvfopLocaltimeN => 1083,
                    SvfopLocaltimestamp | SvfopLocaltimestampN => 1114,
                    _ => 19,
                };
                Ok(self
                    .construct("SQL value", oid, vec![])?
                    .with_modifier((*precision).min(6)))
            }
            Some(
                Syntax::RecursiveCte(_) | Syntax::TableFunction { .. } | Syntax::TableSample { .. },
            ) => {
                unreachable!("table syntax in expression")
            }
            Some(Syntax::Sort(_)) => unreachable!("sort syntax is handled at the ordering clause"),
            Some(Syntax::NamedArgument(_)) => self.typed(&args[0]),
            None => match name {
                "COALESCE" | "__pg_least" | "__pg_greatest" => {
                    let items = self.list(args)?;
                    let context = match name {
                        "__pg_least" => "LEAST",
                        "__pg_greatest" => "GREATEST",
                        _ => "COALESCE",
                    };
                    let common = self.common(&items, context)?;
                    let items = items
                        .into_iter()
                        .map(|v| self.convert_common(v, common, context))
                        .collect::<Result<Vec<_>>>()?;
                    if name == "COALESCE" && items.iter().any(TypedExpr::has_set) {
                        return Err(reject("0A000", "set in coalesce"));
                    }
                    self.construct(
                        if name == "COALESCE" {
                            "coalesce"
                        } else {
                            "minmax"
                        },
                        common,
                        items,
                    )
                }
                "NULLIF" => {
                    let op = self.operator(&["=".into()], self.list(args)?, false)?;
                    if op.oid() != 16 {
                        return Err(reject("42804", "NULLIF comparison"));
                    }
                    let first = op.children[0].ty;
                    let coll = op.input_collation;
                    let mut result = self.construct("nullif", i64::from(first.id.0), vec![op])?;
                    result.ty = first;
                    if result.collation != 0 {
                        result.collation = coll;
                    }
                    Ok(result)
                }
                _ => self.function_call(
                    &name.split('.').map(String::from).collect::<Vec<_>>(),
                    self.list(args)?,
                    mods,
                ),
            },
        }
    }
    fn is_row(&self, e: &Expr) -> bool {
        matches!(e,Expr::FunctionCall{name,..} if matches!(Syntax::lookup(self.syntax,name.as_str()),Some(Syntax::Row)))
            || matches!(e,Expr::Parenthesized(items) if items.len()>1)
    }

    fn case(
        &self,
        base: Option<&Expr>,
        pairs: &[(Box<Expr>, Box<Expr>)],
        otherwise: Option<&Expr>,
    ) -> Result<TypedExpr> {
        let base = base.map(|e| self.output(self.typed(e)?)).transpose()?;
        let mut conditions = vec![];
        let mut results = vec![];
        for (when, then) in pairs {
            let mut w = self.typed(when)?;
            if let Some(x) = &base {
                let mut test = self.node(Kind::CaseTest, x.oid(), vec![])?;
                test.ty = x.ty;
                test.collation = x.collation;
                w = self.op("=", test, w)?
            }
            conditions.push(self.boolean(w)?);
            results.push(self.typed(then)?);
        }
        // ELSE is the first input for select_common_type.
        results.insert(
            0,
            match otherwise {
                Some(e) => self.typed(e)?,
                None => self.constant(&Literal::Null)?,
            },
        );
        let oid = self.common(&results, "CASE")?;
        let values = self.convert_list(results, ty(oid), Coercion::Implicit)?;
        conditions.extend(base);
        let mut e = self.construct("case", oid, values)?;
        if e.has_set() || conditions.iter().any(TypedExpr::has_set) {
            return Err(reject("0A000", "set in CASE"));
        }
        e.argument_types
            .extend(conditions.iter().map(|c| c.ty.id.0));
        e.children.append(&mut conditions);
        e.arity = e.children.len();
        Ok(e)
    }
    pub(super) fn array_input(
        &self,
        expr: &Expr,
        target: Option<(i64, i32)>,
    ) -> Result<Option<TypedExpr>> {
        match expr {
            Expr::Array { elements } => self.array(elements, target).map(Some),
            Expr::FunctionCall { name, args, .. } => {
                let Some(Syntax::Array(location)) = Syntax::lookup(self.syntax, name.as_str())
                else {
                    return Ok(None);
                };
                let a = self.array(args, target)?;
                Ok(Some(self.record(*location, a)))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn array(
        &self,
        elements: &[Box<Expr>],
        target: Option<(i64, i32)>,
    ) -> Result<TypedExpr> {
        let mut multidim = false;
        let mut values = vec![];
        for e in elements {
            let value = if let Some(nested) = self.array_input(e, target)? {
                multidim = true;
                nested
            } else {
                self.typed(e)?
            };
            multidim |= !matches!(value.oid(), INT2VECTOROID | OIDVECTOROID)
                && get_element_type(self.catalog, value.oid()) != 0;
            values.push(value);
        }
        let (array, elem, context) = if let Some((a, m)) = target {
            let elem = if multidim {
                a
            } else {
                get_element_type(self.catalog, a)
            };
            let mut t = ty(elem);
            t.modifier = TypeMod(m);
            (a, t, Coercion::Explicit)
        } else {
            if values.is_empty() {
                return Err(reject("42P18", "empty array"));
            }
            let common = self.common(&values, "ARRAY")?;
            (
                if multidim {
                    common
                } else {
                    self.array_type(common)?
                },
                ty(common),
                Coercion::Implicit,
            )
        };
        if multidim && get_element_type(self.catalog, array) == 0 {
            return Err(reject("42704", "array element"));
        }
        let children = self.convert_list(values, elem, context)?;
        let modifier = TypedExpr::common_modifier(&children);
        Ok(self
            .node(Kind::Array, array, children)?
            .with_modifier(modifier.0))
    }

    fn subscript(
        &self,
        base: TypedExpr,
        indices: &[Box<Expr>],
        slice: bool,
        dimensions: usize,
    ) -> Result<TypedExpr> {
        let oid = self.base(base.oid())?;
        let row = self.type_row(oid)?;
        let result = match row.subscript {
            Subscript::None => return Err(reject("42804", "subscript handler")),
            Subscript::Jsonb if slice => return Err(reject("42804", "jsonb slice")),
            Subscript::Jsonb => oid,
            Subscript::Raw(elem) => {
                if slice {
                    oid
                } else {
                    elem
                }
            }
            Subscript::Array if slice => {
                if matches!(oid, INT2VECTOROID | OIDVECTOROID) {
                    self.array_type(row.array_element)?
                } else {
                    oid
                }
            }
            Subscript::Array => row.array_element,
        };
        let modifier = base.ty.modifier;
        let mut children = vec![base];
        for idx in indices {
            let e = self.typed(idx)?;
            let target = if row.subscript == Subscript::Jsonb {
                if e.oid() == UNKNOWNOID {
                    25
                } else {
                    let int = resolve::can_coerce_type(
                        self.catalog,
                        &[e.oid()],
                        &[23],
                        Coercion::Implicit,
                    )?;
                    let text = resolve::can_coerce_type(
                        self.catalog,
                        &[e.oid()],
                        &[25],
                        Coercion::Implicit,
                    )?;
                    if int == text {
                        return Err(reject("42804", "jsonb subscript"));
                    }
                    if int {
                        23
                    } else {
                        25
                    }
                }
            } else {
                23
            };
            children.push(self.convert(e, ty(target), Coercion::Assignment)?);
        }
        if dimensions > 6 && row.subscript != Subscript::Jsonb {
            return Err(reject("54000", "array dimensions"));
        }
        Ok(self
            .node(Kind::Subscript, result, children)?
            .with_modifier(modifier.0))
    }
    fn in_list(&self, left: TypedExpr, right: Vec<TypedExpr>, not: bool) -> Result<TypedExpr> {
        let op = if not { "<>" } else { "=" };
        let (mut vars, mut others): (Vec<_>, Vec<_>) = right
            .into_iter()
            .partition(|e| e.contains(|k| matches!(k, Kind::Column { depth: 0, .. })));
        let mut children = vec![];
        if others.len() > 1 {
            let ids = std::iter::once(left.oid())
                .chain(others.iter().map(TypedExpr::oid))
                .collect::<Vec<_>>();
            if let Some(common) = resolve::generic::common_oid(self.catalog, &ids)? {
                let array = self.type_row(common)?.array_type;
                if array != 0
                    && common != RECORDOID
                    && resolve::can_coerce_type(
                        self.catalog,
                        &ids,
                        &vec![common; ids.len()],
                        Coercion::Implicit,
                    )?
                {
                    let items = self.convert_list(
                        std::mem::take(&mut others),
                        ty(common),
                        Coercion::Implicit,
                    )?;
                    children.push(self.operator(
                        &[op.into()],
                        vec![left.clone(), self.node(Kind::Array, array, items)?],
                        true,
                    )?);
                }
            }
        }
        vars.append(&mut others);
        for r in vars {
            children.push(self.boolean(self.op(op, left.clone(), r)?)?)
        }
        self.construct("in", 16, children)
    }

    pub(super) fn convert_list(
        &self,
        items: Vec<TypedExpr>,
        target: DialectType,
        context: Coercion,
    ) -> Result<Vec<TypedExpr>> {
        items
            .into_iter()
            .map(|e| self.convert(e, target, context))
            .collect()
    }
}
