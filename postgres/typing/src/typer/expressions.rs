// PostgreSQL 18.6 parse_expr.c and parse_node.c. See licenses/postgres-license.md.
use super::*;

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
            Expr::FunctionCall { name, args, .. } => self.call(name.as_str(), args),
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

    fn call(&self, name: &str, args: &[Box<Expr>]) -> Result<TypedExpr> {
        match Syntax::lookup(self.syntax, name) {
            Some(Syntax::Literal(location)) => Ok(self.record(*location, self.typed(&args[0])?)),
            Some(Syntax::Cast(location, name)) => {
                let value = self.cast(&args[0], name)?;
                Ok(self.record(*location, value))
            }
            _ => Err(Unsupported::Call.into()),
        }
    }
}
