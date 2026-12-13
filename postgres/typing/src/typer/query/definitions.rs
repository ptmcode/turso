// Expression contexts in parse_utilcmd.c and heap.c, PostgreSQL 18.6.
// See licenses/postgres-license.md.
use super::*;

impl Typer<'_> {
    pub(super) fn definition(&self, stmt: &ast::Stmt) -> Result<TypedQuery> {
        use ast::{AlterTableBody as Alter, Stmt};
        let (mut level, _) = self.enter(&None)?;
        let mut q = TypedQuery::default();
        let (mut relation, columns, constraints) = match stmt {
            Stmt::CreateTable {
                tbl_name,
                body:
                    ast::CreateTableBody::ColumnsAndConstraints {
                        columns,
                        constraints,
                        ..
                    },
                ..
            } => (
                Relation {
                    name: tbl_name.name.as_str().into(),
                    ..Default::default()
                },
                columns.as_slice(),
                constraints.as_slice(),
            ),
            Stmt::AlterTable(alter) => {
                let mut r = level.relation(&alter.name)?;
                match &alter.body {
                    Alter::AddColumn(col) => (r, std::slice::from_ref(col), &[][..]),
                    Alter::AlterColumn { old, new } => {
                        r.columns.retain(|c| c.name != old.as_str());
                        (r, std::slice::from_ref(new), &[][..])
                    }
                    Alter::AddConstraint(check) => (r, &[][..], std::slice::from_ref(check)),
                    _ => return Err(Unsupported::Node("ALTER TABLE").into()),
                }
            }
            Stmt::CreatePolicy(policy) => {
                level.bind(level.relation(&policy.tbl_name)?)?;
                for e in policy.using_expr.iter().chain(&policy.check_expr) {
                    q.clauses.push(level.predicate(e)?);
                }
                return Ok(q);
            }
            Stmt::CreateDomain {
                base_type,
                default,
                constraints,
                ..
            } => {
                let ty = level.named_type(&ast::Type {
                    name: base_type.clone(),
                    size: None,
                    array_dimensions: 0,
                })?;
                let value = Column {
                    name: "value".into(),
                    ty,
                    collation: level.type_row(i64::from(ty.id.0))?.collation,
                };
                if let Some(e) = default {
                    q.clauses.push(level.assigned(e, &value)?);
                }
                level.bind(Relation {
                    columns: vec![value],
                    ..Default::default()
                })?;
                for constraint in constraints {
                    q.clauses.push(level.predicate(&constraint.check)?);
                }
                return Ok(q);
            }
            _ => return Err(Unsupported::Node("statement").into()),
        };
        // A generated column or CHECK may name a later column.
        let start = relation.columns.len();
        for c in columns {
            let ty = level.named_type(c.col_type.as_ref().ok_or(Unsupported::TypeName)?)?;
            let collation = level.type_row(i64::from(ty.id.0))?.collation;
            relation.columns.push(Column {
                name: c.col_name.as_str().into(),
                ty,
                collation,
            });
        }
        level.bind(relation.clone())?;
        for (c, col) in columns.iter().zip(&relation.columns[start..]) {
            for constraint in &c.constraints {
                use ast::ColumnConstraint::*;
                let e = match &constraint.constraint {
                    Default(e) => {
                        let value = level.assigned(e, col)?;
                        if value.contains(|k| matches!(k, Kind::Column { .. })) {
                            return Err(reject("0A000", "default column reference"));
                        }
                        value
                    }
                    Generated { expr, .. } => level.assigned(expr, col)?,
                    Check { expr, .. } => level.check_constraint(expr)?,
                    _ => continue,
                };
                q.clauses.push(e);
            }
        }
        for constraint in constraints {
            if let ast::TableConstraint::Check { expr, .. } = &constraint.constraint {
                q.clauses.push(level.check_constraint(expr)?);
            }
        }
        Ok(q)
    }

    fn check_constraint(&self, expr: &Expr) -> Result<TypedExpr> {
        let result = self.boolean_argument(expr, "CHECK")?;
        result.check_scalar("CHECK")?;
        Ok(result)
    }
}
