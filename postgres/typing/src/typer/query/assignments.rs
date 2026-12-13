// PostgreSQL 18.6 analyze.c and parse_target.c. See licenses/postgres-license.md.
use super::*;

impl Typer<'_> {
    pub(in crate::typer) fn statement(&self, stmt: &ast::Stmt) -> Result<TypedQuery> {
        use ast::Stmt;
        let (with, table, returning) = match stmt {
            Stmt::Select(select)
            | Stmt::CreateView { select, .. }
            | Stmt::CreateMaterializedView { select, .. }
            | Stmt::CreateTable {
                body: ast::CreateTableBody::AsSelect { select, .. },
                ..
            } => return self.query(select, true),
            Stmt::Delete {
                with,
                tbl_name,
                returning,
                ..
            } => (with, tbl_name, returning),
            Stmt::Update(update) => (&update.with, &update.tbl_name, &update.returning),
            _ => return Err(Unsupported::Node("statement").into()),
        };
        let (mut level, clauses) = self.enter(with)?;
        let mut q = TypedQuery {
            clauses,
            ..Default::default()
        };
        let target = level.relation(table)?;
        level.bind(target.clone())?;
        let predicate = match stmt {
            Stmt::Update(u) => {
                if let Some(from) = &u.from {
                    level.bind_from(from, &mut q.clauses)?
                }
                u.where_clause.as_deref()
            }
            Stmt::Delete { where_clause, .. } => where_clause.as_deref(),
            _ => None,
        };
        if let Some(e) = predicate {
            q.clauses.push(level.predicate(e)?)
        }
        // transformUpdateStmt transforms RETURNING before its SET list.
        level.targets(returning, &mut q, true)?;
        q.targets = q
            .targets
            .into_iter()
            .map(|e| {
                e.check_scalar("RETURNING")?;
                level.output(e)
            })
            .collect::<Result<_>>()?;
        if let Stmt::Update(u) = stmt {
            level.assign(&target, &u.sets, &mut q.clauses)?
        }
        Ok(q)
    }
    fn assign(
        &self,
        relation: &Relation,
        sets: &[ast::Set],
        clauses: &mut Vec<TypedExpr>,
    ) -> Result<()> {
        let mut seen = std::collections::HashSet::new();
        for set in sets {
            for name in &set.col_names {
                if !seen.insert(name.as_str()) {
                    return Err(reject("42601", "duplicate UPDATE column"));
                }
            }
            match set.col_names.as_slice() {
                [n] => clauses.push(self.assigned(&set.expr, column(relation, n)?)?),
                names => {
                    let values = if let Expr::Subquery(select) = &*set.expr {
                        let mut query = self.query(select, false)?;
                        clauses.append(&mut query.clauses);
                        clauses.append(&mut query.group_keys);
                        query.targets
                    } else {
                        self.typed(&set.expr)?.children
                    };
                    if names.len() != values.len() {
                        return Err(reject("42601", "assignment width"));
                    }
                    for (n, input) in names.iter().zip(values) {
                        clauses.push(self.assign_value(input, column(relation, n)?)?)
                    }
                }
            }
        }
        Ok(())
    }
    fn assign_value(&self, input: TypedExpr, col: &Column) -> Result<TypedExpr> {
        let source = input.oid();
        self.convert(input, col.ty, Coercion::Assignment)
            .map_err(|e| match e {
                Error::Rejected(ref reason) if reason.sqlstate() == "42804" => reject(
                    "42804",
                    format!(
                        "column \"{}\" is of type {} but expression is of type {}",
                        col.name,
                        self.catalog.format_type_name(i64::from(col.ty.id.0)),
                        self.catalog.format_type_name(source)
                    ),
                ),
                _ => e,
            })
    }

    pub(super) fn assigned(&self, e: &Expr, col: &Column) -> Result<TypedExpr> {
        if matches!(e, Expr::Default) {
            return Ok(self
                .construct("default", i64::from(col.ty.id.0), vec![])?
                .with_modifier(col.ty.modifier.0));
        }
        let input = self.typed(e)?;
        input.check_scalar("assignment")?;
        self.assign_value(input, col)
    }
}
fn column<'a>(r: &'a Relation, name: &ast::Name) -> Result<&'a Column> {
    r.columns
        .iter()
        .find(|c| c.name == name.as_str())
        .ok_or_else(|| reject("42703", "assignment column"))
}
