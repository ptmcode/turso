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
            Stmt::Delete { where_clause, .. } => where_clause.as_deref(),
            _ => None,
        };
        if let Some(e) = predicate {
            q.clauses.push(level.predicate(e)?)
        }
        level.targets(returning, &mut q, true)?;
        q.targets = q
            .targets
            .into_iter()
            .map(|e| {
                e.check_scalar("RETURNING")?;
                level.output(e)
            })
            .collect::<Result<_>>()?;
        Ok(q)
    }
}
