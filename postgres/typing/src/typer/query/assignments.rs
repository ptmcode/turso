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
            Stmt::Insert {
                with,
                tbl_name,
                returning,
                ..
            }
            | Stmt::Delete {
                with,
                tbl_name,
                returning,
                ..
            } => (with, tbl_name, returning),
            Stmt::Update(update) => (&update.with, &update.tbl_name, &update.returning),
            Stmt::CreateIndex {
                tbl_name,
                columns,
                where_clause,
                with_clause,
                ..
            } => {
                let (mut level, _) = self.enter(&None)?;
                let table = self
                    .relations
                    .iter()
                    .find(|r| r.name == tbl_name.as_str())
                    .ok_or_else(|| reject("42P01", "index table"))?;
                level.bind(table.clone())?;
                let mut q = TypedQuery::default();
                if let Some(e) = where_clause {
                    q.clauses.push(level.predicate(e)?)
                }
                for c in columns {
                    q.clauses.push(level.typed(&c.expr)?)
                }
                for (_, e) in with_clause {
                    q.clauses.push(level.typed(e)?)
                }
                return Ok(q);
            }
            _ => return Err(Unsupported::Node("statement").into()),
        };
        let (mut level, clauses) = self.enter(with)?;
        let mut q = TypedQuery {
            clauses,
            ..Default::default()
        };
        let target = level.relation(table)?;
        if let Stmt::Insert { columns, body, .. } = stmt {
            level.insert(&target, columns, body, &mut q.clauses)?;
        }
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
    fn insert(
        &self,
        target: &Relation,
        columns: &[ast::Name],
        body: &ast::InsertBody,
        clauses: &mut Vec<TypedExpr>,
    ) -> Result<()> {
        let ast::InsertBody::Select(select, conflict) = body else {
            return Ok(());
        };
        let targets = if columns.is_empty() {
            target.columns.iter().collect()
        } else {
            let mut seen = std::collections::HashSet::new();
            columns
                .iter()
                .map(|n| {
                    let col = column(target, n)?;
                    if !seen.insert(n.as_str()) {
                        return Err(reject("42701", "duplicate INSERT column"));
                    }
                    Ok(col)
                })
                .collect::<Result<Vec<_>>>()?
        };
        let check_width = |width| {
            if width > targets.len() || !columns.is_empty() && width < targets.len() {
                Err(reject("42601", "INSERT column count"))
            } else {
                Ok(())
            }
        };
        if let ast::OneSelect::Values(rows) = &select.body.select {
            let (mut level, with) = self.enter(&select.with)?;
            clauses.extend(with);
            // transformInsertStmt treats one row as a SELECT target list
            // for set-returning functions.
            level.expr_context = if rows.len() == 1 {
                ExprContext::SingleRowInsert
            } else {
                ExprContext::Values
            };
            let mut width = None;
            for row in rows {
                let mut items = vec![];
                for expr in row {
                    if let Some(fields) = level.expand_row(expr)? {
                        items.extend(fields.into_iter().map(|(_, field)| Some(field)));
                    } else if matches!(**expr, Expr::Default) {
                        items.push(None);
                    } else {
                        items.push(Some(level.typed(expr)?));
                    }
                }
                if width.replace(items.len()).is_some_and(|n| n != items.len()) {
                    return Err(reject("42601", "VALUES width"));
                }
                check_width(items.len())?;
                for (item, col) in items.into_iter().zip(&targets) {
                    clauses.push(match item {
                        Some(input) => self.assign_value(input, col)?,
                        None => self.assigned(&Expr::Default, col)?,
                    });
                }
            }
        } else {
            let mut sub = self.query(select, false)?;
            check_width(sub.targets.len())?;
            sub.targets = sub
                .targets
                .into_iter()
                .zip(targets)
                .map(|(e, c)| self.assign_value(e, c))
                .collect::<Result<_>>()?;
            clauses.push(sub.into_node(self, RECORDOID)?);
        }
        if let Some(conflict) = conflict {
            let mut level = self.clone();
            level.bind(target.clone())?;
            if let Some(index) = &conflict.index {
                for item in &index.targets {
                    clauses.push(level.typed(&item.expr)?)
                }
                if let Some(e) = &index.where_clause {
                    clauses.push(level.predicate(e)?)
                }
            }
            if let ast::UpsertDo::Set { sets, where_clause } = &conflict.do_clause {
                let mut excluded = target.clone();
                excluded.name = "excluded".into();
                level.bind(excluded)?;
                level.assign(target, sets, clauses)?;
                if let Some(e) = where_clause {
                    clauses.push(level.predicate(e)?)
                }
            }
        }
        Ok(())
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
