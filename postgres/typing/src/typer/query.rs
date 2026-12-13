// PostgreSQL 18.6 analyze.c, parse_clause.c, parse_expr.c and parse_target.c.
// See licenses/postgres-license.md.
use super::*;

#[derive(Clone, Default)]
pub(super) struct Scope {
    pub(super) tables: Vec<Relation>,
    // USING changes the unqualified namespace and star expansion only.
    columns: Vec<(String, TypedExpr)>,
}

impl Scope {
    fn unique(columns: &[(String, TypedExpr)], name: &str) -> Result<Option<usize>> {
        let mut matching = columns.iter().enumerate().filter(|(_, (n, _))| n == name);
        let first = matching.next().map(|(i, _)| i);
        if matching.next().is_some() {
            return Err(reject("42702", format!("ambiguous column name: {name}")));
        }
        Ok(first)
    }
}

impl TypedExpr {
    fn at_depth(&self, depth: usize) -> Self {
        let mut result = self.clone();
        if let Kind::Column { depth: d, .. } = &mut result.kind {
            *d = depth;
        }
        if depth > 0 {
            for child in &mut result.children {
                *child = child.at_depth(depth);
            }
        }
        result
    }
}

impl Typer<'_> {
    pub(super) fn bind(&mut self, rel: Relation) -> Result<()> {
        let scope = self.scopes.last().unwrap();
        let relation = scope.tables.len();
        if !rel.name.is_empty() && scope.tables.iter().any(|t| t.name == rel.name) {
            return Err(reject("42712", "duplicate relation alias"));
        }
        let columns = rel
            .columns
            .iter()
            .enumerate()
            .map(|(column, c)| {
                let e = self.bound_column(c, 0, relation, column)?;
                Ok((c.name.clone(), e))
            })
            .collect::<Result<Vec<_>>>()?;
        let scope = self.scopes.last_mut().unwrap();
        scope.columns.extend(columns);
        scope.tables.push(rel);
        Ok(())
    }

    pub(super) fn column(
        &self,
        ns: Option<i64>,
        table: Option<&str>,
        name: &str,
    ) -> Result<TypedExpr> {
        for (depth, scope) in self.scopes.iter().rev().enumerate() {
            if table.is_none() {
                if let Some(i) = Scope::unique(&scope.columns, name)? {
                    return Ok(scope.columns[i].1.at_depth(depth));
                }
            }
            let mut found = None;
            let mut visible = false;
            for (relation, r) in scope.tables.iter().enumerate() {
                if table.is_some_and(|t| t != r.name) || ns.is_some_and(|ns| ns != r.namespace) {
                    continue;
                }
                visible = true;
                if table.is_some() && name == "*" {
                    return self.whole_row(r, depth, relation);
                }
                // System attributes participate in lookup, never in SELECT *.
                if name == "tableoid" && matches!(r.relkind, Some('r' | 'm' | 'p' | 'S' | 'f')) {
                    if found.is_some() {
                        return Err(reject("42702", format!("ambiguous column name: {name}")));
                    }
                    found = Some(self.node(
                        Kind::Column {
                            depth,
                            relation,
                            column: usize::MAX - 1,
                        },
                        26,
                        vec![],
                    )?);
                }
                for (column, c) in r.columns.iter().enumerate().filter(|(_, c)| c.name == name) {
                    if found.is_some() {
                        return Err(reject("42702", format!("ambiguous column name: {name}")));
                    }
                    let e = self.bound_column(c, depth, relation, column)?;
                    found = Some(e)
                }
            }
            if let Some(e) = found {
                return Ok(e);
            }
            if table.is_some() && visible {
                return Err(reject(
                    "42703",
                    format!("no such column: {}.{name}", table.unwrap()),
                ));
            }
            if table.is_none() {
                if let Some((relation, r)) = scope
                    .tables
                    .iter()
                    .enumerate()
                    .find(|(_, r)| r.name == name)
                {
                    return self.whole_row(r, depth, relation);
                }
            }
        }
        Err(match table {
            Some(t) => reject("42P01", format!("no such table: {t}")),
            None => reject("42703", format!("no such column: {name}")),
        })
    }

    fn whole_row(&self, r: &Relation, depth: usize, relation: usize) -> Result<TypedExpr> {
        self.node(
            Kind::Column {
                depth,
                relation,
                column: usize::MAX,
            },
            if r.row_type == 0 {
                RECORDOID
            } else {
                i64::from(r.row_type)
            },
            vec![],
        )
    }

    fn bound_column(
        &self,
        c: &Column,
        depth: usize,
        relation: usize,
        column: usize,
    ) -> Result<TypedExpr> {
        let mut e = self.node(
            Kind::Column {
                depth,
                relation,
                column,
            },
            i64::from(c.ty.id.0),
            vec![],
        )?;
        e.ty = c.ty;
        e.collation = c.collation;
        Ok(e)
    }}

impl Typer<'_> {
    pub(super) fn expression_list(&self, items: &[Box<Expr>]) -> Result<Vec<TypedExpr>> {
        let mut result = vec![];
        for item in items {
            if let Some(fields) = self.expand_row(item)? {
                result.extend(fields.into_iter().map(|(_, value)| value));
            } else {
                result.push(self.typed(item)?);
            }
        }
        Ok(result)
    }

    // parse_target.c ExpandRowReference expands a whole-row variable
    // to its columns. For other expressions each field retains its input.
    fn expand_row(&self, expr: &Expr) -> Result<Option<Vec<(String, TypedExpr)>>> {
        let Expr::FunctionCall { name, args, .. } = expr else {
            return Ok(None);
        };
        if !matches!(
            Syntax::lookup(self.syntax, name.as_str()),
            Some(Syntax::ExpandRow)
        ) {
            return Ok(None);
        }
        let row = self.typed(&args[0])?;
        let mut fields = vec![];
        if let Kind::Column {
            depth,
            relation,
            column: usize::MAX,
        } = row.kind
        {
            let table = &self.scopes[self.scopes.len() - 1 - depth].tables[relation];
            for (column, c) in table.columns.iter().enumerate() {
                let value = self.bound_column(c, depth, relation, column)?;
                fields.push((c.name.clone(), value));
            }
        } else {
            let columns = self
                .row_columns(&row)
                .ok_or_else(|| reject("42809", "star on scalar"))?;
            for (index, column) in columns.into_iter().enumerate() {
                fields.push((column.name.clone(), self.field(&row, index, &column)?));
            }
        }
        Ok(Some(fields))
    }
}
