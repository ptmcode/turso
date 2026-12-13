// PostgreSQL 18.6 analyze.c, parse_clause.c, parse_expr.c and parse_target.c.
// See licenses/postgres-license.md.
use super::*;

mod assignments;
mod definitions;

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
    fn check_scalar(&self, context: &'static str) -> Result<()> {
        if self.has_aggregate() {
            return Err(reject("42803", context));
        }
        if self.has_window() {
            return Err(reject("42P20", context));
        }
        if self.has_set() {
            return Err(reject("0A000", context));
        }
        Ok(())
    }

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
    pub(super) fn scalar_query(&self, q: &ast::Select, array: bool) -> Result<TypedExpr> {
        let sub = self.query(q, true)?;
        let [target] = sub.targets.as_slice() else {
            return Err(reject("42601", "scalar subquery width"));
        };
        // get_promoted_array_type adds a dimension when the element
        // is itself an array. A vector can have its own array type.
        let oid = if array {
            let row = self.type_row(target.oid())?;
            if row.array_type == 0 && row.array_element != 0 {
                target.oid()
            } else {
                self.array_type(target.oid())?
            }
        } else {
            target.oid()
        };
        let collation = target.collation;
        let modifier = target.ty.modifier;
        let mut node = sub.into_node(self, oid)?;
        node.collation = collation;
        node.ty.modifier = modifier;
        Ok(node)
    }

    pub(super) fn compare_query(
        &self,
        names: &[String],
        lhs: &Expr,
        q: &ast::Select,
    ) -> Result<TypedExpr> {
        let sub = self.query(q, true)?;
        let left = self.typed(lhs)?;
        let args = if left.kind == Kind::Row {
            left.children
        } else {
            vec![left]
        };
        let outputs = sub
            .targets
            .iter()
            .enumerate()
            .map(|(i, target)| {
                let mut e = self.node(Kind::QueryOutput(i), target.oid(), vec![])?;
                e.ty = target.ty;
                e.collation = target.collation;
                Ok(e)
            })
            .collect::<Result<_>>()?;
        let comparison = self.row_compare(names, args, outputs)?;
        self.construct(
            "subquery comparison",
            16,
            vec![comparison, sub.into_node(self, RECORDOID)?],
        )
    }

    pub(super) fn query(&self, select: &ast::Select, output: bool) -> Result<TypedQuery> {
        self.query_body(select, output, None)
    }

    fn query_body(
        &self,
        select: &ast::Select,
        output: bool,
        recursive: Option<(&str, &[ast::IndexedColumn])>,
    ) -> Result<TypedQuery> {
        let (mut level, clauses) = self.enter(&select.with)?;
        let mut q = level.one_select(
            &select.body.select,
            output && select.body.compounds.is_empty(),
        )?;
        if !select.body.compounds.is_empty() {
            level.finish_select(&select.body.select, &mut q)?;
        }
        q.clauses.extend(clauses);
        for (index, branch) in select.body.compounds.iter().enumerate() {
            // determineRecursiveColTypes publishes the left side of UNION
            // before transforming the recursive term.
            let recursive = recursive.filter(|_| index + 1 == select.body.compounds.len());
            if let Some((name, columns)) = recursive {
                q.targets = self.output_columns(q.targets)?;
                level.ctes.push(q.cte(name, columns)?);
            }
            *level.scopes.last_mut().unwrap() = Scope::default();
            let mut right = level.one_select(&branch.select, false)?;
            level.finish_select(&branch.select, &mut right)?;
            if q.targets.len() != right.targets.len() {
                return Err(reject("42601", "set operation width"));
            }
            q.clauses.extend(right.clauses);
            q.clauses.extend(right.group_keys);
            let mut targets = vec![];
            for (l, r) in q.targets.into_iter().zip(right.targets) {
                let (initial, coll) = (l.ty, l.collation);
                let merged = self.merge(
                    vec![l, r],
                    match branch.operator {
                        ast::CompoundOperator::Union | ast::CompoundOperator::UnionAll => "UNION",
                        ast::CompoundOperator::Intersect => "INTERSECT",
                        ast::CompoundOperator::Except => "EXCEPT",
                    },
                )?;
                if branch.operator != ast::CompoundOperator::UnionAll {
                    if merged.collation_conflict {
                        return Err(reject("42P21", "set operation collation"));
                    }
                    level.comparison_type(merged.oid(), false)?;
                }
                if recursive.is_some() {
                    if initial != merged.ty {
                        return Err(reject("42804", "recursive column type"));
                    }
                    if coll != merged.collation {
                        return Err(reject("42P21", "recursive column collation"));
                    }
                }
                targets.push(merged);
            }
            q.targets = targets;
        }
        for key in &select.order_by {
            let value = level.sort_target(level.sort_operand(&key.expr), &q)?;
            level.check_sort_operator(&key.expr, &value)?;
            if !q.targets.contains(&value) {
                if !select.body.compounds.is_empty() {
                    return Err(reject("0A000", "set operation order expression"));
                }
                if matches!(
                    select.body.select,
                    ast::OneSelect::Select {
                        distinctness: Some(ast::SelectDistinctness::Distinct),
                        ..
                    }
                ) {
                    return Err(reject("42P10", "DISTINCT order expression"));
                }
            }
            q.clauses.push(value)
        }
        if let Some(limit) = &select.limit {
            for e in limit.offset.iter().chain([&limit.expr]) {
                let input = level.typed(e)?;
                input.check_scalar("LIMIT")?;
                let e = level.convert(input, ty(20), Coercion::Assignment)?;
                if e.contains(|k| matches!(k, Kind::Column { depth: 0, .. })) {
                    return Err(reject("42P10", "LIMIT variable"));
                }
                q.clauses.push(e);
            }
        }
        if select.body.compounds.is_empty() {
            level.finish_select(&select.body.select, &mut q)?;
        } else {
            level.check_sort_collations()?;
        }
        if output {
            q.targets = self.output_columns(q.targets)?;
        }
        // expandRecordVariable needs the source field types after the
        // subquery scope has gone away. RECORDOID alone has no descriptor.
        for (index, target) in q.targets.iter().enumerate() {
            if target.oid() == RECORDOID {
                if let Some(fields) = level.row_columns(target) {
                    q.record_fields.insert(index, fields);
                }
            }
        }
        Ok(q)
    }

    fn output_columns(&self, targets: Vec<TypedExpr>) -> Result<Vec<TypedExpr>> {
        targets.into_iter().map(|e| self.output(e)).collect()
    }

    fn enter(&self, with: &Option<ast::With>) -> Result<(Self, Vec<TypedExpr>)> {
        let mut level = self.clone();
        level.windows = RefCell::default();
        level.sort_conflict = Rc::default();
        level.expr_context = ExprContext::Ordinary;
        level.scopes.push(Scope::default());
        let mut clauses = vec![];
        if let Some(with) = with {
            for cte in &with.ctes {
                let (name, recursive) = match Syntax::lookup(level.syntax, cte.tbl_name.as_str()) {
                    Some(Syntax::RecursiveCte(name)) => {
                        (name.as_str(), Some((name.as_str(), cte.columns.as_slice())))
                    }
                    _ => (cte.tbl_name.as_str(), None),
                };
                let sub = level.query_body(&cte.select, true, recursive)?;
                level.ctes.push(sub.cte(name, &cte.columns)?);
                clauses.push(sub.into_node(self, RECORDOID)?);
            }
        }
        Ok((level, clauses))
    }

    fn one_select(&mut self, select: &ast::OneSelect, output: bool) -> Result<TypedQuery> {
        let mut q = TypedQuery::default();
        match select {
            ast::OneSelect::Values(rows) => {
                let mut level = self.clone();
                level.expr_context = ExprContext::Values;
                let mut columns = Vec::new();
                for (i, raw) in rows.iter().enumerate() {
                    let row = level.expression_list(raw)?;
                    if i == 0 {
                        columns.resize_with(row.len(), Vec::new);
                    } else if row.len() != columns.len() {
                        return Err(reject("42601", "VALUES width"));
                    }
                    for (col, e) in columns.iter_mut().zip(row) {
                        col.push(e)
                    }
                }
                for column in columns {
                    q.targets.push(self.merge(column, "values")?);
                    q.names.push(format!("column{}", q.targets.len()));
                }
            }
            ast::OneSelect::Select {
                from,
                columns,
                where_clause,
                group_by,
                distinctness,
                ..
            } => {
                if let Some(from) = from {
                    self.bind_from(from, &mut q.clauses)?
                }
                self.targets(columns, &mut q, output)?;
                if let Some(e) = where_clause {
                    q.clauses.push(self.predicate(e)?)
                }
                q.grouped_from = q.clauses.len();
                if let Some(group) = group_by {
                    if let Some(e) = &group.having {
                        let having = self.typed(e)?;
                        if having.has_window() {
                            return Err(reject("42P20", "window in HAVING"));
                        }
                        if having.has_set() {
                            return Err(reject("0A000", "set in HAVING"));
                        }
                        q.clauses.push(self.boolean(having)?)
                    }
                    let mut sets = 1usize;
                    for key in &group.exprs {
                        sets = sets.saturating_mul(self.group_key(key, &mut q)?);
                    }
                    if sets > 4096 {
                        return Err(reject("54001", "too many grouping sets"));
                    }
                }
                if let Some(d) = distinctness {
                    if matches!(d, ast::SelectDistinctness::Distinct) {
                        for value in &q.targets {
                            self.require_comparison(&self.output(value.clone())?, false)?;
                        }
                    }
                    for item in d.exprs() {
                        let value = self.sort_target(item, &q)?;
                        self.require_comparison(&value, false)?;
                        q.clauses.push(value)
                    }
                }
            }
        }
        Ok(q)
    }

    // transformGroupingSet builds one flat list of typed keys. Count
    // the combinations for parseCheckAggregates without materializing them.
    fn group_key(&self, expr: &Expr, q: &mut TypedQuery) -> Result<usize> {
        use turso_pg_parser::translator::analysis::GroupingSetKind::*;
        if let Expr::FunctionCall { name, args, .. } = expr {
            if let Some(Syntax::GroupingSet(kind)) = Syntax::lookup(self.syntax, name.as_str()) {
                let mut sets = 0usize;
                for item in args {
                    sets = sets.saturating_add(self.group_key(item, q)?);
                }
                return match kind {
                    GroupingSetEmpty | GroupingSetSimple => Ok(1),
                    GroupingSetSets => Ok(sets),
                    GroupingSetRollup => Ok(args.len() + 1),
                    GroupingSetCube if args.len() > 12 => Err(reject("54011", "CUBE width")),
                    GroupingSetCube => Ok(1 << args.len()),
                    Undefined => unreachable!("unknown grouping set"),
                };
            }
        }
        // A bare name in GROUP BY prefers a local FROM column to an alias.
        let value = if matches!(expr, Expr::Id(n) if Scope::unique(&self.scopes.last().unwrap().columns,n.as_str())?.is_some())
        {
            self.typed(expr)?
        } else {
            self.sort_target(expr, q)?
        };
        if value.has_aggregate() {
            return Err(reject("42803", "aggregate in GROUP BY"));
        }
        if value.has_window() {
            return Err(reject("42P20", "window in GROUP BY"));
        }
        self.require_comparison(&value, false)?;
        if !q.group_keys.contains(&value) {
            q.group_keys.push(value);
        }
        Ok(1)
    }

    fn predicate(&self, e: &Expr) -> Result<TypedExpr> {
        let mut level = self.clone();
        level.expr_context = ExprContext::Predicate;
        let e = level.typed(e)?;
        e.check_scalar("predicate")?;
        self.boolean(e)
    }

    fn merge(&self, values: Vec<TypedExpr>, kind: &'static str) -> Result<TypedExpr> {
        let common = self.common(&values, kind)?;
        let mut items = Vec::with_capacity(values.len());
        for value in values {
            // transformSetOperationTree leaves unknown expressions alone
            // unless they are constants or parameters. Only the set output
            // acquires the common type in that case.
            if matches!(kind, "UNION" | "INTERSECT" | "EXCEPT")
                && value.oid() == UNKNOWNOID
                && !matches!(value.kind, Kind::Constant(_) | Kind::Parameter(_))
            {
                items.push(value);
            } else {
                items.push(self.convert_common(value, common, kind)?);
            }
        }
        let node = match kind {
            "UNION" | "INTERSECT" | "EXCEPT" => "set operation",
            _ => kind,
        };
        self.construct(node, common, items)
    }

    fn bind_from(&mut self, from: &ast::FromClause, clauses: &mut Vec<TypedExpr>) -> Result<()> {
        let mut start = self.scopes.last().unwrap().columns.len();
        let mut first_table = self.scopes.last().unwrap().tables.len();
        self.table(&from.select, clauses)?;
        for join in &from.joins {
            let width = self.scopes.last().unwrap().columns.len();
            if matches!(join.operator, ast::JoinOperator::Comma) {
                start = width;
                first_table = self.scopes.last().unwrap().tables.len();
            }
            self.table(&join.table, clauses)?;
            let scope = self.scopes.last().unwrap();
            let (prefix, joined) = scope.columns.split_at(start);
            let (left, right) = joined.split_at(width - start);
            let names = match &join.constraint {
                Some(ast::JoinConstraint::On(e)) => {
                    // JOIN binds more tightly than a comma. Keep the table
                    // indexes stable while hiding earlier FROM items.
                    let mut on = self.clone();
                    let visible = on.scopes.last_mut().unwrap();
                    visible.columns.drain(..start);
                    visible.tables[..first_table].fill_with(Relation::default);
                    clauses.push(on.predicate(e)?);
                    continue;
                }
                Some(ast::JoinConstraint::Using(names)) => names
                    .iter()
                    .map(|n| n.as_str().to_owned())
                    .collect::<Vec<_>>(),
                None if matches!(join.operator,ast::JoinOperator::TypedJoin(Some(t)) if t.contains(ast::JoinType::NATURAL)) => {
                    left.iter()
                        .filter(|(l, _)| right.iter().any(|(r, _)| l == r))
                        .map(|(n, _)| n.clone())
                        .collect()
                }
                None => continue,
            };
            let mut merged = vec![];
            for name in &names {
                if merged.iter().any(|(n, _)| n == name) {
                    return Err(reject("42701", "duplicate USING column"));
                }
                let lookup = |side: &[(String, TypedExpr)]| {
                    let i = Scope::unique(side, name)?
                        .ok_or_else(|| reject("42703", "USING column"))?;
                    Ok::<_, Error>(side[i].1.clone())
                };
                let l = lookup(left)?;
                let r = lookup(right)?;
                clauses.push(self.op("=", l.clone(), r.clone())?);
                merged.push((name.clone(), self.merge(vec![l, r], "join")?));
            }
            merged.splice(..0, prefix.iter().cloned());
            merged.extend(joined.iter().filter(|(n, _)| !names.contains(n)).cloned());
            self.scopes.last_mut().unwrap().columns = merged;
        }
        Ok(())
    }

    fn table(&mut self, table: &ast::SelectTable, clauses: &mut Vec<TypedExpr>) -> Result<()> {
        let rel = match table {
            ast::SelectTable::Table(n, alias, _) => {
                let mut r = self.relation(n)?;
                if let Some(a) = alias {
                    r.name = a.name().as_str().into();
                    r.namespace = 0
                }
                r
            }
            ast::SelectTable::Select {
                select,
                alias,
                lateral,
            } => {
                let mut inner = self.clone();
                if !lateral {
                    *inner.scopes.last_mut().unwrap() = Scope::default();
                }
                let sub = inner.query(select, true)?;
                let r = sub.relation(alias.as_ref().map_or("", |a| a.name().as_str()));
                clauses.push(sub.into_node(self, RECORDOID)?);
                r
            }
            ast::SelectTable::TableCall(n, args, alias) => {
                if let Some(Syntax::TableSample {
                    relation,
                    method,
                    repeatable,
                }) = Syntax::lookup(self.syntax, n.name.as_str())
                {
                    let mut table = self.relation(relation)?;
                    if !matches!(table.relkind, Some('r' | 'm' | 'p')) {
                        return Err(reject("0A000", "TABLESAMPLE relation"));
                    }
                    if let Some(alias) = alias {
                        table.name = alias.name().as_str().into();
                        table.namespace = 0;
                    }
                    clauses.push(self.table_sample(method, args, *repeatable)?);
                    return self.bind(table);
                }
                if let Some(Syntax::TableFunction {
                    name,
                    alias,
                    columns,
                    definitions,
                    ordinality,
                }) = Syntax::lookup(self.syntax, n.name.as_str())
                {
                    let mut rel = Relation {
                        name: alias.as_ref().unwrap_or(name).clone(),
                        ..Default::default()
                    };
                    for (e, fields) in args.iter().zip(definitions) {
                        let call = self.typed(e)?;
                        if call.has_aggregate() {
                            return Err(reject("42803", "aggregate in FROM"));
                        }
                        if call.has_window() {
                            return Err(reject("42P20", "window in FROM"));
                        }
                        if !fields.is_empty() {
                            if call.oid() != RECORDOID
                                || matches!(call.kind, Kind::Function {oid,..} if !self.catalog.output_parameters(oid).is_empty())
                            {
                                return Err(reject("42601", "redundant column definition list"));
                            }
                            let mut seen = std::collections::BTreeSet::new();
                            for (label, name) in fields {
                                if !seen.insert(label) {
                                    return Err(reject("42701", "duplicate record column"));
                                }
                                let ty = self.named_type(name)?;
                                rel.columns.push(Column {
                                    name: label.clone(),
                                    ty,
                                    collation: self.type_row(i64::from(ty.id.0))?.collation,
                                });
                            }
                            clauses.push(call);
                            continue;
                        }
                        if let Kind::Function { oid, .. } = call.kind {
                            if call.oid() == RECORDOID {
                                let outputs = self.catalog.output_parameters(oid);
                                if outputs.is_empty() {
                                    return Err(reject("42601", "record column definition list"));
                                }
                                for (i, (name, field_oid)) in outputs.into_iter().enumerate() {
                                    let field = i64::from(field_oid);
                                    rel.columns.push(Column {
                                        name: if name.is_empty() {
                                            format!("column{}", i + 1)
                                        } else {
                                            name
                                        },
                                        ty: ty(field),
                                        collation: self.type_row(field)?.collation,
                                    });
                                }
                                clauses.push(call);
                                continue;
                            }
                        }
                        if let Some(composite) =
                            self.relations.iter().find(|r| r.row_type == call.ty.id.0)
                        {
                            rel.columns.extend(composite.columns.clone());
                        } else {
                            let label = if args.len() == 1 {
                                rel.name.clone()
                            } else {
                                self.output_name(e).into()
                            };
                            rel.columns.push(Column {
                                name: label,
                                ty: call.ty,
                                collation: call.collation,
                            });
                        }
                        clauses.push(call);
                    }
                    if *ordinality {
                        rel.columns.push(Column {
                            name: "ordinality".into(),
                            ty: ty(20),
                            collation: 0,
                        });
                    }
                    if columns.len() > rel.columns.len() {
                        return Err(reject("42P10", "function column count"));
                    }
                    for (c, n) in rel.columns.iter_mut().zip(columns) {
                        c.name.clone_from(n);
                    }
                    return self.bind(rel);
                }
                let name = n.name.as_str();
                let args = args.iter().map(|e| self.typed(e)).collect::<Result<_>>()?;
                let call = self.function_call(&[name.into()], args, Default::default())?;
                let alias = alias.as_ref().map_or(name, |a| a.name().as_str());
                let col = Column {
                    name: alias.into(),
                    ty: call.ty,
                    collation: call.collation,
                };
                clauses.push(call);
                Relation {
                    name: alias.into(),
                    columns: vec![col],
                    ..Default::default()
                }
            }
            ast::SelectTable::Sub(f, None) => return self.bind_from(f, clauses),
            ast::SelectTable::Sub(f, Some(alias)) => {
                // The alias hides the input names. Keep the relation identity
                // of a single table so its system columns remain visible.
                let mut group = self.clone();
                *group.scopes.last_mut().unwrap() = Scope::default();
                group.bind_from(f, clauses)?;
                let mut scope = group.scopes.pop().unwrap();
                let mut relation = if scope.tables.len() == 1 {
                    scope.tables.pop().unwrap()
                } else {
                    Relation {
                        columns: scope
                            .columns
                            .into_iter()
                            .map(|(name, e)| Column {
                                name,
                                ty: e.ty,
                                collation: e.collation,
                            })
                            .collect(),
                        ..Default::default()
                    }
                };
                relation.name = alias.name().as_str().to_owned();
                relation.namespace = 0;
                relation
            }
        };
        self.bind(rel)
    }

    // parse_clause.c transformRangeTableSample uses an exact (internal)
    // lookup. The sampling percentage is an argument of the method, not
    // an argument of the handler function.
    fn table_sample(
        &self,
        method: &[String],
        args: &[Box<Expr>],
        repeatable: bool,
    ) -> Result<TypedExpr> {
        let missing = || reject("42704", "TABLESAMPLE method");
        let (name, path) = self.lookup(method).map_err(|err| match err {
            Error::Rejected(e) if e.sqlstate() == "3F000" => missing(),
            other => other,
        })?;
        let handlers = self.catalog.pg_proc(name);
        let handler = path
            .iter()
            .find_map(|ns| {
                handlers
                    .iter()
                    .find(|p| p.namespace == *ns && p.arg_types == [INTERNALOID])
            })
            .ok_or_else(missing)?;
        if handler.result
            != self
                .catalog
                .pg_type_oid("tsm_handler")
                .ok_or(Unsupported::TypeName)?
        {
            return Err(reject("42809", "TABLESAMPLE handler type"));
        }
        // FIXME(pg-tablesample): SYSTEM and BERNOULLI both take one float4
        // and support REPEATABLE. An injectable TsmRoutine descriptor would
        // supply the argument types and repeatability of extension methods.
        if handler.namespace != PG_CATALOG_NAMESPACE || !matches!(name, "system" | "bernoulli") {
            return Err(Unsupported::Node("sampling method metadata").into());
        }
        if args.len() != 1 + usize::from(repeatable) {
            return Err(reject("2202H", "TABLESAMPLE argument count"));
        }
        // The current FROM items are lateral-only during this step.
        let mut level = self.clone();
        *level.scopes.last_mut().unwrap() = Scope::default();
        let mut children = Vec::new();
        for (arg, oid) in args.iter().zip([700, 701]) {
            let value = level.typed(arg)?;
            if value.has_aggregate() {
                return Err(reject("42803", "aggregate in TABLESAMPLE"));
            }
            if value.has_window() {
                return Err(reject("42P20", "window in TABLESAMPLE"));
            }
            children.push(level.specific_type(value, oid)?);
        }
        self.node(
            Kind::TableSample {
                handler: handler.oid as u32,
            },
            handler.result,
            children,
        )
    }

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

    fn relation(&self, n: &ast::QualifiedName) -> Result<Relation> {
        // Relation lookup uses the missing-relation error even if the
        // qualifier does not identify a schema (parserOpenTable).
        let missing = || {
            let prefix = n
                .namespace
                .as_ref()
                .map(|ns| format!("{}.", ns.as_str()))
                .unwrap_or_default();
            reject(
                "42P01",
                format!("no such table: {prefix}{}", n.name.as_str()),
            )
        };
        let ns = n
            .namespace
            .as_ref()
            .map(|n| self.catalog.namespace(n.as_str()).ok_or_else(missing))
            .transpose()?;
        let mut r = self
            .ctes
            .iter()
            .rev()
            .chain(self.relations)
            .find(|r| r.name == n.name.as_str() && ns.is_none_or(|ns| ns == r.namespace))
            .cloned()
            .ok_or_else(missing)?;
        if let Some(a) = &n.alias {
            r.name = a.as_str().into();
            r.namespace = 0
        }
        Ok(r)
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

    fn sort_target(&self, expr: &Expr, q: &TypedQuery) -> Result<TypedExpr> {
        // findTargetlistEntrySQL92 accepts only integer A_Const nodes.
        // The scanner classifies the magnitude before folding a minus sign.
        let expr = match expr {
            Expr::FunctionCall { name, args, .. }
                if matches!(
                    Syntax::lookup(self.syntax, name.as_str()),
                    Some(Syntax::Literal(_))
                ) =>
            {
                &args[0]
            }
            _ => expr,
        };
        if let Expr::Literal(literal) = expr {
            let Literal::Numeric(n) = literal else {
                return Err(reject("42601", "non-integer sort position"));
            };
            let i = n
                .strip_prefix('-')
                .unwrap_or(n)
                .parse::<i32>()
                .map_err(|_| reject("42601", "non-integer sort position"))?;
            if i == 0 || n.starts_with('-') {
                return Err(reject("42P10", "sort position"));
            }
            let value = q
                .targets
                .get(i as usize - 1)
                .ok_or_else(|| reject("42P10", "sort position"))?;
            return self.output(value.clone());
        }
        if let Expr::Id(n) = expr {
            let mut matches = q
                .names
                .iter()
                .zip(&q.targets)
                .filter(|(label, _)| label.as_str() == n.as_str());
            if let Some((_, target)) = matches.next() {
                if matches.any(|(_, t)| t != target) {
                    return Err(reject(
                        "42702",
                        format!("ORDER BY \"{}\" is ambiguous", n.as_str()),
                    ));
                }
                return self.output(target.clone());
            }
        }
        self.output(self.typed(expr)?)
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
    }

    pub(super) fn sort(&self, expr: &Expr) -> Result<TypedExpr> {
        let value = self.output(self.typed(self.sort_operand(expr))?)?;
        self.check_sort_operator(expr, &value)?;
        Ok(value)
    }

    pub(super) fn sort_operand<'a>(&self, expr: &'a Expr) -> &'a Expr {
        if let Expr::FunctionCall { name, args, .. } = expr {
            if matches!(
                Syntax::lookup(self.syntax, name.as_str()),
                Some(Syntax::Sort(_))
            ) {
                return &args[0];
            }
        }
        expr
    }

    pub(super) fn check_sort_operator(&self, expr: &Expr, value: &TypedExpr) -> Result<()> {
        if let Expr::FunctionCall { name, .. } = expr {
            if let Some(Syntax::Sort(names)) = Syntax::lookup(self.syntax, name.as_str()) {
                let op = self.operator(names, vec![value.clone(), value.clone()], false)?;
                // compatible_oper permits binary-compatible arguments only.
                for arg in &op.children {
                    if !self.binary_compatible(value.oid(), arg.oid())? {
                        return Err(reject("42883", "ordering operator conversion"));
                    }
                }
                if let Kind::Operator { oid, .. } = op.kind {
                    if self.catalog.strategies(oid) & ((1 << 1) | (1 << 5)) == 0 {
                        return Err(reject("42809", "ordering operator"));
                    }
                }
                self.note_sort_collation(value);
                return Ok(());
            }
        }
        self.require_comparison(value, true)
    }
    fn binary_compatible(&self, source: i64, target: i64) -> Result<bool> {
        let base = self.base(source)?;
        Ok(base == target
            || self.catalog.pg_cast(base, target).is_some_and(|row| {
                row.context == Coercion::Implicit && row.method == CastMethod::Binary
            }))
    }
    pub(super) fn require_comparison(&self, value: &TypedExpr, ordering: bool) -> Result<()> {
        self.comparison_type(value.oid(), ordering)?;
        self.note_sort_collation(value);
        Ok(())
    }
    fn note_sort_collation(&self, value: &TypedExpr) {
        if value.collation_conflict {
            self.sort_conflict.set(true);
        }
    }
    // get_sort_group_operators uses the default btree family for sorting.
    // Grouping can also use equality from a default hash family.
    fn comparison_type(&self, oid: i64, ordering: bool) -> Result<()> {
        let oid = self.base(oid)?;
        let row = self.type_row(oid)?;
        if row.array_element != 0 {
            return self.comparison_type(row.array_element, ordering);
        }
        if matches!(
            row.kind,
            TypeKind::Range | TypeKind::Multirange | TypeKind::Composite | TypeKind::Enum
        ) {
            return Ok(());
        }
        let methods: &[&str] = if ordering {
            &["btree"]
        } else {
            &["btree", "hash"]
        };
        for method in methods {
            for input in self.catalog.default_opclass_types(method) {
                if self.binary_compatible(oid, input)? {
                    return Ok(());
                }
            }
        }
        Err(reject(
            "42883",
            if ordering {
                "ordering operator"
            } else {
                "grouping operator"
            },
        ))
    }

    pub(super) fn expression_windows(&self, value: &mut TypedExpr) -> Result<()> {
        let references = std::mem::take(&mut *self.windows.borrow_mut());
        for spec in references {
            let ast::Over::Window(w) = spec else {
                return Err(reject("42704", "window lookup"));
            };
            let spec = self.inherit_window(w, &BTreeMap::new())?;
            value.children.extend(self.window(&spec)?);
        }
        value.arity = value.children.len();
        self.check_sort_collations()
    }

    fn finish_select(&self, select: &ast::OneSelect, q: &mut TypedQuery) -> Result<()> {
        let references = std::mem::take(&mut *self.windows.borrow_mut());
        let mut defs = BTreeMap::new();
        if let ast::OneSelect::Select { window_clause, .. } = select {
            for def in window_clause {
                let name = def.name.as_str();
                if defs.contains_key(name) {
                    return Err(reject("42P20", "duplicate window"));
                }
                let spec = self.inherit_window(def.window.clone(), &defs)?;
                q.clauses.extend(self.window(&spec)?);
                defs.insert(name, spec);
            }
        }
        for reference in references {
            match reference {
                ast::Over::Name(name) => {
                    if !defs.contains_key(name.as_str()) {
                        return Err(reject("42704", "window lookup"));
                    }
                }
                ast::Over::Window(w) => {
                    let spec = self.inherit_window(w, &defs)?;
                    q.clauses.extend(self.window(&spec)?);
                }
            }
        }
        // assign_query_collations follows expression and window analysis,
        // before parseCheckAggregates.
        self.check_sort_collations()?;
        let grouped = matches!(
            select,
            ast::OneSelect::Select {
                group_by: Some(_),
                ..
            }
        );
        let mut checked = q.targets.iter().chain(&q.clauses[q.grouped_from..]);
        if grouped || checked.clone().any(|e| aggregate_at(e, 0)) {
            if let Some(offender) = checked.find_map(|e| ungrouped(e, 0, &q.group_keys)) {
                if let Kind::Column {
                    relation, column, ..
                } = offender.kind
                {
                    let table = &self.scopes.last().unwrap().tables[relation];
                    if let Some(col) = table.columns.get(column) {
                        return Err(reject(
                            "42803",
                            format!(
                                "column \"{}.{}\" must appear in the GROUP BY clause or be used in an aggregate function",
                                table.name, col.name
                            ),
                        ));
                    }
                }
                return Err(reject("42803", "ungrouped column"));
            }
        }
        Ok(())
    }

    fn check_sort_collations(&self) -> Result<()> {
        if self.sort_conflict.get() {
            return Err(reject("42P21", "sort or group collation"));
        }
        Ok(())
    }

    fn inherit_window(
        &self,
        mut w: ast::Window,
        defs: &BTreeMap<&str, ast::Window>,
    ) -> Result<ast::Window> {
        if let Some(name) = &w.base {
            let base = defs
                .get(name.as_str())
                .ok_or_else(|| reject("42704", "window lookup"))?;
            if !w.partition_by.is_empty()
                || (!base.order_by.is_empty() && !w.order_by.is_empty())
                || base.frame_clause.is_some()
            {
                return Err(reject("42P20", "window override"));
            }
            w.partition_by.clone_from(&base.partition_by);
            if w.order_by.is_empty() {
                w.order_by.clone_from(&base.order_by);
            }
        }
        Ok(w)
    }

    fn window(&self, w: &ast::Window) -> Result<Vec<TypedExpr>> {
        let mut level = self.clone();
        level.expr_context = ExprContext::WindowDefinition;
        let mut items = vec![];
        for key in &w.order_by {
            items.push(level.sort(&key.expr)?)
        }
        for key in &w.partition_by {
            let value = level.output(level.typed(key)?)?;
            level.require_comparison(&value, false)?;
            items.push(value)
        }
        if let Some(frame) = &w.frame_clause {
            if w.order_by.is_empty() && frame.mode == ast::FrameMode::Groups {
                return Err(reject("42P20", "GROUPS without order"));
            }
            for bound in std::iter::once(&frame.start).chain(&frame.end) {
                if let ast::FrameBound::Following(e) | ast::FrameBound::Preceding(e) = bound {
                    let range = frame.mode == ast::FrameMode::Range;
                    if range && w.order_by.len() != 1 {
                        return Err(reject("42P20", "RANGE requires one order key"));
                    }
                    let value = level.typed(e)?;
                    let offset = if range {
                        self.range_offset(self.base(items[0].oid())?, value.oid())?
                    } else {
                        20
                    };
                    let value = self.convert(value, ty(offset), Coercion::Assignment)?;
                    if value.contains(|k| matches!(k, Kind::Column { depth: 0, .. })) {
                        return Err(reject("42P10", "window frame variable"));
                    }
                    items.push(value)
                }
            }
        }
        Ok(items)
    }

    // transformFrameOffset prefers an exact match, or the sort key type
    // when the offset is unknown.
    fn range_offset(&self, sort: i64, actual: i64) -> Result<i64> {
        let preferred = if actual == UNKNOWNOID { sort } else { actual };
        let mut result = None;
        let mut count = 0;
        for offset in self.catalog.range_offsets(sort) {
            if resolve::can_coerce_type(self.catalog, &[actual], &[offset], Coercion::Implicit)? {
                if offset == preferred {
                    return Ok(offset);
                }
                result = Some(offset);
                count += 1;
            }
        }
        result
            .filter(|_| count == 1)
            .ok_or_else(|| {
                reject(
                    "0A000",
                    format!(
                        "RANGE with offset PRECEDING/FOLLOWING is not supported for column type {} and offset type {}",
                        self.catalog.format_type_name(sort),
                        self.catalog.format_type_name(actual)
                    ),
                )
            })
    }
}
impl TypedQuery {
    fn cte(&self, name: &str, columns: &[ast::IndexedColumn]) -> Result<Relation> {
        let mut relation = self.relation(name);
        if columns.len() > relation.columns.len() {
            return Err(reject("42P10", "CTE column count"));
        }
        for (c, n) in relation.columns.iter_mut().zip(columns) {
            c.name = n.col_name.as_str().into();
        }
        Ok(relation)
    }

    fn relation(&self, name: &str) -> Relation {
        let columns = self
            .names
            .iter()
            .zip(&self.targets)
            .map(|(n, e)| Column {
                name: n.clone(),
                ty: e.ty,
                collation: e.collation,
            })
            .collect();
        Relation {
            name: name.into(),
            columns,
            record_fields: self.record_fields.clone(),
            ..Default::default()
        }
    }
    pub(super) fn into_node(mut self, typer: &Typer<'_>, oid: i64) -> Result<TypedExpr> {
        self.targets.append(&mut self.clauses);
        self.targets.append(&mut self.group_keys);
        typer.node(
            Kind::Subquery {
                columns: self.names,
            },
            oid,
            self.targets,
        )
    }
}
pub(super) fn aggregate_at(e: &TypedExpr, level: usize) -> bool {
    if matches!(e.kind, Kind::Function { aggregate: true, window: false, aggregate_level, .. } | Kind::Grouping { aggregate_level } if aggregate_level == level)
    {
        return true;
    }
    let inner = level + usize::from(matches!(e.kind, Kind::Subquery { .. }));
    e.children.iter().any(|c| aggregate_at(c, inner))
}
fn ungrouped<'a>(e: &'a TypedExpr, level: usize, keys: &[TypedExpr]) -> Option<&'a TypedExpr> {
    if level == 0 && keys.contains(e) {
        return None;
    }
    match e.kind {
        Kind::Grouping { aggregate_level } if aggregate_level == level => e
            .children
            .iter()
            .find(|arg| !keys.iter().any(|key| &key.at_depth(level) == *arg)),
        Kind::Column {
            depth,
            relation,
            column,
        } if depth == level => (!keys.iter().any(|key| {
            matches!(key.kind,
                Kind::Column {depth:0, relation:r, column:c} if r==relation && c==column)
        }))
        .then_some(e),
        Kind::Function {
            aggregate: true,
            window: false,
            direct,
            aggregate_level,
            ..
        } if aggregate_level == level => e.children[..direct]
            .iter()
            .find_map(|c| ungrouped(c, level, keys)),
        _ => {
            let inner = level + usize::from(matches!(e.kind, Kind::Subquery { .. }));
            e.children.iter().find_map(|c| ungrouped(c, inner, keys))
        }
    }
}

impl Typer<'_> {
    fn targets(
        &self,
        columns: &[ast::ResultColumn],
        query: &mut TypedQuery,
        output: bool,
    ) -> Result<()> {
        for col in columns {
            match col {
                ast::ResultColumn::Expr(e, alias) => {
                    if let Some(fields) = self.expand_row(e)? {
                        for (name, value) in fields {
                            query.names.push(name);
                            query.targets.push(value);
                        }
                        continue;
                    }
                    let name = alias
                        .as_ref()
                        .filter(|a| !matches!(a, ast::As::ImplicitColumnName(_)))
                        .map(|a| a.name().as_str())
                        .unwrap_or_else(|| self.output_name(e));
                    query.names.push(name.into());
                    let mut value = self.typed(e)?;
                    // After an unknown output becomes text, its parent sees a
                    // typed column even if the planner flattens the subquery.
                    if output && value.oid() == UNKNOWNOID && self.scopes.len() > 1 {
                        if let Expr::FunctionCall { name, .. } = e.as_ref() {
                            if let Some(Syntax::Literal(location)) =
                                Syntax::lookup(self.syntax, name.as_str())
                            {
                                value = self.record(*location, self.output(value)?);
                            }
                        }
                    }
                    query.targets.push(value);
                }
                ast::ResultColumn::Star | ast::ResultColumn::TableStar(_) => {
                    let before = query.targets.len();
                    let scope = self.scopes.last().unwrap();
                    if matches!(col, ast::ResultColumn::Star) {
                        for (name, value) in &scope.columns {
                            query.names.push(name.clone());
                            query.targets.push(value.clone());
                        }
                    } else {
                        for (index, r) in scope.tables.iter().enumerate() {
                            if matches!(col,ast::ResultColumn::TableStar(n) if n.as_str()!=r.name) {
                                continue;
                            }
                            for (column, c) in r.columns.iter().enumerate() {
                                query.targets.push(self.bound_column(c, 0, index, column)?);
                                query.names.push(c.name.clone());
                            }
                        }
                    }
                    if before == query.targets.len() {
                        return Err(reject(
                            if matches!(col, ast::ResultColumn::Star) {
                                "42601"
                            } else {
                                "42P01"
                            },
                            "star expansion",
                        ));
                    }
                }
            }
        }
        Ok(())
    }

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

    fn output_name<'b>(&'b self, e: &'b Expr) -> &'b str {
        match e {
            Expr::Id(n) | Expr::Qualified(_, n) | Expr::DoublyQualified(_, _, n) => n.as_str(),
            Expr::FunctionCall { name, .. } | Expr::FunctionCallStar { name, .. } => {
                match Syntax::lookup(self.syntax, name.as_str()) {
                    Some(Syntax::Function { name, .. }) => name.last().unwrap(),
                    Some(Syntax::Array(_)) => "array",
                    Some(Syntax::Field(name)) => name,
                    Some(Syntax::Row) => "row",
                    Some(Syntax::Grouping) => "grouping",
                    Some(Syntax::Json(j)) => j.kind.label(),
                    Some(_) => "?column?",
                    None => match name.as_str() {
                        "COALESCE" => "coalesce",
                        "NULLIF" => "nullif",
                        "__pg_least" => "least",
                        "__pg_greatest" => "greatest",
                        n => n,
                    },
                }
            }
            Expr::Case { .. } => "case",
            Expr::Array { .. } => "array",
            _ => "?column?",
        }
    }
}
