// PostgreSQL 18.6 parse_func.c and parse_oper.c. See licenses/postgres-license.md.
use super::*;
use resolve::{
    candidates::FuncCandidate,
    function::{self, FuncDetailCode},
    FunctionName,
};

#[derive(Default)]
pub(super) struct Modifiers<'a> {
    pub tail: Option<&'a ast::FunctionTail>,
    pub star: bool,
    pub distinct: bool,
    pub order: &'a [ast::SortedColumn],
    pub within: &'a [ast::SortedColumn],
    pub variadic: bool,
    pub named: Vec<String>,
}

impl Typer<'_> {
    pub(super) fn function_call(
        &self,
        names: &[String],
        args: Vec<TypedExpr>,
        mods: Modifiers<'_>,
    ) -> Result<TypedExpr> {
        let mut filter = None;
        let over = mods.tail.and_then(|t| t.over_clause.as_deref());
        if let Some(f) = mods.tail.and_then(|t| t.filter_clause.as_deref()) {
            filter = Some(self.boolean(self.typed(f)?)?)
        }
        let mut args = args;
        let direct = args.len();
        // transformFuncCall analyzes WITHIN GROUP in ORDER BY context.
        // Placement checks for the outer call follow overload resolution.
        if !mods.within.is_empty() {
            let mut order = self.clone();
            order.expr_context = ExprContext::Ordinary;
            for item in mods.within {
                args.push(order.typed(order.sort_operand(&item.expr))?)
            }
        }
        if args.len() > 100 {
            return Err(reject("54023", "argument count"));
        }
        let (name, namespaces) = self.lookup(names)?;
        let actual = args.iter().map(TypedExpr::oid).collect::<Vec<_>>();
        let function = FunctionName {
            name,
            namespaces: &namespaces,
        };
        let candidates = resolve::candidates::candidates(
            self.catalog,
            function,
            actual.len(),
            &mods.named,
            mods.variadic,
        )?;
        let cast_type = if actual.len() == 1 && mods.named.is_empty() {
            let target = if names.len() == 1 {
                self.catalog.pg_type_oid(name)
            } else {
                self.catalog
                    .qualified_type(namespaces[0], name)
                    .map(i64::from)
            };
            target.filter(|&oid| {
                self.catalog
                    .pg_type(oid)
                    .is_some_and(|t| t.kind != TypeKind::Composite)
            })
        } else {
            None
        };
        let literal = matches!(args.first().map(|a| &a.kind), Some(Kind::Constant(_)));
        let detail = function::choose_candidate(
            self.catalog,
            function,
            &actual,
            candidates,
            cast_type,
            literal,
        )?;
        let aggregate = detail.code == FuncDetailCode::Aggregate;
        let window = over.is_some();
        let oid = detail.funcid as u32;
        match detail.code {
            FuncDetailCode::NotFound => {
                if names.len() == 1
                    && args.len() == 1
                    && (args[0].oid() == RECORDOID
                        || self.type_row(args[0].oid())?.kind == TypeKind::Composite)
                {
                    if let Some(field) = self.project(&args[0], name)? {
                        return Ok(field);
                    }
                }
                return Err(Error::Rejected(resolve::error::function_does_not_exist(
                    &function::func_signature_string(self.catalog, &names.join("."), &actual),
                )));
            }
            FuncDetailCode::Multiple => {
                return Err(Error::Rejected(resolve::error::function_is_not_unique(
                    &function::func_signature_string(self.catalog, &names.join("."), &actual),
                )))
            }
            FuncDetailCode::Procedure => return Err(reject("42809", "procedure in expression")),
            FuncDetailCode::Coercion => {
                return self.convert(args.remove(0), ty(detail.rettype), Coercion::Explicit)
            }
            FuncDetailCode::Normal => {
                if mods.distinct
                    || !mods.order.is_empty()
                    || !mods.within.is_empty()
                    || filter.is_some()
                    || window
                    || mods.star
                {
                    let modifier = if !mods.within.is_empty() {
                        "WITHIN GROUP"
                    } else if mods.distinct {
                        "DISTINCT"
                    } else if filter.is_some() {
                        "FILTER"
                    } else if window {
                        return Err(reject(
                            "42809",
                            format!("{name}() may not be used as a window function"),
                        ));
                    } else if mods.star {
                        "*"
                    } else {
                        "ORDER BY"
                    };
                    return Err(reject(
                        "42809",
                        format!("{modifier} may not be used with non-aggregate {name}()"),
                    ));
                }
            }
            FuncDetailCode::WindowFunc => {
                if !window || !mods.within.is_empty() {
                    return Err(reject("42809", "window call"));
                }
                if filter.is_some() {
                    return Err(reject("0A000", "window filter"));
                }
            }
            FuncDetailCode::Aggregate => {
                if let Some((kind, count)) = self.catalog.aggregate(oid) {
                    if (kind == 'n') != mods.within.is_empty() {
                        return Err(reject("42809", "ordered aggregate"));
                    }
                    if kind != 'n' && window {
                        return Err(reject("0A000", "ordered aggregate as window"));
                    }
                    if kind != 'n' && detail.nvargs == 0 && count != direct {
                        return Err(reject("42883", "direct arguments"));
                    }
                }
                if args.is_empty() && !mods.star {
                    return Err(reject("42809", "aggregate star"));
                }
            }
        }
        if window && (mods.distinct || !mods.order.is_empty()) {
            return Err(reject("0A000", "window decoration"));
        }
        let (targets, result) = self.signature(&actual, &detail.true_typeids, detail.rettype)?;
        let mut children = self.arguments(args, &targets)?;
        if mods.variadic
            && children
                .last()
                .is_none_or(|arg| get_element_type(self.catalog, arg.oid()) == 0)
        {
            return Err(reject("42804", "VARIADIC argument"));
        }
        for (item, value) in mods.within.iter().zip(&children[direct..]) {
            self.check_sort_operator(&item.expr, value)?;
        }
        if mods.distinct {
            for child in &children {
                self.require_comparison(child, true)?
            }
        }
        for key in mods.order {
            let e = self.sort(&key.expr)?;
            if mods.distinct && !children.iter().any(|a| a.kind == e.kind && a.ty == e.ty) {
                return Err(reject("42P10", "distinct aggregate order"));
            }
            children.push(e);
        }
        if let Some(f) = filter {
            children.push(f)
        }
        if aggregate || window {
            if children.iter().any(TypedExpr::has_set) {
                return Err(reject("0A000", "set in aggregate or window"));
            }
            if children.iter().any(TypedExpr::has_window) {
                return Err(reject(
                    if window { "42P20" } else { "42803" },
                    "nested window",
                ));
            }
        }
        let direct = if mods.within.is_empty() { 0 } else { direct };
        let aggregate_level = if aggregate && !window {
            Self::aggregate_level(&children, direct)?
        } else {
            0
        };
        if self.expr_context == ExprContext::Predicate
            && aggregate
            && !window
            && aggregate_level == 0
        {
            return Err(reject(
                "42803",
                format!("misuse of aggregate function {name}()"),
            ));
        }
        // transformWindowDefinitions runs after the target list and LIMIT.
        if let Some(spec) = over {
            if self.expr_context == ExprContext::WindowDefinition {
                return Err(reject("42P20", "nested window definition"));
            }
            self.windows.borrow_mut().push(spec.clone());
        }
        let set = self.catalog.returns_set(oid);
        let kind = Kind::Function {
            oid,
            aggregate,
            aggregate_level,
            window,
            set,
            variadic: detail.nvargs,
            direct,
        };
        let call = self.node_with_signature(
            kind,
            result,
            children,
            targets.into_iter().map(|t| t as u32).collect(),
        )?;
        // Check placement at the call. An error in the enclosing operator
        // must not hide a forbidden call in a VALUES row.
        if matches!(
            self.expr_context,
            ExprContext::Values | ExprContext::SingleRowInsert
        ) {
            if window {
                return Err(reject("42P20", "window in VALUES"));
            }
            if aggregate && aggregate_level == 0 {
                return Err(reject("42803", "aggregate in VALUES"));
            }
            if self.expr_context == ExprContext::Values && set {
                return Err(reject("0A000", "set in VALUES"));
            }
        }
        Ok(call)
    }

    // parse_agg.c check_agg_arguments. Local references in a subquery
    // do not contribute to the level of the enclosing aggregate.
    pub(super) fn aggregate_level(children: &[TypedExpr], direct: usize) -> Result<usize> {
        let (direct, inputs) = children.split_at(direct);
        let mut vars = usize::MAX;
        let mut aggs = usize::MAX;
        Self::input_levels(inputs, 0, &mut vars, &mut aggs);
        let level = match vars.min(aggs) {
            usize::MAX => 0,
            n => n,
        };
        if aggs == level {
            return Err(reject("42803", "nested aggregate"));
        }
        // Direct arguments are evaluated once per group. They cannot
        // refer to a lower query level or depend on a peer aggregate.
        if !direct.is_empty() {
            vars = usize::MAX;
            aggs = usize::MAX;
            Self::input_levels(direct, 0, &mut vars, &mut aggs);
            if vars < level || aggs <= level {
                return Err(reject("42803", "direct aggregate arguments"));
            }
        }
        Ok(level)
    }

    fn input_levels(items: &[TypedExpr], sublevels: usize, vars: &mut usize, aggs: &mut usize) {
        for e in items {
            match e.kind {
                Kind::Column { depth, .. } if depth >= sublevels => {
                    *vars = (*vars).min(depth - sublevels);
                }
                Kind::Function {
                    aggregate: true,
                    window: false,
                    aggregate_level,
                    ..
                }
                | Kind::Grouping { aggregate_level }
                    if aggregate_level >= sublevels =>
                {
                    *aggs = (*aggs).min(aggregate_level - sublevels);
                }
                _ => {}
            }
            let inner = sublevels + usize::from(matches!(e.kind, Kind::Subquery { .. }));
            Self::input_levels(&e.children, inner, vars, aggs);
        }
    }

    pub(super) fn project(&self, row: &TypedExpr, name: &str) -> Result<Option<TypedExpr>> {
        let Some(columns) = self.row_columns(row) else {
            return Ok(None);
        };
        columns
            .iter()
            .enumerate()
            .find(|(_, c)| c.name == name)
            .map(|(index, column)| self.field(row, index, column))
            .transpose()
    }

    pub(super) fn row_columns(&self, row: &TypedExpr) -> Option<Vec<Column>> {
        if row.kind == Kind::Row && row.oid() == RECORDOID {
            return Some(
                row.children
                    .iter()
                    .enumerate()
                    .map(|(i, e)| Column {
                        name: format!("f{}", i + 1),
                        ty: e.ty,
                        collation: e.collation,
                    })
                    .collect(),
            );
        }
        if let Kind::Column {
            depth,
            relation,
            column,
        } = row.kind
        {
            let table = &self.scopes[self.scopes.len() - 1 - depth].tables[relation];
            if column == usize::MAX {
                return Some(table.columns.clone());
            }
            if row.oid() == RECORDOID {
                return table.record_fields.get(&column).cloned();
            }
        }
        self.relations
            .iter()
            .find(|r| r.row_type == row.ty.id.0)
            .map(|r| r.columns.clone())
    }

    pub(super) fn field(
        &self,
        row: &TypedExpr,
        index: usize,
        column: &Column,
    ) -> Result<TypedExpr> {
        let mut e = self.node(
            Kind::Field(index),
            i64::from(column.ty.id.0),
            vec![row.clone()],
        )?;
        e.ty = column.ty;
        e.collation = column.collation;
        Ok(e)
    }

    pub(super) fn op(&self, name: &str, left: TypedExpr, right: TypedExpr) -> Result<TypedExpr> {
        self.operator(&[name.into()], vec![left, right], false)
    }
    /// binary_oper_exact, oper_select_candidate, make_op and make_scalar_array_op.
    pub(super) fn operator(
        &self,
        names: &[String],
        args: Vec<TypedExpr>,
        scalar_array: bool,
    ) -> Result<TypedExpr> {
        if let [l, r] = args.as_slice() {
            if matches!(l.kind, Kind::Row) && matches!(r.kind, Kind::Row) && !scalar_array {
                return self.row_compare(names, l.children.clone(), r.children.clone());
            }
        }
        let mut actual = args.iter().map(TypedExpr::oid).collect::<Vec<_>>();
        if scalar_array && actual[1] != UNKNOWNOID {
            actual[1] = get_element_type(self.catalog, self.base(actual[1])?);
            if actual[1] == 0 {
                return Err(reject("42809", "ANY or ALL array"));
            }
        }
        let (name, path) = self.lookup(names)?;
        let rows = self.catalog.operators(name);
        let mut candidates: Vec<FuncCandidate> = vec![];
        for (pathpos, &ns) in path.iter().enumerate() {
            for row in &rows {
                if row.namespace != ns || row.left.is_some() != (args.len() == 2) {
                    continue;
                }
                let types = row
                    .left
                    .into_iter()
                    .chain([row.right])
                    .map(i64::from)
                    .collect::<Vec<_>>();
                if !candidates.iter().any(|c| c.args == types) {
                    candidates.push(FuncCandidate {
                        oid: i64::from(row.row.oid),
                        args: types,
                        pathpos,
                        nvargs: 0,
                    });
                }
            }
        }
        let mut exact = actual.clone();
        if actual.len() == 2 {
            if exact[0] == UNKNOWNOID {
                exact[0] = exact[1]
            }
            if exact[1] == UNKNOWNOID {
                exact[1] = exact[0]
            }
        }
        let mut best = candidates.iter().find(|c| c.args == exact).cloned();
        if best.is_none() && exact != actual {
            let base = self.base(exact[0])?;
            best = candidates.iter().find(|c| c.args == [base, base]).cloned();
        }
        let chosen = if let Some(c) = best {
            c
        } else {
            let mut matched = function::func_match_argtypes(self.catalog, &actual, candidates)?;
            let signature = || {
                let format_type = |&oid: &i64| self.catalog.format_type_name(oid);
                match actual.as_slice() {
                    [arg] => format!("{name} {}", format_type(arg)),
                    [left, right] => {
                        format!("{} {name} {}", format_type(left), format_type(right))
                    }
                    _ => unreachable!("an operator takes one or two operands"),
                }
            };
            match matched.len() {
                0 => {
                    return Err(reject(
                        "42883",
                        format!("operator does not exist: {}", signature()),
                    ));
                }
                1 => matched.pop().unwrap(),
                _ => function::func_select_candidate(self.catalog, &actual, matched)?.ok_or_else(
                    || reject("42725", format!("operator is not unique: {}", signature())),
                )?,
            }
        };
        let row = rows
            .iter()
            .find(|r| i64::from(r.row.oid) == chosen.oid)
            .unwrap()
            .row;
        if row.function == 0 {
            return Err(reject("42883", "operator shell"));
        }
        let (mut targets, result) = self.signature(&actual, &chosen.args, i64::from(row.result))?;
        if scalar_array {
            if result != 16 {
                return Err(reject("42809", "non-boolean ANY or ALL"));
            }
            targets[1] = if is_polymorphic_type(chosen.args[1]) && args[1].oid() != UNKNOWNOID {
                args[1].oid()
            } else {
                self.array_type(targets[1])?
            };
        }
        let args = self.arguments(args, &targets)?;
        self.node_with_signature(
            Kind::Operator {
                oid: row.oid,
                function: row.function,
            },
            result,
            args,
            targets.into_iter().map(|t| t as u32).collect(),
        )
    }

    pub(super) fn row_compare(
        &self,
        names: &[String],
        left: Vec<TypedExpr>,
        right: Vec<TypedExpr>,
    ) -> Result<TypedExpr> {
        if left.len() != right.len() {
            return Err(reject("42601", "row width"));
        }
        if left.is_empty() {
            return Err(reject("0A000", "empty row comparison"));
        }
        let mut ops = vec![];
        let mut strategies = u8::MAX;
        for (l, r) in left.into_iter().zip(right) {
            let op = self.operator(names, vec![l, r], false)?;
            if op.oid() != 16 || op.has_set() {
                return Err(reject("42804", "row comparison result"));
            }
            if let Kind::Operator { oid, .. } = op.kind {
                let mut bits = self.catalog.strategies(oid);
                if bits == 0 && self.catalog.strategies(self.catalog.negator(oid)) & (1 << 3) != 0 {
                    bits = 1
                }
                strategies &= bits
            }
            ops.push(op);
        }
        if ops.len() > 1 && strategies == 0 {
            return Err(reject("0A000", "row comparison strategy"));
        }
        self.construct("row comparison", 16, ops)
    }

    fn signature(&self, actual: &[i64], declared: &[i64], result: i64) -> Result<(Vec<i64>, i64)> {
        let sig = resolve::generic::signature(self.catalog, actual, declared, Some(result))?
            .ok_or_else(|| reject("42804", "polymorphic arguments"))?;
        if declared.contains(&INTERNALOID) || result == INTERNALOID {
            return Err(reject("0A000", "internal type"));
        }
        Ok(sig)
    }
    fn arguments(&self, args: Vec<TypedExpr>, targets: &[i64]) -> Result<Vec<TypedExpr>> {
        assert_eq!(args.len(), targets.len());
        args.into_iter()
            .zip(targets)
            .map(|(arg, &oid)| self.convert(arg, ty(oid), Coercion::Implicit))
            .collect()
    }
    pub(super) fn lookup<'a>(&self, names: &'a [String]) -> Result<(&'a str, Vec<i64>)> {
        let (name, qualifiers) = names.split_last().expect("nonempty name");
        let path = match qualifiers {
            [] => self.catalog.search_path().to_vec(),
            [schema] => vec![self.namespace(schema)?],
            [database, schema] => {
                if self.catalog.database() != Some(database) {
                    return Err(reject("0A000", "cross-database reference"));
                }
                vec![self.namespace(schema)?]
            }
            _ => return Err(reject("42601", "improper qualified name")),
        };
        Ok((name, path))
    }
    pub(super) fn namespace(&self, name: &str) -> Result<i64> {
        self.catalog
            .namespace(name)
            .ok_or_else(|| reject("3F000", format!("schema \"{name}\" does not exist")))
    }
}
