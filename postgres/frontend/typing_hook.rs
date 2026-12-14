//! Bind PostgreSQL statements to the session catalog before translation.

use crate::catalog::{user_array_type_oid, user_type_oid};
use std::sync::Arc;
use turso_core::{ast, walk_expr_mut, Connection, Result, WalkControl};
use turso_pg_parser::ParseError;
use turso_pg_typing::catalog::{Column, Relation};
use turso_pg_typing::resolve::Catalog as ResolverCatalog;
use turso_pg_typing::resolve::{catalog::Subscript, ProcRow, TypeKind, TypeRow};
use turso_pg_typing::{Binding, Builtins, Catalog, Error};

use crate::catalog::TypingMode;
use crate::function_resolution::resolve_error;
use crate::resolve::PgCatalog;
use turso_pg_parser::translator::PostgreSQLTranslator;

/// Types `expr` with the PostgreSQL 18 typer. If the typer can't type all of
/// `expr`, strict `typing` refuses `expr`, and fallback `typing` types each
/// operator and cast in `expr` that the typer can type.
///
/// PostgreSQL types an operator or a cast from its operands only
/// (transformExpr works from the leaves up). A string literal or a parameter
/// is the exception: it gets its type from where it is used. The typer types
/// neither, so a subexpression that it types has the type that PostgreSQL
/// gives it in any place.
///
/// An expression that PostgreSQL rejects fails with the error of PostgreSQL in
/// both modes.
pub(crate) fn type_expr(
    expr: &mut ast::Expr,
    context: &dyn ast::TypingContext,
    typing: TypingMode,
) -> Result<()> {
    match turso_pg_typing::type_expr(expr, &RegisteredNames, context) {
        Ok((typed, _)) => {
            *expr = typed;
            return Ok(());
        }
        Err(Error::Rejected(error)) => return Err(resolve_error(&error)),
        Err(Error::Unsupported(reason)) if typing == TypingMode::Strict => {
            return Err(crate::error::not_supported(format_args!(
                "an expression that the PostgreSQL typer can't type ({reason:?})"
            )));
        }
        Err(Error::Unsupported(_)) => {}
    }
    // FIXME(pg-catalog): the parts that the typer can't type fall back to the
    // hand-written rules (read_literal_operands, check_custom_types,
    // typing::type_of). Remove TypingMode::Fallback once the typer covers every
    // node, so that strict typing is the only mode.
    walk_expr_mut(expr, &mut |node| {
        // A constant or a column alone keeps its node, because the
        // hand-written rules of the expression that holds it read that node.
        match turso_pg_typing::type_expr(node, &RegisteredNames, context) {
            Ok((typed @ ast::Expr::TypedCall { .. }, _)) => {
                *node = typed;
                Ok(WalkControl::SkipChildren)
            }
            Err(Error::Rejected(error)) => Err(resolve_error(&error)),
            _ => Ok(WalkControl::Continue),
        }
    })?;
    Ok(())
}

/// Index keys enter through the stored schema, outside the statement translator.
pub(crate) fn bind_index_expr(
    expr: &mut ast::Expr,
    context: &dyn ast::TypingContext,
) -> Result<()> {
    match turso_pg_typing::type_expr(expr, &RegisteredNames, context) {
        Ok((value, _)) => *expr = value,
        Err(Error::Rejected(error)) => return Err(resolve_error(&error)),
        Err(Error::Unsupported(_)) => {}
    }
    Ok(())
}

/// The type that a column declared as `name` has: the built-in type that
/// tursopg registers under that name.
pub(crate) fn declared_type(name: &str) -> Option<ast::DialectType> {
    let oid = RegisteredNames.type_oid(name)?;
    Some(ast::DialectType {
        id: ast::TypeId(oid),
        modifier: ast::TypeMod::NONE,
    })
}

/// The PostgreSQL catalog, where a type name is found as tursopg registers
/// it. The translator writes the names of the registered types, such as
/// bigint, not the pg_type names, such as int8.
struct RegisteredNames;

#[turso_macros::delegate(to = Builtins)]
impl Catalog for RegisteredNames {
    fn type_oid(&self, name: &str) -> Option<u32> {
        let oid = crate::catalog::registered_type_oid(&name.to_lowercase())?;
        Some(u32::try_from(oid).expect("a built-in type oid fits in 32 bits"))
    }
}

#[turso_macros::delegate(to = PgCatalog)]
impl ResolverCatalog for RegisteredNames {}

#[derive(Default)]
pub(crate) struct StatementTypes {
    pub parameters: Vec<u32>,
    pub results: Vec<ast::DialectType>,
    bindings: Option<std::collections::BTreeMap<i32, Binding>>,
}

/// Resolve the original query before execution translation rewrites operators,
/// casts, subqueries and function names.
pub(crate) fn statement_types(
    conn: &Arc<Connection>,
    parsed: &turso_pg_parser::ParseResult,
    parameters: &[u32],
) -> Result<StatementTypes> {
    if !turso_pg_parser::is_query(parsed) {
        return Ok(StatementTypes::default());
    }
    let source = PostgreSQLTranslator::new()
        .translate_for_analysis(parsed)
        .map_err(crate::error::sql_parse_error)?;
    let catalog = SessionCatalog::new(conn)?;
    let relations = catalog.relations(&source.relations, &mut Vec::new())?;
    let tree = turso_pg_typing::analyze(
        &source,
        &catalog,
        turso_pg_typing::Inputs {
            relations: &relations,
            parameters,
            read_literal: Some(&|oid, text| catalog.read_literal(oid, text)),
            bound: None,
        },
    )
    .map_err(|e| match e {
        Error::Rejected(e) => resolve_error(&e),
        Error::Unsupported(reason) => {
            crate::error::not_supported(format!("query analysis ({reason:?})"))
        }
    })?;
    Ok(StatementTypes {
        parameters: tree.parameters,
        bindings: Some(tree.bindings),
        results: tree.query.targets.iter().map(|t| t.ty).collect(),
    })
}

/// Lower a selected operation. No catalog lookup here chooses an overload.
fn lower(
    conn: &Connection,
    mut expr: ast::Expr,
    binding: &Binding,
) -> std::result::Result<ast::Expr, ParseError> {
    use ast::Expr;
    use turso_pg_typing::Kind;
    match (&binding.kind, &mut expr) {
        (Kind::Constant(_), Expr::Literal(ast::Literal::String(_)))
            if binding.result.id.0 == 25 =>
        {
            return Ok(Expr::Cast {
                expr: Box::new(expr),
                type_name: crate::function_resolution::cast_type(25),
            });
        }
        (Kind::Constant(_), Expr::Literal(value @ ast::Literal::Numeric(_))) => {
            return Ok(Expr::TypedConst {
                value: value.clone(),
                ty: binding.result,
            });
        }
        (
            kind,
            Expr::Cast {
                expr: operand,
                type_name: Some(name),
            },
        ) if name.size.is_none()
            && !name.is_array()
            && matches!(binding.result.id.0, 20 | 21 | 23) =>
        {
            if let Kind::Coerce(turso_pg_typing::resolve::ArgCoercion::Function(oid)) = kind {
                let function = ast::FunctionId(*oid as u32);
                if conn.syms.read().resolve_function_id(function, 1).is_some() {
                    return Ok(Expr::TypedCall {
                        function,
                        args: vec![operand.clone()],
                        result: binding.result.id,
                        comparison: None,
                    });
                }
            } else if matches!(
                kind,
                Kind::Column { .. }
                    | Kind::Parameter(_)
                    | Kind::Operator { .. }
                    | Kind::Constant(ast::Literal::Numeric(_))
            ) {
                return Ok(*operand.clone());
            }
        }
        (
            Kind::Array,
            Expr::FunctionCall {
                args, schema_expr, ..
            },
        ) => {
            if matches!(binding.result.id.0, 22 | 30) {
                return Err(ParseError::not_supported(
                    "a cast of an ARRAY constructor to a vector",
                ));
            }
            if binding.inputs.iter().any(|t| t.id.0 == 1700) {
                return Err(ParseError::not_supported("function array(numeric)"));
            }
            coerce_arguments(conn, args, binding)?;
            schema_expr.result = Some(binding.result);
            schema_expr.lowered = true;
        }
        (
            Kind::Function { oid, .. },
            Expr::FunctionCall {
                name,
                args,
                schema_expr,
                ..
            },
        ) => {
            if let Some(row) = crate::procs::PROCS
                .iter()
                .find(|r| r.oid == i64::from(*oid) && r.name == name.as_str())
            {
                if crate::procs::is_resolved(row.name) {
                    if crate::procs::UNIMPLEMENTED_SOURCES.contains(&row.source) {
                        return Err(ParseError::not_supported(format!(
                            "{}() with arguments of these types",
                            row.name
                        )));
                    }
                    coerce_arguments(conn, args, binding)?;
                    *name = ast::Name::exact(row.source.to_owned());
                    schema_expr.lowered = true;
                }
            }
            schema_expr.result = Some(binding.result);
        }
        (Kind::Function { .. }, Expr::FunctionCallStar { schema_expr, .. }) => {
            schema_expr.result = Some(binding.result);
        }
        (Kind::Operator { oid, function }, Expr::Binary(..) | Expr::Unary(..)) => {
            let id = ast::FunctionId(*function);
            if conn
                .syms
                .read()
                .resolve_function_id(id, binding.inputs.len())
                .is_some()
                && binding.inputs.len()
                    == if matches!(expr, Expr::Unary(..)) {
                        1
                    } else {
                        2
                    }
            {
                let args = match expr {
                    Expr::Binary(l, _, r) => vec![l, r],
                    Expr::Unary(_, e) => vec![e],
                    _ => unreachable!(),
                };
                let args = args
                    .into_iter()
                    .zip(&binding.inputs)
                    .map(|(arg, ty)| match *arg {
                        Expr::Literal(value @ ast::Literal::String(_)) => Box::new(Expr::Cast {
                            expr: Box::new(Expr::Literal(value)),
                            type_name: crate::function_resolution::cast_type(i64::from(ty.id.0)),
                        }),
                        Expr::Literal(value @ ast::Literal::Numeric(_)) => {
                            Box::new(Expr::TypedConst { value, ty: *ty })
                        }
                        _ => arg,
                    })
                    .collect();
                return Ok(Expr::TypedCall {
                    function: id,
                    args,
                    result: binding.result.id,
                    comparison: Builtins.comparison(*oid),
                });
            }
        }
        _ => {}
    }
    Ok(expr)
}

fn coerce_arguments(
    conn: &Connection,
    args: &mut [Box<ast::Expr>],
    binding: &Binding,
) -> std::result::Result<(), ParseError> {
    for ((arg, ty), cast) in args.iter_mut().zip(&binding.inputs).zip(&binding.casts) {
        if *cast || matches!(&**arg, ast::Expr::Literal(ast::Literal::String(_))) {
            let target = StatementTypes::type_name(conn, ty.id.0)
                .map_err(|_| ParseError::not_supported(format!("argument of type {}", ty.id.0)))?;
            let value = std::mem::replace(arg.as_mut(), ast::Expr::Literal(ast::Literal::Null));
            **arg = ast::Expr::Cast {
                expr: Box::new(value),
                type_name: Some(target),
            };
        }
    }
    Ok(())
}

impl StatementTypes {
    pub fn lowering(
        &mut self,
        conn: &Arc<Connection>,
        translator: PostgreSQLTranslator,
    ) -> Result<PostgreSQLTranslator> {
        let translator = translator.with_parameter_types(self.parameter_names(conn)?);
        let Some(bindings) = self.bindings.take() else {
            return Ok(translator);
        };
        let conn = Arc::clone(conn);
        Ok(translator.with_lowering(move |location, expr| {
            match bindings.get(&location) {
                Some(binding) => lower(&conn, expr, binding),
                // A bare integer in ORDER BY or GROUP BY can be a target
                // position. It has no value of its own to lower.
                None if matches!(expr, ast::Expr::Literal(ast::Literal::Numeric(_))) => Ok(expr),
                None => Err(ParseError::not_supported(format!(
                    "missing analyzed expression at byte {location}"
                ))),
            }
        }))
    }

    fn parameter_names(&self, conn: &Connection) -> Result<Vec<ast::Type>> {
        self.parameters
            .iter()
            .copied()
            .map(|oid| Self::type_name(conn, oid))
            .collect()
    }

    fn type_name(conn: &Connection, oid: u32) -> Result<ast::Type> {
        let oid = i64::from(oid);
        let element = crate::pg_type::built_in_array_element(oid);
        let (name, array) = if let Some(ty) = element.or_else(|| crate::pg_type::built_in_type(oid))
        {
            (ty.name.to_owned(), element.is_some())
        } else {
            let schema = conn.current_schema();
            let (ty, array) = crate::catalog::custom_type(&schema, oid)
                .ok_or_else(|| crate::error::not_supported(format!("type {oid}")))?;
            (ty.stored_name().to_owned(), array)
        };
        Ok(ast::Type {
            name,
            size: None,
            array_dimensions: u32::from(array),
        })
    }
}

struct SessionCatalog<'a> {
    conn: &'a Arc<Connection>,
    path: Vec<i64>,
    functions: Vec<(String, crate::sql_functions::FunctionRow)>,
}

impl<'a> SessionCatalog<'a> {
    fn new(conn: &'a Arc<Connection>) -> Result<Self> {
        let mut path = Builtins.search_path().to_vec();
        path.extend(
            conn.search_order()
                .iter()
                .map(|q| crate::namespace::namespace_oid(q.target.id)),
        );
        let mut functions = vec![];
        if let Some(state) = crate::schema_state::schema_state(&conn.current_schema()) {
            for function in state.functions.iter() {
                if let Some(row) = function.resolver_row()? {
                    functions.push((function.name.clone(), row));
                }
            }
        }
        Ok(Self {
            conn,
            path,
            functions,
        })
    }

    fn read_literal(
        &self,
        oid: i64,
        text: &str,
    ) -> std::result::Result<(), turso_pg_typing::resolve::ResolveError> {
        let error = |e: turso_core::LimboError| {
            let report = crate::error::ErrorReport::from(&e);
            turso_pg_typing::resolve::ResolveError::Analysis {
                code: report.sqlstate,
                step: report.message,
            }
        };
        // Engine sequences have no pg_class row. The sequence operation
        // looks them up by name and checks access before it runs.
        if oid == 2205
            && text.starts_with("__turso_internal_")
            && self
                .conn
                .current_schema()
                .get_sequence(turso_core::NamespaceId::ROOT, text)
                .is_some()
        {
            return Ok(());
        }
        if let Some(read) = crate::pg_type::type_input(oid) {
            return read(Some(self.conn), text).map(|_| ()).map_err(error);
        }
        let element = if let Some(ty) = crate::pg_type::built_in_array_element(oid) {
            ty.oid
        } else {
            let schema = self.conn.current_schema();
            let Some((ty, array)) = crate::catalog::custom_type(&schema, oid) else {
                return Ok(());
            };
            if !array {
                if let Some(labels) = ty.enum_values() {
                    turso_core::types::EnumValue::position_of(labels, text).ok_or_else(|| {
                        error(turso_core::LimboError::invalid_enum_label(
                            ty.display_name().to_owned(),
                            text.to_owned(),
                        ))
                    })?;
                }
                return Ok(());
            }
            user_type_oid(ty.stored_name())
        };
        let array =
            turso_core::read_text_array_of_texts(text).map_err(|e| error(e.into_error(text)))?;
        for item in array.leaves().map_err(error)? {
            if let turso_core::Value::Text(value) = item {
                self.read_literal(element, value.as_str())?;
            }
        }
        Ok(())
    }

    fn relations(
        &self,
        names: &[(Option<String>, String)],
        views: &mut Vec<(i64, String)>,
    ) -> Result<Vec<Relation>> {
        names
            .iter()
            .filter_map(|(schema, name)| self.relation(schema.as_deref(), name, views).transpose())
            .collect()
    }

    fn relation(
        &self,
        schema: Option<&str>,
        name: &str,
        views: &mut Vec<(i64, String)>,
    ) -> Result<Option<Relation>> {
        if schema.is_none_or(|ns| matches!(ns, "pg_catalog" | "information_schema")) {
            let ns = schema
                .and_then(|n| Builtins.namespace(n))
                .unwrap_or(turso_pg_typing::resolve::catalog::PG_CATALOG_NAMESPACE);
            if schema == Some("pg_catalog") && name.starts_with("__turso_internal_") {
                if let Some(table) = self
                    .conn
                    .current_schema()
                    .get_table(turso_core::NamespaceId::ROOT, name)
                {
                    return Ok(Some(Relation {
                        namespace: ns,
                        name: name.to_owned(),
                        columns: table
                            .columns()
                            .iter()
                            .filter(|c| !c.hidden())
                            .map(|c| self.column(name, c))
                            .collect::<Result<_>>()?,
                        ..Default::default()
                    }));
                }
            }
            if let Some(class) = turso_pg_catalog::PG_CLASS
                .iter()
                .find(|r| r.relname == name && i64::from(r.relnamespace) == ns)
            {
                let oid = class.oid;
                let mut columns: Vec<_> = turso_pg_catalog::PG_ATTRIBUTE
                    .iter()
                    .filter(|a| a.attrelid == oid && a.attnum > 0 && !a.attisdropped)
                    .map(|a| Column {
                        name: a.attname.to_owned(),
                        ty: ast::DialectType {
                            id: ast::TypeId(a.atttypid),
                            modifier: ast::TypeMod(a.atttypmod),
                        },
                        collation: a.attcollation,
                    })
                    .collect();
                // A local catalog can expose fewer columns, or use a different
                // order. Match by name before expanding a star.
                let schema = self.conn.current_schema();
                if crate::catalog_table::is_catalog_table(name)
                    || schema.has_table(turso_core::NamespaceId::ROOT, name)
                {
                    let exposed = crate::catalog::builtin_catalog_columns(&schema, name);
                    columns = exposed
                        .iter()
                        .filter(|c| !c.hidden())
                        .map(|c| {
                            let column = c.name.as_deref().expect("named catalog column");
                            columns
                                .iter()
                                .find(|attr| attr.name == column)
                                .cloned()
                                .map_or_else(|| self.column(name, c), Ok)
                        })
                        .collect::<Result<_>>()?;
                }
                return Ok(Some(Relation {
                    namespace: i64::from(class.relnamespace),
                    name: name.to_owned(),
                    row_type: class.reltype,
                    relkind: Some(class.relkind),
                    columns,
                    ..Default::default()
                }));
            }
        }
        for ns in crate::session::relation_lookup_namespaces(self.conn, schema) {
            let id = ns.target.id;
            if self
                .conn
                .with_schema(ns.database_id(), |s| s.get_sequence(id, name).is_some())
            {
                let table = crate::catalog::sequence_table();
                return Ok(Some(Relation {
                    namespace: crate::namespace::namespace_oid(id),
                    name: name.to_owned(),
                    relkind: Some('S'),
                    columns: table
                        .columns()
                        .iter()
                        .map(|c| self.column(name, c))
                        .collect::<Result<_>>()?,
                    ..Default::default()
                }));
            }
            let view = self.conn.with_schema(ns.database_id(), |s| {
                let select = if let Some(mv) = s.get_materialized_view(id, name) {
                    mv.lock().select_stmt.clone()
                } else {
                    s.get_view(id, name)?.select_stmt.clone()
                };
                let refs = s
                    .referenced_tables_of(id, &select)
                    .into_iter()
                    .map(|(ns, table)| {
                        let schema = if crate::catalog::is_catalog_relation_name(&table)
                            && !s.has_table(ns, &table)
                        {
                            Some("pg_catalog".to_string())
                        } else {
                            s.namespace_name(ns).map(String::from)
                        };
                        (schema, table)
                    })
                    .collect::<Vec<_>>();
                let names = s
                    .get_table(id, name)
                    .map(|t| {
                        t.columns()
                            .iter()
                            .map(|c| c.name.clone())
                            .collect::<Vec<_>>()
                    })
                    .or_else(|| {
                        s.get_view(id, name)
                            .map(|v| v.columns.iter().map(|c| c.name.clone()).collect())
                    });
                Some((select, refs, names))
            });
            if let Some((select, refs, names)) = view {
                let source = turso_pg_parser::translator::analysis::ParsedStatement {
                    stmt: ast::Stmt::Select(select),
                    syntax: vec![],
                    relations: refs,
                };
                let key = (crate::namespace::namespace_oid(id), name.to_string());
                if views.contains(&key) {
                    return Err(crate::error::not_supported(format!(
                        "recursive view {name}"
                    )));
                }
                views.push(key);
                let relations = self.relations(&source.relations, views)?;
                views.pop();
                let analysis = turso_pg_typing::analyze(
                    &source,
                    self,
                    turso_pg_typing::Inputs {
                        relations: &relations,
                        read_literal: Some(&|oid, text| self.read_literal(oid, text)),
                        ..Default::default()
                    },
                )
                .map_err(|e| {
                    crate::error::not_supported(format!("view {name} analysis ({e:?})"))
                })?;
                let columns = analysis
                    .query
                    .targets
                    .iter()
                    .enumerate()
                    .map(|(i, e)| Column {
                        name: names
                            .as_ref()
                            .and_then(|n| n.get(i))
                            .and_then(Clone::clone)
                            .unwrap_or_else(|| analysis.query.names[i].clone()),
                        ty: e.ty,
                        collation: e.collation,
                    })
                    .collect();
                return Ok(Some(Relation {
                    namespace: crate::namespace::namespace_oid(id),
                    name: name.to_owned(),
                    columns,
                    ..Default::default()
                }));
            }
            let table = self
                .conn
                .with_schema(ns.database_id(), |s| s.get_table(id, name));
            let Some(table) = table else { continue };
            let columns = table
                .columns()
                .iter()
                .filter(|col| !col.hidden())
                .map(|col| self.column(name, col))
                .collect::<Result<Vec<_>>>()?;
            return Ok(Some(Relation {
                namespace: crate::namespace::namespace_oid(id),
                name: name.to_owned(),
                columns,
                ..Default::default()
            }));
        }
        Ok(None)
    }

    fn column(&self, name: &str, col: &turso_core::schema::Column) -> Result<Column> {
        let missing =
            || crate::error::not_supported(format!("column type {} in {name}", col.ty_str));
        let element = crate::catalog::stored_type_oid(&self.conn.current_schema(), &col.ty_str)
            .ok_or_else(missing)?;
        let oid = if col.array_dimensions() > 0 {
            self.pg_type(element).ok_or_else(missing)?.array_type
        } else {
            element
        };
        let row = self.pg_type(oid).ok_or_else(missing)?;
        Ok(Column {
            name: col.name.clone().ok_or_else(missing)?,
            ty: ast::DialectType {
                id: ast::TypeId(oid.try_into().expect("a type OID fits in u32")),
                modifier: ast::TypeMod(
                    crate::catalog::attribute_typmod(col)
                        .try_into()
                        .expect("type modifier fits in i32"),
                ),
            },
            collation: row.collation,
        })
    }
}

#[turso_macros::delegate(to = Builtins)]
impl Catalog for SessionCatalog<'_> {
    fn search_path(&self) -> &[i64] {
        &self.path
    }

    fn namespace(&self, name: &str) -> Option<i64> {
        if matches!(name, "main" | "temp") {
            return None;
        }
        Builtins.namespace(name).or_else(|| {
            self.conn
                .qualifier(name)
                .map(|q| crate::namespace::namespace_oid(q.target.id))
        })
    }

    fn type_oid(&self, name: &str) -> Option<u32> {
        self.path
            .iter()
            .find_map(|&ns| self.qualified_type(ns, name))
    }

    fn qualified_type(&self, namespace: i64, name: &str) -> Option<u32> {
        Builtins.qualified_type(namespace, name).or_else(|| {
            self.conn
                .current_schema()
                .type_registry()
                .user_types()
                .find_map(|(_, td)| {
                    if crate::catalog::type_namespace_oid(td) != namespace {
                        return None;
                    }
                    let oid = user_type_oid(td.stored_name());
                    if td.display_name() == name {
                        oid.try_into().ok()
                    } else if (td.is_domain || td.enum_values().is_some())
                        && name.strip_prefix('_') == Some(td.display_name())
                    {
                        user_array_type_oid(oid).try_into().ok()
                    } else {
                        None
                    }
                })
        })
    }

    fn function(&self, oid: u32) -> Option<turso_pg_typing::FunctionRow> {
        Builtins.function(oid).or_else(|| {
            if let Some((_, r)) = crate::procs::ENGINE_PROCS
                .iter()
                .find(|(_, r)| r.oid == i64::from(oid))
            {
                return Some(turso_pg_typing::FunctionRow {
                    arg_count: r.arg_types.len(),
                    result: r.result as u32,
                });
            }
            let (_, row) = self
                .functions
                .iter()
                .find(|(_, r)| r.oid == i64::from(oid))?;
            Some(turso_pg_typing::FunctionRow {
                arg_count: row.arg_types.len(),
                result: row.result.try_into().ok()?,
            })
        })
    }
}

#[turso_macros::delegate(to = Builtins)]
impl ResolverCatalog for SessionCatalog<'_> {
    fn pg_type_oid(&self, name: &str) -> Option<i64> {
        self.type_oid(name).map(i64::from)
    }

    fn pg_type(&self, oid: i64) -> Option<TypeRow> {
        if let Some(row) = Builtins.pg_type(oid) {
            return Some(row);
        }
        let schema = self.conn.current_schema();
        let (td, is_array) = crate::catalog::custom_type(&schema, oid)?;
        let element = user_type_oid(td.stored_name());
        if td.is_domain && !is_array {
            let base = crate::catalog::stored_type_oid(&schema, td.base())?;
            let row = self.pg_type(base)?;
            // FIXME(pg-catalog): domain_in accepts NULL. Read proisstrict
            // from the domain's input function when pg_type links it.
            return Some(TypeRow {
                base,
                kind: TypeKind::Domain,
                category: row.category,
                collation: row.collation,
                is_preferred: false,
                input_strict: false,
                subscript: Subscript::None,
                array_element: 0,
                array_type: user_array_type_oid(element),
            });
        }
        if !td.is_domain {
            td.enum_values()?;
        }
        let array = user_array_type_oid(element);
        // FIXME(pg-catalog): enum_in and array_in are strict. Read
        // their pg_proc rows when the local catalog exposes them.
        Some(TypeRow {
            base: 0,
            collation: if is_array {
                self.pg_type(element)?.collation
            } else {
                0
            },
            is_preferred: false,
            input_strict: true,
            kind: if is_array {
                TypeKind::Base
            } else {
                TypeKind::Enum
            },
            category: if is_array { 'A' } else { 'E' },
            subscript: if is_array {
                Subscript::Array
            } else {
                Subscript::None
            },
            array_element: if is_array { element } else { 0 },
            array_type: if is_array { 0 } else { array },
        })
    }

    fn format_type_name(&self, oid: i64) -> String {
        if let Some(name) = crate::catalog::custom_type_name(self.conn, oid) {
            return name;
        }
        if let Some(row) = Builtins.pg_type(oid).filter(|row| row.array_element != 0) {
            return format!("{}[]", PgCatalog.format_type_name(row.array_element));
        }
        PgCatalog.format_type_name(oid)
    }

    fn pg_proc(&self, name: &str) -> Vec<ProcRow<'_>> {
        let mut rows = Builtins.pg_proc(name);
        rows.extend(
            crate::procs::ENGINE_PROCS
                .iter()
                .filter(|(n, _)| *n == name)
                .map(|(_, r)| *r),
        );
        rows.extend(
            self.functions
                .iter()
                .filter(|(n, _)| n == name)
                .map(|(_, row)| row.proc_row()),
        );
        rows
    }
}
