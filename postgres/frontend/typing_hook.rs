//! `DialectTyping::type_expr` for PostgreSQL.

use crate::catalog::{user_array_type_oid, user_type_oid};
use std::sync::Arc;
use turso_core::{ast, walk_expr_mut, Connection, Result, WalkControl};
use turso_pg_typing::resolve::Catalog as ResolverCatalog;
use turso_pg_typing::resolve::{catalog::Subscript, ProcRow, TypeKind, TypeRow};
use turso_pg_typing::{Builtins, Catalog, Error};

use crate::catalog::TypingMode;
use crate::function_resolution::resolve_error;
use crate::resolve::PgCatalog;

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
