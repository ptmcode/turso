//! PostgreSQL 18 analysis of the translated Turso AST. [analyze] and
//! [analyze_expr] resolve types and calls from the supplied catalog.
//! [type_expr] also lowers the subset the execution frontend can run.

mod builtins;
pub mod catalog;
mod execution;
pub mod resolve;
mod typer;

pub use builtins::Builtins;
pub use catalog::{CastRow, Catalog, FunctionRow, OperatorCandidate, OperatorRow};
pub use execution::{coerce, common_type, type_expr, Coercion, Error, Unsupported};
pub use typer::{analyze, analyze_expr, Analysis, Binding, Inputs, Kind, TypedExpr, TypedQuery};
