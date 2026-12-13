//! PostgreSQL 18.6 parse analysis. See licenses/postgres-license.md.
//! The input tree contains no execution state. Only the parameter types
//! are shared between a query and its subqueries.
use crate::{
    catalog::{Column, Relation},
    resolve,
};
use std::collections::BTreeMap;
use turso_ast::{self as ast, DialectType, Literal, TypingContext};

/// Inputs to parse analysis in addition to the catalog. Declared parameters
/// occupy the first slots. PREPARE can infer further slots.
#[derive(Default)]
pub struct Inputs<'a> {
    pub relations: &'a [Relation],
    pub parameters: &'a [u32],
    pub bound: Option<&'a dyn TypingContext>,
}

#[derive(Debug)]
pub struct Analysis {
    pub query: TypedQuery,
    pub parameters: Vec<u32>,
    /// The selected operations before the execution translator rewrites them.
    pub bindings: BTreeMap<i32, Binding>,
}

#[derive(Clone, Debug)]
pub struct Binding {
    pub kind: Kind,
    pub result: DialectType,
    pub inputs: Vec<DialectType>,
    pub casts: Vec<bool>,
}

#[derive(Clone, Debug, Default)]
pub struct TypedQuery {
    pub targets: Vec<TypedExpr>,
    pub names: Vec<String>,
    /// Expressions in FROM, predicates, sort keys, assignments and limits.
    pub clauses: Vec<TypedExpr>,
    pub group_keys: Vec<TypedExpr>,
    /// Field descriptors of anonymous record outputs, by target index.
    pub record_fields: BTreeMap<usize, Vec<Column>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Kind {
    Constant(Literal),
    Parameter(u32),
    Column {
        depth: usize,
        relation: usize,
        column: usize,
    },
    BoundColumn(ast::TableInternalId, usize),
    Function {
        oid: u32,
        variadic: usize,
        direct: usize,
        aggregate: bool,
        /// Query levels up to the owner of a non-window aggregate.
        aggregate_level: usize,
        window: bool,
        set: bool,
    },
    /// The resolved sampling handler with the percentage and optional seed.
    TableSample {
        handler: u32,
    },
    Operator {
        oid: u32,
        function: u32,
    },
    Coerce(resolve::ArgCoercion),
    Collate,
    Row,
    Field(usize),
    Grouping {
        aggregate_level: usize,
    },
    QueryOutput(usize),
    CaseTest,
    Array,
    Subscript,
    Subquery {
        columns: Vec<String>,
    },
    Construct(&'static str),
}

/// A typed node. The first children of a call are the converted arguments.
/// Aggregate keys and filters follow those arguments. Window definitions
/// are expressions in the enclosing query's clauses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedExpr {
    pub kind: Kind,
    pub ty: DialectType,
    pub collation: u32,
    pub input_collation: u32,
    pub children: Vec<TypedExpr>,
    pub argument_types: Vec<u32>,
    explicit: bool,
    collation_conflict: bool,
    arity: usize,
}
