//! PostgreSQL 18.6 parse analysis. See licenses/postgres-license.md.
//! The input tree contains no execution state. Only the parameter types
//! are shared between a query and its subqueries.
use crate::{
    catalog::{Column, Relation},
    resolve::{self, catalog::*, ResolveError},
    Catalog, Coercion, Error, Unsupported,
};
use std::{
    cell::{Cell, RefCell},
    collections::BTreeMap,
    rc::Rc,
};
use turso_ast::{self as ast, DialectType, Expr, Literal, TypeId, TypeMod, TypingContext};
use turso_pg_parser::translator::analysis::{ParsedStatement, Syntax};

mod calls;
mod constructors;
mod convert;
mod expressions;
mod query;

type Result<T> = std::result::Result<T, Error>;

type ReadLiteral<'a> = &'a dyn Fn(i64, &str) -> std::result::Result<(), ResolveError>;

/// Inputs to parse analysis in addition to the catalog. Declared parameters
/// occupy the first slots. PREPARE can infer further slots.
#[derive(Default)]
pub struct Inputs<'a> {
    pub relations: &'a [Relation],
    pub parameters: &'a [u32],
    /// Read an unknown string once coercion has selected its base type.
    /// A catalog without input functions can still resolve the expression.
    pub read_literal: Option<ReadLiteral<'a>>,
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
    // HAVING, ORDER BY and window keys must pass the grouping checks.
    grouped_from: usize,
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
impl Analysis {
    pub fn validate(&self, c: &dyn Catalog) -> std::result::Result<(), String> {
        if self.query.names.len() != self.query.targets.len() {
            return Err("missing result column".into());
        }
        if self
            .parameters
            .iter()
            .any(|&oid| i64::from(oid) == UNKNOWNOID || c.pg_type(i64::from(oid)).is_none())
        {
            return Err("unresolved parameter type".into());
        }
        for e in self
            .query
            .targets
            .iter()
            .chain(&self.query.clauses)
            .chain(&self.query.group_keys)
        {
            e.validate(c, &self.parameters)?
        }
        Ok(())
    }
}
impl TypedExpr {
    fn validate(&self, c: &dyn Catalog, parameters: &[u32]) -> std::result::Result<(), String> {
        if c.pg_type(self.oid()).is_none()
            || self.arity != self.children.len()
            || self.argument_types.len() > self.arity
        {
            return Err(format!("incomplete {:?} node", self.kind));
        }
        match self.kind {
            Kind::Parameter(i) if parameters.get(i as usize - 1) != Some(&self.ty.id.0) => {
                return Err(format!("parameter ${i}"))
            }
            Kind::Operator { function, .. }
            | Kind::Function { oid: function, .. }
            | Kind::TableSample { handler: function } => {
                let row = c
                    .function(function)
                    .ok_or_else(|| format!("unknown function {function}"))?;
                if !is_polymorphic_type(i64::from(row.result)) && row.result != self.ty.id.0 {
                    return Err(format!("incorrect result of function {function}"));
                }
            }
            Kind::Coerce(resolve::ArgCoercion::Function(oid))
                if c.function(oid as u32).is_none() =>
            {
                return Err(format!("unknown coercion function {oid}"));
            }
            Kind::Subquery { ref columns } if columns.len() > self.children.len() => {
                return Err("missing subquery output".into())
            }
            _ => {}
        }
        for (index, child) in self.children.iter().enumerate() {
            if self
                .argument_types
                .get(index)
                .is_some_and(|&ty| ty != child.ty.id.0)
            {
                return Err(format!("wrong child {index} of {:?}", self.kind));
            }
            child.validate(c, parameters)?;
        }
        Ok(())
    }
    fn inconsistent_param(&self, params: &BTreeMap<u32, u32>) -> bool {
        matches!(self.kind,Kind::Parameter(i) if params.get(&i)!=Some(&self.ty.id.0))
            || self.children.iter().any(|e| e.inconsistent_param(params))
    }
    fn oid(&self) -> i64 {
        i64::from(self.ty.id.0)
    }
    fn contains(&self, p: fn(&Kind) -> bool) -> bool {
        p(&self.kind)
            || (!matches!(self.kind, Kind::Subquery { .. })
                && self.children.iter().any(|child| child.contains(p)))
    }
    fn has_set(&self) -> bool {
        self.contains(|k| matches!(k, Kind::Function { set: true, .. }))
    }
    fn has_aggregate(&self) -> bool {
        query::aggregate_at(self, 0)
    }
    fn has_window(&self) -> bool {
        self.contains(|k| matches!(k, Kind::Function { window: true, .. }))
    }
    // nodeFuncs.c exprTypmod. A common modifier survives only when all
    // converted alternatives have the same type and modifier.
    fn common_modifier(values: &[Self]) -> TypeMod {
        match values.first() {
            Some(first) if values.iter().all(|e| e.ty == first.ty) => first.ty.modifier,
            _ => TypeMod::NONE,
        }
    }
    fn with_modifier(mut self, modifier: i32) -> Self {
        self.ty.modifier = TypeMod(modifier);
        self
    }
}

/// Analyze an entire translated statement. No engine registry is needed.
pub fn analyze(
    parsed: &ParsedStatement,
    catalog: &dyn Catalog,
    inputs: Inputs<'_>,
) -> Result<Analysis> {
    let params = RefCell::new(BTreeMap::new());
    let bindings = RefCell::default();
    let typer = Typer::new(catalog, inputs, &parsed.syntax, &params, &bindings);
    let ast::Stmt::Select(select) = &parsed.stmt else {
        return Err(Unsupported::Node("statement").into());
    };
    let query = typer.query(select, true)?;
    // check_variable_parameters runs before PREPARE checks for gaps.
    if query
        .targets
        .iter()
        .chain(&query.clauses)
        .chain(&query.group_keys)
        .any(|e| e.inconsistent_param(&params.borrow()))
    {
        return Err(reject("42P08", "inconsistent parameter reference"));
    }
    let mut parameters = vec![];
    for (index, oid) in params.into_inner() {
        if index as usize != parameters.len() + 1 || oid == UNKNOWNOID as u32 {
            return Err(reject("42P18", "indeterminate parameter"));
        }
        parameters.push(oid);
    }
    let analysis = Analysis {
        bindings: bindings.into_inner(),
        query,
        parameters,
    };
    analysis
        .validate(catalog)
        .map_err(|_| Unsupported::Node("incomplete analysis"))?;
    Ok(analysis)
}

/// A bound expression before target-list conversion of unknown literals.
pub fn analyze_expr(expr: &Expr, catalog: &dyn Catalog, inputs: Inputs<'_>) -> Result<TypedExpr> {
    let params = RefCell::default();
    let bindings = RefCell::default();
    let mut level = Typer::new(catalog, inputs, &[], &params, &bindings);
    level.scopes.push(query::Scope::default());
    for table in level.relations {
        level.bind(table.clone())?;
    }
    let mut value = level.typed(expr)?;
    level.expression_windows(&mut value)?;
    Ok(value)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ExprContext {
    Ordinary,
    Predicate,
    WindowDefinition,
    Values,
}

#[derive(Clone)]
struct Typer<'a> {
    catalog: &'a dyn Catalog,
    read_literal: Option<ReadLiteral<'a>>,
    context: Option<&'a dyn TypingContext>,
    relations: &'a [Relation],
    syntax: &'a [Syntax],
    params: &'a RefCell<BTreeMap<u32, u32>>,
    bindings: &'a RefCell<BTreeMap<i32, Binding>>,
    scopes: Vec<query::Scope>,
    ctes: Vec<Relation>,
    windows: RefCell<Vec<ast::Over>>,
    // Share deferred sort errors with expressions at this query level.
    sort_conflict: Rc<Cell<bool>>,
    expr_context: ExprContext,
}
impl<'a> Typer<'a> {
    fn new(
        catalog: &'a dyn Catalog,
        inputs: Inputs<'a>,
        syntax: &'a [Syntax],
        params: &'a RefCell<BTreeMap<u32, u32>>,
        bindings: &'a RefCell<BTreeMap<i32, Binding>>,
    ) -> Self {
        params.borrow_mut().extend(
            inputs
                .parameters
                .iter()
                .enumerate()
                .map(|(i, &t)| (i as u32 + 1, if t == 0 { UNKNOWNOID as u32 } else { t })),
        );
        Self {
            catalog,
            read_literal: inputs.read_literal,
            context: inputs.bound,
            relations: inputs.relations,
            syntax,
            params,
            bindings,
            scopes: vec![],
            ctes: vec![],
            windows: RefCell::default(),
            sort_conflict: Rc::default(),
            expr_context: ExprContext::Ordinary,
        }
    }
    fn node(&self, kind: Kind, oid: i64, children: Vec<TypedExpr>) -> Result<TypedExpr> {
        let argument_types = children.iter().map(|e| e.ty.id.0).collect();
        self.node_with_signature(kind, oid, children, argument_types)
    }

    fn node_with_signature(
        &self,
        kind: Kind,
        oid: i64,
        children: Vec<TypedExpr>,
        argument_types: Vec<u32>,
    ) -> Result<TypedExpr> {
        if matches!(oid, 142 | 143) {
            return Err(reject("0A000", "XML"));
        }
        let default = self
            .catalog
            .pg_type(oid)
            .ok_or(Unsupported::TypeName)?
            .collation;
        let mut input = 0;
        let mut explicit = false;
        let mut conflict = false;
        // parse_collate.c. A row and a query keep independent collations.
        if !matches!(
            kind,
            Kind::Row
                | Kind::Grouping { .. }
                | Kind::Subquery { .. }
                | Kind::Construct("exists" | "and" | "or" | "between" | "in" | "row comparison")
        ) {
            for e in &children {
                if e.collation_conflict && !explicit {
                    conflict = true;
                }
                if e.collation == 0 {
                    continue;
                }
                if e.explicit && explicit && e.collation != input {
                    return Err(reject("42P21", "explicit collations"));
                }
                if e.explicit || (!explicit && !conflict && (input == 0 || input == 100)) {
                    input = e.collation;
                    explicit = e.explicit;
                    conflict = false;
                } else if !explicit && e.collation != input && e.collation != 100 {
                    conflict = true;
                }
            }
        }
        let collation = if default == 0 || conflict {
            0
        } else if input == 0 {
            default
        } else {
            input
        };
        let collation_conflict = conflict && default != 0 && !matches!(kind, Kind::Collate);
        Ok(TypedExpr {
            kind,
            ty: ty(oid),
            collation,
            input_collation: if conflict { 0 } else { input },
            explicit: explicit && collation != 0,
            collation_conflict,
            arity: children.len(),
            argument_types,
            children,
        })
    }
    fn construct(&self, name: &'static str, oid: i64, args: Vec<TypedExpr>) -> Result<TypedExpr> {
        let modifier = match name {
            "case" | "coalesce" | "minmax" | "values" | "set operation" | "join" => {
                TypedExpr::common_modifier(&args)
            }
            _ => TypeMod::NONE,
        };
        Ok(self
            .node(Kind::Construct(name), oid, args)?
            .with_modifier(modifier.0))
    }
    fn type_row(&self, id: i64) -> Result<TypeRow> {
        self.catalog
            .pg_type(id)
            .ok_or_else(|| Unsupported::TypeName.into())
    }
    fn base(&self, id: i64) -> Result<i64> {
        Ok(get_base_type(self.catalog, id)?)
    }
    fn array_type(&self, elem: i64) -> Result<i64> {
        let oid = self.type_row(elem)?.array_type;
        if oid == 0 {
            return Err(reject("42704", "array type"));
        }
        Ok(oid)
    }
}

fn ty(oid: i64) -> DialectType {
    DialectType {
        id: TypeId(oid.try_into().expect("pg_type oid")),
        modifier: TypeMod::NONE,
    }
}

fn reject(code: &'static str, step: impl Into<String>) -> Error {
    Error::Rejected(ResolveError::Analysis {
        code,
        step: step.into(),
    })
}
impl From<resolve::Reason> for Error {
    fn from(r: resolve::Reason) -> Self {
        match r {
            resolve::Reason::MissingArrayType => reject("42704", "array type"),
            _ => Error::Unsupported(Unsupported::Resolution(r)),
        }
    }
}
