//! Steer statement generation toward rarely observed pairs of typed nodes.
//! No reference outcome is used to choose the expected types or skip a case.
use super::{Coverage, Edge, Snapshot};
use crate::generator::{Generator, Lcg, ScalarType, Source, SCALAR_TYPES};
use turso_pg_typing::resolve::Catalog;

const GOALS: &[Edge] = &[
    ("target", "values"),
    ("target", "set operation"),
    ("target", "join"),
    ("clause", "default"),
    ("clause", "subquery"),
    ("clause", "parameter"),
    ("group", "column"),
    ("window", "column"),
    ("aggregate", "column"),
    ("subquery", "parameter"),
    ("subquery", "operator"),
    ("subscript", "array"),
    ("operator", "query output"),
    ("case", "parameter"),
    ("function", "array"),
    ("target", "field"),
    ("subquery", "set operation"),
    ("target", "coalesce"),
    ("clause", "operator"),
    ("aggregate", "parameter"),
    ("target", "collation"),
    ("array", "column"),
    ("operator", "array"),
    ("target", "function"),
    ("values", "function"),
    ("set operation", "function"),
    ("group", "function"),
    ("clause", "function"),
    ("subquery", "function"),
    ("coalesce", "function"),
    ("aggregate", "function"),
    ("window", "function"),
    ("field", "row"),
    ("target", "grouping"),
    ("target", "json_object"),
    ("clause", "table sample"),
];

pub(super) struct Guide {
    attempts: [usize; GOALS.len()],
    reached: [usize; GOALS.len()],
    previous: Option<(usize, usize)>,
}

impl Default for Guide {
    fn default() -> Self {
        Self {
            attempts: [0; GOALS.len()],
            reached: [0; GOALS.len()],
            previous: None,
        }
    }
}

impl Guide {
    pub fn generate(
        &mut self,
        source: &Snapshot,
        generator: &mut Generator<'_>,
        coverage: &Coverage,
    ) -> String {
        let goal = self.choose(&mut generator.r, coverage);
        // Reuse the full expression generator in contexts that provide their
        // own scope. Keep the generated FROM clause with its column references.
        let (parent, child) = goal;
        if child == "function" && parent != "target" {
            let from = generator.begin_case(parent != "values").from;
            let expr = generator.expression();
            return match parent {
                "values" => format!("VALUES ({expr}), (NULL)"),
                "set operation" => format!("SELECT {expr}{from} UNION ALL SELECT NULL"),
                "group" => format!("SELECT {expr}{from} GROUP BY 1"),
                "clause" => format!("SELECT 1{from} ORDER BY {expr}"),
                "subquery" => format!("SELECT ARRAY(SELECT {expr}{from})"),
                "coalesce" => format!("SELECT COALESCE({expr}, NULL){from}"),
                "aggregate" => format!("SELECT array_agg({expr}){from}"),
                "window" => format!("SELECT first_value({expr}) OVER (){from}"),
                _ => unreachable!(),
            };
        }
        let wrong = generator.wrong_args;
        let r = &mut generator.r;
        let a = r.pick(SCALAR_TYPES);
        let b = if wrong {
            r.pick(SCALAR_TYPES)
        } else if r.one_in(2) {
            let category = |t: &ScalarType| source.pg_type(source.oid(t.typname)).unwrap().category;
            let alternatives = SCALAR_TYPES
                .iter()
                .filter(|t| category(t) == category(a))
                .collect::<Vec<_>>();
            *r.pick(&alternatives)
        } else {
            a
        };
        let column = format!("c_{}", a.typname);
        let first = value(r, a);
        let second = if wrong && r.one_in(2) {
            r.pick(&["$1", "NULL", "'?'", "false", "$2"]).to_string()
        } else {
            value(r, b)
        };
        let ty = a.sql_name;
        let op = r.pick(&["=", "<>", "<", ">="]);
        match goal {
            ("target", "values") => {
                format!("VALUES ({first},$1),({second},{first})")
            }
            ("target", "set operation") => {
                let set = r.pick(&["UNION", "UNION ALL", "INTERSECT", "EXCEPT"]);
                format!("SELECT {first} AS k {set} SELECT {second} ORDER BY k")
            }
            ("target", "join") => {
                let join = r.pick(&["JOIN", "LEFT JOIN", "FULL JOIN", "RIGHT JOIN"]);
                format!(
                    "SELECT k, l.k, r.k FROM (SELECT {first} AS k) l \
                    {join} (SELECT {second} AS k) r USING(k)"
                )
            }
            ("clause", "default") => {
                format!(
                    "UPDATE ty SET {column}=DEFAULT \
                     WHERE {column} {op} {second} RETURNING {column}, {first}"
                )
            }
            ("clause", "subquery") => {
                format!("INSERT INTO ty ({column}) SELECT {second} RETURNING {column}, {first}")
            }
            ("clause", "parameter") => {
                format!(
                    "UPDATE ty SET {column}=$1 WHERE c_int4=$2 \
                     RETURNING {column}, {second}"
                )
            }
            ("group", "column") => {
                format!(
                    "SELECT {column}, count({second}) FROM ty GROUP BY {column} \
                     HAVING count(*) {op} $1"
                )
            }
            ("window", "column") => {
                let frame = r.pick(&["ROWS", "RANGE", "GROUPS"]);
                format!(
                    "SELECT lead({column},1,{second}) OVER \
                    (ORDER BY {column} {frame} $1 PRECEDING) FROM ty"
                )
            }
            ("aggregate", "column") => {
                format!(
                    "SELECT array_agg({column} ORDER BY {column}) \
                     FILTER (WHERE {column} {op} {second}) FROM ty"
                )
            }
            ("subquery", "parameter") => {
                format!("SELECT $1::{ty}, (SELECT $1), COALESCE($1,{second})")
            }
            ("subquery", "operator") => {
                format!("WITH x(k) AS (SELECT {first}) SELECT (SELECT k {op} {second}) FROM x")
            }
            ("subscript", "array") => {
                format!("SELECT (ARRAY[ARRAY[{first}],ARRAY[{second}]])[$1][1]")
            }
            ("operator", "query output") => {
                format!("SELECT ({first},$1) {op} (SELECT {second},{first})")
            }
            ("case", "parameter") => {
                format!(
                    "SELECT CASE WHEN c_bool THEN $1 WHEN $2 THEN {first} \
                     ELSE {second} END FROM ty"
                )
            }
            ("function", "array") => {
                format!("SELECT array_append(ARRAY[{first}],{second})")
            }
            ("target", "field") => {
                format!("SELECT (ROW({first},{second})).f1,(ROW({first},{second})).f2")
            }
            ("subquery", "set operation") => {
                format!(
                    "WITH RECURSIVE x(n,k) AS (SELECT 1,{first} UNION ALL \
                     SELECT n+1,{second} FROM x WHERE n<3) SELECT n,k FROM x"
                )
            }
            ("target", "coalesce") => {
                format!(
                    "SELECT COALESCE(l.k,{second}) FROM ty t \
                     CROSS JOIN LATERAL (SELECT t.{column} AS k) l"
                )
            }
            ("clause", "operator") => {
                format!(
                    "DELETE FROM ty WHERE {column} {op} {second} \
                     RETURNING {column}, {first}"
                )
            }
            ("aggregate", "parameter") => {
                let direction = r.pick(&["ASC", "DESC"]);
                format!(
                    "SELECT percentile_disc($1) WITHIN GROUP (ORDER BY {column} {direction}) \
                     FILTER (WHERE {column} {op} {second}) FROM ty"
                )
            }
            ("target", "collation") => {
                let coll = r.pick(&["C", "POSIX", "default"]);
                format!(r#"SELECT COALESCE({first}::text, {second}::text) COLLATE "{coll}""#)
            }
            ("array", "column") => {
                format!("SELECT array_length(ARRAY[{column},{second}],$1) FROM ty")
            }
            ("operator", "array") => {
                let quantifier = r.pick(&["ANY", "ALL"]);
                format!("SELECT {first} {op} {quantifier}(ARRAY[{second}])")
            }
            ("field", "row") => {
                format!("SELECT (ROW({column},{first},{second})).* FROM ty")
            }
            ("target", "grouping") => {
                let keys = r.pick(&["GROUPING SETS ((k),())", "CUBE(k)", "ROLLUP(k)"]);
                format!("SELECT GROUPING(k), count({second}) FROM (SELECT {first} AS k) t GROUP BY {keys}")
            }
            ("target", "json_object") => {
                let output = r.pick(&[
                    "",
                    " RETURNING jsonb",
                    " RETURNING text",
                    " RETURNING bytea",
                ]);
                let format = if wrong { " FORMAT JSON" } else { "" };
                format!("SELECT JSON_OBJECT('a' VALUE {first}, 'b' VALUE {second}{format}{output})")
            }
            ("clause", "table sample") => {
                let method = r.pick(&["SYSTEM", "BERNOULLI"]);
                let percentage = if wrong { &second } else { "$1" };
                format!("SELECT {column}, {first} FROM ty TABLESAMPLE {method}({percentage}) REPEATABLE (1)")
            }
            ("target", "function") => {
                let function = r.pick(&["concat", "json_build_array", "jsonb_build_array"]);
                format!("SELECT {function}(VARIADIC ARRAY[{first},{second}])")
            }
            _ => unreachable!(),
        }
    }

    fn choose(&mut self, r: &mut Lcg, coverage: &Coverage) -> Edge {
        self.record(coverage);
        // Prefer contexts with fewer successful visits. Count attempts too
        // so repeated rejections cannot monopolize the run.
        let start = r.below(GOALS.len());
        let i = (0..GOALS.len())
            .map(|i| (i + start) % GOALS.len())
            .min_by_key(|&i| {
                let attempts = self.attempts[i];
                attempts + self.reached[i]
            })
            .unwrap();
        self.attempts[i] += 1;
        self.previous = Some((
            i,
            coverage.edges.get(&GOALS[i]).copied().unwrap_or_default(),
        ));
        GOALS[i]
    }

    pub fn report(&mut self, coverage: &Coverage) {
        self.record(coverage);
        for (i, (parent, child)) in GOALS.iter().enumerate() {
            println!(
                "goal {parent} -> {child} attempts={} hits={}",
                self.attempts[i], self.reached[i]
            );
        }
    }

    fn record(&mut self, coverage: &Coverage) {
        // Count a hit only if the last statement reached its own target.
        // A CTE can also contain a clause subquery, for example, but says
        // nothing about coverage of INSERT ... SELECT.
        if let Some((i, before)) = self.previous.take() {
            if coverage
                .edges
                .get(&GOALS[i])
                .is_some_and(|&after| after > before)
            {
                self.reached[i] += 1;
            }
        }
    }
}

fn value(r: &mut Lcg, t: &ScalarType) -> String {
    let literal = r.pick(t.literals);
    let ty = t.sql_name;
    let cast = format!("({literal})::{ty}");
    match r.below(6) {
        0 => format!("NULL::{ty}"),
        1 => format!("COALESCE(NULL,{cast})"),
        2 => format!("(SELECT {cast})"),
        3 => format!("CASE WHEN true THEN {cast} END"),
        _ => cast,
    }
}

#[test]
#[ignore = "requires PG_DSN"]
fn reaches_all_goals() {
    let mut guide = Guide::default();
    super::run_generated(19, 2048, false, Some(&mut guide), None);
    for (goal, hits) in GOALS.iter().zip(guide.reached) {
        assert!(hits > 0, "no validated tree reached {goal:?}");
    }
}

#[test]
fn feedback_changes_priority_without_starving_uncovered_goals() {
    let mut guide = Guide::default();
    let mut coverage = Coverage::default();
    let mut rng = Lcg(42);
    for _ in GOALS {
        let edge = guide.choose(&mut rng, &coverage);
        if edge != GOALS[0] {
            *coverage.edges.entry(edge).or_default() += 1;
        }
    }
    assert_eq!(guide.attempts, [1; GOALS.len()]);
    assert_eq!(guide.choose(&mut rng, &coverage), GOALS[0]);
    coverage.edges.insert(GOALS[0], 10);
    assert_ne!(guide.choose(&mut rng, &coverage), GOALS[0]);
    assert_eq!(guide.reached, [1; GOALS.len()]);
    for _ in 0..(GOALS.len() * 16) {
        let edge = guide.choose(&mut rng, &coverage);
        if edge == GOALS[0] {
            *coverage.edges.entry(edge).or_default() += 1;
        }
    }
    assert!(guide.attempts.iter().all(|&a| a > 2));
    assert!(guide.attempts[0] < guide.attempts[1]);
}
