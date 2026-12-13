//! Deterministic, executable inputs shared with the live-catalog analyzer test.
//! Keep a single row. Each expression can be evaluated as well as described.

use super::generator::Lcg;

pub const TABLE: &str = "TABLE ty(i int, b bigint, t text, flag bool, n numeric, a int[])";
pub const ROW: &str = "INSERT INTO ty VALUES(7, 31, 'xy', true, 2.50, ARRAY[1,2])";

pub struct Case {
    pub expression: String,
    pub from: &'static str,
}

impl Case {
    pub fn reference(&self, pg: &super::live_pg::LivePg) -> (u32, u32) {
        // Only the bounded, side-effect-free generator is evaluated on the reference.
        let sql = format!(
            "PREPARE result AS {};
             SELECT result_types[1]::oid FROM pg_prepared_statements WHERE name='result';
             DEALLOCATE result;
             SELECT pg_catalog.pg_typeof({})::oid FROM {}",
            self.sql(),
            self.expression,
            self.from
        );
        let rows = pg
            .query(&sql)
            .unwrap_or_else(|err| panic!("{sql}: {err:?}"));
        assert_eq!(rows.len(), 2, "{sql}");
        let oid = |i: usize| rows[i][0].as_ref().unwrap().parse().unwrap();
        (oid(0), oid(1))
    }

    pub fn sql(&self) -> String {
        format!("SELECT {} AS v FROM {}", self.expression, self.from)
    }

    pub fn probe(&self) -> String {
        format!(
            "SELECT pg_catalog.pg_typeof({}) FROM {}",
            self.expression, self.from
        )
    }
}

pub fn generate(r: &mut Lcg, index: usize) -> Case {
    let from = *r.pick(&[
        "ty",
        "ty AS s",
        "(SELECT * FROM ty) AS s",
        "ty CROSS JOIN (SELECT 1 AS k) AS extra",
    ]);
    let depth = 1 + r.below(4);
    let x = integer(r, depth);
    let y = integer(r, depth - 1);
    let text = string(r, depth);
    let k = r.below(400);
    let expression = match index % 36 {
        0 => x,
        1 => text,
        2 => format!(
            "({x}) {} ({y})",
            r.pick(&["+", "-", "*", "=", "<>", "<", ">="])
        ),
        3 => format!("CASE WHEN flag THEN {x} ELSE {k}::bigint END"),
        4 => format!("coalesce(NULL, {x}, {k})"),
        5 => format!("NULLIF({x}, {y})"),
        6 => format!("ARRAY[{x}, {y}, NULL]"),
        7 => format!("(ARRAY[{x}, {y}])[{}]", r.below(3) + 1),
        8 => format!("(SELECT {x})"),
        9 => format!("({x}) BETWEEN -1 AND {k}"),
        10 => format!("({x}) IN ({k}, {y}, NULL)"),
        11 => format!("({x}) IS {}NULL", if r.one_in(2) { "" } else { "NOT " }),
        12 => format!("{}({x})", r.pick(&["min", "max", "sum", "count", "avg"])),
        13 => format!("{}({x}) OVER ()", r.pick(&["min", "max", "sum", "count"])),
        14 => format!(
            "({x})::{}",
            r.pick(&["int", "bigint", "numeric", "text", "float8", "float4"])
        ),
        15 => format!("({x}) + {}.{}", k, r.below(1000)),
        16 => format!("({x}) {} NULL", r.pick(&["+", "-", "=", "<"])),
        17 => format!("length({text})"),
        18 => format!(
            "'{}'::{}",
            k,
            r.pick(&["int2", "numeric", "bigint", "text", "varchar(8)"])
        ),
        19 => format!("CASE WHEN ({x}) > {k} THEN {text} ELSE NULL END"),
        20 => format!("({x}) + b"),
        21 => format!("date '2001-01-01' + {k}"),
        22 => format!("pg_typeof({x})"),
        23 => format!("EXISTS (SELECT 1 WHERE {x} > {k})"),
        24 => format!("(SELECT coalesce({x}, {k}::bigint))"),
        25 => format!("CASE WHEN flag THEN {k}.25 ELSE {x} END"),
        26 => format!("coalesce({k}::smallint, b, n)"),
        27 => format!("NULLIF({x}, {k}::bigint)"),
        28 => format!("ARRAY[{x}, {k}::bigint]"),
        29 => format!("({text}) = 'a{k}'"),
        30 => format!("CAST(({x}) AS numeric(12,2))"),
        31 => format!("({x}) + {k}::float8"),
        32 => format!("({x}) = ANY(ARRAY[{k}, 1, NULL])"),
        33 => format!("lower(upper({text})) || t"),
        34 => format!("coalesce((SELECT {text}), 's{k}')"),
        _ => r
            .pick(&[
                "'001'",
                "NULL",
                "NULL::int",
                "true",
                "2147483648",
                "-2147483648",
                "9223372036854775808",
                "a",
                "n",
                "b",
                "t",
                "flag",
                "CURRENT_DATE",
                "now()",
                "count(*)",
            ])
            .to_string(),
    };
    Case { expression, from }
}

fn integer(r: &mut Lcg, depth: usize) -> String {
    let k = r.below(100);
    if depth == 0 {
        return match r.below(5) {
            0 => "i".into(),
            1 => "NULL::integer".into(),
            2 => format!("'-{k}'::int"),
            _ => k.to_string(),
        };
    }
    let arg = integer(r, depth - 1);
    match r.below(6) {
        0 => format!("abs({arg})"),
        1 => format!("coalesce({arg}, i)"),
        2 => format!("CASE WHEN flag THEN {arg} ELSE {k} END"),
        3 => format!("NULLIF({arg}, {k})"),
        _ => format!("(({arg}) {} {k})", r.pick(&["+", "-"])),
    }
}

fn string(r: &mut Lcg, depth: usize) -> String {
    let k = r.below(100);
    if depth == 0 {
        return r.pick(&["t", "'a'::text", "NULL::text"]).to_string();
    }
    let arg = string(r, depth - 1);
    match r.below(4) {
        0 => format!("lower({arg})"),
        1 => format!("upper({arg})"),
        2 => format!("coalesce({arg}, '{k}')"),
        _ => format!("({arg} || '{k}')"),
    }
}
