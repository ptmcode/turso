//! Run explicitly with --ignored. A missing reference is a test failure.
#[allow(dead_code)]
#[path = "../../../frontend/tests/type_differential/live_pg.rs"]
mod live_pg;
mod snapshot;
use live_pg::LivePg;
/// The oids of the row type of the fuzzers' table `ty` and of its array type.
fn row_types_of_table(pg: &LivePg) -> (i64, i64) {
    let rows = pg
        .query(
            "SELECT t.oid, t.typarray FROM pg_class c JOIN pg_type t ON t.oid = c.reltype \
             WHERE c.oid = 'ty'::regclass",
        )
        .expect("the table has a row type");
    let oid = |index: usize| {
        rows[0][index]
            .clone()
            .unwrap_or_default()
            .parse()
            .expect("an oid")
    };
    (oid(0), oid(1))
}

fn connection(pg: Option<LivePg>) -> LivePg {
    pg.expect("PG_DSN must name a running PostgreSQL 18 database")
}

#[test]
#[should_panic(expected = "PG_DSN must name")]
fn reference_is_required() {
    connection(None);
}
