//! Run explicitly with --ignored. A missing reference is a test failure.
#[allow(dead_code)]
#[path = "../../../frontend/tests/type_differential/live_pg.rs"]
mod live_pg;
mod snapshot;
use live_pg::LivePg;
#[derive(Debug, PartialEq, Eq)]
enum Observation {
    Types(Vec<u32>, Vec<u32>),
    Error(String),
    Unsupported(String),
    Refused(String),
    Invalid(String),
}

#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    Match,
    Rejected,
    WrongState,
    Exception,
    Refused,
    Mismatch,
}

fn compare(expected: &Observation, actual: &Observation) -> Verdict {
    use Observation::*;
    match (expected, actual) {
        (Types(..), Types(..)) if expected == actual => Verdict::Match,
        (Error(e), Error(a)) if e == a => Verdict::Rejected,
        (Error(_), Error(_)) => Verdict::WrongState,
        (Error(e), Unsupported(_)) if e == "0A000" => Verdict::Rejected,
        (Error(_), Unsupported(reason)) if !reason.is_empty() => Verdict::Exception,
        (_, Refused(_) | Unsupported(_)) => Verdict::Refused,
        _ => Verdict::Mismatch,
    }
}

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

#[test]
fn strict_comparison() {
    use Observation::*;
    let yes = Types(vec![23], vec![]);
    let no = Error("42883".into());
    let feature = Unsupported("unavailable feature".into());
    assert_eq!(
        compare(&yes, &Invalid("bypassed".into())),
        Verdict::Mismatch
    );
    assert_eq!(compare(&yes, &Refused("missing".into())), Verdict::Refused);
    assert_eq!(compare(&yes, &Types(vec![], vec![])), Verdict::Mismatch);
    assert_eq!(compare(&no, &yes), Verdict::Mismatch);
    assert_eq!(compare(&no, &Error("42704".into())), Verdict::WrongState);
    assert_eq!(compare(&no, &feature), Verdict::Exception);
    assert_eq!(compare(&no, &Error("0A000".into())), Verdict::WrongState);
    assert_eq!(compare(&yes, &feature), Verdict::Refused);
    assert_eq!(compare(&yes, &Error("0A000".into())), Verdict::Mismatch);
    assert_eq!(compare(&no, &Unsupported(String::new())), Verdict::Refused);
    assert_eq!(compare(&Error("0A000".into()), &feature), Verdict::Rejected);
    assert_eq!(compare(&Error("0A000".into()), &no), Verdict::WrongState);
}
