use turso_pg::{Connection, DatabaseOpts, OpenFlags, TypingMode};

fn connect() -> Connection {
    connect_with(TypingMode::Fallback)
}

fn connect_with(typing: TypingMode) -> Connection {
    let (_io, db) = turso_pg::open_database_with_typing(
        ":memory:",
        None,
        OpenFlags::default(),
        DatabaseOpts::new(),
        typing,
    )
    .unwrap();
    let conn = Connection::connect(&db).unwrap();
    conn.execute("CREATE TABLE t (n int4)").unwrap();
    conn
}

/// The instructions of `sql`, one per line.
fn program(conn: &Connection, sql: &str) -> Vec<String> {
    let statement = conn.inner().prepare(sql).unwrap();
    statement
        .get_program()
        .insns
        .iter()
        .map(|insn| format!("{insn:?}"))
        .collect()
}

/// Asserts that `sql` runs int4mul once and no cast. Casting an int4 to int4
/// emits no cast, as in PostgreSQL. Untyped, `*` also runs int4mul, so the
/// missing cast is what shows the expression was typed.
fn assert_typed(conn: &Connection, sql: &str) {
    let program = program(conn, sql);
    let functions: Vec<&String> = program
        .iter()
        .filter(|insn| insn.starts_with("Function"))
        .collect();
    assert_eq!(functions.len(), 1, "{sql}: {program:#?}");
    assert!(functions[0].contains("int4mul"), "{sql}: {program:#?}");
    assert!(
        !program.iter().any(|insn| insn.starts_with("TypeConversion")
            || insn.starts_with("Cast")
            || insn.starts_with("ConvertToType")),
        "{sql}: {program:#?}"
    );
}

#[test]
fn typed_integer_expression_runs_only_the_function_of_its_operator() {
    assert_typed(&connect(), "SELECT n::int4 * 2 FROM t");
}

#[test]
fn column_of_a_subquery_has_the_type_of_its_expression() {
    let conn = connect();
    assert_typed(&conn, "SELECT x::int4 * 2 FROM (SELECT n AS x FROM t) s");
    assert_typed(&conn, "SELECT x::int4 FROM (SELECT n * 2 AS x FROM t) s");
    assert_typed(
        &conn,
        "SELECT y::int4 FROM (SELECT x * 2 AS y FROM (SELECT n AS x FROM t) s) u",
    );
}

#[test]
fn column_of_a_cte_has_the_type_of_its_expression() {
    assert_typed(
        &connect(),
        "WITH c AS (SELECT n AS x FROM t) SELECT x::int4 * 2 FROM c",
    );
}

/// The names of the functions that `sql` runs, in program order.
fn function_calls(conn: &Connection, sql: &str) -> Vec<String> {
    program(conn, sql)
        .into_iter()
        .filter(|insn| insn.starts_with("Function"))
        .collect()
}

#[test]
fn compound_of_one_type_converts_nothing() {
    let conn = connect();
    assert_typed(&conn, "SELECT n FROM t UNION ALL SELECT n::int4 * 2 FROM t");
}

#[test]
fn compound_converts_each_select_to_the_common_type() {
    let conn = connect();
    // The common type of int4 and int8 is int8, so n runs int48.
    let sql = "SELECT n FROM t UNION ALL SELECT 2147483648";
    let functions = function_calls(&conn, sql);
    assert_eq!(functions.len(), 1, "{functions:#?}");
    assert!(functions[0].contains("int48"), "{functions:#?}");
    // The common type of the first two SELECTs is int4. The third makes it
    // int8, which converts both n and 1.
    let sql = "SELECT n FROM t UNION ALL SELECT 1 UNION ALL SELECT 2147483648";
    let functions = function_calls(&conn, sql);
    assert_eq!(functions.len(), 2, "{functions:#?}");
    assert!(
        functions.iter().all(|insn| insn.contains("int48")),
        "{functions:#?}"
    );
}

#[test]
fn values_converts_each_row_to_the_common_type() {
    let conn = connect();
    let sql = "SELECT x FROM (VALUES (1), (2147483648)) v(x)";
    let program = program(&conn, sql);
    assert!(
        program.iter().any(|insn| insn.contains("int48")),
        "{program:#?}"
    );
}

#[test]
fn assignment_converts_to_the_column_type_with_its_cast() {
    let conn = connect();
    conn.execute("INSERT INTO t VALUES (1)").unwrap();
    for sql in [
        "INSERT INTO t VALUES (2147483648)",
        "INSERT INTO t SELECT 2147483648",
        "UPDATE t SET n = 2147483648",
    ] {
        let calls = function_calls(&conn, sql);
        assert_eq!(calls.len(), 1, "{sql}: {calls:#?}");
        assert!(calls[0].contains("int84"), "{sql}: {calls:#?}");
        let error = conn.execute(sql).unwrap_err().to_string();
        assert!(error.contains("integer out of range"), "{sql}: {error}");
    }
}

#[test]
fn column_of_a_compound_subquery_has_the_common_type() {
    let conn = connect();
    // n runs int48 in the subquery, and x is int8 outside it.
    let sql = "SELECT x * 2 FROM (SELECT n AS x FROM t UNION ALL SELECT 2147483648) s";
    let calls = function_calls(&conn, sql);
    assert_eq!(calls.len(), 2, "{calls:#?}");
    assert!(
        calls[0].contains("int48") || calls[1].contains("int48"),
        "{calls:#?}"
    );
    assert!(
        calls.iter().any(|insn| insn.contains("int84mul")),
        "{calls:#?}"
    );
}

#[test]
fn cast_functions_run_only_in_typed_calls() {
    // PostgreSQL has no functions named int48 or i2toi4: the casts run them by
    // oid, and SQL can't call them by these names.
    let conn = connect();
    assert!(conn.execute("SELECT int48(5)").is_err());
    assert!(conn.execute("SELECT i2toi4(3)").is_err());
}

#[test]
fn column_and_cast_of_a_type_name_alias_are_typed() {
    // bigint and smallint are the names that tursopg registers for int8 and
    // int2. The typer finds them by these names.
    let conn = connect();
    conn.execute("CREATE TABLE b (x bigint, s smallint)")
        .unwrap();
    for (sql, function) in [
        ("SELECT x * 2 FROM b", "int84mul"),
        ("SELECT s * s FROM b", "int2mul"),
        ("SELECT n::bigint * x FROM t, b", "int8mul"),
    ] {
        let calls = function_calls(&conn, sql);
        assert!(
            calls.iter().any(|insn| insn.contains(function)),
            "{sql}: {calls:#?}"
        );
    }
}

#[test]
fn column_of_a_type_that_tursopg_does_not_have_is_refused() {
    let conn = connect();
    for ty in ["money", "point", "xml", "bit", "regproc"] {
        let error = conn
            .execute(format!("CREATE TABLE u (v {ty})"))
            .unwrap_err()
            .to_string();
        assert!(
            error.contains(&format!("unsupported PostgreSQL type: {ty}")),
            "{ty}: {error}"
        );
    }
}

/// PostgreSQL types each operator from its operands only, so an operator
/// that the typer types runs its function also under a node that it can't
/// type, such as IS NOT NULL.
#[test]
fn typed_operator_under_an_untyped_node_runs_its_function() {
    assert_typed(&connect(), "SELECT n::int4 * 2 IS NOT NULL FROM t");
}

/// An index on `n * 2` holds the typed call of int4mul, so a WHERE term must
/// type `n * 2` the same way to use the index.
#[test]
fn comparison_with_a_typed_expression_uses_its_index() {
    let conn = connect();
    conn.execute("CREATE INDEX t_n2 ON t ((n * 2))").unwrap();
    let program = program(&conn, "SELECT n FROM t WHERE n * 2 = 4");
    assert!(
        program.iter().any(|insn| insn.starts_with("Seek")),
        "{program:#?}"
    );
}

/// int4mul is strict (pg_proc.proisstrict), so `u.m * 2 > 4` is never true
/// for the NULL row of u, and the LEFT JOIN runs as an inner join.
#[test]
fn typed_strict_call_turns_an_outer_join_into_an_inner_join() {
    let conn = connect();
    conn.execute("CREATE TABLE u (k int4, m int4)").unwrap();
    let program = program(
        &conn,
        "SELECT t.n FROM t LEFT JOIN u ON u.k = t.n WHERE u.m * 2 > 4",
    );
    assert!(
        program
            .iter()
            .any(|insn| insn.starts_with("Function") && insn.contains("int4mul")),
        "{program:#?}"
    );
    assert!(
        !program.iter().any(|insn| insn.starts_with("NullRow")),
        "{program:#?}"
    );
}

/// Strict mode requires a native implementation after successful analysis.
#[test]
fn strict_typing_requires_native_execution() {
    let strict = connect_with(TypingMode::Strict);
    let fallback = connect();
    for conn in [&strict, &fallback] {
        conn.execute("CREATE TABLE u (m numeric(10, 2))").unwrap();
    }
    assert_typed(&strict, "SELECT n::int4 * 2 FROM t");
    for (sql, part) in [
        // Concatenation runs as a storage operation.
        ("SELECT n || 'a' FROM t", "(Node(\"Concat\"))"),
        // The assignment uses the column modifier at execution.
        ("INSERT INTO u VALUES (1)", "(Assignment)"),
    ] {
        let error = strict.execute(sql).expect_err(sql);
        assert_eq!(error.sqlstate, "0A000", "{sql}: {error:?}");
        assert!(error.to_string().contains(part), "{sql}: {error}");
        fallback.execute(sql).unwrap();
    }
}

/// The plan of `sql` on tables t (n int4) and u (k bigint, m int2), with an
/// index on t.n and on u.k.
fn plan_with_indexes(sql: &str) -> Vec<String> {
    let conn = connect();
    conn.execute("CREATE TABLE u (k bigint, m int2)").unwrap();
    conn.execute("CREATE INDEX u_k ON u (k)").unwrap();
    conn.execute("CREATE INDEX t_n ON t (n)").unwrap();
    program(&conn, sql)
}

/// A typed integer comparison runs the function of its pg_operator row.
#[test]
fn typed_integer_comparison_runs_its_function() {
    let conn = connect();
    conn.execute("CREATE TABLE u (k bigint, m int2)").unwrap();
    let calls = function_calls(&conn, "SELECT m FROM u WHERE m = 70000");
    assert_eq!(calls.len(), 1, "{calls:#?}");
    assert!(calls[0].contains("int24eq"), "{calls:#?}");
}

/// The optimizer uses a typed comparison as the comparison of its btree
/// strategy (pg_amop): it seeks an index for it and runs no function.
#[test]
fn typed_comparison_seeks_an_index() {
    for (sql, seek) in [
        ("SELECT k FROM u WHERE k = 5", "SeekGE"),
        ("SELECT k FROM u WHERE 5 = k", "SeekGE"),
        ("SELECT k FROM u WHERE k < 3", "IdxGE"),
        ("SELECT t.n FROM t JOIN u ON u.k = t.n", "SeekGE"),
    ] {
        let program = plan_with_indexes(sql);
        assert!(
            program.iter().any(|insn| insn.starts_with(seek)),
            "{sql}: {program:#?}"
        );
        assert!(
            !program.iter().any(|insn| insn.starts_with("Function")),
            "{sql}: {program:#?}"
        );
    }
}

/// int24eq never fails (pg_proc.proleakproof), so EXISTS with a typed `=`
/// between an inner and an outer column becomes a semi-join, which builds
/// an automatic index on u.m.
#[test]
fn exists_with_a_typed_comparison_becomes_a_semi_join() {
    let program =
        plan_with_indexes("SELECT n FROM t WHERE EXISTS (SELECT 1 FROM u WHERE u.m = t.n)");
    assert!(
        program.iter().any(|insn| insn.starts_with("OpenAutoindex")),
        "{program:#?}"
    );
}

/// The OR-to-IN rewrite reads a typed `=`, so `k = 1 OR k = 2` becomes
/// `k IN (1, 2)`: one loop over an ephemeral table of the values, which
/// seeks the index for each, and no RowSet of two seeks' rowids.
#[test]
fn or_of_typed_equalities_becomes_an_in_list() {
    let sql = "SELECT k FROM u WHERE k = 1 OR k = 2";
    let program = plan_with_indexes(sql);
    assert!(
        program.iter().any(|insn| insn.starts_with("OpenEphemeral")),
        "{sql}: {program:#?}"
    );
    assert!(
        !program.iter().any(|insn| insn.starts_with("RowSet")),
        "{sql}: {program:#?}"
    );
}

/// A typed `<>` records `!=`, the negation of its negator `=`, so EXISTS with
/// it becomes a semi-join: a nested loop with no subroutine for the subquery.
#[test]
fn exists_with_a_typed_not_equals_becomes_a_semi_join() {
    let sql = "SELECT n FROM t WHERE EXISTS (SELECT 1 FROM u WHERE u.m <> t.n)";
    let program = plan_with_indexes(sql);
    assert!(
        !program.iter().any(|insn| insn.starts_with("BeginSubrtn")),
        "{sql}: {program:#?}"
    );
}

/// A typed `k = 5` is NULL for a NULL k, so it proves `k IS NOT NULL`, the
/// WHERE of a partial index, and the query seeks that index.
#[test]
fn typed_comparison_proves_a_partial_index_is_not_null() {
    let conn = connect();
    conn.execute("CREATE TABLE u (k bigint)").unwrap();
    conn.execute("CREATE INDEX u_k ON u (k) WHERE k IS NOT NULL")
        .unwrap();
    let sql = "SELECT k FROM u WHERE k = 5";
    let program = program(&conn, sql);
    assert!(
        program.iter().any(|insn| insn.starts_with("SeekGE")),
        "{sql}: {program:#?}"
    );
}

#[test]
fn analysis_only_syntax_is_not_executable() {
    for mode in [TypingMode::Fallback, TypingMode::Strict] {
        let conn = connect_with(mode);
        for sql in [
            "SELECT (ROW(1,2)).*",
            "SELECT 1 FROM t GROUP BY GROUPING SETS ((n),())",
            "SELECT XMLPARSE(DOCUMENT '<root/>')",
            "SELECT '<'::xml",
            "SELECT '<x/>'::pg_catalog.xml",
            "SELECT NULL::xml[]",
            "SELECT xml_is_well_formed('<x/>')",
            "SELECT 1 IS DOCUMENT",
            "CREATE TABLE xml_value(v xml)",
            "SELECT JSON_OBJECT('x' VALUE 1)",
            "SELECT 1 FROM t TABLESAMPLE SYSTEM(1)",
        ] {
            let error = conn.execute(sql).expect_err(sql);
            assert_eq!(error.sqlstate, "0A000", "{sql}: {error:?}");
        }
    }
}

#[test]
fn prepared_expression_types() {
    let conn = connect();
    for (sql, oid) in [
        ("SELECT $1 + 1", 23),
        ("SELECT NULL + 1", 23),
        ("SELECT NULL", 25),
        ("SELECT 1.25", 1700),
        ("SELECT ARRAY[1, 2]", 1007),
        ("SELECT CASE WHEN true THEN n ELSE 1::bigint END FROM t", 20),
        ("SELECT (SELECT n FROM t LIMIT 1) + 1", 23),
    ] {
        let stmt = conn
            .prepare(sql)
            .unwrap_or_else(|err| panic!("{sql}: {err}"));
        assert_eq!(
            stmt.parameter_types(),
            if sql.contains("$1") { &[23][..] } else { &[] },
            "{sql}"
        );
        let ty = stmt
            .get_column_type_info(0)
            .unwrap()
            .and_then(|info| info.dialect_type);
        assert_eq!(ty.map(|t| t.id.0), Some(oid), "{sql}");
    }
}

#[test]
fn create_table_as_preserves_analyzed_types_for_the_next_statement() {
    let conn = connect();
    conn.execute("CREATE TABLE projection AS SELECT 1 AS i, ARRAY[1,2] AS a, 'x' AS t")
        .unwrap();
    let mut stmt = conn
        .prepare("SELECT pg_typeof(i), pg_typeof(a), pg_typeof(t), a[2] FROM projection")
        .unwrap();
    let rows = stmt.run_collect_rows().unwrap();
    assert_eq!(
        rows[0].iter().map(|v| v.as_int()).collect::<Vec<_>>(),
        [Some(23), Some(1007), Some(25), Some(2)]
    );
}

#[test]
fn pg_typeof_reads_the_argument_type() {
    let conn = connect();
    conn.execute("INSERT INTO t VALUES (NULL)").unwrap();
    for (sql, oid) in [
        ("SELECT pg_typeof(NULL)", 705),
        ("SELECT pg_typeof('abc')", 705),
        ("SELECT pg_typeof(n) FROM t", 23),
        ("SELECT pg_typeof(NULL + 1)", 23),
        ("SELECT pg_typeof(1.25)", 1700),
        ("SELECT pg_catalog.pg_typeof(ARRAY[1,2])", 1007),
        ("SELECT pg_typeof(pg_typeof(true))", 2206),
        ("SELECT pg_typeof(count(*)) FROM t", 20),
        ("SELECT pg_typeof((SELECT 'a'))", 25),
    ] {
        let mut stmt = conn
            .prepare(sql)
            .unwrap_or_else(|err| panic!("{sql}: {err}"));
        assert_eq!(
            stmt.run_collect_rows().unwrap()[0][0].as_int(),
            Some(oid),
            "{sql}"
        );
    }
}

#[test]
fn pg_typeof_checks_and_evaluates_its_argument() {
    let conn = connect();
    for (sql, state) in [
        ("SELECT pg_typeof()", "42883"),
        ("SELECT pg_typeof(1, 2)", "42883"),
        ("SELECT pg_typeof($1)", "42P18"),
        ("SELECT pg_typeof(1 / 0)", "22012"),
    ] {
        assert_eq!(conn.execute(sql).expect_err(sql).sqlstate, state, "{sql}");
    }
}

#[test]
fn session_types_use_the_local_catalog() {
    let conn = connect();
    conn.execute("CREATE DOMAIN posint AS int").unwrap();
    conn.execute("CREATE TYPE mood AS ENUM ('happy')").unwrap();
    conn.execute("CREATE TABLE local_types(x posint, y mood, z mood[])")
        .unwrap();
    conn.execute("INSERT INTO local_types VALUES (NULL, NULL, '{happy}')")
        .unwrap();
    let mut stmt = conn
        .prepare("SELECT x, y, z, pg_typeof(x), pg_typeof(y), pg_typeof(z) FROM local_types")
        .unwrap();
    let rows = stmt.run_collect_rows().unwrap();
    for (index, name) in ["posint", "mood", "_mood"].iter().enumerate() {
        let mut lookup = conn
            .prepare(format!("SELECT oid FROM pg_type WHERE typname = '{name}'"))
            .unwrap();
        let oid = lookup.run_collect_rows().unwrap()[0][0].as_int().unwrap();
        assert_eq!(i64::from(stmt.result_type(index).unwrap().id.0), oid);
        assert_eq!(rows[0][index + 3].as_int(), Some(oid));
    }
}

#[test]
fn catalog_star_matches_named_columns() {
    let conn = connect();
    for table in [
        "pg_class",
        "pg_type",
        "pg_proc",
        "pg_attribute",
        "pg_namespace",
        "pg_constraint",
    ] {
        let stmt = conn
            .prepare(format!("SELECT * FROM pg_catalog.{table}"))
            .unwrap();
        assert_eq!(stmt.result_type(stmt.num_columns()), None, "{table}");
        for index in 0..stmt.num_columns() {
            let name = stmt.get_column_name(index);
            let by_name = conn
                .prepare(format!("SELECT \"{name}\" FROM pg_catalog.{table}"))
                .unwrap();
            assert_eq!(
                stmt.result_type(index).unwrap(),
                by_name.result_type(0).unwrap(),
                "{table}.{name}"
            );
        }
    }
}

#[test]
fn inferred_array_parameters_keep_their_dimensions() {
    let conn = connect();
    conn.execute("CREATE TABLE arrays(a int[])").unwrap();
    for (expression, expected) in [("coalesce($1, a)", 1007), ("$1 = a", 16)] {
        let stmt = conn
            .prepare(format!("SELECT {expression}, $1 FROM arrays"))
            .unwrap();
        assert_eq!(stmt.parameter_types(), &[1007]);
        assert_eq!(stmt.result_type(0).unwrap().id.0, expected);
        assert_eq!(stmt.result_type(1).unwrap().id.0, 1007);
    }
}

#[test]
fn a_numeric_operator_cannot_use_a_uuid_operand() {
    let conn = connect();
    let sql = "SELECT 1.5 * NULL::uuid";
    assert_eq!(conn.execute(sql).expect_err(sql).sqlstate, "42883");
}

#[test]
fn string_constants_use_the_target_input_during_prepare() {
    let conn = connect();
    let mut failures = Vec::new();
    for (literal, expected) in [
        ("'0x1p2'::float8", Ok(701)),
        ("'0x1p0'::float4", Ok(700)),
        ("'0x0a'::cidr", Ok(650)),
        ("'0x0a/8'::cidr", Ok(650)),
        (
            "' 00000000-0000-0000-0000-000000000000'::uuid",
            Err("22P02"),
        ),
        (
            "'00000000-0000-0000-0000-000000000000 '::uuid",
            Err("22P02"),
        ),
        ("' 0.1'::float8", Ok(701)),
        ("'1:2:3:4:5:6'::macaddr8", Err("22P02")),
        ("'aa-bb:cc-dd:ee-ff'::macaddr", Err("22P02")),
        ("'1e+2'::numeric", Ok(1700)),
        ("'[2:4]={1,2,3}'::int[]", Ok(1007)),
        (r"'\xZZ'::bytea", Err("22023")),
        (r#"'"\ud800"'::json"#, Ok(114)),
        (r#"'"\ud800"'::jsonb"#, Err("22P02")),
        (r#"'"\u0000"'::jsonb"#, Err("22P05")),
        ("'1e400'::json", Ok(114)),
        ("'32768'::int2", Err("22003")),
        ("'bad'::date", Err("22007")),
        ("'bad'::int", Err("22P02")),
        ("'bad'::bool", Err("22P02")),
        ("'{1,bad}'::int[]", Err("22P02")),
        ("'{1,2'::int[]", Err("22P02")),
        ("'can''t'::text", Ok(25)),
        ("'bad'::text::int", Ok(23)),
        ("NULL::uuid", Ok(2950)),
        ("$1::uuid", Ok(2950)),
    ] {
        for (expr, want) in [
            (literal.to_owned(), expected),
            (format!("pg_typeof({literal})"), expected.map(|_| 2206)),
        ] {
            let sql = format!("SELECT {expr}");
            let got = conn
                .prepare(&sql)
                .map(|s| s.result_type(0).unwrap().id.0)
                .map_err(|e| e.sqlstate);
            if got != want {
                failures.push(format!("{sql} expected {want:?}, got {got:?}"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn a_string_coerced_to_a_local_array_uses_array_input() {
    let conn = connect();
    conn.execute("CREATE TYPE mood AS ENUM ('sad')").unwrap();
    conn.execute("CREATE TABLE moods (ms mood[])").unwrap();
    for sql in ["SELECT 'sad'::mood[]", "SELECT ms || 'sad' FROM moods"] {
        let error = conn.prepare(sql).err().expect(sql);
        assert_eq!(error.sqlstate, "22P02", "{sql}");
    }
}

#[test]
fn local_enum_constants_use_the_declared_labels() {
    let conn = connect();
    conn.execute("CREATE TYPE mood AS ENUM ('sad')").unwrap();
    conn.prepare("SELECT 'sad'::mood").unwrap();
    for sql in [
        "SELECT 'SAD'::mood",
        "SELECT ARRAY['1','2']::mood[]",
        "SELECT '{sad,bad}'::mood[]",
    ] {
        let error = conn.prepare(sql).err().expect(sql);
        assert_eq!(error.sqlstate, "22P02", "{sql}");
    }
}
