// PostgreSQL 18.6 parse_func.c and parse_oper.c. See licenses/postgres-license.md.
use super::*;

impl Typer<'_> {
    fn signature(&self, actual: &[i64], declared: &[i64], result: i64) -> Result<(Vec<i64>, i64)> {
        let sig = resolve::generic::signature(self.catalog, actual, declared, Some(result))?
            .ok_or_else(|| reject("42804", "polymorphic arguments"))?;
        if declared.contains(&INTERNALOID) || result == INTERNALOID {
            return Err(reject("0A000", "internal type"));
        }
        Ok(sig)
    }
    fn arguments(&self, args: Vec<TypedExpr>, targets: &[i64]) -> Result<Vec<TypedExpr>> {
        assert_eq!(args.len(), targets.len());
        args.into_iter()
            .zip(targets)
            .map(|(arg, &oid)| self.convert(arg, ty(oid), Coercion::Implicit))
            .collect()
    }
    pub(super) fn lookup<'a>(&self, names: &'a [String]) -> Result<(&'a str, Vec<i64>)> {
        let (name, qualifiers) = names.split_last().expect("nonempty name");
        let path = match qualifiers {
            [] => self.catalog.search_path().to_vec(),
            [schema] => vec![self.namespace(schema)?],
            [database, schema] => {
                if self.catalog.database() != Some(database) {
                    return Err(reject("0A000", "cross-database reference"));
                }
                vec![self.namespace(schema)?]
            }
            _ => return Err(reject("42601", "improper qualified name")),
        };
        Ok((name, path))
    }
    pub(super) fn namespace(&self, name: &str) -> Result<i64> {
        self.catalog
            .namespace(name)
            .ok_or_else(|| reject("3F000", format!("schema \"{name}\" does not exist")))
    }
}
