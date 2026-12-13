// Translated from PostgreSQL 18.6, src/backend/parser/parse_coerce.c.
// See licenses/postgres-license.md.
use super::{can_coerce_type, catalog::*, Reason};
use crate::Coercion::Implicit;

/// select_common_type. Preserve a domain only if every input has that type.
pub fn common_oid(c: &dyn Catalog, inputs: &[i64]) -> Result<Option<i64>, Reason> {
    if inputs.is_empty() {
        return Ok(None);
    }
    Ok(select_common_type(c, inputs)?.ok())
}

/// On a category conflict, report the two types that failed to match.
pub(crate) fn select_common_type(
    c: &dyn Catalog,
    inputs: &[i64],
) -> Result<Result<i64, (i64, i64)>, Reason> {
    let first = inputs[0];
    if first != UNKNOWNOID && inputs.iter().all(|&t| t == first) {
        return Ok(Ok(first));
    }
    let mut result = UNKNOWNOID;
    for &oid in inputs {
        let next = get_base_type(c, oid)?;
        if next == UNKNOWNOID || next == result {
            continue;
        }
        if result != UNKNOWNOID {
            let (category, preferred) = get_type_category_preferred(c, result)?;
            if get_type_category_preferred(c, next)?.0 != category {
                return Ok(Err((result, next)));
            }
            if preferred
                || !can_coerce_type(c, &[result], &[next], Implicit)?
                || can_coerce_type(c, &[next], &[result], Implicit)?
            {
                continue;
            }
        }
        result = next;
    }
    Ok(Ok(if result == UNKNOWNOID { 25 } else { result }))
}
