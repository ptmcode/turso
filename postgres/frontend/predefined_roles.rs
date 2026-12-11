//! PostgreSQL's predefined roles, such as `pg_read_all_data` and
//! `pg_monitor`: the built-in rows of `pg_authid` other than the bootstrap
//! superuser and `pg_database_owner`, which tursopg has in other ways.
//!
//! A predefined role is not stored. It has the role id
//! [`RoleId::dialect_builtin`] of its negated PostgreSQL oid, so that a
//! membership, an owner or a policy can name it as it names a stored role,
//! and its oid is the same as in PostgreSQL.
//!
//! Only `pg_read_all_data` and `pg_write_all_data` give privileges in
//! tursopg, see [`gives_privileges`]. GRANT refuses to make a role a member
//! of any other predefined role, because a member would not get what the
//! role gives in PostgreSQL.

use turso_core::security::roles::RoleId;
use turso_pg_catalog::{PgAuthid, PG_AUTHID};

use crate::acl::Privileges;
use crate::catalog::{PG_DATABASE_OWNER_OID, SUPERUSER_OID};
use crate::roles::{Role, RoleCatalog};

/// `pg_read_all_data`: SELECT on every relation and USAGE on every schema.
pub(crate) const PG_READ_ALL_DATA: RoleId = RoleId::dialect_builtin(-6181);

/// `pg_write_all_data`: INSERT, UPDATE and DELETE on every relation and
/// USAGE on every schema.
pub(crate) const PG_WRITE_ALL_DATA: RoleId = RoleId::dialect_builtin(-6182);

/// The predefined roles, in the order of their oids. They cannot log in and
/// inherit the privileges of their roles, as in PostgreSQL.
pub(crate) fn predefined_roles() -> impl Iterator<Item = Role> {
    predefined_rows().map(|row| Role {
        id: id_of_oid(row.oid),
        name: row.rolname.to_string(),
        superuser: row.rolsuper,
        inherit: row.rolinherit,
        bypassrls: row.rolbypassrls,
    })
}

/// The predefined role with PostgreSQL oid `oid`.
pub(crate) fn predefined_role_by_oid(oid: i64) -> Option<RoleId> {
    predefined_rows()
        .find(|row| i64::from(row.oid) == oid)
        .map(|row| id_of_oid(row.oid))
}

/// The PostgreSQL oid of predefined role `id`, None when `id` is not the id
/// of a predefined role.
pub(crate) fn predefined_role_oid(id: RoleId) -> Option<i64> {
    let oid = id.get().checked_neg()?;
    predefined_role_by_oid(oid).map(|_| oid)
}

/// Whether a member of predefined role `id` gets in tursopg what a member
/// gets in PostgreSQL. The other predefined roles give access to server
/// functions and statistics that tursopg does not have, or to privileges
/// that it does not check, such as MAINTAIN.
pub(crate) fn gives_privileges(id: RoleId) -> bool {
    id == PG_READ_ALL_DATA || id == PG_WRITE_ALL_DATA
}

/// The privileges that `role` has on every relation through the predefined
/// roles whose privileges it has, as PostgreSQL's `pg_class_aclmask` gives
/// them: SELECT from `pg_read_all_data`, and INSERT, UPDATE and DELETE from
/// `pg_write_all_data`. They do not bypass row-level security.
pub(crate) fn privileges_on_all_relations(roles: &RoleCatalog, role: RoleId) -> Privileges {
    let mut privileges = Privileges::empty();
    if roles.has_privileges_of(role, PG_READ_ALL_DATA) {
        privileges |= Privileges::SELECT;
    }
    if roles.has_privileges_of(role, PG_WRITE_ALL_DATA) {
        privileges |= Privileges::INSERT | Privileges::UPDATE | Privileges::DELETE;
    }
    privileges
}

/// The privileges that `role` has on every schema through the predefined
/// roles whose privileges it has, as PostgreSQL's `pg_namespace_aclmask`
/// gives them: USAGE from `pg_read_all_data` or `pg_write_all_data`.
pub(crate) fn privileges_on_all_schemas(roles: &RoleCatalog, role: RoleId) -> Privileges {
    if roles.has_privileges_of(role, PG_READ_ALL_DATA)
        || roles.has_privileges_of(role, PG_WRITE_ALL_DATA)
    {
        Privileges::USAGE
    } else {
        Privileges::empty()
    }
}

fn predefined_rows() -> impl Iterator<Item = &'static PgAuthid> {
    PG_AUTHID.iter().filter(|row| {
        let oid = i64::from(row.oid);
        oid != SUPERUSER_OID && oid != PG_DATABASE_OWNER_OID
    })
}

fn id_of_oid(oid: u32) -> RoleId {
    RoleId::dialect_builtin(-i64::from(oid))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_role_constants_have_the_oids_of_their_names() {
        let name_of = |id| {
            predefined_roles()
                .find(|role| role.id == id)
                .map(|role| role.name)
        };

        assert_eq!(
            name_of(PG_READ_ALL_DATA).as_deref(),
            Some("pg_read_all_data")
        );
        assert_eq!(
            name_of(PG_WRITE_ALL_DATA).as_deref(),
            Some("pg_write_all_data")
        );
    }

    #[test]
    fn oids_and_ids_map_to_each_other() {
        assert_eq!(predefined_role_by_oid(6181), Some(PG_READ_ALL_DATA));
        assert_eq!(predefined_role_oid(PG_READ_ALL_DATA), Some(6181));
        assert_eq!(predefined_role_by_oid(SUPERUSER_OID), None);
        assert_eq!(predefined_role_by_oid(PG_DATABASE_OWNER_OID), None);
        assert_eq!(predefined_role_oid(RoleId::PUBLIC), None);
        assert_eq!(predefined_role_oid(RoleId::SUPERUSER), None);
    }
}
