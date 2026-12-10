# M106-C report

Contract: the primary's after-write action belongs to one write, and A7 is
closed (`doc/contracts/status.md`: System, primary after-write; Safety /
primary durability). The primary keeps one action per write
(`sys_primary_after_writes`), started once after the write is accepted and
its replication operation exists, before its ack, with a permit held, at a
location holding the write's own operation in the primary's translog, with
the durability read then; the ack reads the write's own action, and with
none needs ASYNC (O23 for the refresh policy). Its sync syncs the primary's
translog up to that location; sync and refresh failures fail the action,
whose write is then never acked (`failed_primary_after_write_not_acked`,
`failed_primary_after_write_stays_failed`). Engine changes drop the
actions. On reachable states every translog is bounded
(`system_translogs_bounded`) and every action's location holds its write's
operation, synced once a REQUEST sync finished
(`system_primary_after_writes_ok`). So an acked write whose action was
built under REQUEST is synced at its own location
(`reachable_acked_request_primary_synced`), is in the acting primary's
durable store (`acked_request_write_durable_on_primary`), survives the
primary's crash (`acked_request_write_survives_primary_crash`), and is kept
by a restart from the primary's own-line store after any time down
(`acked_request_write_kept_by_primary_restart`). A7 is CLOSED (D58; O24 for
a second look); the refresh side is A8's (O23), the write's permit A10's
(O7), the engine failure after an fsync failure B19's. Next: A8.
