# M90 report — FIDELITY_GAPS A1 (T2 half; A1 stays OPEN)

## Built

- Write receipts `(id, kind, seqno, content)`: every accepted primary write adds
  `write_receipt_of req seqno` to `sys_accepted_writes`.
- `sys_mark_primary_applied` requires an accepted receipt and an op that is not
  yet primary-applied, and binds the receipt (`sys_op_write`).
  `sys_replication_reset` clears the binding.
- New step `sys_ack_write`: when `system_ack_ok`, the bound receipt joins
  `sys_acked_writes`.
- `sys_crash` resets the replication op and clears receipts, binding and acks.
- `sys_primary_write_locked` takes the rely `primary_append_only_fresh`: an
  add-document write has no map entry and no Lucene doc for its id (Java
  `assertDocDoesNotExist`, `InternalEngine.java:2234`, 2417-2435).
- `system_realtime_get` follows Java's realtime get on the primary engine: a
  delete in the version map gives not-found; otherwise the INTERNAL searcher
  after the unsafe-map refresh, i.e. `pes_lucene`
  (`InternalEngine.java:931-1083`, `getVersionForRead` 1189-1228).
  `system_realtime_visible` now uses it.
- Reachable invariant `system_write_receipts_ok`, proved by induction over
  every step: each accepted receipt has seqno ≤ the max seqno, and its realtime
  get equals its result or that of a later accepted write to the same id;
  acked ⊆ accepted; bound ⊆ accepted; primary-applied ⇒ bound.
- T2 in `Safety`: `acked_realtime_get_visible_on_reachable`, corollaries
  `acked_index_realtime_get_visible_on_reachable` and
  `ack_ok_realtime_get_visible_on_reachable`, non-vacuity
  `acked_write_reachable`. `system_acked_id_live` and every lemma built on it
  are removed.

Plan step 6 changed: the invariant is stated on the realtime get result rather
than on version-map entries.

## Also in this snapshot (M91 groundwork, no theorem uses it yet)

- `sys_refreshed_writes` ghost: set to the accepted writes by every step that
  runs an EXTERNAL refresh on `sys_listeners` (public refresh, forced refresh at
  the listener cap, IMMEDIATE post-write refresh, primary post-recovery);
  cleared by crash.
- `sys_recovery_post_recovery` enables the existing `sys_listeners` instead of
  replacing them with `rec_listeners` (which erased the searcher).
- New step `sys_primary_post_recovery`: `IndexShard.postRecovery`
  (`IndexShard.java:2182-2215`) refreshes, then the shard is read-allowed.

## Build

MCP: full session (ROOT, 39 theories) — 0 errors.
