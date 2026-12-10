# M109 report — FIDELITY_GAPS A9, part 2 (replica requests carry the primary's max seqno of updates; Java's MSU invariants)

## Built

- `Replication_Operation`: field `rop_msu`; `replication_operation_initial`
  has `no_ops_performed`; new `sampled_replication_operation` and its simp
  lemmas; `mark_primary_applied_fields` and the copy-step lemmas keep
  `rop_msu`.
- `Replica_Apply`: `compare_op_to_lucene_doc_on_seq_no` reads the version
  map, else the Lucene document's doc values; the planning functions take the
  Lucene store; new `replica_advance_msu` and its simp lemmas.
- `Primary_Write`: the primary advances its MSU by Java's rule
  (`primary_advances_msu`: a delete, or an index that is not an append-only
  create and whose document is live), with `version_is_live` and
  `apply_primary_accept_msu`.
- `System`: `sys_mark_primary_applied` starts from
  `sampled_replication_operation (pes_msu (sys_primary st))`;
  `sys_replica_write` applies the op to `replica_advance_msu (rop_msu rop)
  (sys_replicas st aid)`; `primary_append_only_fresh` also needs the id to
  have no doc values. Proofs follow.
- New theory `Failover` (after `Restart_Durability`, imported by `Safety`):
  - `system_seq_no_bounds_ok`: every engine's and store's maximum seqno is
    at least -1 and every accepted write's seqno is at least 0.
  - `accepted_writes_finite`, `last_accepted_write_exists`,
    `current_version_live_before` (the primary's current version of an id is
    live exactly when the line's history says so).
  - `earlier_writes`, `latest_earlier_write`, `live_before`,
    `advances_msu`, `system_rop_msus`, and the invariant `system_msu_ok`
    (I1 and I2 for the primary's MSU and for each sampled MSU, and each copy
    that applied a write holds at least its sampled MSU), proved over every
    step (`system_reachable_msu_ok`).
  - Theorems `replicated_write_msu_covers_earlier_writes` (I1),
    `replicated_write_msu_below_seq_no` (I2),
    `replica_append_only_has_no_gap`,
    `replica_no_append_only_after_later_write`.
  - `replica_takes_append_only` and `replica_takes_append_only_iff`;
    `compare_op_to_lucene_doc_on_seq_no_replay`,
    `replay_outcome_non_primary_plan` (the replica plan and the restart
    replay compare an op the same way).
- `Safety`: witnesses follow the sampled operation and the advanced copy
  engine; new `a9_msu_witness`.
- Docs: D61; JAVA-1 (javadoc); FIDELITY_GAPS A9 "Since M109", B3, B5;
  README §4; TRACEABILITY; status (Safety / failover).

## Against the plan (`M109.md`)

- Changes 1–3 and 5 done as planned.
- The primary-side bound differs. The plan proved "MSU is at least the seqno
  of every accepted delete and of every write that follows an earlier write
  to its id", which is true only of the old rule, under which every
  explicit-id index advanced the MSU. Java advances it only for a delete or
  an update of a live document (`InternalEngine.java:1388-1391`), so an
  index after a delete leaves it alone. The model now uses Java's rule
  (D61), and the invariant is the Engine javadoc's I1 and I2
  (`Engine.java:2670-2703`) instead.
- The plan's theorem became two: a copy that appends a write has applied
  every earlier write on its id and the document was not live before it
  (`replica_append_only_has_no_gap`), and a copy that has applied a later
  write on the id does not append the earlier one
  (`replica_no_append_only_after_later_write`). Both follow the javadoc's
  argument.
- "The primary resolves a version for every id it has accepted a write to"
  is derived from `system_occ_history_ok` and the new finiteness lemma, not
  stated as its own invariant.
- Added: the per-copy conjunct of `system_msu_ok`, the replay lemmas and
  `a9_msu_witness`.

## Build

`Elasticsearch_Document_Write`, 41 theories: 0 errors (warnings ignored).
