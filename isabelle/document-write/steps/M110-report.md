# M110 report — FIDELITY_GAPS A9, part 3 (each copy of the line shows the writes it processed)

## Built

- `System`: ghost field `sys_line_copies`, every id in `system_initial`;
  `line_start_ok p ks ws res` (the copy processed nothing above `p`'s max
  seqno, resolves every document to the version `p` resolves and covers
  every write in `ks`) and `line_start_copies`. The takeover
  (`system_hand_over_primary`), the empty-store recovery
  (`system_recover_from_store`), the restart from the store
  (`system_restart_from_store`, with the gap-filled checkpoint) and the
  primary's crash set the field to the copies that agree with the new
  engine and its kept writes; peer recovery tracking
  (`sys_recovery_initiate_tracking`) inserts its target and the relocation
  handoff (`system_complete_relocation_handoff`) the source. No guard reads
  the field. Existing proofs follow.
- New theory `Line_Copies` (after `Failover`, imported by `Safety`):
  - `system_engines_ok` (`engine_parts_ok`, `store_parts_ok`): every
    engine's processed seqnos and version-map and Lucene seqnos are at most
    its max seqno, a version-map delete hides the Lucene document, and a
    store's checkpoint and Lucene seqnos are at most its max seqno
    (`system_reachable_engines_ok`).
  - `system_line_base_ok`: the line's restored versions are at most the
    primary's max seqno, they and the kept writes are below every accepted
    write, and the kept writes are history writes
    (`system_reachable_line_base_ok`).
  - `copy_version`, `engine_shows`, `latest_processed`, the per-copy
    invariant `line_copy_ok` and `system_line_copies_ok`, proved over every
    step (`system_reachable_line_copies_ok`).
  - Theorems `line_copy_covers_processed_writes`,
    `line_copy_covers_acked_writes`, `line_copy_covers_kept_writes`, and
    `promoted_copy_in_new_line` (a copy that takes over is a copy of the
    line it starts).
  - Replica plan lemmas: `replay_outcome_unprocessed` (an unprocessed op is
    stale only below the copy's version of the document, and is applied
    only by the append-only path or above that version),
    `replica_apply_step_processed_iff`, `replica_apply_step_keeps_store`,
    `replica_apply_step_applies`, `apply_receipt_version`,
    `apply_receipt_shows`; coverage lemmas `engine_shows_covers`,
    `engine_covers_write_mono`; `latest_processed_exists`.
- `Safety`: imports `Line_Copies`. `two_copy_state` also records that `r`
  is in the line set, that the used allocations are `{p, r}` and that only
  `r` has a recovery. `a9_msu_witness` gains conclusion (4) and
  `a4_failover_witness` conclusion (3); new `a9_line_copies_witness`.
- Docs: D62; FIDELITY_GAPS A9 "Since M110"; README §4; TRACEABILITY; status
  (Safety / failover).

## Against the plan (`M110.md`)

- Changes 1–3 done as planned. "The store recovery" of the plan is the
  empty-store recovery, the only one that makes a new primary engine.
- The base also states that the kept writes are history writes, so the
  kept-write theorem can speak of coverage over the history.
- The per-copy invariant has the planned four parts. The latest processed
  write on a document is shown through `engine_shows` (realtime get and
  Lucene) with the copy's max seqno bound; coverage of earlier writes
  follows (`engine_shows_covers`).
- Witnesses as planned, in two runs. `a9_msu_witness` (4): `r` is in the
  line set after applying the second write on `d` before the first.
  `a9_line_copies_witness` (1): `q` is in the line set after recovering
  from `p` once `p` accepted a write; (2): `q` is left out at `r`'s
  takeover because it processed that write and `r` did not, and `r` is in
  the new line.
- Added: `a4_failover_witness` (3), a reachable state where a copy of the
  line processed an acked write, and a later one where its takeover kept
  the write and the copy is in the new line, so the acked and kept
  theorems' premises are met too; `promoted_copy_in_new_line`; the three
  `two_copy_state` conjuncts.

## Build

`Elasticsearch_Document_Write`, 42 theories: 0 errors (warnings ignored).
`Line_Copies` and `Safety` were checked one by one; every theory that
depends on `System` is in `Safety`'s imports.
