# M1-R report

## What changed (each its own commit)

- Split `Integrity_Invariants` (2888 lines) into a chain: `Integrity_Invariants` (clauses, helpers, 419),
  `Integrity_Snapshot_Shard` (603), `Integrity_Data_Node_Writes` (696), `Integrity_Finalize` (486),
  `Integrity_Write_Index_Gen` (633), `Integrity_Step` (61). Commit eaae8ba.
- Split `Restore_Invariants` (1203) into `Restore_Invariants` (640), `Restore_Finalized_Snapshots` (526) and
  `Restore_Step`. Commit eed5e03.
- Split `Generation_Invariants` (1061) into clauses and helpers (266) and `Generation_Preservation` (763). b1f0e16.
- Duplication: the 18-way case analyses of `system_step_preserves_generation_invariant` and
  `system_step_preserves_integrity_invariant` are one `blast` call (0001705); `restore_step_records_only_aux` is one
  call instead of seven cases (bea444a). The per-rule lemmas already share `generation_invariant_frame`,
  `protocol_move_integrity`, `master_write_integrity`, `data_node_write_integrity` and the `*_cong` lemmas, so no
  further extraction was worth its cost.
- Naming: blob store variables are `repository_store` and `repository_store'` in all theories (7f3dfdd, 65a3db6).
  The record selectors are not renamed (see proposals). The convention is stated in the overview of
  `Blob_Store_Repository.thy`.
- Documentation (2763413): overviews for `Blob_Store_Repository`, `Cluster_State`, `Repository_Data`,
  `Restore_Invariants`; comments saying "not yet" or "will be added" now say what is not modelled (deletes, faults,
  `write_blob_atomic`). No milestone references remain.
- Dead code (2a10a84): removed `snapshot_blobs_reachable` and `stored_data_blobs_present_extends`. The other unused
  lemmas are interface or sanity lemmas of `Blob_Container` and `Repository_Data` and were kept.
- `TRACEABILITY.md` created (d782515). CONVENTIONS.md layout list and `README.md` intro updated.

## Sizes and times (one thread, `-o timeout=60`)

Largest theory before: Integrity 2888, Restore 1203, Generation 1061, Blob_Store_Repository 841, Repository_Data 812.
After: Blob_Store_Repository 858 (comments added), Repository_Data 813, Generation_Preservation 763, none else above 700.
Slowest theories before: Restore_Invariants 5.0 s, Integrity_Invariants 4.2 s, Generation_Invariants 3.3 s.
After: Generation_Preservation 3.2 s, Restore_Invariants 2.8 s, Restore_Finalized_Snapshots 2.2 s,
Blob_Store_Repository 2.1 s, Repository_Data 2.0 s; no integrity theory above 1.4 s. Total about 20 s as before.
No proof was slow enough to rewrite, and no command comes near the 5 s limit.

## Evidence that meaning is unchanged

- A script compared every `lemma`, `theorem`, `definition`, `primrec` and `lemmas` statement (name and text up to the
  proof) at ec9c266 and at HEAD, treating `blob_store` and `repository_store` as one name: 300 before, 298 after,
  the two removed are the unused lemmas, and no statement differs.
- `Safety.thy` differs only in a comment. `System_Invariant.thy` differs only in its `imports`. `intact`,
  `restorable`, `restorable_data`, `system_step`, `initial_state` and `system_invariant` are text-identical up to the
  variable rename.
- Smoke test (scratch session, not committed): an explicit 16-step run (start, shard snapshot with no data files,
  report, finalize through `set_safe_generation`) was proved reachable with `snap` in `finalized`, so every rule of the
  snapshot path still fires.

## Proposals not made

- Rename the record selectors (`blob_store`, `generation`, `repository_metadata`, `snapshots`, `shard_generations`) to
  `repository_blobs`, `safe_generation`, and so on. It touches every theory and the statements in `Safety.thy`, and
  the clash now costs only the naming rule above. Do it in a single mechanical commit if M2 grows the state.
- `Blob_Store_Repository` (858) and `Repository_Data` (813) are at the size limit. The first holds the in-flight
  records (lines 1-340) and the rules; the records could move out, but the Java component is one class.

## Discrepancies with the plan, not resolved

- README.md section 4 sketches `repository_never_corrupted` over `readable_generations` as safe plus pending; the model
  has only the safe generation (`Safety.thy`). `finalized` is a set of snapshots, `delete_started` is always empty.
- DESIGN.md section 7 gives a different order of shard writes from the Java and the model (M0 notes).
- `restorable` does not require the shard generation blob (README section 3 already says so).

## For M2

- `Integrity_Snapshot_Shard` holds the helpers (`master_blob`, `*_absent_names`, `finalize_integrity_extends`) that
  every later write lemma uses; dedup and several snapshots will extend them. Add new rules' preservation lemmas to the
  theory of their rule group, and add one theory per group when it passes about 700 lines.
- `Restore_Finalized_Snapshots` is where `no_lost_updates` (every generation containing a finalized snapshot) belongs.
- `Blob_Store_Repository` and `Repository_Data` will pass 800 lines with dedup and shard generation chains.

## Build

`cd snapshots/isabelle && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .`
Final line: `Finished Snapshots (0:00:20 elapsed time, 0:00:20 cpu time, factor 1.00)`. No `sorry` in any theory.
