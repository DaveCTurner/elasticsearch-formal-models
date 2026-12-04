# M2.6 report

## What was built
- `Repository_Data_Consistency`: `repository_data_consistent` (shards of snapshots have shard generations, every shard generation is recorded by a snapshot, index metadata entries match, no entry for an unrecorded snapshot or index), `add_snapshot_consistent` (by construction, given a new snapshot id and the finalize's metadata map), clauses `written_data_consistent` (data of every written generation) and `operation_data_consistent` (the finalize's metadata map, then the protocol's data), `data_consistency_invariant`, one lemma per rule, `system_step_preserves_data_consistency`. Snapshot ids are unique because `snapshots` is a set; snapshot names (`SnapshotNameAlreadyInUseException`) are not modelled, so two ids with one name are not excluded (TRACEABILITY, `start_snapshot` row).
- Sound shard generation blobs, five theories: `Shard_Generation_Invariants` (definitions `shard_snapshots_listed` (lower bound, an inclusion), `shard_generation_sound`, `data_shard_generations_sound`, `reported_shard_sound`; data-level `add_snapshot_generations_sound`; six clauses joined as `shard_generation_invariant`; `base_invariant`), `Shard_Generation_Steps` (what every step does to the blobs: `system_step_blob_effect`), `Shard_Generation_Frames`, `Shard_Generation_Master`, `Shard_Generation_Preservation` (one lemma per rule, `system_step_preserves_shard_generation_invariant`).
- `Snapshot_Immutability`: clause `finalized_snapshots_immutable` (same shards and references in every written generation from the finalization generation), `snapshot_unchanged`, `snapshot_blobs_present`, `finalized_snapshot_restorable_data`, one lemma per rule.
- `Safety`: `written_data_internally_consistent`, `safe_data_internally_consistent`, `shard_generation_blobs_sound`, `safe_generation_shard_generations_sound`, `shard_statuses_name_sound_generations`, `shard_records_name_sound_generations`, `finalized_snapshot_shards_immutable`, `finalized_snapshot_blobs_present`, `finalized_snapshot_blobs_never_change`. `system_invariant` gained the three families. The seven earlier theorems are untouched and re-proved.

## Decisions
- The model's shard generation blob lists data files, not snapshots, so the lower bound is on the data files of each recorded shard snapshot (`files ⊆ listed`). The Java's snapshot list in `BlobStoreIndexShardSnapshots` is not modelled.
- Soundness is stated for generation blobs that are in the store, not for every reference: the cleanup removes the blobs of old generations, so a written old generation may reference an absent blob. For the safe generation (intact) the proviso goes away (corollary). A blob the data does not reference is not covered.
- In-flight statements are measured against `safe_data` (the data of the safe generation). A shard status or record carries the lower bound for the blob it names; the danger bound for a blob being written stays the existing "present or outstanding" clause.
- Immutability of content is over a run (`rtranclp`), because the set of blobs must be fixed in the first state; the one-step argument is inside the induction. What is shown about A9 names: no step rewrites them, contents are abstract, bytes are left to A9 (comment at the theorem). Clone requirements are in that comment.

## Equality
No clause, rule or proof of this step needed equality between the files a shard generation blob lists and those of the data's snapshots. Grep of all theories for `Shard_generation_content`: the only exact values are the contents the rule `write_shard_generation_blob` writes (`history ∪ reused ∪ new_files`), which is not compared with the data. Nothing needed fixing.

## Nitpick/Quickcheck record (order actually worked)
Per family: definitions written; Nitpick on the data-level lemma, then proof; clauses defined and committed; Nitpick on the one-step goals; then proofs. Clause statements did not change during the proofs.
1. Consistency: `add_snapshot_consistent` (cards 1-3): no counterexample with `max_potential = 0`, only spurious potential ones (nat approximation) otherwise. The control without `snapshot ∉ snapshots` gave a potential counterexample. Quickcheck narrowing not available (no GHC), so its "no counterexample" is empty. The 19 one-step goals: all "outside Nitpick's supported fragment", so no evidence.
2. Shard generations: `shard_snapshots_listed_new` (control without consistency found a real counterexample), `add_snapshot_generations_sound` (potential counterexample for the control without the danger hypothesis; none for the control without the lower bound, so Nitpick does not exercise it). 9 one-step goals (start_snapshot, start_snapshot_shard, read, write generation blob, write shard snap blob, report, start_write_index_gen, write_index_blob, set_safe_generation): all outside the fragment.
3. Immutability: `keeps_snapshots_unchanged` no counterexample, `snapshot_blobs_present` outside the fragment, 19 one-step goals outside the fragment or no counterexample.
Nitpick therefore gave little beyond the data-level lemmas.

## Open questions, Java
None for the Java; no `JAVA_ISSUES.md` entry. `Shard_Generation_Master` is 709 lines, `Shard_Generation_Preservation` 728.

## For the review step and later
- Look at: new theories import `Snapshots.X` qualified (the unqualified form is used elsewhere); `status_clauses_frame` picks the key `undefined`; `reported_statuses_sound` and `shard_record_listed` are the in-flight clauses a delete step must extend (a delete rewriting the blob makes the superset strict).
- A delete must restrict `finalized_snapshots_immutable` and `finalized_snapshot_blobs_never_change` to snapshots whose delete has not started. The proof of `set_safe_generation` uses one snapshot in progress (`in_progress_unique`) and no shard records during a finalize.
- Reusable: `base_invariant`, `safe_data`, `system_step_blob_effect`, `shard_record_listed_transfer`, `reported_status_transfer`.

## Build
`cd snapshots/isabelle && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .`
Final line: `Finished Snapshots (0:00:51 elapsed time, 0:00:52 cpu time, factor 1.01)`. No `sorry`. No smoke test (no rule changed).
