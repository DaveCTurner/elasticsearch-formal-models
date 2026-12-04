# M6.6 report: the headline theorems at the system layer, and the monolith retired

Done. New theories: `System_Generation_Safety` (6 theorems), `System_Headline` (the README section 4 theorems, assumptions in prose at its top). The monolith is deleted (D78).

## Correspondence: the 17 theorems of the monolith's `Safety.thy`
| Monolith theorem | System-layer theorem | Class |
| --- | --- | --- |
| `repository_never_corrupted` | `System_Create_Safety.repository_never_corrupted` (safe generation, which is the readable one) | same |
| `repository_never_marked_corrupted` | `System_Generation_Safety.generations_ordered` (1) | new |
| `index_blobs_write_once` | `System_Create_Safety.index_blobs_write_once` | same |
| `blobs_never_overwritten` | `System_Create_Safety.blobs_never_overwritten` | same |
| `pending_generation_at_least_generation` | `System_Generation_Safety.generations_ordered` (2) | new |
| `created_snapshot_restorable` | `System_Snapshot_Safety.created_snapshot_restorable` | stronger (no `delete_started` premise) |
| `restore_reads_succeed` | `System_Restore_Safety.restore_reads_present_blobs` (per run) | same |
| `no_lost_updates` | `System_Snapshot_Safety.no_lost_updates` (per write) and `finalized_stays` | reformulated |
| `generation_monotonic` | `System_Create_Safety.generation_monotonic` (no `reset_step`) | same |
| `generation_read_never_decreases` | `System_Generation_Safety.safe_generation_never_decreases` (over a run) | new |
| `written_data_internally_consistent` | `link_data_wellformed`, `created_snapshot_restorable` | superseded (D78) |
| `shard_generation_blobs_sound` | `link_shard_chain`, `link_success_blobs`, `link_held_ok` | superseded |
| `shard_statuses_name_sound_generations` | `link_snapshot_statuses_exact`, `chain_covered` | superseded |
| `shard_records_name_sound_generations` | `link_shard_chain`, `link_history_sound` | superseded |
| `finalized_snapshot_shards_immutable` | `System_Generation_Safety.finalized_snapshot_shards_immutable` (one step, no delete started) | new |
| `finalized_snapshot_blobs_present` | `System_Generation_Safety.finalized_snapshot_blobs_present` (the `restore_read_blob` conjunct: `removal_keeps_safe_data_blobs`) | new |
| `finalized_snapshot_blobs_never_change` | `System_Generation_Safety.finalized_snapshot_blobs_never_change` (one step; `blobs_immutable` for every blob) | new |

The four superseded rows are steps of the monolith's restorability argument (the last three are shard-history invariants that the system layer carries as live-set clauses); `repository_data_consistent` (every shard generation recorded by a snapshot) is not restated in full: the delete-compatible part is `data_wellformed` (open point, D78).
The two run-forms (`generation_read_never_decreases`, `blobs_never_change`) were over a run in the monolith, which had no deletes; here the blob statement is per step (a delete later removes blobs of a deleted snapshot), and the shards statement needs `¬ delete_started`.

## Import-graph check (script over the `imports` clauses)
No theory outside the 39 monolith theories imports one (directly, so transitively). The monolith imported three non-monolith theories beyond the data layer: `Cluster_State`, `Repository_Data_Cleanup`, `Transition_System`. Theories that stay (110 before the two new ones): `Identifiers`, `Transition_System`, `Rely_Guarantee`, `Contract_Events`, `Blob_Container`, `Repository_Data`, `Repository_Data_Cleanup`, `_References`, `_Remove`, `_Remove_History`, `_Footprints`, `Repository_Ghosts`, `Cluster_State`, `Shard_Snapshot_Status`, `Boundary_Events`, the component families (`Shard_Snapshotter_*`, `Root_Protocol_*`, `Finalizer_*`, `Delete_Snapshots_*`, `Removal_Tails_*`, `Restore_Snapshot_*`, `Snapshots_In_Progress*`) and the 59 `System_*` theories. Nothing had to be moved. Deleted: `Blob_Store_Repository*` (5), `Snapshot_Shards_Service`, `Snapshots_Service`, `Restore_Service`, `System`, `Generation_*` (3), `Integrity_*` (8), `Protection_*` (6), `Restore_*` of the monolith (8), `Repository_Data_Consistency`, `Shard_Generation_*` (5), `Snapshot_Immutability`, `System_Invariant`, `Safety`.
`grep -n Blob_Store_Repository *.thy ROOT` finds nothing.

## Lines
`wc -l *.thy` total: 65698 before the deletion (65368 at the start of the step plus the two new theories), 50454 after (the 39 theories were 15244 lines).

## Assumptions of the headline theorems (prose at the top of `System_Headline.thy`; `doc/invariants.md` section 9)
The model's steps only (no ambiguous writes, zombies, shard or node failure, takeover: M7 to M11); A1 to A11 as encoded (A3 and A11 as freshness and the guards `create_indices_ok`, `create_name_ok`; A9 atomic overwrites and reads; A10 the safe generation is the only readable one); A12 is a theorem since D73. Java changes JAVA-6, 8, 9 (`restore_starts_safe`), 10, 12; JAVA-11 a takeover obligation. Guards that restrict executions: the delete's `targets ⊆ snapshots old`, `restore_starts_safe`, `create_indices_ok`, `create_name_ok`; the finalize and delete start guards on intact and sound data are proved implied (D74, D75).
Not headline here: `failed_shard_not_claimed` (M9), `remote_observed_snapshot_restorable` (M8).

## Documents changed
README (section 4 rewritten with the table, section 'What the theorems assume', milestone line), DESIGN (monolith sections marked historical, M6.6 done), CONVENTIONS section 2 (monolith entries removed, new theories added, the invariants bullet), TRACEABILITY (monolith tables retired, note naming tag `m3`), `doc/contracts/status.md`, `doc/system-digest.md`, `steps/README.md`, `doc/decisions.md` D78. CLAUDE.md had no monolith instruction. The step reports and briefs of earlier steps are history and still name monolith theories.

## Build
`isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .` finishes `Finished Snapshots (0:00:38 elapsed time, ...)` after the deletion, no sorry, no locale hypotheses.
No Java issue was found; no statement failed.
