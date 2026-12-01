# M18.1 report: a restore never fails for a missing object (JAVA-9)

Java: `steps/M18-1-java-notes.md`. Decision D149 in `doc/decisions.md`. Built on WIP branch `m18-1-wip`, merged to main.

## What was built
- `Restore_Snapshot_Contract`: `restore_local` has a second map `restore_reads` (the master's read records: no marker, no footprint) beside `restore_runs`
  (restores with a marker). `restore_start` (event None: data read at some generation, snapshot found in it by name) and `restore_read_snapshot_info`,
  `_global_metadata`, `_index_metadata` act on `restore_reads`; `restore_read_abandoned` ends a read record whose next read fails (no marker, no shard).
  `restore_start_shards` is the marker task: it moves a read record into `restore_runs` as `restore_marked_run` and sends `Restore_marker_sent (Restore_in_use S)`
  in the same step (RS 2612, 2640-2649), guarded by `restorable_data` of the data read.
- `Restore_Snapshot_Steps`/`_Guarantees`: `restore_guarantee_runs_same`, `restore_marked_run_protects_present`, `restore_start_shards_guarantee`,
  `restore_start_shards_adds_one_footprint`; the rely and the footprint are unchanged (the footprint covers `restore_runs` only).
- System layer: `restore_starts_safe` renamed `restore_task_checks` (same predicate, now the fixed task's check: A26; A13 is its `pending = generation` half).
  `restore_step_start`, `restore_step_runs`, `restore_step_inner` (`System_Restore_Links`, `System_Container_Links`) and the footprint proofs
  (`System_Listed_Blobs`, `restore_marked_run_reachable` in `System_Listed_Footprints`) were repaired; no other invariant changed (`restore_runs` still
  holds exactly the restores with a marker). `full_cluster_restart` also drops `restore_reads`.
- Theorems (`System_Restore_Safety`, lifted in `Repositories_Headline`): `restore_started_no_missing_object` (RS-G2 strengthened),
  `restore_shards_only_after_task_check` (no entry unless the check passed), `restore_task_check_restorable` (the component guard is implied by the check).

## The unfixed variant and the interleaving
Not a rule (not cheap). The interleaving, from the Java: the master reads the data of g with S in it; a delete of S then starts (no marker, so the delete
start passes), commits g+1, finishes and its tail removes S's blobs; the task's only re-check, `ensureSnapshotNotDeleted` (RS 2452, 2712), finds no entry,
creates the shards; each shard recovery reads `snap-S` (`BlobStoreRepository.java:3917, 4207`) and fails. Recorded in JAVA-9.

## Residuals
- A23/JAVA-17 (file-store overwrite window on `snap-S`/`meta-S`): `restore_read_fails` can hold for a marked restore as a failed read, not a missing object.
- The master's reads before the marker are unprotected and no theorem covers them; a restore with stale data waits as a read record (no liveness claimed).
- The theorem for the fixed variant leans on the component guard `restorable_data`; `restore_task_check_restorable` shows the check implies it.
- Suspiciously easy: the restore theorems are the old footprint theorems; the new content is the structure and that the check is the old guard.

## Java issues
JAVA-9 updated (authorised). No new candidate.

## Build
`isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`: `Finished Snapshots`.
