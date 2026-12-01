# M18.1 report (plan; the results are added as the step proceeds)

Java: `steps/M18-1-java-notes.md`. Branch for the system-layer change: `m18-1-wip`.

## Structure choice
The restore component gets a second map beside `restore_runs`: `restore_reads`, the restores whose master is still reading (no marker, no shard).
- `restore_start` (event None): the master read the data of some generation (`getRepositoryData`, `view_reads`), found the snapshot in it and the requested
  indices; a record with master position `Read_snapshot_info` is put in `restore_reads`. The `restorable_data` guard of today's start is gone.
- `restore_read_snapshot_info`, `_global_metadata`, `_index_metadata` act on `restore_reads`; a read of the next blob that fails
  (`restore_read_fails`) drops the read record (the restore fails before any shard exists).
- `restore_start_shards` becomes the marker task: it moves a read record whose master is done into `restore_runs` (master `Restoring_shards`, every
  shard at `Load_shard_snapshot`) and sends `Restore_marker_sent (Restore_in_use S)` in the same step (marker and shards are one cluster-state update:
  `RestoreService.java:2612, 2640-2649`).
- `restore_runs` therefore holds exactly the restores whose marker is set; every invariant that quantifies over it (`link_restore_rows`, `link_restores`,
  `link_old_data`, `link_restore_snapshot_in_data`, the footprint `restore_protects`) keeps its meaning and its proofs; the footprint of a read record is
  empty (the master's reads are not protected: that is JAVA-9).
- System layer: the rule `restore_marker` pairs the marker task with SIP's `Receive_restore_marker` and carries the task's check
  (`restore_task_checks`: the data of the record is the data at the register's generation, `pending = generation`, the snapshot is in it; SIP's
  `start_restore` already refuses a snapshot of a delete entry: `ensureSnapshotNotDeleted`). It replaces `restore_starts_safe`: the check is the same
  predicate, now made at the marker on data read earlier, so A13 becomes the check (A26 = the Java makes it).

## Two variants
FIXED: the rule above (theorem: a restore with a marker never fails for a missing object, and no shard exists unless the check passed).
UNFIXED: the task trusts the data (no check); the failing interleaving is in the Java notes and JAVA-9; not modelled as a rule.

## Staging
Component theories first (Restore_Snapshot_*), then the system theories that unfold `restore_start`/`restore_step_start` (System_Restore_Rows,
System_Restore_Links, System_Container_Links, System_Listed_*, System_Steps `restore_marker`). Commit after each repaired theory on the WIP branch.
