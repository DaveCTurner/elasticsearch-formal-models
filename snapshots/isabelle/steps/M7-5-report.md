# M7.5 report: ambiguous cluster-state tasks and the retried create

Outcome: a small step. No theory changed; the tree is as M7.4 left it (green, 118 theories). Docs and D106 only.

## Why nothing more is needed
- Java (`SnapshotsService.handleFinalizationFailure`, line 2651; `UpdateNodeIdsForRemovalTask.onFailure`, line 1397): a task failing with `NotMasterException` or `FailedToCommitClusterStateException` fails the submitter's listeners, ends the repository-data write task and leaves the entry for the next master. The submitter on the failure path does strictly less than on success (no post-commit cleanup, no response).
- The model's components may continue with the success path and may stop at any point (safety only), so the failure path is contained. An ambiguous task is therefore the task's own step (`root_publish_finalize`, `root_publish_delete`, `delete_report`, `shard_result`, the create) followed by `master_deposed`: CS-G3 modelled with no new rule. The cluster state is then frozen (`deposed_step_cluster_state_frozen`) and A16 blocks the new master while an entry, deletion or cleanup exists.
- New thing checked: after an applied finalize the entry is gone, so `takeover_free` can hold beside the old finalizer's cleanup tail; its removals check the protected set of their own state (`zombie_removal_removes_only_unprotected`, M7.4), so nothing protected is removed.

## The retried create (JAVA-8, assumed fixed)
The retry is a second `Create_snapshot` step. The guards decide every interleaving: the SIP name check (an entry of the same name exists), `create_name_ok` (the name in the safe data or in `system_unresolved`, A14), and `event_snapshots event inter system_created sys = {}` (fresh id, A3). After the first snapshot is deleted the retry is a new snapshot with a new id and so new blob names.
Trace the fix prevents: the client retries a create with the request's uuid after the first snapshot finished (or its entry was deleted); the second snapshot reuses the uuid, so its `snap-<uuid>.dat`, `meta-<uuid>.dat` and shard-level `snap-<uuid>.dat` blobs collide with or overwrite the first's, and the data names one uuid twice. A3's guard is exactly the fix; the unfixed behaviour is not built.

## Fault pass
Every headline and use-case theorem holds unchanged: worlds project to system executions (`zombie_reachable_projects`) and a retried create is a system execution. No restatement.

## For M11
The new master's resolution of an old session's entry (applied or not), replacing A16; idempotent shard reports retried to the new master; takeover with `root_inflight`. See `doc/contracts/master-takeover.md`.

No Java issue found; `JAVA_ISSUES.md` untouched. Docs: D106, cluster-state.md, snapshots-in-progress.md, master-takeover.md, status.md, fault-plan.md, invariants.md, system-digest.md.
