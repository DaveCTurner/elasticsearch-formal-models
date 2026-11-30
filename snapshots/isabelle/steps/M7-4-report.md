# M7.4 report: zombie masters and master sessions (PLAN, then progress)

Branch while unfinished: `m7-4-wip` (main is `2026/11/27/snapshots-model`, green).

## The cut (the smallest sound one)
A master change at any time deposes the master. While deposed, the old master's operations still
take their blob-store steps (the `*_alone` rules of Shard, Root, Finalize, Delete, Removal, Restore),
but every cluster-state task fails with no effect (CS-G2): a step of a deposed tenure leaves
`system_sip`, `system_metadata` and `system_snapshot_statuses` unchanged and has no SIP participant.
Until M11 (takeover) the new master takes office (the tenure becomes `Master_in_office`) only when
the cluster state holds no entry, no deletion and no cleanup (A16, a guard); so no operation of an
older session is ever restarted. A blocked master is not a step, so every property is still about
executions that are a subset of the existing ones.

## Java reading (SnapshotsService, pinned reading of ~/src/elasticsearch)
- `applyClusterState` on a node that is no longer master calls `failAllListenersOnMasterFailOver`:
  the finalization and deletion LISTENERS fail; nothing is removed from the cluster state.
- `handleFinalizationFailure` with `NotMasterException` or `FailedToCommitClusterStateException`:
  the snapshot is NOT removed from the cluster state ('the next master will try ending this
  snapshot again'); the in-flight repository-data write is not forgotten (the node keeps its write
  slot `repositoriesRunningRepositoryDataWriteTasks` until the write finishes or fails).
- A new master ends the snapshots in the cluster state again (`processExternalChanges(newMaster..)`):
  that is takeover, M11 (MT-G*).

## Rules and theory (sub-deliverable 1: sessions and the deposed tenure)
New theory `System_Zombies` after `System_Headline`: record `zombie_world` (system and tenure),
rules `master_deposed`, `master_takes_office` (guard `takeover_free`, A16), `zombie_world_step`
(a step of the system, and if deposed then a zombie step); theorems `zombie_reachable_projects`
(every reachable world projects to a reachable system), `deposed_step_cluster_state_frozen`,
restatements of the headline theorems for worlds.

## Dangerous interleavings (a) to (d) under the cut
See the table at the end (filled as proved).

## What is assumed until M11
A16 (guard `takeover_free`), and that no operation of an older session is restarted.

## Sub-deliverable 2 (not started): late landing of a reported-failed write
A write the issuer reported failed lands later (the real zombie effect): needs an in-flight set,
a late-landing system rule, and a second instance of Root, Finalize and Delete so that the new
master's operations run beside the zombie's. This is as large as M7.1 and is the continuation.
