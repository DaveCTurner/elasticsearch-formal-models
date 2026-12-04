# M7.4 report: zombie masters, master sessions and the late landing of a reported-failed root write (done)

Status: both sub-deliverables are on the main branch, full build green (118 theories), no sorry, no locale hypotheses; one headline statement restated (`no_lost_updates`).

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
- (a) zombie root create vs the new master's resolution: cannot occur in the cut (a root write needs an entry or deletion in the cluster state, which blocks the new master, A16). The late landing of a write reported failed is NOT modelled (the failed outcome takes effect at its own step): continuation, sub-deliverable 2.
- (b) PROVED: `zombie_removal_removes_only_unprotected` (each step checks the protected set of its own state; the list comes from data differences, L3, K2, K3).
- (c) `zombie_blobs_immutable`, `blobs_never_overwritten`: the new master's creates take fresh uuids; a restart with the old uuid (A9, JAVA-8, Q6) is takeover, M11.
- (d) `deposed_step_cluster_state_frozen`: a claim that landed stays; nobody resolves until the entry is gone; takeover is M11.
No Java issue added; nothing to add to JAVA_ISSUES.md.

## What is assumed until M11
A16 (guard `takeover_free`), and that no operation of an older session is restarted. The cut is easy to prove because it adds no behaviour (`zombie_reachable_projects` is an induction over the projection); the interleavings with content are in the continuation.

## Sub-deliverable 2: the late landing (D105)
Design: the landing is a step of the ROOT component (a system-level ghost breaks the rely of every component). `root_local.root_inflight` (generation, data) of root writes reported failed; `root_late_landing` creates the blob if absent (`land_blob`); `root_inflight_ok` in `root_fault_clauses`; `inflight_blobs` in `root_protects` (closes interleaving (a): a removal between the failure and the landing); `rely_root_inflight_stay` in `root_rely`; A17 (README): late data, metadata and shard-generation blobs are not modelled (fresh names, leak only).
What the proof needed beyond the plan (fourth run):
- The first design left a hole: the adoption emptied `system_unresolved` while a failed write could still land; the next resolution would adopt data no clause covers. Now `root_resolve_adopt` keeps the set when the candidate is the safe generation (empties otherwise), so `link_unresolved_roots` allows the copy and the failed copy (`root_resolving_operation`) while the set is nonempty, and a root above the safe generation OR an in-flight write above it has adoptable data or awaiting data at a writing position. `frozen_step` and `new_member_cases` are now stated per member (the set only grows except at an adoption above safe).
- Clauses extended with the in-flight data: `live_indices` (`inflight_data_indices`; `live_indices_step`, `unresolved_data_indices_step`), `link_data_wellformed`, `link_generations_chosen`, `link_unresolved_sound` (with `awaiting_data_sound`, `resolving_new_blob`); new system lemmas `system_step_inflight` and `system_step_inflight_below` (System_Register_Indices), `system_step_root_cases` moved to System_Frame.
- Repaired in order: Register_Indices, Live_Indices, Dropping_Containers, Data_Wellformed, Chosen_Generations, Confinement, Unresolved_Roots/Steps (r3 family, frozen_step), Closure (rely), Listed_Steps/Footprints/Blobs (`root_step_new` needs `inflight_roots_below`), Sound_History, Snapshot_Safety, Headline, Zombies.
Fault pass: `index_blobs_write_once` (create-if-absent never overwrites), `generation_monotonic`, `repository_never_corrupted`, `delete_is_all_or_nothing` and the other headline theorems are re-proved unchanged. `no_lost_updates` fails literally: a late landing at a generation below the safe one (a stale root, absent because cleanup removed it) holds data without a later finalized snapshot. Restated: `snapshot_id in snapshots written` OR the written blob is an in-flight write at a generation not above the safe generation. Such a root is never the greatest above safe, so no resolution adopts it. No Java issue found (JAVA_ISSUES.md untouched): the interleaving is closed by the create-if-absent copy-forward plus keeping the failed write's references (a Java that removed them before the resolution would corrupt).
Built: `Root_Protocol_Contract/Footprint/Faults`, `System_Steps` (rule `root_resolve_adopt`, `inflight_data_indices`), `System_Unresolved_Roots`, the theories above. Docs: README A9/A16/A17, D105, invariants section 15, contracts (root-protocol, blob-container, cluster-state, delete-and-cleanup, master-takeover, status, fault-plan), digest.
Moves on: second instances of Root, Finalize and Delete (need takeover for the entries: M7.5 and M11); takeover (M11, replaces A16).
State at hand-back: main branch `2026/11/27/snapshots-model` checked out, green; the WIP branch is merged and deleted.
