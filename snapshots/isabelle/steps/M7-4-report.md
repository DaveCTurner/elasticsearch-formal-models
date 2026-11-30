# M7.4 report: zombie masters and master sessions (first sub-deliverable done; late landing in progress on m7-4-wip)

Status: sub-deliverable 1 is on the main branch, full build green (118 theories), no sorry, no locale hypotheses, no headline statement changed. Sub-deliverable 2: plan written, `land_blob` built (below); the rule is not built.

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

## Sub-deliverable 2 (not started; the continuation): late landing of a reported-failed write
A write the issuer reported failed lands later (the real zombie effect): needs an in-flight set,
a late-landing system rule, and a second instance of Root, Finalize and Delete so that the new
master's operations run beside the zombie's. This is as large as M7.1 and is the continuation.

## Built
`System_Zombies.thy` (ROOT, after `System_Headline`), `System_Headline` comment updated. Docs: README A16, D104, invariants section 14, contracts (cluster-state, root-protocol, delete-and-cleanup, master-takeover, status, fault-plan), digest.
Build: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`; last line `Finished Snapshots`.

## Sub-deliverable 2: the late landing (third run: built in the root component, WIP branch `m7-4-wip`, RED)
Design change against the second run's plan. The system-level ghost `system_inflight` and a system rule `late_landing` were tried first (committed and reverted): the late landing then violates the rely of every component (`rely_*_unwritten`, `rely_shard_confined`, `system_step_store`), and a metadata or shard-generation blob that lands late needs a system invariant that no live position names it. Only the late ROOT write is dangerous (interleaving (a)), and the root protocol owns its writes, so the landing is a step of the root component:
- `Root_Protocol_Contract`: `root_local` gains the ghost `root_inflight` (generation, data) of root writes reported failed (`root_write_index_blob_failed` adds the write; `root_resolve_copy` adds the copy when its write failed); new `inflight_blobs` (what the data of an in-flight write for a generation in (safe, pending] reaches), `inflight_roots_below`, `inflight_references_present`, `rely_root_inflight_stay` (a conjunct of `root_rely`), `inflight_blobs_pending/_cong/_cong_store`.
- `Root_Protocol_Footprint`: `root_protects` gains `inflight_blobs`, so the removal tails skip those blobs (the late root, once landed, is an unresolved root whose references must be present: DANGEROUS INTERLEAVING (a)); `root_protects_claim/_commit` need `inflight_roots_below`; `inflight_blobs_stable_after_rely`.
- `Root_Protocol_Faults`: `root_late_landing` (a disjunct of `root_fault_step` and `root_fault_alone_step`: create-if-absent of `index-g` with the data, the ghost `root_written_data` recorded when it creates the blob), the clause `root_inflight_ok` (in `root_fault_clauses` and `root_fault_guarantee`: every in-flight generation is above the empty one and not above the pending one; the pending generation is at most one above the safe one; references present for g above the safe generation; while a write is in progress (Ensure/Write/Commit) every in-flight generation is not above the safe one, so the write's own root cannot be pre-empted), `root_inflight_ok_preserved`, `root_late_landing_guarantee`, `root_protects_late_landing`, `data_at_landing`, `root_write_ok_landing`, `root_resolution_ok_landing`. `root_resolution_ok` lost its three clauses 'no root blob above X' (false once a write lands late: the copy to safe+1 is create-if-absent and finds the late root, so the resolution restarts); `rp_g7_latest_is_greatest` now says that only the pending generation can be above `latest`. The ghost `root_written_data` is now set only when the write creates the blob (a copy that finds a blob there, or fails with no effect, records nothing). `root_fault_alone_step_blob_data` has a third alternative (content is in-flight data); `root_fault_alone_step_no_data` says 'no data or a landing'.
- Why the late root is safe at the component level: the claim needs pending = safe, so pending <= safe + 1 always; the only unresolved generation is safe + 1; an in-flight write at that generation is either pre-empted by the copy (Already_exists, relist, the data adopted is a member: the old clauses), or lands after the adoption at a generation <= safe (present: no effect; below safe: a stale root, never the greatest, whose references nobody needs).
- System theories repaired so far: `System_Discharge` (`obligation_root_inflight_stay`), `System_Store_Typed`, `System_Root_Data_Link`. The build is RED. First failures: `System_Confinement` (line 273: a blob of `inflight_blobs` must have a live index) and `System_Register_Indices` (line 348: the content of a landed root may be in-flight data, whose indices must be registered). Both need ONE system invariant, to be added after `System_Snapshot_Status_Links` and preserved by every `system_step` rule (the rules do not change): `link_inflight`: every in-flight (g, data) with safe < g <= pending has its data among the awaiting data (`system_finalize`/`system_delete` position) or in `system_unresolved`; every in-flight data has registered indices (`system_minted_indices`); this lets all existing clauses about members and awaiting data apply. Then `System_Unresolved_Steps` (4 sites unfold `root_fault_alone_step_def`), `System_Sound_History` (line 405), `System_Listed_Footprints` (`root_protects_claim/_commit` need `inflight_roots_below` from `root_fault_clauses`), `System_Closure` (`root_inflight_ok` rides in `root_fault_clauses`), and every later theory in ROOT order; commit after each; full build between.
- Not modelled (stated abstraction, to document as A17): a late landing of a data, metadata, shard-generation blob. Each has a fresh name (A3) that no live position will write and no component reads unreferenced, so a late landing only leaks.
- Second instances of Root, Finalize, Delete: NOT built (they need M11 for the entries; A16 stays).
- Java: no issue found. Observation to confirm in the fault pass: the interleaving (a) is closed by the create-if-absent copy-forward plus the protection of the in-flight data's references (`inflight_blobs`); without the latter a removal between the failure and the late landing could leave an unresolved root with missing references (a Java fix would be to keep the failed write's data referenced until the resolution).

State at hand-back: branch `m7-4-wip` checked out (RED); main branch unchanged (green, 118 theories, has `land_blob` in `Blob_Container`, which the root landing uses).
