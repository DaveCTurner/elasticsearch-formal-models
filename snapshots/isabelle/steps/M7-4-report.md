# M7.4 report: zombie masters and master sessions (FIRST SUB-DELIVERABLE DONE, continuation open)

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

## Sub-deliverable 2: plan for the late landing (second run; plan and the BC semantics only)
Java reading: a cloud client (S3 `S3BlobContainer`, multipart abort is best effort and its failure is only logged) that times out or fails a call does not stop the request already sent; the store may execute it later. `FsBlobContainer` writes a temp file and `moveBlobAtomic`s it inside the call, so it has no late effect. So late landing is a property of the cloud containers, and the model's `Write_failed` already covers 'failed with no effect' and 'failed with effect at once'; the new outcome is 'effect deferred'.
- Outcome and semantics: `Blob_Container.land_blob flag name content store` (BUILT, with `land_blob_cases`, `_frame`, `_create_if_absent_present`, `_never_removes`): the issued write applied to the store as it is at landing time (create-if-absent sees the blob present or absent then).
- Ghost: `system_inflight :: (bool x blob_name x blob_content) set` in `system`, empty initially. Every failure rule that today adds to `system_orphans` (`finalize_write_failed`, `root_fail_answer_finalize`, `delete_write_failed`, `root_fail_answer_delete`, `root_fault_alone`) adds the issued write whatever the outcome (a superset is sound: a write that took effect may land again as a harmless overwrite or a re-creation of a removed blob). This needs the component fault steps (`finalizer_fault_step`, `delete_fault_step`, `root_fault_step`) to expose the issued (flag, name, content), now hidden in their `written:` premise; a ghost `failed_write` function of the position is the least invasive way.
- Rule `late_landing` (component set {}: it is the store's step, no participant): premise `(flag, name, content) in system_inflight sys`; `system_store := land_blob ...`; the inflight set is kept (a request may be replayed) unless proved unnecessary. It changes only the store, so `system_step_store` gains a case: a landing changes one blob, of an inflight name.
- Special case: M7.1's 'ambiguous write' (effect at the failure step) is the landing taken at once; the rule subsumes it, the old outcome stays as the immediate case.
- Invariants expected to be restated: (1) every clause that says 'a present blob is referenced or minted' must hold for inflight names too (as it does for `system_orphans`; so `inflight names` are added to the allowed-blob sets of `link_store`, `live_containers`, `link_store_typed`); (2) `live_root_blobs` (L4): a late `index-g` may appear at g below the safe generation after the removal tail deleted it (stale root, not the greatest, but cleanup lists must not assume absent) and at g in (safe, pending] after an adoption (conflict with the resolution's copy-forward `failIfAlreadyExists`: the copy fails Already_exists, the restart path; or a late root whose data names blobs removed meanwhile: `link_unresolved_roots` must say the landed root's data is a member of the unresolved set AND that data's blobs stay unprotected-but-present only while the resolution is open, so the adoption must happen before any removal of blobs of unresolved data; check this is what `link_unresolved_*` already say for the member set, else a Java issue); (3) a late data/metadata blob in a container the delete tail has listed and finished: leaks (no invariant; `live_containers` must admit inflight names); (4) derived names (A9, JAVA-8, Q6): a late metadata write on a name a later write reuses overwrites it: stays under A3 (fresh uuids) until M11 restarts reuse names.
- Cost: `system_step.cases` occurs at 120 sites in 31 theories; each gets a `late_landing` case, which changes the store only, so a lemma 'the landing preserves every store-shape clause when the blob is an inflight name' discharges most. The component fault steps change in three theories. It needs the WIP branch and several runs (as M7.1).
- Second instances of Root, Finalize, Delete (the zombie's operation beside the new master's): NOT started; blocked by the same repair, and by M11 for the entries (A16 stays). The zombie effect without them is exactly the late landing of writes of deposed tenures: the landing rule above is independent of the tenure.

State at hand-back: main branch only gains `land_blob` (build green, 118 theories). No rule, no ghost yet.
