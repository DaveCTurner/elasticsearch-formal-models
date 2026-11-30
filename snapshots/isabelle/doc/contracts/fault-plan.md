# Fault plan: the contract rows each later milestone will weaken (M5-C)

Written at the close of M5 so that M7 starts with a list. Source: the 'May change' notes of [../invariants.md](../invariants.md), the rows of [status.md](status.md) marked 'by construction', and the plan in `README.md` section 6. A row 'weakened' by a milestone is one whose current proof uses a fact that the milestone removes (one master, one outcome per operation, no node failure, a current view of the data). 'Guard' is a precondition of a rule that stands for an unproved fact. Not mechanised: the reviewer's reading. The user may reorder milestones; the rows move with the fault they depend on.

## Debts to settle first (not a fault)

| Debt | What | Scheduled |
| --- | --- | --- |
| D65 `finalize_results_covered`, README A12 | Accepted as an assumption of the finalizer (`finalizer.md` FN-R1 (c), M5-C). Its argument for a rewritten result needs SH-G6. Becomes `link_success_files` (a `live_set` clause). | Build SH-G6 in **M6.1** (create); prove `link_success_files` and delete the guard in **M6.2** at the latest; must go before **M9** whichever happens. |
| DC-R7 `delete_data_sound` (guard) | Found by M5-C: no system clause proves `history_sound` and `inj_on snapshot_name_of`. | Prove `link_history_sound` over SH-G6 in **M6.2** (delete use case), replacing the guard; `fault-plan` entry for M9. |
| `finalize_results_ok` (guard) and the other start guards | The start part of FN-R1. Not audited by M5-C beyond the three above. | Audit in **M6.1** against the links; record each in `doc/invariants.md` section 8. |

## M7: store outcomes, zombie masters, ambiguous writes, sessions (phase F, first)

- BC-G1, BC-G3, BC-G4 gain failure outcomes (failed without effect, took effect but reported failure, partial blob, partial delete); BC-G2 and A9 stay but the clause `link_store_typed` loses its basis (ambiguous overwrites).
- CS-G1 to CS-G3 and SIP-R3 (sessions, zombie masters, ambiguous tasks); RP-R1, RP-R5 and RP-R7 (by construction today); RP-G4 (the rejected commit is never exercised), RP-G5, RP-G6 (a zombie breaks the proof, M2.5), RP-G7 and RP-R6 (JAVA-6, built here).
- FN-G3, DC-G3 and DC-G4 (failed or ambiguous publish: cleanup deferred, orphans), SH-G3; FN-R3, DC-R4 and SH-R3 across sessions (JAVA-8, #167743).
- Invariants that may change: `link_register_safe`, `link_expected_safe`, `link_root_data`, `link_old_data`, `link_finalize_slot`, `link_delete_slot` (a superseded master's task fails: A2), `live_entries_created` (retried create), `link_store_typed`, `link_finalize_created`, L4 `live_root_blobs`. The joint commit (D68) stays one step; what changes is that the register and SIP can disagree after a failed or ambiguous commit.
- Assumptions released: A9 partly; JAVA-6 and JAVA-8 become obligations of the model, not assumptions.

## M8: remote read-only cluster

RR-G1 to RR-G4 and RR-R1 to RR-R6 built; RP-G8 (every generation an outside reader can read is intact; today only the safe generation, and the model's older generations may reference removed shard blobs), DC-G7 (no retention window, JAVA-3: exercised for the first time), BC-G5 (listing), A10. Invariants: L4 `live_root_blobs` and `live_publications` (a root read through a stale listing).

## M9: shard failure, node failure, disconnects, reassignment

SH-G3, SH-G6, SH-G8-like rows (SIP-G6 stale result rejected, SIP-G8 terminal states, SIP-G1 and SIP-G2 with statuses other than `INIT`, `SUCCESS`, `QUEUED`), SH-R1, SH-R2; FN-R1 (c) and the D65 guard must be replaced by the clause (the shard-level blob and the generation blob can differ after a partial write); DC-R7's guard likewise.
Invariants: `link_store_typed` (partial blobs, JAVA-4), `link_data_wellformed`, `link_generations_chosen`, `link_snapshot_statuses*`, `link_records_active`, `link_records_init` (a record whose node vanished), `link_finalize_results` (failed shards give no result), `link_flight_removals`, `live_minted` (a failed create leaves a container), the held-generation clauses K1 to K3c (JAVA-1: a generation recorded after a failed shard snapshot). The `Shard_init`-only shard status set of the shard snapshotter and the common status type unify here (M5-R proposal, D69).

## M10: clone and the repository cleanup operation

M10.1 (clone) is built (D124, D125): SIP-G7 for clones, the shard clone in the shard snapshotter, the fault pass is the existing outcomes of `shard_snapshotter_step` for the clone positions (ambiguous or partial write, failed clone shard as a partial snapshot, abandon, zombie master through `System_Zombies`, delete of the source or the target as `delete_request_allowed`). The cleanup operation (SIP-G4, DC-G1 and DC-G2 for the cleanup) is M10.2.

SIP-G4 (the cleanup operation), SIP-G7 (clones as in-use), DC-G1 and DC-G2 (the protected set gains the clone sources; the finalize context's obsolete generations are no longer empty), DC-R1, DC-R3. Invariants: `link_held_cleanup` (K3a) and the cleanup list (`FN-G5`), `live_delete_listed`.

## M11: new-master takeover and generation recovery

MT-G1 to MT-G6, MT-R1 to MT-R4; FN-G4 (idempotent add after a takeover), FN-R3 (MT-G4), RP-G7, RP-R6, SIP-R1 to SIP-R3, CS-G3. JAVA-11 (a delete through an ABA failover) is the takeover proof obligation for DC-G4 and DC-G5: the argument is the delete's entry (`snapshots-in-progress.md`). Invariants: `link_finalize_slot`, `link_delete_slot` (takeover must recover the slot), `link_finalize_created`, `link_snapshot_status_unique`, `link_records_init`, `link_held_*`, `link_expected_safe`.

## M12 to M16

- **M12, store-weakening sweep:** BC-G2, A9, SH-R4, FN-R5, RS-R4, RR-R5 (all by construction); `link_store_typed`.
- **M13, M14:** A7 (disjoint namespaces; BC-R1) and repository format versions (RP and FN data formats, RP-G7 resolution rules). No contract row changes before the rows are written.
- **M16:** CS-G5 and MT-G6 (loss of the in-progress queues, JAVA-7).

## M17: the repository object's local view of the repository data

RP-G1 (the model reads `pending` from the cluster state, the Java from a cached field: JAVA-6), RP-G8, RS-R5, the A11 assumption that a create reads the safe data current when its task runs (JAVA-12): the guard `create_indices_ok` becomes a theorem about the local view. Invariants: `link_entries_minted`, `link_register_safe` (the master's view of the data), L3 `dropping_containers` (a create whose resolution is stale).

## M18: restores that never fail for missing objects

RS-G2 strengthened from 'readable while in use' to 'a started restore never fails', RS-R2 and RS-R5; the guard `restore_starts_safe` (D42, JAVA-9) is dropped and restated as a rely on the data of the run. Invariants: `link_restore_rows`, `link_restores`, `link_delete_targets`, `link_old_data`.

## State at the close of M6 and the first three things for M7 (M6-C)

The debts of the first table are settled: `finalize_results_covered` is a theorem (D73), `delete_data_sound` and the finalize and delete start guards are proved implied (D74, D75). What restricts executions today is the five guards of `status.md` (section 'M6-C'): the delete's `targets`, `create_indices_ok`, `create_name_ok`, `restore_starts_safe`, A3's freshness. The headline theorems (`System_Headline`) hold for the model's steps only; M7 is the first milestone to add steps that are not in the happy path.

Rows and invariants M7 weakens: the M7 list above, in particular BC-G1, BC-G3, BC-G4 (failure outcomes), CS-G1 to CS-G3, SIP-R3, RP-R1, RP-R5, RP-R7, RP-G4 to RP-G7, FN-G3, DC-G3, DC-G4, SH-G3, FN-R3, DC-R4, SH-R3 across sessions; invariants `link_register_safe`, `link_expected_safe`, `link_root_data`, `link_old_data`, `link_finalize_slot`, `link_delete_slot`, `live_entries_created`, `link_store_typed`, `link_finalize_created`, `live_root_blobs` (L4). Headline theorems that M7 can falsify and must restate: `no_lost_updates` (a zombie writer, JAVA-6), `generation_monotonic`, `repository_never_corrupted` (an ambiguous root write), `delete_is_all_or_nothing`.

First three things for M7:
1. **Give the blob operations their failure outcomes before anything else** (BC-G1, BC-G3, BC-G4: failed without effect, took effect but reported failure; partial blob later in M9). Every discharge of a rely obligation goes through `System_Step_Writes.system_step_store` ("what any step does to each blob"), so restate that theorem with the new outcomes first and read the list of proofs that break: it is the work list for the rest of M7. Keep one outcome per operation in the first commit and add the ambiguous outcome in a second.
2. **Build the resolution rule RP-G7 and the session (CS-G2, CS-G3, JAVA-6)**: a master session on the cluster-state tasks, the ambiguous task result, and the rule that runs before a write when `pending > generation`. The joint commits `root_publish_finalize` and `root_publish_delete` (D68) stay one step; restate `link_register_safe` and `link_expected_safe` for a register that a failed or ambiguous commit leaves ahead of SIP's safe generation.
3. **Replace the delete-target guard and the create guards by outcomes where the Java has one** (a delete of a missing snapshot, `SnapshotMissingException`; a create whose name is in use), re-run `finalize_start_guards_implied` and `delete_start_guards_implied` (their proofs read `link_register_safe` and the chain), and list in the M7 report which of the five guards remain. Before step 2, run the full build with the new rules added behind no guard to find which `link_*_step` cases fail: each failing theory is named in this plan's invariant list.

## Abort of an in-progress snapshot by a delete (built in M9.3, D119 and D120; the text below is the plan)

A delete request for a snapshot that is still in progress aborts it in the Java (`SnapshotsService`: the entry becomes `ABORTED` and its shards `ABORTED` or `FAILED`, and the delete runs once the abort has finished). The model excludes this: `delete_request_allowed` refuses a target that has an entry (`SIP-G3`, SIP-G8 not modelled), so a delete targets only finalized snapshots and `scheduling_exclusion` (`System_Scheduling_Safety`) is stated without aborted shard statuses. Fault-milestone item (M9, with the failed, aborted and missing shard statuses): add the abort rule, the shard statuses `ABORTED` and `FAILED` to the queueing and exclusion clauses, and re-prove `scheduling_exclusion`, `delete_waits_for_snapshots` and `snapshot_during_delete_queued`.

## What M7.1 settled and what moves on (M7.1)

Done: BC outcomes (`write_blob`: `Write_failed`, with and without effect; D79); the root protocol's failed write (`Fail_publish`, `Publish_failed`) and RP-G7 (positions `Resolve_*`, rules in `Root_Protocol_Faults`, `root_fault_guarantee` with the clauses `unresolved_intact` and `written_roots_present`, D80), proved at the component and not yet in `system_step`. The Java was read for the orphans (D81).

Also done (D82): the finalizer's and the delete's failure rules at the component (`Finalizer_Faults`, `Delete_Snapshots_Faults`, event `Finalize_failure_reported`).

Done since: the failed finalize and the failed delete (shard generation write) are system rules (D83 to D90); every headline theorem is re-proved for them with no change of statement. Not done, in this order for M7.2: (1) done, (2) the SIP rules for a failed finalize (the entry is removed, the generations are handed over as for a success, the slot goes to `Write_choosing`: `SnapshotsService.removeFailedSnapshotFromClusterState` passes the failed snapshot's shard generations to `stateWithoutSnapshot`), for a failed delete (the delete entry is removed, its ids kept) and for the resolution's safe-generation change (rebase of the entries, the shard generations of the resolved data), (3) the shard snapshotter's failure (SH-G3; the master needs a failed shard status, M9), (4) the joint rules in `system_step` (`root_answer_publish_failed` with Finalize or Delete and SIP, `root_resolve_adopt` with SIP) and the root footprint with `unresolved_blobs` (`root_protects`), (5) re-proving the links; the ones to expect to restate are listed in `doc/invariants.md` section 10.

Done since (ninth run): the root group is partly built: the unresolved roots are in the root footprint, the fault clauses in `system_guarantee`, their indices live, and `root_fault_alone` is a system rule (D91, D92). Done since (tenth run): `root_fail_answer_finalize` and `root_fail_answer_delete` are system rules (D93), with the headline theorems re-proved unchanged. Still to do, in this order: the adoption rule `Root_resolved` with SIP's resolution, then the fault pass for them (the ambiguous-delete candidate is in `doc/invariants.md` section 11).

Done since (eleventh to nineteenth run, D94 to D101): the adoption (`root_resolve_adopt`: Root and SIP; the rule `resolve_safe_generation` re-bases the entries and deletions and leaves the copy), the ghost `system_unresolved` with its member clauses (`link_unresolved`: roots, rows, cleanup, copy, shape, delete-retained, delete-unheld; `link_unresolved_sound` for the history), the failed answers as joints, A13 (JAVA-13) and A14 (JAVA-14). The full build is green and every headline theorem is re-proved for every rule with no change of statement (the fault pass found no statement that fails: each is over `system_step`, which contains every failure rule and the adoption; `delete_started` was widened for Q3 in the eleventh to fifteenth runs and is the only restated premise). M7.1 is complete. Moves to M7.2 to M7.5: the shard snapshotter's failure (SH-G3, M9 for its master statuses), zombie masters and takeover (M7.2 to M7.5), the JAVA-6 session and the cluster-state tasks (CS-G2, CS-G3) as components of their own; the failed-write orphans stay leaked (D81) and the accepted leaks Q1 and Q3 stay accepted.

Done in M7.2 (D102): the partial bulk delete of the removal tails (`Blob_Container`: `Delete_failed`, any subset removed; `Removal_Tails_*`: `removal_abandon`, a system rule through `removal_alone`). Every headline theorem holds unchanged; a leaked blob is never named again (data-derived lists, A3, L3). Moves to M7.3 to M7.5: zombie masters and takeover, the JAVA-6 session and the cluster-state tasks (CS-G2, CS-G3), the shard snapshotter's failure (SH-G3, M9); the repository cleanup (M10) is the only collector of orphans.

## What M7.3 settled (partial new blob)

Settled: BC-G1, BC-G3 and BC-G4 for the partial new blob, BC-G6 (new), `link_store_typed` restated (a partial blob fits every name and is not present), the reference clauses speak of complete blobs, `written_before_referenced`. The root generation blob is atomic in the Java (A15), so the JAVA-6 resolution never meets a partial root. Not settled and moved on: the file-system overwrite is delete-then-write (a note on JAVA-5, A9 kept; relevant to M7.4 and M7.5 only through a retried finalize or a zombie master), the partial blob of a failed SHARD snapshot (M9: SH-G3, the held generations K1 to K3c), orphans stay leaked (M10 collects them).

## What M7.4 settled and what moves on (M7.4, first sub-deliverable)

Done (D104): the deposed master as a tenure with the cluster state frozen (CS-G2), A16, every headline theorem for worlds with zombies. Not done, in this order: (1) the late landing of a write that its issuer reported failed (an in-flight set, a late-landing system rule, `Blob_Container` outcome), (2) second instances of Root, Finalize and Delete so the new master runs beside a zombie's operation, with the guards of (a) to (d) re-proved, (3) takeover (M11, replaces A16).

## What M7.4 settled (second sub-deliverable) and what moves on

Settled (D105): the late landing of a root write reported failed (`root_late_landing`, A17), the zombie without takeover (A16 stays). Every headline statement holds; `no_lost_updates` is restated with the stale-root exception. Moves to M7.5 and M11: second instances of Root, Finalize and Delete so the new master runs beside a zombie's operation (they need takeover for the entries), takeover itself (M11), the late landing of data, metadata and shard-generation blobs stays out of the model (A17: fresh names, leak only).

Settled (M7.5, D106): ambiguous cluster-state tasks (the task's step plus `master_deposed`; the component's failure path only drops post-commit work, so the success path is an over-approximation) and the retried create (a second create with a fresh id; A3 is the JAVA-8 fix, not built unfixed). No theorem changes. M7 is complete; M8 onward. M11 must resolve the old session's entry and make the shard report idempotent (master-takeover.md).

## Plan for M8: the remote reader (M7-C)

Aim: the RR contract and the theorem `remote_observed_snapshot_restorable` (README section 4), with the root found by listing (A10).

**Contract rows M8 touches.** RR-G1 to RR-G4 (built), RR-R1 (RP-G6, discharged), RR-R2 (RP-G7 and the adoption, discharged; check that a read of a root above the safe generation is covered), RR-R3 (DC-G4, DC-G1, DC-G6), RR-R4 (DC-G7: first time exercised, JAVA-3), RR-R5 (A9), RR-R6 (FN-G1, DC-G2); RP-G8 (every generation an outside reader can read is intact: today only the safe generation, and an older or a pending generation may reference removed shard blobs), BC-G5 (the reader's listing, which may be stale: A8 applies only to the writing cluster), RS-G2 (the reader's restore reuses the RS path), A10.

**Invariants and facts M8 touches.** `link_register_safe` and `link_unresolved_roots` (a root above the safe generation, owned by a write in flight or a member of `system_unresolved`, is now readable by an outsider: it is not yet committed and may be adopted or never adopted); `live_root_blobs` (L4: the removal lists never name a root in `[generation, pending]`, but the reader may read an older root that the finalize cleanup removes: RR-G3 clean failure); `root_inflight_ok` and `written_roots_present` (a late-landing root is a generation the reader may observe, A17); `link_store_typed` (the reader reads whatever the store holds, including a partial blob under a root name: A15 keeps roots atomic); `no_lost_updates` with its stale-root exception (RR-R1 must cover the stale root that `root_late_landing` creates: a reader observing it sees data that lacks later snapshots, which RR-G2 allows because it speaks of snapshots the reader has read); `restore_protects` and the protected set (a reader's read is not protected by any footprint: DC-G7 is what makes the clean failure acceptable). The unconditional closure gets one more component, so every `*_step` proof of the link chain gets one more case (the reader's steps change no shared state: RR-G1).

**The first three things M8 should do.**
1. **Fix what `observe` ranges over.** Define the set of generations a reader can find by listing: the root blobs present in the store at some earlier state, which includes `root_inflight` landings, an orphan root of a failed write and members of `system_unresolved`. Add the history ghost (`written_repository_data` of the monolith is gone; the nearest are `root_written_data` and `root_inflight` in `root_local`) as a ghost of `system` or of the reader, and prove it lists only roots that were written. Do this before any rule, because RR-G2 and RR-G4 are statements about it.
2. **State `remote_observed_snapshot_restorable` for the safe generation first, then widen.** The reader's read of `index-g` for the safe generation is the RS path and follows from `created_snapshot_restorable`; the work is the stale view: a generation `g` below the safe generation whose data contains `S`, with no delete of `S` started. Prove it for the blobs `S` reaches in the data at `g` (each is present, by RR-R3 and RR-R6) before attempting a root above the safe generation, whose data may be a delete's unadopted data (Q3, JAVA-13): decide with the maintainer (Q4) whether the reader may observe such a root, and state RR-G4 accordingly.
3. **Make the removal of old roots explicit (DC-G7, JAVA-3).** Check that a finalize cleanup removing `index-(expected..new-1)` never removes a root that the reader's `observe` still lists as the highest, and that a read of a removed root returns a clean failure (RR-G3: `Blob_Container` read of an absent blob). Add the reader as a component with a guarantee (read-only, RR-G1) and a rely conditional on `system_step_store`, then run the closure.

Settled (M8.1): the reader is a world beside `system` (not a participant) with ghosts derived from the states; the invariant `lives_on` (a snapshot of an observed root lives on in a root at or above the safe generation) is proved with no new rule case; the observed root is the highest root of a state, so a stale root re-created by a late landing is never observed, but a READ after the listing can find one: A18 (candidate Java issue). RR-G1 to RR-G4, RR-R3, RR-R4, RP-G8, DC-G7 built.

Not for M8: `index.latest` (excluded, A10), the reader's own cluster state, restores of the reader that outlive a delete (M18).

## Plan for M9: shard failure, node failure, disconnects, reassignment (M8-C)

Aim: SH-G3 (a failed shard snapshot leaves the repository usable and records no generation it did not report), SIP-G6 (a late or duplicate result from a replaced node is rejected, JAVA-2), SIP-G8 (the terminal statuses and the abort), and the answers to Q2 and Q3 (may a shard history name a snapshot in no root data after a failed finalize or an ambiguous delete) and to JAVA-1 (the generation a failed status carries).

**What the model lacks.** `shard_snapshot_status` is `Shard_queued | Shard_init generation | Shard_success generation` (`Shard_Snapshot_Status`). The failed outcomes need new statuses: a failed shard (`FAILED`, with the previous generation, JAVA-1), a missing shard (`MISSING`, the index or shard is gone) and an aborted shard (`ABORTED`, by a delete of an in-progress snapshot: today `delete_request_allowed` refuses such a target). The entry's state gains the aborted state, and the finalize's input gains failed shards (a finalize whose snapshot is `PARTIAL`, which records no result for them). The data node needs a failure event (`Shard_snapshot_failure`), the node an identity the master compares on a report (`report_shard_generation` does not check the node today), and a record whose node left (a disconnect) must be reassignable.

**Contract rows M9 weakens or builds.** SH-G3, SH-G5, SH-R1, SH-R2; SIP-G6, SIP-G8, SIP-G1 and SIP-G2 for statuses beyond `INIT`, `SUCCESS`, `QUEUED`, SIP-R1, SIP-R2; CS-G4 (a stale view of the data node); FN-R1 (c) and the D65 argument it uses (the shard-level blob and the generation blob can differ after a partial shard write), DC-R7's guard likewise; BC-G3 for the partial blob of a failed SHARD snapshot (JAVA-4).

**Invariants it weakens** (the 'May change: M9' notes of `doc/invariants.md`): `link_store_typed`, `link_data_wellformed`, `link_generations_chosen`, `link_finalize_results` (failed shards give no result), `link_snapshot_statuses` and `link_snapshot_statuses_init` (an aborted shard), `link_records_active` and `link_records_init` (a record whose node vanished: its generation is never reported), the held-generation clauses K1 to K3c (JAVA-1: a generation written by a failed shard), `link_history_sound` and `link_shard_chain` (Q2, Q3: restated as 'history entries are drawn from snapshots that were created'), `link_flight_removals`, `live_minted` (a failed create leaves a container). Not weakened: `lives_on` and `world_ok` mention data and not shard statuses, so the reader's theorem should survive unless a failed shard changes what a finalized snapshot's data names; the hypothesis to check is `finalized_snapshot_shards_immutable`.

**The first three things M9 should do.**
1. **Add the statuses and the failure event and run the full build with them unguarded**, as M7 did: extend `shard_snapshot_status` with the failed, missing and aborted statuses and the data node's `Shard_snapshot_failure` (the footprint of a failed upload is the partial blobs it left, no generation), and let every `link_*` case that fails name the clause to weaken (the list above is the prediction). Do this before any new rule so the breakage is mapped.
2. **Decide JAVA-1 and JAVA-2 in the model as rules, not guards**: a failed status carries the generation the entry held when the shard started (the last acknowledged generation), and a report is accepted only from the node the cluster state names (`report_shard_generation` compares the node). Record each as an assumption only if the Java does not check it, and add the candidate to `JAVA_ISSUES.md` with the trace. This settles SIP-G6 and the head of SH-G3.
3. **Settle Q2 and Q3 with the restated history clauses and re-prove the finalize and delete start guards** (`finalize_start_guards_implied`, `delete_start_guards_implied`) over data whose shard histories may name snapshots in no root; then add the abort of an in-progress snapshot by a delete (SIP-G8, the section above on abort) and re-run `scheduling_exclusion`. Disconnect and reassignment (a record whose node left, resumed on another node) follow, with the takeover left to M11.


### M9.2 progress

Settled in the model: JAVA-2 is not a model trace (the Java drops a report for a completed status and the model never resumes a terminal status, D114); the node is not on the status; `mark_shard_missing` (D115); the node's departure is `abandon_shard_snapshot` with the failure report as its master side (D116); the zombie data node's late writes are assumption A19 (D117), not a step. Moves to M9.3: ABORTED, PAUSED_FOR_NODE_REMOVAL and its resume on a second node (where the node id would matter, JAVA-2 as written), and a `zombie_write` rule if A19 is to be proved.

### M9.3 progress

Settled in the model: the abort is built (D119, D120). The pause for node removal and its resume are `abandon_shard_snapshot` followed by the existing publication of the status (D122); JAVA-2 as written is not a trace (D121); no Java issue.

### M9.1 progress (merged)

Settled in the model: the failed status carries no generation (D110, JAVA-1: nothing reads it after the report); a failed shard stands where a success does in the shard chain and a missing shard is left out (D111); an entry with failed or missing shards is `completed` and finalizes with results for the successful shards only (D112); the data node's failure event ends a record with `Shard_snapshot_failure`, leaves its blobs as orphans and records no generation. Done (D113): the system-layer links repaired, `failed_shard_not_claimed`, Q2 and Q3 (no restatement needed). Open: the rule that makes a queued shard missing (moves to M9.2). Moves to M9.2: node identity and reassignment; to M9.3: ABORTED.

## State at the close of M9 and what remains (M9-C)

**Settled by M9** (the 'Plan for M9' above, item by item): the failed, missing statuses and the failure event (D110 to D113); JAVA-1 (a failed status's generation is read by nothing, the model carries none); JAVA-2 (not a model trace, D114, D121); Q2 and Q3 (no restatement of the history clauses was needed); SH-G3, SIP-G8 for FAILED and MISSING; the abort (D119, D120); the pause and resume (D122). The prediction that FN-R1 (c) and DC-R7 need replacement clauses was wrong (`failed_shard_not_claimed`, `chain_covered`). Every `link_*` clause marked 'May change: M9' was repaired and restated by no change of statement except the cases added; `link_snapshot_statuses` and `link_records_*` held with the abort and departure. Headline theorems: unchanged statements.

**Left from M9, in order of value.**
1. **A19 as a step** (M9.4, todo): a ghost set of abandoned shard snapshots and a `zombie_write` rule writing under a fresh name. Statements do not change; about 88 `system_step.cases` proofs over 37 theories gain a case. The M9-R advice applies: extract a generic case split for 'a step that only changes the store under a fresh name' first. If A19 is accepted for the model's purpose this can wait for M11, which needs the same machinery for the old master's late writes.
2. **Node identity** on the status and a rejoining node with an old record (D114). Only matters if the Java checks the node somewhere (it does not in `applyShardSnapshotUpdate`), or when M11's new master resolves a record whose node it cannot see.
3. **A started shard that becomes MISSING, a missing shard at creation, `knownFailures`** (copied failure on a queued shard), and the all-shards-of-one-node failure in one task: fidelity differences, no safety consequence found.
4. **Removal of a failed snapshot from the delete entries** (`removeFailedSnapshotFromClusterState`): needed for a delete whose target snapshot failed to finalize to become startable; a liveness matter, the change broke the deletion-shape proofs (D119). Take it with M10 or M11 if a delete entry is ever relevant to a safety clause.
5. **The Java's abort race** (a node that saw INIT before the abort may still start): over-approximated; no action.

**For M10 (clone and the repository cleanup).**
- Rows: SIP-G4, SIP-G7 (a clone is an in-use snapshot), DC-G1, DC-G2 (the protected set gains the clone sources), DC-R1, DC-R3; `link_held_cleanup` (K3a).
- The cleanup is the first collector of orphans: the blobs of failed shard snapshots (SH-G3), failed writes (D81), departed nodes' late writes (A19) and abandoned removal tails (D102). The cleanup's guarantee must say what it may remove: a blob that no data of any generation, no record and no unresolved root names (the protected set is `system_protected`). A19's blobs are not in any record, so DC-G2 must be stated over 'unreferenced by anything', not over 'in a footprint', or the cleanup may remove the late landing of a zombie that is still writing; check that this is the same condition as the late root write (A17).
- Clone adds a shard status path (a clone's shard `INIT`, with a source snapshot): every new `sip_step` case adds cases to the ~90 `system_step.cases` proofs; do the generic case split first (M9-R).
- Q2 and Q3 may reopen: a clone reads a shard generation of the source snapshot.

M10.2 (the repository cleanup, D126) is built: the fault pass is the existing outcomes of the removal tails (`removal_abandon`) plus the receive guard (`pending = generation`, JAVA-6), the restore and the remote reader (their footprints are protected), the zombie master (A16) and the clone sources (a clone entry refuses the cleanup).
