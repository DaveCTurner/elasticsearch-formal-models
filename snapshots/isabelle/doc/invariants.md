# The invariants of the snapshot model, in plain language

This is the safety argument of milestone M5 (the system of seven components: SIP, the shard snapshotter, the root protocol, the finalizer, the delete, the removal tails and the restore), written for a reader who was
not there when the invariants were found. It states only what the theories prove: the definitions are named with their theory, and `grep -rn NAME doc/index` gives the line range. Sources: `doc/system-digest.md`,
`doc/decisions.md` (D-numbers), `steps/M5-9-report.md`, `JAVA_ISSUES.md`, README section 3 (assumptions A1 to A11). D55 says this document is kept current by every later review.

**The theorem.** `system_guarantee_holds_unconditional` (`System_Unconditional`): in every reachable state of the composition, every component's guarantee holds, with no locale hypothesis and no `sorry`. The guarantee that
carries the safety content is the removal tails' `removal_unprotected` (`Removal_Tails_Contract`, DC-G2): *nothing a removal record can still remove is protected*, where protected is `system_protected` (`System_Views`), the union
of every component's footprint and the blobs of the published shard snapshot statuses. The rest of the guarantees (SIP's, the shard snapshotter's, ...) are what the footprints are computed from. The proof is one induction over `system_step`
(`System_Closure`, `System_Unconditional`) of the conjunction `system_guarantee` and `live_set` (`System_Flight_Removals`, `system_guarantee_and_live_set`): `live_set` is the list of invariants below.

## 1. The argument on one page

**Why a listed blob is never in use.** A finalize or a delete ends by handing a list of blobs (and, for a delete, of index containers) to a removal tail. A tail deletes those blobs one at a time, in any interleaving with everything else
(`System_Closure`'s rely obligations). That is safe only if no blob on the list is protected now, and none becomes protected later. A blob is protected when a running operation or a published status can reach it. Three facts make a listed
blob unreachable for good:
1. *The list names dead things.* A listed root blob `index-g` has `g` below the master's safe generation (L4, `live_root_blobs`, from `live_publications`); a listed UUID-named blob carries a UUID the system chose once (L1a, `live_used_uuids`) and a listed
   snapshot-named blob belongs to a snapshot that no entry holds any more (L1b, `live_fresh_snapshots`, `live_delete_listed`). A listed container is one no operation can write into again (L3, `dropping_containers`: its index is not live and was minted).
2. *Nothing creates a new reference to a dead name.* Names are fresh (A3: UUIDs, snapshot ids, index ids are never reused: `system_created`, `system_minted_indices`, `chosen_uuids`), so a later create, restore or shard snapshot cannot name a blob that was listed.
   The two places where the Java could reuse an index id are closed by the assumed fixes (JAVA-10, A11: the delete's commit preserves the index ids of the entries, `create_indices_ok`; JAVA-8: snapshot ids are generated afresh).
3. *The shard generations the master holds are not listed.* A cleanup list or a delete's removal list never names the shard generation blobs (or their files) that an entry, the master's copy or an in-flight write holds
   (the held-generation clauses `link_held_*`, `link_finalize_copy`, `link_delete_copy`, `link_rewrites_fresh`, `link_report_copy`, `link_flight_removals`), because `rewrite_generations` (`Snapshots_In_Progress`) rewrites the `Shard_success` generation of every other entry to the finalized snapshot's generation at the same step, and a `Shard_init` generation is never stale: a shard starts from the predecessor's *reported* generation (SIP-G2, `rewrite_status_init`).

**Why a snapshot's blobs are never removed under it.** Removal only takes blobs off a list; the list was computed from the data without the deleted snapshots, and the deleted snapshot's blobs are the ones listed. A snapshot that is not being deleted keeps all its blobs because
(a) its root, metadata and shard blobs are written under names derived from its own id and are never overwritten with different content (A3, A9, `link_store_typed`, `link_store`), (b) the delete targets only snapshots without a restore (`link_delete_targets`, `link_restores`) and
a restore protects the closure of the data it holds (`link_restore_rows`, `link_old_data`), and (c) the shard generation blob a snapshot's shard data hangs from is the one in the data at the safe generation, which the delete lists only when the new data no longer names it (`link_shard_copy`, `link_held_ok`).

**Why the register and the master's view stay in step.** The register's generation is the master's safe generation in every state (`link_register_safe`, D68): the root protocol writes the new `index-g` blob first (`link_root_data` ties the write in flight to the operation that built its data),
and the commit in the register and the master's update (`finalize_snapshot_done`, `publish_delete_snapshots`) are one joint step with the write slot held (`link_finalize_slot`, `link_delete_slot`). Because the master has one write slot, at most one finalize or delete is writing a root generation, and it
expects the safe generation it started with (`link_expected_safe`). Everything that reads "the data at the safe generation" (creates, restores, the delete's old data) therefore reads current data (`link_old_data`, `restore_task_checks`, `create_indices_ok`).

## 2. How to read an entry

Each entry gives: **Meaning**; **Ties together**; **Needed by** (the lemma or obligation it discharges); **Holds because** (assumption or modelling choice); **Breaks if** (an interleaving, from the decision log where one exists, otherwise marked *sketch*, an argument not mechanised);
**May change** (the later milestone that restates it: M7 ambiguous writes and zombie masters, M9 shard and node failure, M11 takeover, M17 the repository's local view (built beside the system, section 13), M18 restores that never fail). Every clause `C` has `C_initial` and `C_step` (`C_step` assumes `system_guarantee sys`, the earlier links and one `system_step`).
`live_set = live_set_held` (`live_set_base` plus the thirteen clauses of `System_Flight_Removals`; `live_set_base` is in `System_Chosen_Generations`) and `link_shard_chain` (`System_Shard_History`, D72).

## 3. Names are fresh and identities are typed

**`live_entries_created`** (`System_Entry_Links`): the snapshots named by the entries were created, `entry_snapshots sip ⊆ system_created sys`. Ties SIP's entries to the ghost set of snapshot ids a create has minted. Needed by `link_store`, `live_fresh_snapshots`.
Holds because: only `Create_snapshot` adds an entry, and the rule extends `system_created` with the same id (A3 for snapshot ids). Breaks if: a retried create reused an id (JAVA-8: the Java fixes the id before the cluster-state task runs, so a stale retry carries the old id; the model assumes it is generated afresh each time the task executes, A3). May change: M7 (a create whose response is lost and retried).

**`link_entries_minted`** (`System_Store_Links`): `entry_indices sip ⊆ system_minted_indices`. Ties the index ids in the entries to the ghost set of minted index ids. Needed by `live_minted`. Holds because a create's index ids come from `create_indices_ok` (an id of the safe data, of an entry, or never minted: A3 for index ids, A11).
Breaks if: the create resolved against stale data, giving a fresh-looking id that is in fact a dropped container's (JAVA-10, JAVA-12; D38, D39). The create reads the repository object's view, not the safe data: a read at the register's generation is the safe data (`System_Repository_View.view_read_at_register_is_safe_data`), and `view_create_indices_ok` derives this guard for a create whose task checks the data's generation (A25); without the check the data may be one generation behind (JAVA-12). Likely to change: the check itself, if the Java fix differs.

**`live_minted`, `link_store_minted`, `link_runs_minted`** (`System_Dropping_Containers`): every live index, every index of a stored blob and every container a delete run lists is minted. Ties the stores' and operations' index ids to the mint. Needed by `dropping_containers` (a container to drop is an index no create can name again).
Holds because every blob is written by an operation that holds its index among its live indices (`system_step_new_blob_live`) and the data only names indices that were live. Breaks if: indices came from outside the mint (an A3 violation). May change: M9 (a failed create that leaves a container).

**`link_generations_chosen`** (`System_Chosen_Generations`): the generations held by entries, the master's copy, the stored data, the finalize and the delete are *used* generations, and a freshly reported generation differs from all of them. Needed by `link_rewrites_fresh`, `link_held_*` (a new shard generation never equals a held one). Holds because of A3 for shard generation UUIDs (`chosen_uuids`).
Breaks if: a data node reused a generation UUID, so the rewrite of one entry's status would be confused with another's (A3). May change: M9.

**`link_store_typed`** (`System_Store_Typed`): each stored blob holds content of the kind its name says (`store_typed`). Needed by every argument that reads a blob's children (`blob_children`) from its name, notably the footprint of a finalize and the closure of a delete's listing. Holds because each writer's content is determined by the blob's name and a blob is written once
(A9: an overwrite lands as another valid capture of the same metadata, JAVA-5). Since M7.3 a partial blob is typed too: `content_fits` holds of `Partial_blob_content` for every name, and the clauses that read a content take it from a PRESENT blob (`present_blobs` counts complete blobs only), so a partial blob is never read. Breaks if: a stale writer's overwrite carried different content, or if a partial blob could be referenced (it cannot: the guarantee is write-before-reference, FN-G2, RP-G3, SH-G1, DC-G4, stated as `written_before_referenced`). May change: M9.

**`link_data_wellformed`** (`System_Data_Wellformed`): root data blobs in the store, and the data in flight in the finalize and the delete, are `data_wellformed` (shards belong to indices of the data, snapshot lists are consistent). Needed by lemma P (`protected_blob_index_live`, `System_Confinement`, D58) and the container obligations.
Holds because the finalizer and the delete build data from well-formed data by the contract's own rules. May change: M9.

## 4. Who holds the write slot, and what the data in flight is

**`link_finalize_created`** (`System_Write_Slot_Links`): a finalize in flight is for a created snapshot. Needed by `link_store`. Holds because a finalize starts from a `Finalize_start` request of the master for an entry (`sip_step_finalize_request_entry`). May change: M11.

**`link_finalize_slot`, `link_delete_slot`** (`System_Write_Slot_Links`): a finalize that has not reported holds `Write_finalizing` for its snapshot, and one that has reported is for a snapshot that has left the entries; a delete that has not reported holds `Write_deleting`. Ties the operations' positions to SIP's `write_task`.
Needed by `link_store`, the register links, `finalize_holds_after`. Holds because the master serialises root writes with one slot (SIP-G, D31) and the commit step releases it. Breaks if: two writers held the slot, so two finalizes expected the same safe generation (JAVA-6 is the Java's version: the root generation is resolved before the writes, a stale
writer can overwrite; the model assumes the repository metadata check holds). May change: M7 (zombie masters; a superseded master's task fails by A2), the takeover resets the slot to `Write_idle`.

**`link_register_safe`** (`System_Generation_Links`): `generation (register) = safe_generation (sip)` in every state. Ties the register to the master's safe generation. Needed by `live_indices_step`, `link_expected_safe`, every argument that says "the data at the safe generation".
Holds because the commit of a finalize (`root_publish_finalize`: Root, Finalize, SIP) and of a delete (`root_publish_delete`) are one joint step with the master's update (D68; the Java commits in one cluster-state task, `BlobStoreRepository.java:3221-3262`). Breaks if (the old model, D40, D42): the commit in the register and the master's update were two steps; between
them a create or a restore would read the old safe data while the register held the new generation, with a restore's footprint then naming blobs a tail is about to remove. D68 replaced the guard conjuncts by the equality. May change: M7, M17 (the master's local view of the data).

**`link_expected_safe`** (`System_Generation_Step`): a finalize or delete that has not sent its write expects the safe generation. Holds because the safe generation moves only when the operation holding the write slot reports. May change: M7.

**`link_root_data`** (`System_Root_Data_Link`): the root write in flight carries the data of the awaiting finalize or delete. Needed by `live_indices_step` (the register's data names only live indices). Holds because the root protocol sends only what the operation gave it (`root_request_finalize`, `root_request_delete`). May change: M7 (ambiguous write: the write may have landed).

**`link_old_data`** (`System_Register_Restore_Data`): the root's operation is a failing one, or a finalize or delete awaiting publication has `register_data = Some existing` (`old_data_awaiting`: its old data is the register's data). Needed by `link_restore_rows` and the index growth lemmas. Holds because the operation read the data at the safe generation and nothing else commits while it holds the slot.

**`link_finalize_data`, `link_finalize_results`** (`System_Shard_Generation_Links`): the finalize's snapshot is not yet in its existing data and the data it builds adds it; while it holds results (before it reports) there is a completed entry for its snapshot and the results are exactly that entry's `Shard_success` generations (`entry_shard_results`). Needed by the held-generation induction. Holds because of D53 and D54: the finalizer takes the
results from the entry's statuses at finalization (`Finalize_start` carries `entry_shard_results`), as the Java does (`SnapshotsService.java:2383`, `buildGenerations`). Breaks if (D53): the finalizer took the results from a ghost written once at the report: S2 reports `g2`, S1 builds on it and finishes first with `g1'`, S1's finalize rewrites S2's entry to `g1'`, and S2's finalize
would then write the stale `g2` into the data. May change: M9 (failed shards give no result).

**`link_delete_targets`, `link_restores`, `link_restore_rows`** (`System_Restore_Links`): a delete that has not emitted is for a started deletion entry covering its targets; the restores' runs are bounded by SIP's restore entries; every row of a running restore (snapshot, index) is in the register's data. Needed by the restore's footprint being below the data
and by `restore_task_checks`. Holds because SIP refuses a delete of a snapshot with a restore (`delete_request_allowed`) and refuses a restore of a snapshot of a started delete (`start_restore`). Breaks if (D17, JAVA-9): a restore reads the data before `RestoreInProgress` is set, a delete
commits meanwhile and its tail removes the snapshot's blobs; the model has the two phases (`restore_reads`, then the marker task); the marker task's check `restore_task_checks` (A26) refuses stale data, so no entry of `restore_runs` is created for it (see section 7).

## 5. Statuses and shard records (the INIT status as the data node sees it)

The master's entry holds a `shard_snapshot_status` per shard (`Shard_Snapshot_Status`); the model keeps the data node's view, `data_node_status` (`Init_shard_snapshot_status snapshot index shard previous`, the Java's `ShardSnapshotStatus` in state `INIT`), in `system_snapshot_statuses` (formerly "markers", D64).

**`link_snapshot_statuses`** (`System_Snapshot_Status_Links`): a published status names a created snapshot whose entry has the shard started or done (`nonqueued`). Ties the data node's statuses to the entry. Needed by `link_store`, `link_shard_blobs`. Holds because a status is published only for an entry's started shard (`publish_snapshot_statuses`) and an entry's shard never goes back to the queue (`sip_step_entries_started`). May change: M9 (an aborted shard).

**`link_snapshot_statuses_init`** (`System_Container_Links`): a published status has an entry whose shard is active (`has_active`). Needed by `live_indices` (the status's index is an entry index). Holds because the shard's report removes the status at the step where the master accepts the result. May change: M9.

**`link_snapshot_status_unique`** (`System_Settled_Links`): the generation of a published status agrees with the `Shard_init` generation the entry holds. Needed by `obligation_snapshot_status_previous`. Holds because the status is published with the generation the entry started the shard from, and neither the entry's `Shard_init` generation nor the status is rewritten afterwards (`rewrite_status_init`: `rewrite_generations` changes `Shard_success` only).
Breaks if (D52): two statuses for one shard disagree on `previous`, so the shard snapshot would build on a generation the entry no longer holds; the uniqueness is therefore a link. May change: M9, M11.

**`link_snapshot_statuses_exact`** (`System_Snapshot_Status_Records`): stronger form: a published status has an entry holding exactly `Shard_init previous`. Needed by the held-generation clauses (the status's `previous` is held). Holds because the entry's `Shard_init` generation is fixed when the shard starts (it is not rewritten) and the status leaves with the report that settles the shard.

**`link_shard_blobs`** (`System_Settled_Links`): a shard-level snapshot blob in the store names a shard whose status is still published, or whose entries all have it settled. Needed by D52's lemma part 1 of `obligation_snapshot_status_published` (a status published now finds no blob). Holds because the report removes the status.
Breaks if (D52): the earlier link "a blob implies a status" was false for exactly this reason (the report removes the status).

**`link_store`** (`System_Store_Links`): metadata blobs belong to a created snapshot whose entry, while present, is held by the finalize; a shard-level snapshot blob belongs to a created snapshot with the shard started. Ties the store to the entries and the finalize. Needed by `live_delete_listed`, L1b. Holds because every new blob of a step is named after a snapshot
or UUID of its writer (`store_new_blob`, `shard_record_snapshot_status`). May change: M9.

**`link_records_active`, `link_records_init`** (`System_Record_Links`, `System_Snapshot_Status_Records`): a data node's shard record has an entry holding the shard active (and `Shard_init` with the generation the record builds on, `record_previous_ok`). Holds because the record exists from the status's receipt until the report, which the master accepts in the same step.
Needed by `live_indices` and the held-generation clauses. May change: M9 (node failure leaves a record with no live node), M11.

## 6. Generations the master holds (the held-generation induction, D56)

**`held_generation`** (`System_Held_Generations`) is `shard_held`: the master's copy of the shard generation, or the generation of an entry's `Shard_init`/`Shard_success`. **`link_held_ok`** (K1): each held generation's blob is present and complete (`shard_generation_blob_ok`).
**`link_held_unlisted`** (K2), **`link_held_containers`** (K2c), **`link_held_cleanup`** (K3a), **`link_held_pending_blobs`** (K3), **`link_held_pending_containers`** (K3c): no removal record, no finalize about to emit and no delete about to emit lists a blob of a held generation, or the container of its index. Together these are
the real safety argument for shard generation blobs. Needed by `obligation_removal_listed_blobs_unprotected` (`System_Listed_Blobs`), which is proved for the finalize's and the delete's removal lists.
Holds because a held generation is the generation of the data at the safe generation, of the data in flight, or of a reported shard write, and lists are computed from data without the generations other entries hold: `rewrite_generations` rewrites the other entries' `Shard_success g1` to the finalized snapshot's `g'` (the finalize), a `Shard_init` generation is the predecessor's reported one (SIP-G2), and for the delete `rewrite_updates` gives the new generation of each rewritten shard, which no entry holds (`link_rewrites_fresh`).
Breaks if (D53, D56): a stale generation survives in an entry after the finalize replaced it in the data; a later list then names a generation an entry still builds on. May change: M9 (failed shard snapshots, JAVA-1), M11.

**`link_shard_copy`** (`System_Shard_Generation_Links`): the master's copy of the shard generations equals those of the data at the safe generation (`delete_done_shard_generations`). **`link_finalize_copy`, `link_delete_copy`** (`System_Copy_Links`): the existing data of a finalize and the old data of a delete, until the delete reports, have the master's copy.
**`link_report_copy`** (`System_Held_Containers`): a delete that has committed and not reported has the master's copy equal to its new data's (D68: the commit sets the copy). Needed by K1 to K3. Holds because the copy moves only at a commit and the write slot is held between read and commit. Breaks if: another commit intervened (link_finalize_slot, link_delete_slot).

**`link_rewrites_fresh`** (`System_Cleanup_Links`): a rewrite blob's new shard generation UUID in a delete is not a generation of a finalize's existing data. Needed by K3a. Holds because of A3 (`chosen_uuids`). **`link_flight_removals`** (`System_Flight_Removals`): a delete about to emit removes no blob of a generation that a shard record in flight is writing. Holds because the delete's removals exclude
the generation the data node writes (`link_held_unlisted`'s shape, with the data node's new generation). May change: M9 (a shard record whose node vanished: the generation is never reported).

## 7. The live set's own clauses

**L1a `live_used_uuids`** (`System_Live_Clauses`): every UUID in a blob name on a removal record is in `chosen_uuids` (it was chosen, once, by a writer). Needed by the container and listed-blob obligations (a listed UUID-named blob is not freshly written by anyone). Holds because the lists are built from the data's references and the listing, whose UUIDs are used (`shard_generations_used`, `delete_list_uuids_used`, D27 put the facts in the components' guarantees). Breaks if: a list contained a UUID a later create could generate (A3).

**L1b `live_fresh_snapshots`** (`System_Live_Clauses`): every snapshot id derivable from a listed blob name is created and has no entry. Needed by the obligations for snapshot-named blobs (the finalize of a snapshot is not still writing them). Holds because of `live_delete_listed` (the delete's listed blobs), `link_store`, A3 for snapshot ids and D31
(`executing_queued`: while a delete executes, every shard of every entry is queued, so no entry's shard snapshot has written a blob the delete lists). Breaks if (D33): the deleted snapshot's id was reused by a new create while its blobs were still on a list (JAVA-8).

**`live_delete_listed`** (`System_Delete_Listed`): the blobs of a delete's position (`delete_position_listed`) that derive from a snapshot id are created and not held by an entry. Ties the delete's listing to SIP. Needed by L1b. Holds because a delete starts only when no entry is writing and creates are queued while it executes (D31).

**L3 `dropping_containers`** (`System_Dropping_Containers`): every index in `dropping sys` (the containers a delete or removal record has not yet finished with) is not a live index and was minted. Needed by `obligation_removal_container_blobs_unprotected` and `..._containers_unwritten`: a dropped container is empty for good because no one can name it.
Holds because the delete's commit excludes every index the entries name (`preserved = entry_indices`, D38, D39, A11) and a later create resolves ids against the current safe data or mints a fresh one, and because a delete or finalize that has reported names no index (`delete_indices`, `finalize_indices` are empty at the emit positions, D34).
Breaks if (JAVA-10, D24 to D39): a create resolves `S` to the id of an index `X` that a delete is about to drop (the delete listed the containers, the create's task resolves `X` from the safe data because the delete has not committed, the delete commits and drops `X`'s container, the create's shard snapshots write into it). Breaks if (D34, a false first statement): the clause was stated for finalize or delete positions after the report: F reports, the slot is freed,
a delete D of the snapshots holding `X` runs to the end while F's list is still to be handed over, and D's list names the container of `X` that F's new data still names. May change: M17 (a create whose resolution is stale), M18.

**L4 `live_root_blobs`** and **`live_publications`** (`System_Live_Clauses`): a listed root `Index_generation_blob g` has `g < safe_generation`; a finalize or delete at the emit position has `published <= safe_generation` (the report to the master comes first). Needed by the removal lists never naming the current root or one a restore or a remote reader could still be reading.
Holds because the safe generation only grows (`system_step_safe_generation`, SIP-G5) and `delete_position_ok` says the rewrite blobs are shard-level (D26: `rewrite_blobs_in_shards`). May change: M7, M17 (a root read through a stale listing, A10).

**`container_links`** (`System_Live_Indices`): the conjunction of `link_snapshot_statuses_init`, `link_root_data`, `link_register_safe`, `link_expected_safe`; its step lemma is `live_indices_step`: the set of live indices (the entries', records', finalize's, delete's, restore's and register's) grows only by indices that are fresh or were already named by the data (D43).

## 8. Assumptions in the shape of guards

A guard in a rule removes steps; it is an assumption about the environment, not a theorem, unless a theorem says that every request the other components can make already satisfies it. After the use-case theorems the guards are of three kinds.

**Proved implied (they exclude no execution; kept in the rule because the component's position invariants are stated from them, D74):**
- `finalize_results_ok` and `intact expected` of the finalize start (`System_Create_Safety.finalize_start_guards_implied`); the root `meta-`/`snap-` blobs are absent at the finalize start, or orphans of a finalize that a change of master dropped (`System_Snapshot_Safety.finalize_start_blobs_absent`; the guard of the finalize start is `metadata_clear`: absent or already holding the content the finalizer writes).
- `delete_data_sound` (unique names, `history_sound`) and `intact expected` of the delete start (`System_Sound_History.delete_start_guards_implied`, from `link_history_sound`, D75).
- `finalize_results_covered` follows from the chain and K1 (`chain_covered`, `System_Shard_History`); the shard-level blob of a result is covered by its generation blob (README A12 is a theorem).

**Faithful Java conditions or modelling choices (keep):** the delete's `targets <> {}`, a status published, `history name = None`, `reused <= listed_files history`; the start guards of the restore (`restorable_data`) and of the component rules that read the safe data are premises of the guarantee they support (RS-G2).

**Assumptions in guard form (they restrict the executions the theorems cover):**
- **The delete's targets** (`targets \<subseteq> snapshots old`, `Delete_Snapshots_Contract`): the master resolves the names against the repository data and `removeSnapshots` refuses a missing snapshot; the model does not model the failure, so the input is assumed to be among the snapshots of the data the delete reads. Settles with the failure of a delete request (M7 with the delete's failure outcomes).
- **`create_indices_ok`** (`System_Steps`; D38 to D40, JAVA-10, JAVA-12, A11): a create takes index ids that are in the safe data, in an entry, or never minted. It encodes "the create resolves against the safe data current when its task runs", which the Java does not guarantee today (JAVA-12). It does not mention the register's generation (D68). `view_create_indices_ok` shows the repository object's view implies it under A25.
- **`create_name_ok`** (`System_Steps`; D72, A3): a create refuses a snapshot name that is in the repository data at the safe generation (`ensureSnapshotNameAvailableInRepo`); it is the basis of `inj_on snapshot_name_of (snapshots data)`.
- **`restore_task_checks`** (`System_Steps`; D42, JAVA-9): the marker task's check (A26): a restore record new in a step holds the data of the master's safe generation and `pending = generation`. Without it a restore could resolve a snapshot in an old generation whose root blob a tail has not yet removed, and its footprint would protect blobs on a removal list: the removal obligations would be false in the model. Without the check the Java's failure outcome appears (the shard recoveries read removed blobs); the model assumes the fix. Reverse by restating the restore clause of L3 as a rely on the data of the run (M18).
- **`event_snapshots` disjoint from `system_created`** (A3): a snapshot id never repeats.

## 9. Assumptions to invariants

| Assumption | Invariants that depend on it |
| --- | --- |
| A2 cluster-state updates are linearizable CAS (a superseded master's task fails) | `link_register_safe`, `link_finalize_slot`, `link_delete_slot`, `link_expected_safe` (one task = one step; one write slot) |
| A3 fresh UUIDs, snapshot ids, index ids | `live_entries_created`, `link_entries_minted`, `live_minted`, `link_store_minted`, `link_generations_chosen`, `link_rewrites_fresh`, L1a, L1b, L3 |
| A9 an overwritten blob holds whole content at every step, any version of a snapshot's metadata is valid (JAVA-5); a read may fail (M12.2); A23 a failed rewrite keeps the old blob | `link_store_typed`, `link_store`, the restore's closure, `finalizer_fault_step_store` |
| A24 / JAVA-18 every write of the repository data is at the one format at which it loses nothing | not an invariant: no system state field holds a version (`Repository_Format`, imported by no system theory) |
| A11 / JAVA-10 delete-side fix: the commit preserves the entries' index ids; creates resolve against the current safe data | L3 `dropping_containers`, `link_runs_minted`, `create_indices_ok` |
| JAVA-6 root generation resolved before writes (the metadata check holds) | `link_expected_safe`, `link_root_data`, `link_old_data` |
| JAVA-8 snapshot id generated afresh at the task | `live_entries_created`, L1b, `live_delete_listed` |
| JAVA-9 / A26 the marker task checks the safe data | `restore_task_checks`, `link_restore_rows`, `link_old_data` |
| JAVA-12 the create's data matches the repository metadata (A25) | `create_indices_ok`, implied by `view_create_indices_ok` |
| D53 the finalizer's results come from the entry at finalization | `link_finalize_results`, the held-generation clauses |
| D65 / D67 `finalize_results_covered` (README A12) | the finalize part of `obligation_removal_listed_blobs_unprotected` |
| DC-R7 `delete_data_sound` (guard) | the delete's guarantees (`delete_guarantee_holds` in the system), hence `removal_unprotected` for delete tails |
| JAVA-11 an ABA delete (not an issue) | no invariant; a proof obligation of M11 for DC-G4, DC-G5 |
| A21 `takeover_allowed` (JAVA-16 interleaving excluded) | `data_agreement` (`agree_ordered` at a takeover: `protected_step`), the guard theorem `finalize_guard_implied` |
| A22 late writes of a dropped operation are idempotent rewrites or fresh-named orphans (not steps) | no invariant: the dropped operation's blobs are `takeover_orphans`, the clone records are kept; `link_store`, `link_store_typed` need no late-write case |
| D68 joint commit (fidelity to the Java task) | `link_register_safe`, `link_report_copy`, `link_shard_copy` |

Not covered by any listed invariant, hence not proved: ambiguous writes and zombie masters (M7), shard and node failure (M9), takeover (M11), the repository's cached view (M17), restores that never fail (M18).

## 10. Contract rows that each invariant supports 

The reviewer's reading from the 'Needed by' lines and the status table, not mechanised. Contract ids: [contracts/status.md](contracts/status.md).

| Invariant | Contract rows |
| --- | --- |
| `live_entries_created`, `live_fresh_snapshots` (L1b), `live_delete_listed`, `link_store` | SIP-G9, SH-R3, FN-R3, DC-R4 (A3, JAVA-8) |
| `link_entries_minted`, `live_minted`, `link_store_minted`, `link_runs_minted`, L3 `dropping_containers` | DC-G6, DC-R6 (A3, A11, JAVA-10, JAVA-12) |
| `link_generations_chosen`, `link_rewrites_fresh`, L1a `live_used_uuids` | SH-R5, FN-R3, DC-R4 (A3) |
| `link_finalize_slot`, `link_delete_slot`, `link_expected_safe` | SIP-G5, FN-R4, FN-R2, DC-R1, RP-R5 (JAVA-6) |
| `link_register_safe`, `link_root_data`, `link_old_data` | RP-G4, RP-G5, RP-G6, RP-R3, FN-R2, DC-R2, RS-R5 (D68) |
| `link_finalize_data`, `link_finalize_results` | FN-G1, FN-R1 (b) (D53, D54) |
| `link_delete_targets`, `link_restores`, `link_restore_rows` | SIP-G7, RS-R2, RS-R3, DC-R3 (JAVA-9) |
| `link_snapshot_statuses*`, `link_shard_blobs`, `link_records_*` | SH-R1, SH-R2, SH-R3, SIP-G1, SIP-G2 |
| K1, K2, K2c, K3a, K3, K3c, `link_flight_removals`, `link_shard_copy`, `link_finalize_copy`, `link_delete_copy`, `link_report_copy` | DC-G2, DC-G5, DC-G6, FN-G5, SH-R1, DC-R4 |
| L4 `live_root_blobs`, `live_publications` | DC-G1, RP-G5, RS-R3 |
| `link_store_typed` | BC-G2 (A9; restated, a removed or short blob is typed: `store_typed_write_overwriting`), FN-R5, RS-G5, DC-G2 |

**Not tied to any contract row (proof devices):** `link_data_wellformed` (lemma P, D58), `link_finalize_created`, and `container_links` with the live-index set (`live_indices`; it serves L3 only). They are consequences of the model's rules, not promises of a boundary. If a later review moves cut points, these are the clauses that may belong to a contract of their own (a candidate: a "repository data wellformedness" guarantee of FN and DC).

**Reviewer's spot check .** Seventeen clauses were read against their definitions through the index (`link_register_safe`, `link_expected_safe`, `link_finalize_results`, `link_snapshot_status_unique`, `link_snapshot_statuses_exact`, `link_shard_blobs`, `link_snapshot_statuses_init`, `link_finalize_slot`, `link_delete_slot`, `link_old_data`, `link_report_copy`, `live_delete_listed`, L1b, L3, L4, `create_indices_ok`, `restore_task_checks`).
Statements matched. Three prose errors were corrected: the claim that `rewrite_generations` re-bases `Shard_init` statuses (it rewrites `Shard_success` generations only; section 1, 5, 6), and the finalize-results clause (it holds while the finalize holds results). The 'Breaks if' interleavings were checked against decisions D33, D34, D38, D39, D42, D52, D53 only; the others are labelled sketches by M5-R. The proofs themselves were not re-read.

**`link_shard_chain`** (`System_Shard_History`, D72): for each shard, the chain of shard generations along the master's entries is sound. Starting from the master's copy of the repository's shard generation, each entry with `Shard_success g` for the shard has its shard-level `snap-` blob's files included in the entry of its name in the generation blob `g` (`success_files`), and `g` extends the running generation (`generation_extends`: the earlier blob's listing is a sub-map of the later one, each entry unchanged). Both are conditional on the blobs being present. It is the system form of SH-G6 (the history of the shard snapshot is the previous generation's content; `record_entries_agree`, `record_previous_ok`) and what `finalize_results_covered`, `finalize_results_ok` and `delete_data_sound` are to be derived from. Holds because: a report extends the generation its status was started on (`shard_chain_ok_report`), a create appends an entry with no success, a finalize commit rewrites the successes of earlier entries to the finished snapshot's generation, which extends all of them (`shard_chain_ok_rewrite`, `generation_extends_trans`, with K1 for presence), a delete executes only when no entry has a success (`executing_queued`), and a store step keeps the contents of present blobs and never writes `snap-S` for a snapshot whose entry holds a success (`system_step_snapshot_blob_stays`, from `store_new_blob` and `link_records_init`).

**`create_name_ok`** (an assumption of the step `sip_alone`, `System_Steps`, not a clause): a create refuses a snapshot name that is in the repository data at the safe generation (`ensureSnapshotNameAvailableInRepo`, D72). With the rule's own check against the entries it is the basis of `inj_on snapshot_name_of (snapshots data)` (not yet proved as a clause: the link that the names of the entries and of the data are disjoint is open).

**D73 addendum.** `success_files` includes that the success generation is `Shard_generation uuid`; with K1 it gives `chain_covered` (the data blobs of an entry's shard-level `snap-` blob are among those of the generation blob it names), which replaced the guard `finalize_results_covered`.

**`link_success_blobs`** (`System_Success_Blobs`, D73): for an entry of the master holding `Shard_success` for a shard, the shard-level `snap-` blob of the entry's snapshot is present. Holds because the report accepts only after the blob is written (`record_entries_agree`), a snapshot with an entry is in no removal list (`live_fresh_snapshots`, L1b), and a finalize commit only re-labels the successes of entries. With K1 and `link_shard_chain` it gives `chain_results_ok`.

**M6.1 (final).** New clauses: `link_shard_chain`, `link_success_blobs` (in `live_set`); `link_history_sound` (over the reachable states, D75). Section 8: `delete_data_sound` and `finalize_results_ok` are proved implied (`delete_start_guards_implied`, `finalize_start_guards_implied`) and `finalize_results_covered` is removed; the three D70 guards no longer restrict any execution. What remains is the delete's `targets` condition (see doc/contracts/status.md).

**M6.2 to M6.5 (no new `live_set` clause).** The use-case theorems of `System_Delete_Safety`, `System_Concurrent_Safety`, `System_Scheduling_Safety` and `System_Restore_Safety` are statements over `system_reachable` derived from the existing clauses: `sip_guarantee` (queueing, exclusion, `executing_queued`), `link_finalize_slot`, `link_delete_slot`, `link_records_active`, `link_delete_targets`, `link_restores`, `link_old_data`, `link_register_safe`, `link_shard_chain`, `link_generations_chosen`, K1, K2, K3 (`link_held_ok`, `link_held_unlisted`, `link_held_containers`, `link_held_pending_blobs`, `link_held_pending_containers`) and the removal and restore guarantees (`removal_unprotected`, `restore_protects_present`). The four scheduling predicates are defined in `System_Scheduling_Safety` over the system state.

## 11. Clauses restated under the ambiguous write

Component level (`Root_Protocol_Faults`, proved): `root_guarantee` gains the clauses `unresolved_intact` (every root blob in `(generation, pending]` is intact: the resolution may make it the safe data) and `written_roots_present` (a recorded root at or above the safe generation has its blob), and `root_resolution_ok` per position. The assumption that broke is 'every blob write succeeds': a root blob can be in the store above the safe generation with `pending > generation` and no write in flight. The rely gains the conjunct that the data of those roots stays present (not yet written: it belongs with the footprint `unresolved_blobs`).

The failed delete (`delete_write_failed`). It changes no restated clause: the failed write ends the position, adds at most one blob under an unchosen uuid (an orphan, in `system_orphans`), and SIP's `fail_delete_state` starts queued shards from the unchanged data, so the master's copy stays equal to the data (no hand-over, unlike the failed finalize). The classification lemmas of delete moves gained the None case. The links that read the delete position (`link_delete_slot`, `link_root_data`, `link_delete_targets`, `link_runs_minted`, `dropping_containers`, `link_delete_copy`, `link_register_safe`) hold as stated because the position becomes empty and the slot goes to `Write_choosing` with the safe generation unchanged. Headline theorems: no restatement.

The clauses the ambiguous write threatens, each with the interleaving that breaks it (all are restated or re-proved as listed below):
- `link_register_safe`, `link_expected_safe`: a resolution changes the register's safe generation while a finalize or delete holds a request built on the old one (SIP must rebase, and the waiting write fails). Generation equality with SIP stays, with the resolution a joint step.
- `link_root_data`: a root write in flight is no longer the only owner of data above the safe generation: an orphan root holds data of a failed finalize.
- `live_root_blobs` (L4): a listed root blob is below the safe generation; an orphan `index-N` above it is not listed, and a resolution makes it safe: the removal lists must not name roots in `[generation, pending]`.
- `link_store_typed`: unchanged in shape (`store_typed_write` holds for every outcome).
- `live_minted`, the 'present implies referenced or minted' clauses: orphans need a class, since a failed write leaves a minted-name blob that no data references.
- Candidate to check (not a proved failure): a failed finalize hands over its shard generations (Java `removeFailedSnapshotFromClusterState`), so a later snapshot's shard history can list a snapshot that is in no root data; `link_shard_chain`, `link_history_sound` and `delete_data_sound` assume histories of committed snapshots.

The SIP side of the failure rules (D82):
- `write_slot_exclusion` (SIP): the slot's generation equals the safe generation. A resolution moves the safe generation while a finalize or delete holds the slot with the old one (the write already waiting, which fails once, Q1), so the clause becomes `generation <= safe_generation`, with the stale write the only way it is strict; `link_finalize_slot` and `link_delete_slot` (the component's expected generation is the slot's) are unchanged, and `link_register_safe` (the register's safe generation equals the master's) holds because the resolution is one joint step. Every use of `generation = safe_generation` for a slot (the commit steps, `finalize_start_guards_implied`) must be re-read.
- `operations_expect_safe_generation`: unchanged under the failed finalize (the rebase old to old is the identity) and under the resolution (entries and deletes are rebased as at a commit).
- `generation_hand_over` and `link_shard_copy` (`System_Shard_Copy`: the master's copy of the shard generations is the data's at the safe generation, or a generation in the ghost `system_handed`): a failed finalize hands the failed snapshot's generations to the entries behind it and to the master's copy, so the copy names a shard generation blob that no data at the safe generation records; the clause says 'the data's, or handed over by a failed finalize'. A failed delete does not hand anything over.
- `executing_queued`, `queueing`, `distinct_snapshots`: no change expected (the failed finalize is `finalize_snapshot_state` and the failed delete is `finish_delete_state` without the removal of ids).
- `link_history_sound`, `link_shard_chain`, `delete_data_sound`: Q2's superset.

The root's fault rules (D91 and D92): the root's fault clauses are in `system_guarantee`; the unresolved roots are in the root footprint and their data's indices are live indices; the root's failed write, resolution listing, read and copy are the system rule `root_fault_alone`. Restated: `root_rely` (fourth footprint conjunct), `root_protects` (unresolved blobs), `live_indices` (unresolved data indices), `system_step_root_blob_written` (a second disjunct: the copy of the resolution), `root_resolution_ok` (generations from the safe generation up only: the assumption that broke is 'nothing below the safe generation is removed', false for the cleanup of an earlier commit). Unchanged and re-proved: `link_root_data`, `link_register_safe`, `link_expected_safe`, `link_store_typed`, the removal obligation, every headline theorem. Open for the joints and the adoption: `link_register_safe` and `write_slot_exclusion` at adoption; and a candidate (not proved) for the ambiguous delete: its root lands above the safe generation, the snapshots queued behind it start from the old shard generations, the resolution adopts the delete's root, their finalizes fail once (Q1), but `removeFailedSnapshotFromClusterState` hands the failed snapshot's generations to the entries behind it, so a later snapshot's shard history can name the deleted snapshot, which the adopted data no longer names: `link_handed_copy` (copy extends the data's generation) fails when the data's generation is the delete's rewritten one (not an extension of the old). No committed data names the deleted snapshot (`delete_is_all_or_nothing`, `no_lost_updates` hold by Q1), but the shard-level history does: a leak, to be confirmed when the adoption rule is built.

The `Publish_failed` joints (D93): the two `Publish_failed` joints (`root_fail_answer_finalize`, `root_fail_answer_delete`). No invariant is restated: the answer changes no store or register, the position afterwards is `None` (so every link about a position is vacuous for it), the root's footprint only shrinks, and SIP's failure rules are the ones already proved. Statement changes are only in step-classification lemmas (D93). Headline theorems: unchanged statements, re-proved with both joints in `system_step`.

The adoption and the members (D94 to D101). The assumptions that broke and what replaced them:
- 'The register's safe generation is the SIP's safe generation and a write's expected generation is the safe one': a resolution moves the safe generation (D94). `write_slot_exclusion` is `generation <= safe_generation`; `link_register_safe` holds with the adoption a joint; `restore_task_checks` also requires `pending = generation` (A13).
- 'Only a write in flight owns data above the safe generation': `link_unresolved_roots` (every root blob above the safe generation holds the safe data, a member of `system_unresolved`, or the awaiting data of a writing operation; a nonempty set means a quiet root and `generation < pending`; a failing write has `old_data_awaiting`). The members are the new data of a failed publish (D96, D97).
- 'The master's copy of a shard's generation is the data's or handed over': `link_handed_copy` and `link_unresolved_copy` (the copy extends the generation of the data and no entry holds it, except `New_shard_generation`, D100); `link_delete_retained` and `link_delete_unheld` for a delete in flight (D101).
- 'Snapshot names in the data and the entries are distinct': `link_history_sound` still holds as stated for the data at the safe generation; `link_unresolved_sound` says the same for a member that is the data of a root blob above it. The create guard `create_name_ok` also refuses the names of members (A14).
- Rows, cleanup lists and shape of a member: `link_unresolved_rows`, `link_unresolved_cleanup`, `link_unresolved_shape` (a member is the safe data plus a fresh snapshot or minus a delete's targets).
- Unchanged in statement: every clause not listed above, re-proved with the new rules (the failure rules add a disjunct or a position-gone case to the step lemmas; none changes a clause).

## 12. The partial bulk delete

No clause was restated and none was added. The removal tails gain `removal_abandon` (a failed bulk delete: any subset of the given blobs removed, the abandoned blobs and containers dropped from the record, D102). The clauses that mention what a removal step does to the store (`system_step_store_removed`, `removal_step_store`, `removal_step_shared_cases`, `link_held_unlisted`, K2/K3, `link_held_pending_blobs`, `link_cleanup_unused`, `dropping_containers`, `live_root_blobs`, `live_used_uuids`) hold because a partial removal removes a SET of blobs each of which a record still had left and none protected, which is a subset of what the full removals remove one by one; the statements that spoke of one removed blob now speak of a set (`removed \<subseteq> removal_blobs_left entry`, `removed \<inter> system_protected = {}`). No clause says that a listed blob is gone after the tail, so none needed 'or leaked'. A leaked blob needs no orphan class: the presence clauses speak of minted uuids (`live_used_uuids`, `link_store_typed`), which stay true; the abandoned containers leave `dropping`, their index ids stay not live and minted (L3, A3). The assumption that broke: the old reading of A9 ('deletion succeeds'); what stays is JAVA-6/D81 style leakage.

## 13. The partial new blob

A non-atomic write that creates a blob can fail and leave a partial blob (`Partial_blob_content`) under its final name (JAVA-4). The clauses did not change in shape; what changed is the meaning of presence.
- `present_blobs` counts COMPLETE blobs only (content not partial); `stored_blobs` counts every stored blob (what a listing finds). Every reference clause (`references_present`, `intact`, `restorable`, `shard_generation_blob_ok`, the footprints and protected sets, the restore's `restore_protects_present`) speaks of present blobs, so the headline theorems now say 'complete'. Clauses about names, minted uuids and listings (removal records: `live_used_uuids`, the lists of the tails) speak of stored blobs: a listing finds a partial blob and the tail removes it like any other.
- The rely clauses that said 'a present blob stays stored' (`≠ None`) are unchanged: the discharge proves 'a complete blob stays complete' from `system_step_store(1)` (a step never changes a stored blob's content, it may only remove it): `footprint_present_stays`, and the rely of the restore (`rely_restore_protected_present`) is stated for present blobs. Where a proof read a content from a stored blob it now takes it from a present one, or uses `kept_content` (equal content when stored before and after).
- A replacement by `Partial_blob_content` is excluded where a blob is replaced (`rs_g5_metadata_blob_replaceable` assumes complete content; `references_present_root_write` and `intact_root_write` assume `content ≠ Partial_blob_content`).
- Assumption that broke: the old reading 'a stored blob is complete'. Not an assumption now: referenced blobs are complete by the ordering (a blob is referenced after its writer was told success, and no step changes a stored blob).
- The root generation blob is written atomically (A15): the resolution (RP-G7) lists, reads and copies only complete roots. With a non-atomic root write the Java would read a truncated `index-N`, fail to parse it (`getRepositoryData` throws `RepositoryException`, not marking the repository corrupted) and stay unable to write: not modelled.

## 14. Zombie masters

- No clause is restated: the tenure is outside `system`, and every theorem about reachable system states holds for the worlds of `System_Zombies` (`zombie_reachable_projects`).
- The clauses that said 'only the current master writes the store' (`system_step_writer`, the writers, `rely_root_roots_unwritten`, RP-R5, `rely_shard_confined`) are about steps of components, and a zombie's step is the same step of the same component without the cluster-state task: they hold unchanged.
- The rely of a removal tail that outlives its entry (DC-G2) already holds against the protected set of the state each step runs in (`removal_removes_only_unprotected`, `link_flight_removals`, K2, K3): `zombie_removal_removes_only_unprotected`.
- The takeover (`master_takeover`) resets the slot and drops the master's finalize and delete, so the old operation's writes are a zombie's (orphans and the root's in-flight set) and there is no second instance of the master-side components. Expected to change under a second instance of the master-side components: `link_finalize_slot`, `link_delete_slot`, `link_root_data` (a zombie's operation and a new one hold the write slot at the same time), `link_unresolved_*` (a candidate that lands after the adoption), `live_root_blobs` (L4), `written_roots_present`, RP-R5.

## 15. The late landing of a reported-failed root write

- New: `root_inflight_ok` (in `root_fault_clauses`): every in-flight generation is above the empty one and not above the pending generation; pending at most one above safe; references present for an in-flight generation above safe; while a write is in progress every in-flight generation is not above safe. Broken assumption: none (A17 is the new freedom).
- Restated: `root_resolution_ok` loses its three 'no root above X' clauses (a write can land late); `rp_g7_latest_is_greatest` says only the pending generation can be above `latest`; `root_written_data` is set only when the write creates the blob.
- `link_unresolved_roots` (and `unresolved_blobs_adoptable`): a root above the safe generation OR an in-flight write above it has adoptable data or awaiting data at a writing position; unresolved data implies a resolving root operation (quiet, copy, `Fail_publish`). `system_unresolved` is kept by the adoption of the safe generation.
- Extended with the in-flight data: `link_data_wellformed`, `link_generations_chosen`, `link_unresolved_sound`, `live_indices` (`inflight_data_indices`), `root_protects` (`inflight_blobs`), `root_rely` (`rely_root_inflight_stay`).
- Headline: `no_lost_updates` has the late-landing exception (stale root at a generation not above the safe one); the others are unchanged.

- Ambiguous cluster-state tasks and the retried create (D106): no new clause. The ambiguous task is a step plus `master_deposed`, and the retried create is a second create; `create_name_ok` (A14), `system_created` (A3) and the SIP name check are the guards, and `live_entries_created`, `live_fresh_snapshots`, `link_finalize_created` hold unchanged.

## 16. Clauses outside `live_set`, and aliases

- `link_root_requested` (`System_Generation_Step`): a root operation in progress has a finalize or delete awaiting its answer (`finalize_awaits`, `delete_awaits`). Proved with `link_expected_safe`; needs the write slot's single owner (`link_finalize_slot`, `link_delete_slot`).
- `link_restore_data` (`System_Restore_Rows`): unless the root's operation is failing, a delete that has sent its write has new data containing every index of every running restore (the restore's snapshot is not a target). Used by `link_restore_rows` and `dropping_containers`.
- `live_containers` (L3, `System_Live_Clauses`) is derived from `dropping_containers` (`dropping_containers_live_containers`); `link_held_pending` is `link_held_pending_blobs` and `link_held_pending_containers` together.
- `link_unresolved` is the conjunction of the member clauses of section 11 (`link_unresolved_roots`, `_rows`, `_cleanup`, `_copy`, `_shape`, `link_delete_retained`, `link_delete_unheld`); `live_set` = `live_set_held` and `link_shard_chain`, `link_success_blobs`, `link_unresolved`.

## 17. The remote reader (RR)

`lives_on sys D S` (`System_Remote_Reader`): S is in the data of a root at or above the safe generation, with the shards and references D gives it. State clause, not part of `live_set`: it is preserved along the world (`world_ok`), whose ghosts are derived from the states. Uses: `root_data_stays` (`system_step_store`, `root_kept_roots`), `system_step_generation_pending` (the safe generation moves at most to the pending one, `link_unresolved_roots`: pending at most safe + 1), `finalized_snapshot_shards_immutable`, `root_at_or_above_safe_intact` (`root_safe_generation_intact`, `unresolved_intact`, `roots_not_above_pending`), `intact_restorable`, `link_store_typed`. Assumption A18 (read finds the listed data) guards `reader_step`. Contract rows: RR-G1 to RR-G4, RR-R3, RR-R4, RP-G8, DC-G7. The state-based `delete_started` is replaced for the reader by the history `world_deleted` (a delete that finished leaves no deletion entry, while the data of an older root still names the snapshot).

## 18. The failure of a shard snapshot (M9.1)

The data node's failure event (`fail_shard_snapshot`, SH-G3) ends the record of a shard with `Shard_snapshot_failure` and the master's `update_shard_snapshot_failed` turns the INIT into `Shard_failed` (no generation, D110) and hands the shard to the next queued entry with the INIT's generation. Restated, with the assumption that broke it (the old statement assumed that a report is a success):
- `shard_settled` and `link_shard_blobs`: settled means terminal (success, failed, missing). Broke: a `snap-` blob may be written by a shard snapshot that then fails, and the status is answered with no success.
- `sip_step_active_stays`, `sip_step_init_stays`, `shard_step_report`, `system_step_snapshot_status_lost`: stated for any outcome. Broke: a result report ended the shard only with a success.
- `sip_step_chain` (the chain facts of a master step): the hypothesis excludes only a success report; the failure is a step with no new success (`shard_chain_ok_failed`).
- `completed` (every shard terminal) in place of "every shard a success": the finalize, the commit, the exclusion, the write slot, the generations (`generations_fresh_failed`), the held generations (`held_failed`).
- `chain` and `chain_before`: a failed shard stands where a success does in the order of the chain, a missing shard is left out (D111).
Unchanged by the failure (same text, re-proved): `link_finalize_results` (no result for a failed shard, `failed_shard_not_claimed`), `link_history_sound`, `link_shard_chain` (a failed shard is skipped), `delete_data_sound`, `link_store_typed`, the held-generation clauses, `live_minted`, `link_snapshot_statuses*`, `link_records_*`, and the start guards (Q2, Q3). The only shard-step lemmas that grew are the footprints (`shard_protects_fail`) and the frame of the store (`fail_shard_snapshot_effect`: at most one blob, in the container of the failed shard).
M9.2. `mark_shard_missing` (a queued shard of an entry becomes `Shard_missing`, event none, only while no delete executes: `executing_queued` is unchanged) and the node's departure `abandon_shard_snapshot` (a fifth sub-rule of `fail_shard_snapshot`: any record or none ends, no blob effect; its master side is `update_shard_snapshot_failed`). Statements changed: `fail_shard_snapshot_effect` (the record is only constrained when it exists, and a missing record means the store is unchanged), `guarantee_after_failure_general` (the target of the record only when it exists). New lemmas: `queueing_update_missing`, `generations_fresh_missing`, `held_missing`, `chain_missing`, `shard_chain_ok_missing`, `has_init_missing`. Every `sip_step` case analysis gained the missing case (a queued shard removed from the chain: the sortedness, the queued-follows-active and the hand-over clauses hold for the sub-list, and no entry is handed anything) and every `fail_shard_snapshot` analysis the abandon case. No other clause changed; `failed_shard_not_claimed` now speaks of a reachable missing status. Not modelled: the late writes of the departed node (A19, D117) and a zombie's late report (no step).


## 19. The abort (M9.3, D119 to D120)

The delete-request rules abort the target entries (`abort_entries`) and drop queued shards from the chains (`drops_queued`). Restated by a lemma about `abort_entries` instead of a rule case: `queueing` (`queueing_drop_queued`), `generations_fresh` (`generations_fresh_abort`), `shard_held` (`held_abort`), `write_slot_exclusion` (`write_slot_exclusion_abort`), `executing_queued` (`abort_entries_queued`), `delete_excludes_work`, `distinct_snapshots`, `shard_chain_ok` (`shard_chain_ok_abort`), `chain_facts` (`chain_facts_abort`), `entry_grows`, `entry_settled`, `entry_started`, `has_active` and the published statuses (`abort_entries_init`). No clause changed its statement.


## 20. The clone (M10.1, D124 to D125)

A clone entry is an entry with `clone_source = Some source`; its keys are shards of the source (`create_source_ok`, a guard of the create), and the source is in the safe data. Nothing else about the entry differs: its shards run the same statuses, chain and finalize. What the clone changes:
- `sip_g7_clone_of_deleted_refused`, `sip_g7_delete_of_clone_source_refused`: a snapshot named by `clone_source` of an entry is not a delete target (`delete_request_allowed`), and a delete entry that holds the source blocks the create (`create_snapshot` guard).
- the shard record has two more positions; every function on `shard_snapshot` (target, written, uuids, blobs, relied blobs, read blobs, `shard_position_ok`, entries agree, history, previous, generation) has the two equations. `primrec` over `shard_snapshot` accepts a missing equation silently, so each was checked by name.
- `Clone_write_generation` holds `files` listed by the history (`shard_record_sound`: `files \<subseteq> listed_files history`), so the generation blob it writes is sound, and `shard_step_flight` (the in-flight generation blob of the held-generation links) has the clone's blob as a case with no new files.
- the `INIT` status of a clone shard has the `Clone_shard_status` companion, so `start_shard_clone` and `start_shard_snapshot` are exclusive (the status carries the source or does not).
Unchanged: the statements of the system theorems, the live set, the links. Their proofs gained cases for the two positions.



## 21. The repository cleanup (M10.2, D126)

One rule, `repository_cleanup_list` (participant Removal), no store write and no SIP move. `repository_cleanup_ready sys old` is its guard (entry open for the safe generation, finalize and delete at rest, no root write, `pending = generation`, the data at the safe generation is `old`); the list is `repository_cleanup_removals store old safe held` (stale root blobs of `Repository_Data_Remove.stale_root_blobs` over the present root blobs, the listed containers the data does not name and the master does not hold). Clauses that needed a case: `live_used_uuids`, `live_fresh_snapshots`, `live_root_blobs` (helpers `cleanup_list_blobs`, `cleanup_list_fresh`, `cleanup_ready_entries` in `System_Live_Clauses`), `link_held_unlisted` and `link_held_containers` (`removal_step_shape` has a fourth disjunct), `dropping_containers` (`cleanup_dropped`, `cleanup_dropped_ok`, `system_step_removal_left` gained `cleanup_dropped sys`; `dropping_containers_step` takes `link_store_minted` and `link_restore_rows`). 15 other theories gained a case that does not touch the clause (a removal-only step). The theorems at the headline are `repository_cleanup_list_unreferenced`, `repository_cleanup_containers_unprotected`, `repository_cleanup_keeps_restorable_blobs`.

### M11.2: the takeover with an operation in flight

`link_handed_copy` and `link_unresolved_copy` say `copy_related` (equal to the master's copy, or the copy extends it and no entry holds it, or a completed entry holds `Shard_success g` with no earlier entry having a success at the key). `link_finalize_data` is unchanged: the finalize read step requires the snapshot absent from the data. A21 (`takeover_allowed`) is used by `link_unresolved_copy_step` (the takeover with a finalize in flight: the finalized entry is the holder). Assumption table: README section 3, A21.


## M12.1 (D136, D137)

`link_finalize_data` (System_Shard_Copy): at `Write_snapshot_metadata` a snapshot already in `existing` has `results_listed existing results`; at `Await_publication` `finalize_data_from_entry` says `new_data = finalize_add_snapshot ...`, with the same guard. `link_unresolved_shape`: the data of a failed write is `finalize_add_snapshot` of some snapshot on the data at the safe generation, or a delete's removal. `System_Metadata_Whole.snapshot_metadata_whole` is a theorem over `system_reachable`, not a link. `System_Data_Agreement.data_agreement` (also over `system_reachable`, not a link) says: every datum in play (`data_play`: the index blobs, the root writes in flight, the data the finalize and the delete hold) lists only created snapshots; an entry whose snapshot a datum lists is completed and the datum lists the generations the entry names (`results_listed`); and no entry before such an entry has a success at a shard where it has one, except the entry that is being finalized for the first time (A21 carries this across a takeover). Consequence `finalize_guard_implied`: the guard of `finalize_read_existing_data` always holds.

## 10. Several repositories

Every invariant of this document is a statement about one repository's system. In a world of repositories keyed by `project_repo` each holds in every repository of every reachable world (`repositories_reachable_local`), because a world step moves one repository and leaves the others as they were. The only new assumption is the layout hypothesis A7 (`container_paths_disjoint`).

## 11. Format versions and store types

`Repository_Format` and `Blob_Container_Store_Types` hold no invariant of the system state: no theory of the system imports them, the system state has no version, and the finalize rule is not parameterized by the store type. They state, at the data level, what the system theorems assume: the format arithmetic (A24: every write is at the one format at which it loses nothing, `entry_version_lossless_after_delete` is the gap, JAVA-18) and the store types (A23 is the theorem `atomic_replace_guard` for atomic stores, a hypothesis for `Delete_then_write`; A15 is `write_root_blob_atomic`). Likely to change if a version field is added to the entries and the data (OPEN-14): the entry's version would then be an invariant of each entry and a guard on the finalize.

## 12. The full-cluster restart (M16.1, D147)

The restart `system_restart` (rule `full_cluster_restart`) leaves entries, deletions, cleanup, restores, statuses and the master's finalize, delete and root write empty (a root write in flight joins `root_inflight`, its data `system_unresolved` as in a takeover) and keeps the store, the register and the ghosts. Each link holds after it: those about entries, statuses, restores and shard records are vacuous; those about the data and the unresolved set carry over from the takeover (`restart_twin`); `link_handed_copy` and `link_shard_copy` need the copy to move to the chain's end (`restart_copy_extends`, `restart_copy_extends_success`, `restart_copy_extends_holder`, `copy_related_restart`, `restart_not_held`); `link_unresolved_copy` and `data_agreement` follow. It adds no assumption. Its one guard, that no shard record runs, loses no execution: a restart with a record running is the node's `abandon_shard_snapshot` of each record (a step at any time that ends the record and answers the status, which the restart empties anyway) followed by the restart; the late writes of such a record are A19. Likely to change: the registration of a repository (OPEN-13) and the late writes of a former life into a re-registered container (A17, A19, A22), which are not modelled.

## 13. The repository object's view (`System_Repository_View`)

`view_world_ok world`: the system is reachable; `state_roots` of the current state are in the ghost `view_roots` (every root of every state so far); `roots_consistent`: a root of `view_roots` at or above the safe generation is present with the same data (`root_data_stays`, `system_step_safe_generation`); the cached pair is in `view_roots` (the view is never ahead of the store). Preserved by `view_world_ok_step` for the system's steps (ghost grows, cache unchanged) and each view step. Contract rows RV-G1 to RV-G5, RV-R1 to RV-R4; assumption A25 (`create_task_checks`).
