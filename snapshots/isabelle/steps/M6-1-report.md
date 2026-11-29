# M6.1 report (in progress: Part 0 mostly done, Part 2 begun; the step continues under the same id)

## Done and committed (all in ROOT, full build green)
- **SH-G6 at the component** (D71): history ghost in `Upload_data`, `Report_result`; `record_entries_agree`; `write_generation_blob` aborts on a duplicate name. System link `history_follows`/`record_history` in `link_records_init`.
- **The shard chain is a clause of `live_set`** (D72). `System_Shard_History` (after `System_Flight_Removals`): `generation_entries`, `generation_extends`, `success_files` (also: the success generation is `Shard_generation uuid`), `shard_chain_ok`, `link_shard_chain`, and `link_shard_chain_step`
  for every step: `sip_step_chain` (create, finalize commit via `shard_chain_ok_finalize`/`shard_chain_ok_rewrite`, delete commit and end via `executing_queued`, all others), `shard_chain_ok_report` (shard result), `chain_transfer` and `shard_chain_ok_mono` (store steps: `system_step_generation_stays`, `system_step_snapshot_blob_stays`
  from `store_new_blob` and `link_records_init`; K1 for presence). `live_set = live_set_held (the old live_set) /\ link_shard_chain`; every `live_set_def` use now also unfolds `live_set_held_def`.
- **Name check at create** (D72): `System_Steps.create_name_ok`, a premise of `sip_alone`: the name of a create is not a name in the data at the safe generation (Java `ensureSnapshotNameAvailableInRepo`, `SnapshotsService.java:2132`). Positional `sip_alone(6)` is now `sip_alone(7)`.
- **Guard `finalize_results_covered` removed** (D73): `chain_covered` (chain + K1), used in `System_Listed_Steps`.
- **`link_success_blobs`** (new `live_set` clause, `System_Success_Blobs`, which now defines `live_set = live_set_held /\ link_shard_chain /\ link_success_blobs`): the shard-level `snap-` blob of an entry's success is present (the report, `record_entries_agree`; no removal list names a snapshot with an entry, L1b). With K1 and `chain_covered`: `chain_results_ok`.
- **`System_Create_Safety.finalize_start_guards_implied`**: every finalize request the master can send in a reachable state has `expected` = the safe generation, intact, and complete (`finalize_results_ok`) and covered results: the two guards exclude no execution. They stay in the start rule only because the position invariants of the finalizer are stated from them (see D73).
- **Part 2, first theorems** (`System_Create_Safety`, from `system_guarantee_and_live_set`): `repository_never_corrupted` (data at the safe generation is `intact`; the monolith says the register's generation: same, via `link_register_safe`), `index_blobs_write_once` (same), `blobs_never_overwritten` (same),
  `generation_monotonic` (same, for the safe generation, a step lemma), `blobs_immutable` (a present blob keeps its content until a removal deletes it: for every blob, so it covers the root `snap-`/`meta-` and shard `snap-` blobs; weaker than the monolith's `finalized_snapshot_blobs_never_change` only in allowing removal of an unreferenced blob).

## Guard audit (state)
| Guard | Kind | Status |
| --- | --- | --- |
| `finalize_results_covered` | was assumption in disguise | **proved and removed** (D73) |
| `finalize_results_ok` | consequence of invariants | **proved implied** (`chain_results_ok`, `finalize_start_guards_implied`); kept in the start rule as the source of the position invariants (removing it needs a rely-form conjunct in the finalizer contract, D73) |
| `delete_data_sound` | assumption in disguise | open: `link_history_sound` (below) |
| `intact expected` (finalize, delete start) | consequence | **proved implied** for finalize (`finalize_start_guards_implied`); delete: same argument (`sip_step_send_delete`), not stated |
| `targets <= snapshots old` | consequence of `link_delete_targets` | not done |
| root `meta-`/`snap-` blobs absent (finalize start) | consequence of A3 and a link not yet stated (a blob of S exists only if a finalize of S ran) | open |
| `targets <> {}`, status published, `history name = None`, `reused <= listed_files history` | faithful Java conditions / modelling choices | keep |
| `create_indices_ok`, `create_name_ok`, `restore_starts_safe`, `event_snapshots disjoint system_created` | explicit assumptions A11/JAVA-10/12, JAVA-9, A3, D72 | keep |

## Not done, in order, for the next agent
1. **`link_history_sound`** (`repository_data_at store safe = Some data -> delete_data_sound store data`). Steps: (a) every step that keeps the safe generation: `delete_data_sound_stays` (Delete_Snapshots_Rely) with `blobs_kept (referenced_blobs data)`, from `repository_never_corrupted`-style intactness before and after (needs `root_guarantee` of sys', available from the closure lemmas in `System_Closure`)
   and `system_step_store(1)`; (b) delete commit (`root_publish_delete`): the delete's `Await_publication` position invariant (`delete_position_ok`, `inj_on` and `history_sound` of `new_data`); (c) finalize commit (`root_publish_finalize`): needs `new_data = finalize_add_snapshot snapshot results metas existing` as a conjunct of `finalize_position_ok` at `Await_publication` and `Emit_cleanup_list`
   (new component conjunct; created at `finalize_send_write_index_gen`, line about 288 of `Finalizer_Contract`), `existing` = the data at the safe generation (slot held, `link_expected_safe`, `link_finalize_copy`), and for each shard of S and each older snapshot T: `shard_chain_ok_extends_end`/`generation_extends_trans` give the entry of T in `g_F` (K1 for presence).
2. **Names**: the link "names of the entries and names of the snapshots of the data at the safe generation are disjoint, and entry names are distinct" (create: `create_name_ok` + the rule's own check; finalize commit adds `name F` and removes the entry; delete commit shrinks the data), then `inj_on snapshot_name_of (snapshots data)` follows; combine with 1.
3. Remove the guards `delete_data_sound`, `finalize_results_ok` as in D73 (or keep them with a redundancy lemma and say so), prove the remaining audit rows (`targets <= snapshots old`, root blobs absent).
4. **Part 2 remaining**: `created_snapshot_restorable`, `no_lost_updates` (needs ghosts or definitions for `finalized` and `delete_started`: the data at the safe generation containing S, a deletion entry naming S), compared with `Safety.thy`.
5. Update `steps/README.md` to done when 1 to 4 are finished, `doc/contracts/status.md`, the digest, and regenerate the theory index.

Build command: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .` (last line: `Finished Snapshots`).
