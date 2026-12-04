# M6.1 report (done)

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

## Finished in the last run (all in ROOT, green)
- `System_Sound_History`: `link_history_sound` and `history_sound_at_safe_generation` (reachable-state induction, D75: it is not a `live_set` clause because its step needs the guarantees after the step), `delete_start_guards_implied`.
- `System_Snapshot_Safety`: `created_snapshot_restorable`, `finalized_stays`, `no_lost_updates`, `finalize_start_blobs_absent`; `finalized`/`delete_started` defined from the state.
- `finalize_data_from_entry` extended (argument `existing`, snapshot new, built data).

## Final guard audit
| Guard | Kind | Result |
| --- | --- | --- |
| `finalize_results_covered` | assumption in disguise | proved and removed (D73) |
| `finalize_results_ok`, `intact expected` (finalize) | consequence | proved implied (`finalize_start_guards_implied`) |
| root `meta-`/`snap-` blobs absent (finalize) | consequence | proved implied (`finalize_start_blobs_absent`, from `link_store` and the idle finalizer) |
| `delete_data_sound`, `intact expected` (delete) | consequence | proved implied (`delete_start_guards_implied`) |
| delete `targets <> {}`, `targets <= snapshots old` | master input not tied to the data | recorded assumption: Java resolves names against the repository data (`SnapshotsService`), `removeSnapshots` refuses a missing snapshot; failure not modelled |
| `history name = None`, `reused <= listed_files history`, status published | faithful Java conditions | keep |
| `create_indices_ok`, `create_name_ok`, `restore_starts_safe`, `event_snapshots` disjoint | explicit assumptions A11/JAVA-10/12, A3/JAVA-8 | keep, reasons in status.md |

## Statements against the monolith (`Safety.thy`)
| System theorem | Monolith | |
| --- | --- | --- |
| `repository_never_corrupted`, `index_blobs_write_once`, `blobs_never_overwritten`, `generation_monotonic` | same names | same (register generation = safe generation, `link_register_safe`) |
| `blobs_immutable` | `finalized_snapshot_blobs_never_change` | weaker only in allowing removal of an unreferenced blob; for every blob |
| `created_snapshot_restorable` | same | stronger: no delete premise; `finalized` = in the data at the safe generation, defined from the state |
| `finalized_stays` | `finalized_in_safe_data` / the history | same content, by one step, until a `Delete_started` entry names the snapshot |
| `no_lost_updates` | same | different form: about each root blob written (its data contains every finalized, not delete-started snapshot); with `finalized_stays` the same content, no ghost of the finalization generation |

The delete's targets condition is the only assumption left from D70. Build: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .` (last line `Finished Snapshots`).
