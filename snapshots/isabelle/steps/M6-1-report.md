# M6.1 report (in progress: Part 0 partly done; the step continues under the same id)

## Done and committed
- **SH-G6 at the component** (D71). `Upload_data` and `Report_result` carry the history ghost (`shard_snapshot_files`). `record_entries_agree` now says: the generation blob written is `with_added_snapshot history name files` and `history name = None`.
  `write_generation_blob` gained the Java's duplicate-name abort (`history (snapshot_name_of snapshot) = None`). All of `Shard_Snapshotter_*` and the `System_*` theories that match the two constructors were adapted (about 120 sites); full build green.
- **System link of the history** (`System_Snapshot_Status_Records`): `history_follows`, `record_history`; `record_previous_ok` holds at all four positions: the history of a record whose entry has `Shard_init p` is the content of the generation blob `p`
  (empty for `New_shard_generation`); `link_records_init` (already in `live_set`) now carries it to `Upload_data` and `Report_result`. Preservation: `history_follows_stays`, and the `other` case of `link_records_init_step`.
- **WIP (not in ROOT, committed): `wip/System_Shard_History.thy`**, builds in the fast loop: `generation_entries`, `generation_extends` (map_le of the entry maps), `success_files`, `shard_chain_ok` (a recursion over the entries with the running generation, starting at the master's copy),
  `link_shard_chain`, the lemmas `shard_chain_ok_append`, `_hand_over`, `_no_success`, `shard_chain_end_latest`, `generation_extends_report`, and **`shard_chain_ok_report`**: the step of `shard_result` (`update_shard_snapshot_status`) keeps the chain.

## Plan for the rest of Part 0 (what a fresh agent does, in order)
1. Clause `link_shard_chain` (+ `link_history_sound`, below) as new conjuncts of `live_set`: rename the definition in `System_Flight_Removals` to `live_set_held`, put the new theory after it (before `System_Closure`), define `live_set` there; `System_Closure.live_set_step` splits the conjunction.
2. Remaining steps of `link_shard_chain`: create (`create_snapshot` appends an entry with `initial_shard_status`, never a success); `finalize_snapshot_done` (entries become `rebase_entries (map (rewrite_generations F) before @ after)`, the copy becomes F's success): needs transitivity of
   `generation_extends` along the chain, which needs presence of every generation of the chain (K1 `link_held_ok`; `generation_extends` is conditional on the blob being present); `publish_delete_snapshots` / `finish_delete_snapshots`: no entry has a success while a delete executes (SIP: a delete starts only when no entry is writing, and queued statuses need an active one),
   so the chain is vacuous; to be stated as a SIP fact. Store steps: contents of present blobs never change (`system_step_store`); snap-blob presence is the open point (item 5).
3. `link_history_sound`: `repository_data_at store safe = Some data -> delete_data_sound store data`. Steps: finalize commit (`finalize_add_snapshot`: for S the shard generation is S's success, covered by `success_files`; for an older snapshot T the generation is `g_F`, and `entries(c) <=m entries(g_F)` by the chain,
   so T's entry survives; `history_sound` is monotone along `<=m`); delete commit (the delete's own position invariant `history_sound new_data` of `Await_publication`). `inj_on snapshot_name_of (snapshots data)` needs a **name guard at create** (the Java's `ensureSnapshotNameAvailableInRepo` also checks the repository data, the model's `create_snapshot` checks only the entries) in `sip_alone`,
   as `create_indices_ok` is, plus the link: names of entries and of the data's snapshots are disjoint.
4. Remove the three guards: the facts become hypotheses of the component lemmas that used them (`Finalizer_Steps`, `Delete_Snapshots_Steps/_Rely/_Writes`, `System_Listed_Steps.finalize_results_gap`) and the system step lemmas supply them from the clauses; `finalize_results_covered` follows from `success_files` (children of an absent blob are empty), `finalize_results_ok` from K1 and `success_files`.
5. Open point for `finalize_results_ok`: that the shard-level `snap-S` blob of an entry's success is never removed before the finalize starts. No footprint protects it in that window. The removal lists never name it if `S` is not a delete target (targets are in the safe data, entries are not: a new link `entries and the safe data are disjoint`, true because S enters the data only at the commit that removes the entry) and the container is preserved (`entry_indices`).

## Guard audit (classified from the code and contracts; none removed yet)
| Guard | Where | Kind | Action |
| --- | --- | --- | --- |
| `delete_data_sound` | `delete_start`, `delete_position_ok` | assumption in disguise | to prove (steps 1 to 4) |
| `finalize_results_covered` | `finalize_start` | assumption in disguise | to prove (steps 1, 2, 4) |
| `finalize_results_ok` | `finalize_start` | assumption in disguise (needs item 5) | to prove |
| `intact expected` | `finalize_start`, `delete_start` | consequence of an invariant (root protocol guarantee that the register's generation is intact, plus `link_register_safe` and `link_expected_safe`) | removable like the three; not done |
| `targets <= snapshots old` | `delete_start` | consequence of an invariant (`link_delete_targets` is in `live_set`) | removable; not done |
| root `meta-`/`snap-` blobs absent | `finalize_start` | consequence of A3 and `live_fresh_snapshots` (L1b) | removable; not checked |
| `targets <> {}` | `delete_start` | faithful Java condition | keep |
| status published | `start_shard_snapshot` | faithful (the task comes from the master's status) | keep |
| `history name = None` | `write_generation_blob` | faithful Java condition (duplicate name abort), added here | keep |
| `reused <= listed_files history` | `write_generation_blob` | modelling choice, over-approximates the Java | keep |
| `create_indices_ok`, `restore_starts_safe`, `event_snapshots disjoint system_created` | `system_step` | explicit assumptions A11/JAVA-10/12, JAVA-9, A3 with written reasons | keep |

## Not done
The clause set in `live_set`, the guard removals, the use-case theorems (`System_Create_Safety`, the table of statements) and the comparison with `Safety.thy`. No `JAVA_ISSUES.md` entry: the model lacked the Java's name check against the repository data at create (see step 3); it is a modelling gap, not a Java issue.

Build command: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`
