# M5.5 report: the system, its views and the closure theorem

Done. Commits `12c6672` (`System_State`), `630b784` (`System_Views`), `ee5738c` (`System_Steps`), `cb61b0e` (`System_Frame`), `a3f97c3` (`System_Obligations`), `3058350` (`System_Closure`), `4c2ef73` (`ROOT`, layout, status); this report follows.
No component, framework (`Rely_Guarantee`, `Contract_Events`) or monolith theory changed, so **no framework change**. The joint event is generalised to n participants inside the step relation, not in `Contract_Events` (D8). No `sorry`. No `JAVA_ISSUES.md` entry.

## State and views (`System_State`, `System_Views`)
One flat state `system`: the seven local states, each exactly the component's own type, and one shared part `system_common :: system_shared` (extends `repository_ghosts`).

| Component | Local state | View of the shared part (injection writes) |
| --- | --- | --- |
| SIP | `sip_state` | none (`unit`) |
| SH | `shard_records` | `shard_shared` = store, markers, ghosts (all three) |
| RP | `root_local` | `root_shared` = store, register (both) |
| FN | `finalize_local` | `finalize_shared` = store, ghosts, shard results (not results: read only) |
| DC | `delete_local` | `delete_shared` = store, ghosts (both) |
| removal | `removal_local` | `protection_view removal_shared` = store, and the locals of SH, RP, FN, DC, RS with register and markers (store only) |
| RS | `restore_local` | `restore_shared` = store (store) |

Shared part: `system_store`, `system_metadata` (RP alone writes), `system_markers` (SH removes, the master publishes), `system_results` (the master records a shard's reported generation, FN reads), `chosen_uuids`, `overwrote_blob`.
Views and injections: `shard_view`/`shard_inject`, ..., with `*_view_inject` (view after injection is the injected value). The protected set is `system_protected` = footprints of SH, RP, FN, DC, RS plus `marker_blobs`; `system_protected_views` gives it on the real views; `system_protected_shrink_on_removal` (needs a new `restore_protects_removed`, proved here) instantiates `removal_tails` as `system_removal`. DC-G2 is **not** proved; `protected_blobs` is a definition only.

## Step relation (`System_Steps`) and joint events
`system_step participants sys sys'`, 8 single rules (SIP alone: create, delete request, cleanup, internal; `publish_markers`; SH, RP, FN, DC, removal, RS internal) and 12 joint rules:
SH+SIP report (and the result record); SIP+FN finalize request; FN+RP and DC+RP `Write_index_gen`; RP+FN and RP+DC `Published` (the RP commit writes the register, the other side none); FN+SIP finalize report; SIP+DC delete request; DC+SIP `Delete_done`; FN+removal and DC+removal list emission; RS+SIP restore marker.
`system_initial` = every component initial; `system_guarantee` = the seven guarantees on their views. Frame (`System_Frame`): `system_step_frame_locals` (idle components keep their local state), `_metadata`, `_results`, `_markers`, `system_step_removal_alone_view`.

## Closure (`System_Closure`)
`system_closure` (reachable, all guarantees, any step, then all guarantees), `system_guarantee_holds` (every reachable state), in locale `system_obligations`. A component that moves keeps its guarantee by its own `*_step_guarantee` (`*_moved`); one that does not keeps its local state (frame) and its rely holds by the obligations, then `*_guarantee_after_rely`. For the removal side of `finalize_list`/`delete_list` the protected set shrinks because the emitting position's footprint is empty (`finalizer_emit_protects`, `delete_emit_protects`).

## Obligations (the M5.6 work plan). Form: `others_step C sys sys' ==> rely_conjunct` (a step from a reachable state with all guarantees, C not moving)
| Obligation (`obligation_...`) | Contract | Discharged by | Expected proof |
| --- | --- | --- | --- |
| `shard_history_stays` | SH-R1 | removal DC-G2, footprint | `rely_shard_history_stays_iff_protects`; only a removal removes a blob and a listed blob is outside `system_protected` |
| `shard_confined` | SH-R3, SH-G2 | **false, see below** | |
| `shard_markers` | SH-R2, R3, SIP-G2 | SIP, FN, DC | a published marker is of a fresh snapshot id (snap blob absent, A3, JAVA-8), a record's marker stays until its report, a marker's generation blob is intact (FN-G1, DC-G5, SH-G6) |
| `shard_fresh` | SH-R5, A3 | FN, DC | each writer adds its UUIDs to `chosen_uuids`, no overwrite (their guarantees) |
| `root_register_unchanged` | RP-R1, R5 | frame | `system_step_frame_metadata` |
| `root_roots_unwritten` | RP-R5 | SH, FN, DC | their writes are shard-container or metadata blobs, never `index-N` |
| `root_blobs_write_once` | RP-R2 | BC-G3, SH, FN, DC | `overwrote_blob` stays false |
| `root_roots_stay`, `root_safe_data_stays` | RP-R4, G5 | removal (DC-G2) | `root_rely_stays_iff_protects` with the removal guarantee |
| `root_references_stay` | RP-R3 | FN-G2, DC-G1/G2 | the write's data is in the FN or DC footprint (`*_protects`) |
| `finalize_shard_results_stay`, `_expected_stays`, `_references_stay` | FN-R1, R2, FN-G2 | removal, SH-G1, RP-G5 | `finalizer_rely_stays_iff_protects` with the removal guarantee |
| `finalize_metadata_unwritten` | FN-R3, R4 | SH, RP, DC, SIP-G5 | writers' blob kinds |
| `finalize_blobs_write_once`, `finalize_fresh` | FN-R5, A3 | SH, RP, DC | as `shard_fresh`, `root_blobs_write_once` |
| `delete_expected_stays`, `_references_stay` | DC-R1 | removal, RP-G5, SIP-G3 to G5 | `delete_rely_stays_iff_protects` |
| `delete_blobs_write_once`, `delete_fresh` | A9, A3 | SH, FN, RP | as above |
| `removal_listed_blobs_unprotected` | DC-G2, R4, R6 | FN-G5, delete list, A3, RP-G5/G6 | a listed name never becomes protected; the fixed-but-unemitted list is a virtual record (D15, D18) |
| `removal_container_blobs_unprotected`, `removal_containers_unwritten` | DC-G6, R6 | A3 for index ids (D13), SIP-G3, SH-G2 | no step writes into a dropped container |
| `restore_protected_present`, `restore_shard_snapshots_unchanged` | RS-R3, R4 | removal, SIP-G7, BC-G3 | footprint kept by the removal guarantee; snapshot blobs written once |
| `removal_finalize_list_unprotected`, `removal_delete_list_unprotected` | DC-G2 | FN-G5, DC list | not a rely conjunct: the receive guard holds at the emission (the step is not blocked); unused by the closure |

## Findings (flagged, nothing changed)
- **`rely_shard_confined` is false against the delete.** `delete_write_shard_generation` creates a `Shard_generation_blob` in a shard container, which the conjunct forbids ("absent stays absent for any blob of a shard container"). `obligation_shard_confined` therefore cannot hold in a reachable state with a delete rewriting a shard, so the locale is unsatisfiable until the SH rely is weakened (confine only the snap and data blobs and the generation blobs of records and markers) and `shard_guarantee_after_rely` reproved. M5.6 must do this first.
- **Commit and the master's update are two steps.** The RP commit writes the register at `Published`; the master's entries and safe generation change at the finalizer's report. For that interval the register is ahead of `safe_generation`. The write slot is held, so nothing starts, and SIP rebases at `Finalize_done`. The brief's three-sided commit (RP, FN, SIP) is these two joint events.
- **Cleanup.** The repository cleanup is not a component; its `Cleanup_done` is a step only with the expected generation (`sip_local_event`).
- Markers are published by their own step (`publish_markers`), after the entry is started (asynchrony of cluster-state application).
- Removal receive guard is evaluated on the state before the emission, where the emitter's footprint is empty (D18).

## Size and build
Six theories, 1644 lines (115, 435, 365, 336, 160, 233 after the formatter). The six add 5 s to the session.
`cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .`
final line: `0:01:36 elapsed time, 0:01:34 cpu time, factor 0.97`. The closure proof is not suspiciously easy only because it is by cases over the step rules; it is short because the obligations carry the cross-component content, and one of them is false (above).
