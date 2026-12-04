# M5.6 report: discharging the system obligations (partial)

Partly done. 21 of the 27 obligations are theorems; six stay as hypotheses of `system_obligations`, so `system_closure` is **not yet unconditional**. Everything builds clean, no `sorry`, no `JAVA_ISSUES.md` entry.
Commits: `0cb44d5` (SH confinement weakened), `b08e940` (`System_Writers`), `aa3235e` (`System_Discharge`, locale trimmed), `90c255f` (markers), then this one (`system_dc_g2`, documents).

## Changes to existing theories (statement comparison, D20)
- `Shard_Snapshotter_Contract`: `rely_shard_confined` takes the records. Before: any blob of a shard container is unchanged or removed. After: unchanged, removed, or (absent before, a shard generation blob with a used UUID after
  that no record reads). `record_read_blobs` moved here from `Shard_Snapshotter_Footprint`. `shard_rely` text unchanged apart from the argument.
- `Shard_Snapshotter_Rely`: `rely_kept` needs the blob present before, new `rely_kept_not_generation`; `generation_ok_after_rely` and `snapshot_ok_after_rely` assume the confinement for present blobs only. The statement of
  `shard_guarantee_after_rely` is unchanged; its proof takes the UUID of a new generation blob from the conjunct.
- `Shard_Snapshotter_Footprint`: `shard_protects_stable_after_rely` reproved (statement unchanged, `rely_shard_confined` has the new argument). No other statement changed.

## New theories
- `System_Writers` (871 lines): `system_step_writer` (a step changes the shared part through one writer or none), per-writer facts (`shard_step_store`, `root_step_store`, `delete_step_fresh`, `removal_step_store`, `*_step_chosen`,
  `record_read_uuid_used`), and `system_step_store`: for a step from a state with every guarantee, each present blob is unchanged or removed by the tails outside the protected set, each new blob is of the writer's kind,
  the used UUIDs grow, no overwrite, every UUID-named blob has a used UUID.
- `System_Discharge`: the theorems below, `marker_generation_stays`, and `system_dc_g2` (DC-G2 for the system: a step changes no protected blob that is present, and only the tails remove).

## Obligations: how each was discharged
| Obligation | By |
| --- | --- |
| `shard_fresh`, `finalize_fresh`, `delete_fresh` | `system_step_store` (chosen grows, no overwrite, UUID-named blobs used) |
| `root_register_unchanged` | `system_step_frame_metadata` |
| `root_roots_unwritten`, `finalize_metadata_unwritten` | new blob kinds (`new_blob_written`), `metadata_blob_not_shard` |
| `root_blobs_write_once`, `finalize_blobs_write_once`, `delete_blobs_write_once` | `system_step_store` (present blobs unchanged or removed) |
| `shard_confined` | new blobs: only the delete's, with a UUID it had not used; records read blobs with used UUIDs (`record_read_uuid_used`) |
| `shard_history_stays`, `root_roots_stay`, `root_safe_data_stays`, `root_references_stay`, `finalize_*_stay` (3), `delete_expected_stays`, `delete_references_stay`, `restore_protected_present` | the `*_stays_iff_protects` lemmas, footprint inside `system_protected`, `system_dc_g2` |
| `restore_shard_snapshots_unchanged` | footprint present (restore guarantee) and `system_dc_g2` |
| `shard_markers` | derived from `obligation_marker_published` and the protected marker blobs (`marker_generation_stays`) |

## What remains (hypotheses of `system_obligations`)
1. `obligation_marker_published`: when the master publishes an `INIT` marker, the snapshot id has no shard-level blob and the previous shard generation blob is intact.
2. `obligation_removal_listed_blobs_unprotected`, 3. `obligation_removal_container_blobs_unprotected`, 4. `obligation_removal_containers_unwritten`.
5., 6. `obligation_removal_finalize_list_unprotected`, `obligation_removal_delete_list_unprotected` (not conjuncts, unused by the closure).
All six are one live-set invariant. What is on a removal list (or in a dropped container) is dead: no blob a later footprint can contain. Each new footprint term (a restarted shard snapshot, a finalize or delete,
a restore, a published marker) names blobs that are old and already protected, or new with fresh UUIDs, or derived from a snapshot id (`snap-`, `meta-`, shard-level blobs), which is where A3 for snapshot ids
and JAVA-8 enter. Stating it needs a link between the master's entries (`Shard_init` generations, snapshot ids), the repository data and the lists of the removal records. It was not started. A proof by
cases over the writers (the style of `System_Discharge`) then closes the three rely obligations. Footprint growth lemmas (`shard_protects_start` and the like, per component) give the cases. Whether a snapshot
id can be reused while a removal of its old blobs runs is not excluded by the model as it stands and may need an assumption or expose JAVA-8 as a safety bug.

## Findings
- The system layer needed only guarantees and DC-G2 for 21 obligations; the writers' facts were mostly in the component theories already (`finalizer_step_store`, `delete_step_store`, `step_frame`).
- `System_Invariant` is the monolith's theory (it imports monolith theories) and was not extended; the live-set invariant belongs in a new theory.
- `process_theories` needs `timeout=100` here (an early command takes 30 s or more); a simp lemma `finalize_store (finalize_view s) = system_store s` makes `simp` loop if the opposite equation is also given.

## Size and build
`System_Writers` 871 lines, `System_Discharge` 547, `System_Obligations` 160. The session now takes 1:35.
`cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .`
final line: `0:01:39 elapsed time, 0:01:36 cpu time, factor 0.97`.
