# M3.1 report: snapshot names, and the shard generation blob keyed by name

## What was built (each its own commit after a full build)
- `Identifiers`: `typedecl snapshot_name`, `consts snapshot_name_of :: snapshot_id => snapshot_name` (unspecified, so every
  result holds for every assignment of names; `snapshot_id` and its proofs are untouched).
- `start_snapshot`: the name is not that of a snapshot in the safe data nor of one in progress.
- `repository_data_consistent` gained `inj_on snapshot_name_of (snapshots data)` (`add_snapshot_names_distinct`, and
  `add_snapshot_consistent` takes the fresh-name hypothesis). `in_progress_not_in_repository` now says the in-progress
  snapshot's *name* is not among the names of the safe data (implies the old statement); its four proofs were adapted.
- `Repository_Data`: `shard_snapshot_files` (= `snapshot_name => data_file set option`), `Shard_generation_content` holds it,
  `listed_files` (union), `with_added_snapshot` (map update), `entry_includes`. Everything that only cares which files are listed
  (`blob_children`, `shard_generation_blob_ok`, integrity clauses) uses `listed_files`, so `reachable_blobs`, `intact`,
  `restorable` needed no change in their text.
- Rules: the history in `Write_shard_generation_blob` is a map; `write_shard_generation_blob` writes `with_added_snapshot history
  (snapshot_name_of snapshot) (reused U new_files)`, `reused` any subset of `listed_files history`; no guard on the name.
- `Shard_Generation_Invariants`: `shard_snapshots_listed` is per snapshot by name (`entry_includes`); new
  `shard_names_recorded` (entry names are names of snapshots the data records for the shard) in `shard_generation_sound`,
  `reported_shard_sound` and the record clause. `write_shard_generation_blob_name_unused` (Preservation) proves the Java's
  duplicate-name abort unreachable from `shard_record_name_unused` and `shard_names_recorded`.

## Decisions
- Entries are a map, not a list: the Java appends to a list but aborts before a duplicate name; the lemma above justifies it.
  Shard-state identifier left out (comment at the type).
- The lower bound is an inclusion in both respects. **Nothing needed equality** (grep of all theories: no clause or proof compares
  the blob's entries or files with the data's). `shard_names_recorded` is an upper bound on names only; a delete or failure
  step must relax it (comment at the definition).
- Order of work: names; start guard; uniqueness clause; map representation (an intermediate commit had a name guard in the
  rule, removed in the last commit when the lemma was proved); lower bound per name; names bound and unreachability.

## Statement comparison (script over `lemma/theorem/definition/primrec/...` up to the proof, comments removed, 535294d vs HEAD)
625 before, 647 after. Removed: `shard_snapshots_listed_mono` (file-level, replaced by `shard_snapshots_listed_with_added_snapshot`).
Added: 23 (`snapshot_name`, `snapshot_name_of`, `shard_snapshot_files`, `listed_files`, `with_added_snapshot`, `entry_includes` and
lemmas on them, `add_snapshot_names_distinct`, `shard_names_recorded` and four lemmas, `shard_snapshots_listed_add_snapshot`,
`shard_snapshots_listed_with_added_snapshot`, `write_shard_generation_blob_name_unused`, `shard_record_name_unused`).
Changed (20), all because of names or the content:
- `start_snapshot` (name check); `repository_data_consistent`, `add_snapshot_consistent` (names); `in_progress_not_in_repository` (name form).
- `blob_content`, `content_fits`, `blob_children`, `shard_generation_blob_ok` (content is a map, files via `listed_files`).
- `snapshot_shard`, `initial_shard_position` (history type, `Map.empty`); `write_shard_generation_blob` (new entry, no
  `history U`); `shard_position_integrity` (`listed_files history`).
- `shard_snapshots_listed`, `shard_generation_sound`, `reported_shard_sound`, `shard_record_listed`, `shard_snapshots_listed_new`,
  `shard_snapshots_listed_keeps_read_blobs`, `add_snapshot_generations_sound` (entries, names bound, fresh snapshot hypothesis).
- `Safety.shard_records_name_sound_generations` (statement over entries and the names bound).
Every other statement is textually identical, including `repository_never_corrupted`, `repository_never_marked_corrupted`,
`index_blobs_write_once`, `blobs_never_overwritten`, `created_snapshot_restorable`, `restore_reads_succeed`, `no_lost_updates`,
`generation_monotonic`, `generation_read_never_decreases`, `system_invariant`, `intact`, `restorable`, `reachable_blobs`.

## For the delete step
- `with_added_snapshot` has a removal counterpart to add; `listed_files` of the result is the new file universe. A delete must
  restate `shard_names_recorded` (names only bounded when the blob is rewritten) and keep `entry_includes` per surviving snapshot.
- Name uniqueness and `shard_record_name_unused` give the delete its name-to-snapshot lookup; clone uses `withClone(source, target)`.
- Nitpick/Quickcheck: not used beyond early data-level runs that gave inconsistent models (not recorded, per the coordinator).

## Build
`cd snapshots/isabelle && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .`
Final line: `Finished Snapshots (0:00:47 elapsed time, 0:00:48 cpu time, factor 1.01)`. No `sorry`.
