# M2.2 report
## What changed
- `Blob_Store_Repository.write_shard_generation_blob` now chooses `reused` (a subset of the history) and
  `new_files` (fresh UUIDs, stored or virtual). The generation blob lists `history ∪ reused ∪ new_files`; the
  position `Write_data_blobs` carries `reused ∪ new_files` with the outstanding set `{uuid. Stored_file uuid ∈ new_files}`;
  `used_uuids` gains only the new files' UUIDs. `write_shard_snapshot_blob` writes all the files. The model lets any
  history file be reused (a superset of the Java's reuses); sizes and checksums are not modelled.
- Preservation proofs adapted: `write_shard_generation_blob_preserves_generation_invariant` (Generation_Preservation)
  and `write_shard_generation_blob_preserves_integrity_invariant` (Integrity_Data_Node_Writes). Nothing else needed a change.
- New lemmas in `Integrity_Invariants`: `write_data_blobs_files_present` (stored files of the snapshot that are not
  outstanding are present, which covers the reused files) and `write_data_blobs_present_not_outstanding` (a present
  data blob is never outstanding, so a reused blob is never an upload target).
- Doc updates: `shard_snapshot_integrity_at` comment, position comments, `TRACEABILITY.md`.
## Clauses
The clause statements are unchanged. `shard_snapshot_integrity_at` for `Write_data_blobs` already says `files ⊆ listed`,
listed stored blobs present or outstanding, outstanding absent; with reuse this gives the reused files present. The
shard `snap-` clause (`shard_snapshot_blob_ok` after the last upload) is preserved by the existing proof. I did not add a
conjunct, because the new facts follow from the old clause; they are lemmas instead.
`blobs_never_overwritten` and `index_blobs_write_once` need nothing: the only data-blob write is of an outstanding blob,
which is absent. Reachability (`reachable_blobs`, `snapshot_references`) needed no change: the closure already
goes through the shard generation and shard `snap-` blobs, and a blob shared by two snapshots is just in both closures.
`created_snapshot_restorable` and `restore_reads_succeed` are re-proved by the build. The second snapshot's restorability
does not depend on it uploading a copy: its shard `snap-` blob names the first snapshot's blob, present by the history clause.
## Nitpick/Quickcheck record (scratch session, not committed; card 2-3, 60s)
| Goal | Result |
| --- | --- |
| one-step `shard_snapshot_integrity` after `write_shard_generation_blob` (changed rule), Nitpick and Quickcheck (narrowing) | no counterexample |
| one-step `shard_snapshot_integrity` after `write_data_blob`, `write_shard_snapshot_blob` | no counterexample |
| `write_data_blobs_files_present` | no counterexample |
| control: false claim (stored files all outstanding) | "potential" counterexample, so Nitpick does run on these types |
Run before the proofs; small cardinalities, so weak evidence.
## Open questions
None for the Java; no `JAVA_ISSUES.md` entry.
## Note for the delete step (M3)
A data blob is now named by several snapshots: it is in `blob_children` of the shard `snap-` blob of each snapshot that
uses it, and in the shard generation blob of the latest generation. Deleting snapshot S removes the root blobs and shard
`snap-` of S only if no other snapshot needs them, but a data blob `Data_blob index shard uuid` may be deleted only if it
is not in `reachable_blobs store data'`, where `data'` is the repository data after S is removed (equivalently, in no
`snapshot_blobs store data' T` for T in `snapshots data'`, and not in the children of the new latest shard generation
blob). The delete must therefore compute the data blobs of the remaining snapshots from `snapshot_references data'` and
the stored `snap-` blobs, and the proof must show: every blob the delete removes is outside `reachable_blobs` of the data
at the safe generation after the new root index is written, and the new data stays `intact`/`restorable` for each
remaining snapshot even if a concurrent snapshot reuses a blob that the delete is about to remove.
## For M2.3 (several shards)
The history, `reused` and `new_files` are per shard record; a snapshot of several shards runs one `Write_shard_generation_blob`
per shard, so the single `shard_in_flight` record and `in_progress_integrity`'s "at most one snapshot" assumption
must be generalised. `blob_children` of a shard blob is per (index, shard) container, so a reused blob must stay in the same
shard container: `reused ⊆ history` holds this because the history is read from that shard's generation blob.
Smoke test (scratch, not committed): a 34-step run reaches `finalized = {snap1, snap2}`; snapshot two reuses
`Stored_file (Uuid 2)` with `new_files = {}` and no `write_data_blob` step.
## Build
`cd snapshots/isabelle && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .`
Final line: `Finished Snapshots (0:00:21 elapsed time, 0:00:21 cpu time, factor 0.99)`. No `sorry`.
