# M7.3 report: a partial new blob under its final name (COMPLETE)

Status: the partial outcome is part of `Blob_Container.write_blob` and so of every non-root write of `system_step`. Full build green on the main branch, no sorry, no locale hypotheses. Every headline theorem holds with no change of statement; two theorems are new.

## Built
- `Blob_Container`: `write_blob_atomic` is the old definition (outcomes: success, failed without effect, took effect but reported failure) with its lemmas renamed `write_blob_atomic_*`; `write_blob` (not atomic) adds `Write_failed` leaving `partial_content` under a name that held no blob. Class `partial_blob` (one constant `partial_content`). Lemmas for every outcome: `write_blob_store_cases` (three cases), `write_blob_frame`, `write_blob_failed`, `write_blob_create_if_absent_*` (BC-G3 also for a partial existing blob), `write_blob_Write_succeeded`.
- `Repository_Data`: `Partial_blob_content` (instance of `partial_blob`), `content_fits` admits it for every name, `present_blobs` counts complete blobs only, `stored_blobs` counts every stored blob.
- The root protocol (`Root_Protocol_*`, `System_Writers`, `System_Register_Indices`) uses `write_blob_atomic`: A15.
- Repairs (no new rule): `Shard_Snapshotter_Rely` (`present_blob_stays`), `Root_Protocol_Rely`, `Finalizer_Rely`, `Delete_Snapshots_Rely` (reachable blobs stay complete through `kept_content`), `Root_Protocol_Steps` (`references_present_root_write` and `intact_root_write` take `content ≠ Partial_blob_content`), `Finalizer_Faults`, `Delete_Snapshots_Faults`, `System_Writers` (a third store case), `Restore_Snapshot_Contract` (`rely_restore_protected_present` is stated for present blobs), `System_Discharge.footprint_present_stays`, `System_Store_Typed` (`store_typed_write_atomic`), `System_Live_Uuids` (listings: `stored_blobs`), `System_Flight_Removals`, `System_Unresolved_Steps`.
- `System_Headline`: `written_before_referenced` (the data at the safe generation reaches only complete blobs), `complete_blobs_stay` (a step never turns a complete blob into a partial one: it may only remove it).

## Modelling decisions
D103. A partial blob is stored (so a create-if-absent over it fails, a listing finds it) and is not present. `system_step_store(1)` (no step changes a stored blob's content) is the whole argument for write-before-reference. The overwrite of an existing blob stays atomic (A9).

## Java reading (pinned commit)
- Root `index-N`: `writeIndexGen` calls `writeAtomic` (`writeMetadataBlob` atomic true: FS temp file plus hard link, cloud object visible on completion). No partial root exists: A15. If it did, `getRepositoryData` would throw `RepositoryException` on the parse failure and NOT call `markRepoCorrupted` (only a `NoSuchFileException` does), so writes would fail forever: hypothetical, not modelled, no issue.
- Partial blobs: only `FsBlobContainer.writeBlob` and `writeMetadataBlob(atomic=false)`: data blobs, `snap-`, `meta-`, index metadata, shard-level `snap-`, uuid-named shard generation blobs. The cloud containers have none. JAVA-4 stays a candidate; not edited.
- Note for the coordinator (JAVA-5, not added): the FS overwrite (`failIfAlreadyExists=false`) deletes the blob and rewrites it, so it is NOT atomic on the file system; A9 is violated there for a retried finalize of the same snapshot uuid or a stale writer.

## Fault pass
Every statement of `System_Headline` and the use-case theorems is over `system_step`: none changed. `repository_never_corrupted`, `created_snapshot_restorable`, `delete_is_all_or_nothing` now say complete. `index_blobs_write_once`, `generation_monotonic`: root blobs are atomic, so no partial `index-N` above the safe generation. The interleaving that broke proofs: a rely clause 'stored before implies stored after' did not carry completeness; the fix is `kept_content` (stored before and after implies equal content).

## Docs
`doc/contracts/blob-container.md` (BC-G6, which stores can leave a partial blob), `status.md`, RP, FN, SH, DC contract notes, `doc/invariants.md` section 13, digest, `fault-plan.md`, README A9 and A15, `decisions.md` D103.

## What moves on
M7.4, M7.5: zombie masters and takeover, the JAVA-6 session and cluster-state tasks (CS-G2, CS-G3). M9: the partial blob of a failed shard snapshot (SH-G3, K1 to K3c). Orphans stay leaked (D81).

Build command: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`; last line `Finished Snapshots`.
