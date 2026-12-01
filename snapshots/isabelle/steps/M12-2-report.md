# M12.2 report: the store-weakening sweep (in progress)

Java reading: `steps/M12-2-java-notes.md` (pinned commit). Method: WIP branch `m12-2-wip` per part, ff-merged when green. Full builds are about 70 s (`-o timeout=300`); a failing `blast` in a changed definition shows as `*** Timeout` with no location, so look for statements that still mention the old definition.

## Plan (the brief's order)

1. A9, the overwrite window. 2. A10 and listing. 3. Evidence lines for BC-G2, SH-R4, FN-R5, RS-R4, RR-R5, `link_store_typed`. 4. Read-after-write and deletion visibility.

## Part 1: A9, the overwrite window (DONE, merged)

Java: the file store overwrites by delete then write under the final name (`FsBlobContainer.writeToPath`); the cloud stores replace atomically and protect a resumed read with `BlobVersionMismatchException`; the format read checks a footer checksum. `finalizeSnapshot` reads the data, then writes `snap-S`, `meta-S` and index metadata unconditionally, then publishes.

Built:
- `Blob_Container`: `Read_failed` (a `read_response`), `read_blob_failed` (any blob, store unchanged), `write_blob_overwriting` (`write_blob` plus the destructive failures of an overwrite of an existing blob: removed or short), `write_blob_overwriting_cases`, `_frame`, `_keeps_old`.
- `Restore_Snapshot_Contract`: `restore_read_fails`; `restore_finish` also ends a run whose next read fails (marker `Restore_finish`, store untouched). No system rule changed; `restore_finish_guarantee` and every proof built unchanged.
- `Finalizer_Faults`: `finalize_write_metadata_blob_failed` draws its outcomes from `write_blob_overwriting` with the guard A23 (an existing blob stays present with its content). `System_Store_Typed.store_typed_write_overwriting`; the three system proofs that unfolded the rule use `write_blob_overwriting_cases`.
- Docs: README A9 (released), A23; blob-container.md BC-G2; status rows BC-G2, SH-R4, FN-R5, RS-R4, RR-R5, RS-G5; fault-plan; invariants; D141; `System_Headline` prose.

The key question: yes, in the model, a window and a destructive failure can hit the `snap-S`/`meta-S` of a snapshot listed in the safe data, through the re-run of a finalize that reads data already listing S (`finalize_add_snapshot` idempotent branch; the Java writes before it reads whether S is listed). A failed read in the window is a transient restore failure and is allowed. A failed overwrite on the file store destroys the listed snapshot's blob for good: JAVA-17 candidate (told to the coordinator in the hand-back, not in `JAVA_ISSUES.md`); assumed fixed by A23. Without A23 `finalizer_fault_step_store` (a step removes no blob) is false, then `references_present` and RS-G2.
A weaker `write_blob` for every caller was tried first and dropped (D141): every shard and delete failure lemma needed an absent premise.

## Part 2: A10 and listing (DONE, merged)

`list_blobs_by_prefix` is now any subset of the present names with the prefix (it may miss blobs). Everything built unchanged but `delete_listing_ok`, `removal_list_container_guarantee` (inclusion only) and `root_resolve_list_guarantee` (no longer derives 'no root above `latest`'; `rp_g7_latest_is_greatest` follows from `roots_not_above_pending`). So no statement used 'the listing is complete': A8 is released for the model (RP-R6 discharged, MT-R4 only for the unmodelled recovery of an unknown generation), A10 is restated as the root blobs at some instant (the existing `world_history`), D142. The extra-name direction (a deleted blob still shown) is not modelled: it needs the store's history, and the listers delete with ignore-if-absent. No Java issue.
