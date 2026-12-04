# M12-R report: review and refactor of M12

Done. Full build green (`Finished Snapshots (0:01:07 elapsed time ...)`), no `sorry`. Branch `2026/11/27/snapshots-model`. The brief was the coordinator's prompt (no `M12-R.md`).

## JAVA-17 (first task, commit e12d656)
Recorded as `JAVA-17` in `JAVA_ISSUES.md` and as `Q9` (table row, JAVA-17 row, entry) in `doc/questions-for-maintainer.md`. Lines re-verified against `305a80f1d289` (the checkout `0fe71f7576f3` has the three files unchanged): `ChecksumBlobStoreFormat.write` 356-366, `FsBlobContainer.writeToPath` 289-308, `finalizeSnapshot` read at 1974, `meta-S` write 2015, `snap-S` write 2085, `writeIndexGen` 2100 (range 1974-2100 correct). README A23 now says "JAVA-17 candidate, Q9" instead of "not in JAVA_ISSUES.md".

## Changes
- `71c67a1`: removed the unused lemma `read_blob_failed_store` (`Blob_Container`). Comments corrected: `write_blob` said an overwrite "is atomic (A9)" (it now points to `write_blob_overwriting`, A23); `Repository_Ghosts` (`overwrote_blob` "is assumption A9") and `System_Zombies` (the overwrite "is atomic": it is the A22 rewrite with the same content).
- `09b0ccf`: README A9 row no longer says torn reads are not modelled (they are, released in M12.2); `TRACEABILITY.md` gains rows `finalize_write_metadata_blob_failed` (A23, open, JAVA-17) and `restore_read_fails`, the reader's rows say "read returns whole content or fails" and the listing is "the root blobs at some instant" (A10), the `root_resolve_adopt` row says the listing may miss blobs (A8 released, D142); `CONVENTIONS.md` layout lists `System_Metadata_Whole` and `System_Data_Agreement`.
- Deleted the untracked `wip/fb.sh`.
- Theory index regenerated last (own commit).

## Checks with no change needed
- Dead code: of the 93 declarations M12 added, only the headline theorems (`remote_restore_fails_only_after_delete_or_rewrite`, `repository_cleanup_list_keeps_restore_snapshot_blobs`) and `[simp]` rules have no textual user. No unused definition in the session. `finalize_guard_implied` leaves no unused helper; `finalize_write_metadata_blob_failed` is used.
- No `wf`, no decision or milestone number in a theory comment (grep). Stale-comment sweep over `Blob_Container`, `Finalizer_*`, `Remote_Reader_Contract`, `System_Headline` overview: the overview already states A9 (whole contents, failing read), A23, A22, A10 and the idempotent finalize; nothing says the listing is complete.
- Assumptions table order A1..A15, A17..A19, A21..A23 (A16 and A20 were dropped by earlier milestones; the README prose says so). `doc/invariants.md` and `doc/system-digest.md` mention the M12.2 weakening and the two new theories.
- Sizes: `System_Data_Agreement` 2313 lines is the largest theory (one preservation proof of the agreement family, imported only by `System_Headline` and later); not split since nothing heavy sits after it, so a split would not shorten a rebuild. `Shard_Snapshotter_Writes` 1479 and others unchanged.

## Meaning preserved
`git diff m11 -- System_Headline.thy System_Unconditional.thy`: `System_Unconditional` identical; `System_Headline` differs in the import (`System_Data_Agreement`), the overview prose (A9, A22, A23, idempotent finalize, `finalize_guard_implied`) and ONE added theorem, `repository_cleanup_list_keeps_restore_snapshot_blobs` (logged in M12.1, uses `link_restore_snapshot_in_data`). No existing headline theorem line changed. This review changed no definition or statement: the diffs are two comments, one deleted lemma, documents.

## Not done, for the maintainer
- Nothing proposed that changes meaning. Q9 is the one open question.
- `wip/rest/`, `wip/rem.txt`, `wip/delete_await.txt` are tracked or referenced by older reports and stay.

Build: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`
