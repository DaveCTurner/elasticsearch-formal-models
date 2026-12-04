# M14-R report: review and refactor of M14

Branch `2026/11/27/snapshots-model`. Brief: the orchestrator's prompt. Full build green (`Finished Snapshots (0:01:09 ...)`), no `sorry`. No theory body changed: the review found nothing to refactor.

## Commits
- `4fe7d75`: JAVA-18 in `JAVA_ISSUES.md` and Q10 in `doc/questions-for-maintainer.md` (table row, JAVA row, entry).
- `a5bfc69`: prose only (README A15, A23, A24 rows; `System_Headline` overview; `doc/invariants.md` row and section 11; fault-plan, status OPEN-14, M14-1 report now name JAVA-18 and Q10).
- Theory index regenerated last (own commit).

## JAVA-18: Java re-verified
Checkout `0fe71f7576f3` has no diff from the pin `305a80f1d289` in `SnapshotsService`, `RepositoryData`, `SnapshotsServiceUtils`, `BlobStoreRepository`. The line numbers in the brief are right: 2245-2253 and 505-509 (entry version), 735-790, 635-788 (`includesUUIDs` 638, lost uuid 683-701, lookup 721-727, shard gens 772-784), `minCompatibleVersion` 910-933, the delete's format 1053-1075 (in `createSnapshotsDeletion`), `UNASSIGNED_QUEUED` 1043-1047. The Java comment at the create says the format advances only in a delete 'never concurrent to other writes': that is the assumption the trace breaks. Added to the entry: the window is between the delete's start and the landing of its root write (a create reading N+1 after the write lands fails the metadata comparison and retries), so it is narrow, and narrower in the legacy naming (root first). Versions of old snapshots are cached at every root write (`BlobStoreRepository` 3140-3172), so the silent mid-format cases (7.6 to 7.11 snapshots) are real, not masked by the unknown-version rule (7.5).
Reachability, stated plainly in the entry and in A24: needs a repository that still holds snapshots from before 7.12 (7.9, 7.6 for the silent cases) and a retention delete racing a create. Nodes' minimum version does not matter (supported nodes are above 7.16). Practically unreachable on a repository created at 7.12 or later. The consequence of a silently omitted shard generation (a later snapshot reads the shard in legacy mode) is not traced beyond the missing record.

## Checks
- `git diff m13 -- System_Unconditional.thy` is empty; `System_Headline.thy` differs by three overview lines (A24).
- Dead code, `wf`, milestone or decision numbers, single-character variables in the two new theories: none (grep). Lemmas used by no other lemma (`includes_uuids_use_index_generations`, `use_index_generations_use_shard_generations`, `lossless_write_le`, `min_compatible_version_readable`, `delete_then_write_not_survives`, `write_root_blob_atomic`) are results the documents cite, not scaffolding; kept.
- Prose: README sections 3 to 5 (A15, A23, A24 rows corrected), digest, TRACEABILITY rows (one per Java construct; no atomicity column as the theories have no rules), CONVENTIONS layout list: accurate.
- Meaning preserved: no definition or theorem text changed.

## Open limitation (said plainly)
`Repository_Format` and `Blob_Container_Store_Types` are imported by no theory (`grep` over `*.thy` and `ROOT`). The typed store is parallel to the system layer: `finalize_write_metadata_blob_failed` is not parameterised by the store type, it carries the A23 guard, so A23 is a theorem for atomic stores only at the data level (`atomic_replace_guard`) and an assumption in the system theorems. The system state has no version (A24). Both theories are easy by design (arithmetic over thresholds, case analysis of outcome sets).

## For M15 to M18
M16 (restart) rereads the data, so entries vanish and the format is the data's. A version field (OPEN-14) costs about 30 theories (D123). A typed store parameter on the system rule would need the same.
