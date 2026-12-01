# M14.1 report: format versions, rolling upgrade and store types

Plan (written before modelling): read the Java (`M14-1-java-notes.md`); model the format version at the data level (a version number with the Java's four monotone flags, the minimum-compatible rule, a readable predicate) and the store types as typed outcome sets, both as theories that no system theorem imports (D123: a version in the state touches ~30 theories). Branch: work stayed on `2026/11/27/snapshots-model`; no `m14-1-wip` was needed.

## Java finding (part 1)
- Four formats still exist (`SnapshotsService.java:129-137`); the format is `min(node version, versions of the data's snapshots)`, fixed in the entry at create/clone (2245-2253, 505-509) and recomputed by a delete with the deleted snapshots excluded (`BlobStoreRepository.java:1053-1075`).
- Supported nodes have an index version above 7.16, so the node term never selects a format: a rolling upgrade, or a node joining or leaving between a read and a write, changes nothing. Every node reads every format (`RepositoryData.java:831-845`). Questions (a) and (b) are vacuous at this commit.
- What remains: a delete that removes the oldest snapshots advances the format; an entry created earlier finalizes later at the older version, and the serializer then omits shard generations (below 7.6) and index metadata generations (below 7.9) silently, or throws `lost uuid` (below 7.12). Trace in the notes. **Candidate Java issue, told to the coordinator, not in `JAVA_ISSUES.md`; assumed fixed by A24.**
- `metadata_blob_content` stays a function of the name: the entry's version is frozen, so a takeover's re-run writes the same names and content; a delete's re-run recomputes the same format from the same data.

## Built
- `Repository_Format.thy`: `use_shard_generations`, `use_index_generations`, `includes_uuids` (monotone), `written_features`, `min_compatible_version`; `min_compatible_version_readable`, `min_compatible_version_covers_snapshot`, `format_independent_of_nodes`, `delete_advances_format`, `lossless_write`, `entry_version_lossless_after_delete`.
- `Blob_Container_Store_Types.thy`: `overwrite_type`, `root_write_type`, `write_blob_replacing`, `write_root_blob`; `atomic_replace_old_blob_survives`, `atomic_replace_guard` (A23 is a theorem for atomic stores), `delete_then_write_may_destroy`, `write_blob_overwriting_is_delete_then_write`, `write_root_blob_atomic`, `atomic_root_no_partial`, `direct_root_may_leave_partial` (A15).
- Docs: README A24, status OPEN-14, fault-plan, D146, steps/README.

## Decisions and abstractions
- The system state has no version; the system theorems cover the single format at which writes are lossless (A24). The finalize rule is not parameterized by the store type: the typed lemmas show its guarded outcomes are those of the atomic store (OPEN-14).
- The A23 guard needs the old blob to hold the name's content: stated as a hypothesis of `atomic_replace_guard`.
- The theorems are easy by design (arithmetic over thresholds, case analysis of outcome sets).

## Open
OPEN-14. A3 for index ids (the version changes which index metadata names exist) is untouched. OPEN-9 (listings) is unchanged: the typed store has no history.

## Build
`isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .` finished `Finished Snapshots (0:01:09 elapsed time, 0:06:24 cpu time, factor 5.53)` (before the doc edits).
