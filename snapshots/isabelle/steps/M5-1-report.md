# M5.1 report: the delete as a primary component, up to `Delete_done`

Done. Prerequisite commits 7e308dc, 1c9b597, ae64d12 (shared ghosts), 34bc723 (`Delete_done`), 93b5b05 (SIP no-op); Java notes 045b091; theories 932cbf4, bb7dca2, b1f25fe, eb63a74, ef9b906, caf60a4,
f0db968, split 2073a2c; the documents and this report follow. No `JAVA_ISSUES.md` entry. Component imports: `Contract_Events`, `Boundary_Events`, `Repository_Data_*`, `Repository_Ghosts` only (script: 0 monolith theories in the closure).

## Prerequisites (each after a build, statements compared by script, declarations before and after)
1. **Shared ghosts (D9).** `Repository_Ghosts.thy`: `record repository_ghosts = chosen_uuids, overwrote_blob`. SH and FN extend it (`record shard_shared = repository_ghosts + ...`), so the
   two fields were renamed and three record literals became updates. 1037 declarations on each side, the only differences are the two records. RP carries no such ghosts, so there was nothing to migrate.
2. **`Delete_done generation shard_generations`** in `Boundary_Events.thy` (the Java's response is the new `RepositoryData`). No theory used the old constructor; only the datatype differs.
3. **SIP no-op.** `delete_covered` and the rule `delete_snapshots_covered` (state unchanged); the two rules that add targets require `¬ delete_covered`. A new case in each of nine proofs that split on
   `sip_step`. Declarations: only `delete_covered` and `sip_step` differ, every guarantee statement is unchanged. A request covered only in part still makes a second entry (as the Java does).

## Built
- `Repository_Data_Remove.thy`, `Repository_Data_Remove_History.thy` (data level): `remove_snapshots` (with `shard_update`), `index_snapshots`, `shards_to_rewrite`, `retain_entries`, the four pieces of the removal list
  (`stale_root_blobs`, `unreferenced_index_metadata`, `shard_removal_blobs`, `removed_containers`), `history_sound`, `rewrite_matches`; lemmas `remove_snapshots_keeps_remaining_snapshots`,
  `remove_snapshots_removed_gone`, `remove_snapshots_names_unique`, `references_present_remove_snapshots`, `history_sound_remove_snapshots`, `*_unreferenced`.
- `Delete_Snapshots_Contract` (positions `List_root_blobs`, `Read_old_data`, `List_index_containers`, `Rewrite_shards` with per-shard `Shard_to_list`/`Listed`/`Read`/`Rewritten`, `Await_publication`, `Report_deleted`,
  `Emit_removal_list`; rules `delete_*`; `delete_rely`; `delete_guarantee`), `_Rely` (`delete_guarantee_after_rely`), `_Steps`, `_Writes` (`delete_step_guarantee`), `_Guarantees`
  (`delete_guarantee_holds`, `delete_step_store`, `dc_g4_*`, `dc_g5_*`, `dc_g6_removals_unreferenced`, `dc_g1_removals_fixed`, completeness lemmas). Boundary type `delete_cleanup_request = Delete_cleanup_list blobs containers` (new).

## Footprint and rely
Local: the delete in flight. Shared, read and written: the blob store (list root, index containers and each shard container, read `index-<expected>` and the old shard generation blobs, write new shard generation blobs), the two ghosts.
Not in the footprint: the register (RP), the cluster state. Events: `Delete_start` in, `Write_index_gen` out, `Published` in, `Delete_done` out, `Delete_cleanup_list` out. FN's `Root_*` constructors are not reused (distinct names).

| Conjunct | Id | Discharged by |
| --- | --- | --- |
| `rely_delete_expected_stays` (safe root and what its data reaches stay until the request is sent) | DC-R1, RP-G5 | RP-G5, DC-G2 (tails of an earlier finalize or delete skip the safe data), SIP-G3 to G5 |
| `rely_delete_references_stay` (the new shard blobs, then everything the new data reaches and the root, stay until the report) | DC-G2 protected set | DC-G2 (M5.2), SIP-G3, SIP-G4 |
| `rely_delete_blobs_write_once` | A9, BC-G3 | BC-G3, no-overwrite of SH, FN (`finalizer_step_store`), RP, DC (`delete_step_store`) |
| `rely_delete_fresh` | A3 | A3 for the supply, the no-overwrite guarantees for the ghost |
Not conjuncts: DC-R2 (guard on `Published`, RP-G4 and G6 restated), DC-R3 (the delete removes nothing and has no restore state: it first constrains the tails, M5.2), DC-R4 (FN-R3, open across sessions), DC-R5, DC-R6.
**DC-R1, the finalize tail:** it can still run (`onResponse` precedes `cleanupOldMetadata`), and so can an earlier delete's tail; both remove only data older than the safe generation, which the rely permits. The rely does not forbid creation of blobs.
Guards of `delete_start` (facts about the data of the safe generation, not proved here): intact (RP-G5), targets in the data, unique names, `history_sound`.

## Proved (through the three obligations, any rely step)
DC-G4: `dc_g4_write_before_reference` (request after every shard is rewritten, references present, history sound), `dc_g4_removal_after_publication`, `dc_g4_list_fixed_by_publication`, `dc_g4_list_carried`.
DC-G5: `dc_g5_published_data` (`remove_snapshots` of the data read for exactly the requested ids, `keeps_remaining_snapshots`, names unique, history sound), `dc_g5_new_shard_generation_blob` (entries of the survivors unchanged, none of a removed one),
`dc_g5_start_carries_targets`. List: `dc_g6_removals_unreferenced` (names nothing the new data reaches, from `delete_removals_unreferenced`), `dc_g1_removals_fixed`, `*_complete` (every listed blob only removed snapshots used is in it).
Left for M5.2: DC-G1's "no in-flight data" half and the tail removing only the list, DC-G2, DC-G3, the removals of shared blobs by a tail. DC-G7 is not touched. Nothing looked suspiciously easy except `dc_g4_list_carried` (a read of the rules).

## Modelling decisions and abstractions
Listings are effects (root, containers, each shard container); the new shard blob is absent from its listing. Only shards a removed snapshot covers are rewritten. Index metadata reads for the shard count, temp blobs, legacy naming, the recovery path for a missing blob and
the skipped-shard failure are not modelled. Container deletion is listed by index (the tail lists when it runs). The data is read from `index-<expected>` where the Java reads a cache (as FN, open).

## For M5.2 (what it takes from the list)
`Delete_cleanup_list blobs containers` after `Delete_done`: blobs one by one, containers whole. Nothing in it is named by the new data (`dc_g6_removals_unreferenced`, for the data root); it can name blobs of a later operation only if a UUID or an index id is reused (A3
for index ids, which A3 does not name). The tail must skip the protected set, including a finalize that started after `Delete_done` (SIP-G10 lets it): that is the system clause DC-G2. The finalize list and this list overlap, deleting an absent blob is a no-op.

## Contract text wrong or missing (ids untouched)
DC-G6 says "not listed by the new latest shard generation blob" as the only test: true of the Java, safe only under `history_sound`, which no contract states (it is SH-G6 with FN-G1 at system level, and DC-G5 establishes it for the new data). The contract's "one blob per step"
is two bulk calls and a container delete that lists when it runs. DC-G1's "was not referenced by any in-flight operation" has no data in the delete component. The finalize list uses a 1000-generation window, the delete's `staleRootBlobs` takes every `index-<N>` below the new generation.

## Open questions
A failed shard rewrite is skipped silently in the Java (BSR 1570-1578): the published data keeps the old shard generation, whose blob still has the removed snapshots' entries, so a later create of a snapshot with a removed name fails at that shard (`snapshotShard` aborts on a name in the history). Not a safety matter,
a liveness one. Not modelled.

## Build
`cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .`
final line: `0:01:17 elapsed time, 0:01:14 cpu time, factor 0.96`. No `sorry`.
