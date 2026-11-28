# M5.9 report: preservation of the live set (partial, stopped at a clean point)

Done and committed: the hypothesis `obligation_live_set_preserved` split per clause, the proof of L4, the link clause `live_publications`. Not done: L1, L3, L2 and the derivation of the six obligations, so
`system_guarantee_holds` is still conditional on three locale hypotheses (L1, L3) plus the six obligations. The session builds clean, no `sorry`.

## Per clause
- Split: the locale had one hypothesis; now `obligation_live_set_preserved_l1` and `_l3` (L4 is a theorem). `system_guarantee_and_live_set` uses them with `live_root_blobs_step`, `live_publications_step`.
- **L4 proved** (`System_Live_Set`, `live_root_blobs_step`). Pieces: `sip_step_safe_generation` (the safe generation never decreases; a finalize or delete report sets it to the published generation;
  from SIP-G5 and the cleanup guard of `sip_alone`), `system_step_safe_generation`; `removal_root_in_list` (a root blob of a record is in its list, by `removal_records_within_lists`);
  `removal_internal_lists`, `removal_create_lists` (a tails step keeps every list; a receive adds one); `finalizer_step_emit`, `delete_step_emit`, `finalizer_step_cleanup_emitted`,
  `delete_step_removal_emitted` (the emitting position is reached only by the report); `delete_removals_root_below`.
- **Clause added: `live_publications`** (fourth conjunct of `live_set`): at `Emit_cleanup_list` and `Emit_removal_list`, `published <= safe_generation`. Proved by `live_publications_step`.
- **Component change (D26):** `Delete_Snapshots_Contract` adds `rewrite_blobs_in_shards` to `delete_position_ok` at `Await_publication`, `Report_deleted`, `Emit_removal_list`, proved at the build
  (`delete_send_write_index_gen_guarantee`) from `shard_progress_ok` and `listing_ok`, carried by `delete_position_ok_after_rely` and the two later rules. Without it nothing excluded a root blob
  among the shard blobs of the list.
- **L1 not proved.** The snapshot-id part looks provable from the create guard and `delete_request_allowed`, but the UUID part needs a fact about the store that no guarantee gives:
  every UUID named in the shard generations of a stored root data blob is in `chosen_uuids` (the cleanup list of a finalize names shard generation blobs of the old data, which may be absent by then,
  and the `Emit_cleanup_list` position forgets that the old data's references were present). Plan: derive "UUIDs of data in the store are chosen" from RP-R3 (`root_write_ok`: references present when
  written) and `chosen_uuids` only growing, or add `finalize_uuids_used` to `finalize_position_ok` from the `Write_snapshot_metadata` position (same style as `rewrite_blobs_in_shards`), and likewise for
  the delete's lists (`shard_removal_blobs` of listed names, `listing_ok` already gives used UUIDs but is forgotten after the build).
- **L3 not proved.** Needs (as the M5.8 report says) that entries only gain indices through a create (a lemma over the 13 rules of `sip_step`), shard records' indices come from entries, and the clause
  that a record's containers avoid the data indices at the safe generation, preserved by the finalize and the delete commits.
- **L2 not started**, and no obligation derived.

## Findings
- No Java discrepancy found. The L4 proof needed no assumption beyond the guarantees; the delete's forgetting of its listing evidence is a modelling gap, closed by D26.
- The preservation proof is by participants: a component not in the step keeps its local state (`system_step_frame_locals`), so only the rules that touch the removal tails need cases; this scaled well
  and L1, L3 can follow the same shape.

## Build
final line: see below. `cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .`
`0:01:41 elapsed time, 0:01:38 cpu time, factor 0.97`
