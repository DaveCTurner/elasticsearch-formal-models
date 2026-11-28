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
- **L1 split (D27) into L1a, L1b.** **L1a (used UUIDs) proved**: `live_used_uuids_step`. The cleanup-list problem was solved in the components (D27): `finalize_position_ok` carries
  `shard_generations_used` and `delete_position_ok` carries `delete_list_uuids_used` from the position where the data is read or built to the emission (fix chosen over a store-wide invariant).
  **L1b (fresh snapshot ids) not proved.** Auxiliary clause proved: `live_entries_created` (the entries' ids are in `system_created`; `live_entries_created_step`, `sip_step_entry_snapshots`), a sixth
  conjunct of `live_set`. Still needed for L1b: (S1) a stored blob named after a snapshot has a created id (needs markers and shard records linked to entries; writers' new blobs); (S3) a
  `snap-S`/`meta-S` blob is present only when S has no entry or the finalize holds S, and a delete's listed root blobs and shard snapshot blobs keep `S` outside the entries from the listing on
  (the delete excludes in-flight shard writes; creates take fresh ids). `obligation_live_set_preserved_l1` (now about `live_fresh_snapshots`) and `_l3` remain locale hypotheses.
- **L3 not proved.** Needs (as the M5.8 report says) that entries only gain indices through a create (a lemma over the 13 rules of `sip_step`), shard records' indices come from entries, and the clause
  that a record's containers avoid the data indices at the safe generation, preserved by the finalize and the delete commits.
- **L2 not started**, and no obligation derived.
- **Per-kind identifier supplies (coordinator's design input):** not applied, D28. Snapshot ids (`system_created`) and blob UUIDs (`chosen_uuids`) are already separate supplies and L1 is split by kind
  (L1a, L1b); the UUID difficulty was a missing guarantee of the components, not a supply problem, and is closed by D27. Index ids have no supply to split: L3 is about *reused* index ids (A11 guards the create),
  so a minted-once ghost for indices would not shorten it; its clauses are about where an id is named (entries, records, finalize, delete), which a ghost does not give.

## Findings
- No Java discrepancy found. The L4 proof needed no assumption beyond the guarantees; the delete's forgetting of its listing evidence is a modelling gap, closed by D26.
- The preservation proof is by participants: a component not in the step keeps its local state (`system_step_frame_locals`), so only the rules that touch the removal tails need cases; this scaled well
  and L1, L3 can follow the same shape.

## Build
final line: see below. `cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .`
`0:01:41 elapsed time, 0:01:38 cpu time, factor 0.97`
