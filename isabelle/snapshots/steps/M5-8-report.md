# M5.8 report: the A11 guard and the live-set structure (partial, stopped at a clean point)

Done and committed: the A11 guard, `System_Live_Set`, the restructured obligations and closure. Not done: the preservation of L1, L3, L4 by the steps, so `system_closure` is **not yet
unconditional** and no obligation is derived from the clauses. The whole session builds clean, no `sorry`. No component theory changed.

## The guard (A11, JAVA-10)
`System_Steps`: the rule `sip_alone` also requires `event_indices event` (the indices of a create's shards) to avoid `delete_dropped_indices (system_store ..) (system_delete sys)` and
`removal_dropped_indices (system_removal sys)`. The first is by position of the delete: from `Rewrite_shards` on it is the run's listing minus the indices of the data without the targets
(`remaining_indices`), then `removed_containers` of the new data, then the fixed list; before the containers are listed it is `present_indices` (the containers with a present blob) minus the indices
of the data at the expected generation without the targets. This is conservative where the listing is not yet known. The guard removes steps only: every earlier lemma built unchanged.

## The structure
- `System_Live_Set` (before `System_Obligations`): `live_set = live_used_identifiers (L1) /\ live_containers (L3) /\ live_root_blobs (L4)`, helper definitions `blob_derived_snapshot`,
  `removal_record_blobs`, `entry_indices`, `entry_snapshots`, `shard_record_indices`, `finalize_indices`, `delete_indices`; `live_set_initial`.
  L1: UUIDs of listed blobs in `chosen_uuids`; snapshot ids of derived names in `system_created` and in no entry. L3: a container left of a record is named by no entry, shard record, finalize or
  delete (by position). L4: a listed `Index_generation_blob g` has `g < safe_generation`.
- `System_Obligations`: the six obligations each take `live_set sys` as an extra premise; the locale has a seventh hypothesis `obligation_live_set_preserved` (reachable, guarantee, live set, a step
  gives the live set after). `obligation_shard_markers` takes `live_set sys`.
- `System_Closure`: `shard_environment`, `removal_environment`, `shard_closure`, `removal_closure` and `system_closure` take `live_set sys`; new `system_guarantee_and_live_set` (one induction),
  `system_guarantee_holds` follows from it.

## Per clause
Proved: only the initial state. Premised: preservation, as the one hypothesis `obligation_live_set_preserved`. Obligations derived from the clauses: none (the container obligations also need
that a writer's new blobs lie in indices its local state names, a lemma `System_Writers` does not have).

## M5.9 work plan (the preservation lemma, by cases over the 20 rules, as `System_Discharge`)
1. Frame: steps with no removal, sip or created change keep all clauses (needs `system_step_writer`, `system_step_frame_locals`).
2. L4: `safe_generation` only grows under `sip_step` (from `sip_rely_input` plus `write_task`'s expected generation equal to the safe one, SIP guarantee); a record created at `finalize_list` or
   `delete_list` has roots below the position's `published`, and `published <= safe_generation` after `finalize_report`/`delete_report`. Needs a link clause FN/DC position to SIP.
3. L1: UUIDs used (`system_guarantee_uuids_used` for present blobs; for absent listed ones, from the data that named them); derived snapshot ids of a new list are in `system_created` and in no
   entry (delete targets have no entry, `delete_request_allowed`; a finalize list names stale blobs of other snapshots). A create takes an id outside `system_created`, which keeps the clause.
4. L3: needs the guard at create (done), that entries only gain indices through a create (a lemma on `sip_step`, 13 rules), shard records' indices come from entries, and a clause about the data at
   the safe generation (a record's containers avoid `data_indices` of it), preserved by finalize commit (the new data's indices come from entries) and the delete's commit.
5. Then derive `obligation_removal_containers_unwritten` and `_container_blobs_unprotected` from L3 plus "a writer's new blobs have indices named by its state".

## Open questions
- L3 as stated may need the data-at-safe-generation clause; if so it is part of the invariant, not an assumption of the Java.
- The early (pre-listing) form of the A11 guard is stronger than the Java needs; a precise form would need the listing time. No `JAVA_ISSUES.md` entry added beyond marking JAVA-10 encoded.

## Build
`cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .`
final line: `0:01:42 elapsed time, 0:01:39 cpu time, factor 0.97`.
