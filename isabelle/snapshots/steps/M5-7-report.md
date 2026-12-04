# M5.7 report: the live-set invariant (partial, stopped at a clean point)

Not done: the six obligations are still hypotheses of `system_obligations`, `system_closure` is **not yet unconditional**. Built and committed: the model of A3 for snapshot ids, JAVA-10, assumption A11, decision D22.
Everything builds clean, no `sorry`. No component theory changed.

## What was built
- `System_State`: ghost `system_created :: snapshot_id set` in the record `system` (not in the shared part: no component reads it).
- `System_Steps`: `event_snapshots`; the rule `sip_alone` requires the id of a create to be outside `system_created` and adds it; `system_initial` has `system_created sys = {}`. This is README A3 for snapshot ids
  (JAVA-8's fix), which was only prose. The guard removes steps only, so no statement of an earlier step changed and no earlier proof needed repair.

## Why the step stops here (findings)
1. **A3 was not in the model.** `create_snapshot` checks only the name against the entries. A snapshot `S` finalized, deleted, and created again (same id) while the tail still lists `snap-S.dat`
   puts a listed blob into a shard record's footprint, so `obligation_removal_listed_blobs_unprotected` was false, not just unproved. Now excluded by the guard above.
2. **JAVA-10 (new, `JAVA_ISSUES.md`).** A create resolves an index id against the safe data, which still holds an index that a running delete is about to drop; the delete's tail then deletes the whole
   container, with the new snapshot's blobs in it. The model reaches it (create rule has no index guard), so `obligation_removal_containers_unwritten` and `_container_blobs_unprotected` are false in the
   model. Assumed fixed as **A11** (README) and D22. **Not yet encoded** as a guard of `sip_alone`: the index ids of the keys must avoid the removed containers of the delete in flight (its run's
   `removed_containers`, known from the run once it is set) and the `removal_containers_left` of every record.
3. **The invariant needs links the guarantees do not give.** Reduction (worked out, not formalised): for a step of the others, `P(sys') subseteq P(sys) union Fresh union Named`, where `P` is `system_protected`,
   `Fresh` the blobs whose UUID is unused, whose snapshot id is not in `system_created`, or whose root generation is at least the safe one, and `Named` the blobs the master names (entries,
   `system_results`, `repository_shard_generations`) which are in no footprint between a shard's report and the finalize start. The three removal conjuncts then follow from the invariant
   `listed and dropped-container blobs are disjoint from Fresh and Named`. Its clauses, which the next step has to state and prove across the writers:
   - L1 used identifiers: UUIDs in a list are in `chosen_uuids` (follows from `system_guarantee_uuids_used` for present blobs; for absent ones from the data that named them), snapshot ids of derived names
     in a list are in `system_created` and in no entry, marker, record or in-flight position (create takes a fresh id, a delete's targets have no entry, `delete_request_allowed`).
   - L2 master named: entries, results and markers name only blobs that are on no list and in no dropped container. This needs the link "every shard record or marker has an entry with `Shard_init`" and
     "`repository_shard_generations` and the `Shard_success` generations name intact blobs of the data" (the monolith's `shard_generation_invariant`, about 4000 lines there), none of which is in a guarantee now.
   - L3 containers: no entry, record, finalize position or delete run names an index in `removal_containers_left` (needs A11 for creates; the delete queues shards while it runs, `no_active_shard_while_executing`).
   - L4 listed root blobs are below `safe_generation` (generations only grow).
   Preservation is by cases over the 20 step rules using the footprint growth lemmas of each component (`shard_protects_start`, `root_protects_start`, `finalize_protects_*`, `delete_protects_*`), as
   `System_Discharge` did, plus the joint events. I estimate 2000 to 3000 lines. The marker obligation is the L1/L2 case for `publish_markers`.
4. **Structure of the final theorem.** The obligations quantify over `system_reachable sys` with `system_guarantee sys`, but the invariant is proved on reachable states by an induction that itself
   needs the guarantee, which needs the obligations: the closure and the invariant must be proved in one induction. The locale `system_obligations` should take `live_set sys` as an extra premise of each
   obligation (the theory `System_Live_Set` must come before `System_Obligations`), and `system_guarantee_holds_unconditional` then proves "guarantee and live set" together. Not done.

## Not done (what remains)
`System_Live_Set` does not exist; none of the six obligations is derived; the A11 guard is not encoded; the five documents asked for are updated only as far as the facts above (`steps/README.md` rows,
`doc/contracts/status.md` note). `CONVENTIONS.md` section 2 unchanged: no theory was added.

## Size and build
`cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .`
final line: `0:02:15 elapsed time, 0:01:54 cpu time, factor 0.85`.
