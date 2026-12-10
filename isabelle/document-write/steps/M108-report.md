# M108 report — FIDELITY_GAPS A9, part 1 (a promoted copy reads its own engine and keeps its writes)

## Built

- `System`:
  - `write_search_result` moved next to `write_get_result`, and
    `restart_searcher` before the hand-over, so the hand-over can use them.
  - New `searcher_refreshed` (the external generation is above 0: an
    external refresh ran since the searcher opened), `takeover_listeners`
    (the initial listener state with reads allowed and a `restart_searcher`
    over the given Lucene store), `engine_covers_write` and
    `takeover_kept_writes` (the history writes the promoted copy's engine
    covers).
  - `system_hand_over_primary` sets `sys_listeners := takeover_listeners
    (res_lucene (sys_replicas st aid))` and `sys_kept_writes :=
    takeover_kept_writes aid st`. Its text cites `IndexShard.java:751` and
    `InternalEngine.java:329`.
  - Lemmas `takeover_listeners_fields` (simp), `restart_searcher_fields`,
    `restart_searcher_not_refreshed` (simp) and
    `takeover_kept_writes_witness` (each kept write has a kept witness, the
    write or a later one, that the promoted engine shows).
  - The search-receipts proof's takeover case uses the new searcher.
- `Restart_Durability`:
  - `system_kept_search_ok` puts the kept writes in the refreshed part when
    `searcher_refreshed` holds, not when reads are allowed. New simp lemma
    `searcher_refreshed_refresh`. `system_kept_search_same` and
    `system_kept_search_refreshed` lose their read-allowed premise.
  - The primary write keeps `searcher_refreshed` (a write leaves the
    external generation alone). The restart case gets
    `searcher_refreshed_def`.
  - Takeover cases in `system_step_preserves_kept_writes` and
    `system_step_preserves_kept_search`, from
    `takeover_kept_writes_witness`.
- `Safety`:
  - `kept_write_search_visible` takes `searcher_refreshed (rls_searcher
    (sys_listeners st))`. In `a6_restart_witness` the post-recovery refresh
    gives it (`ref5`).
  - New `takeover_reads_promoted_engine` and `takeover_keeps_covered_writes`.
  - `a4_failover_witness` part 1 also shows that the acked write the
    promoted copy applied is a kept write of the new primary.
- Docs: D60 (A9 scope, B3's replica half pulled forward, searcher and kept
  writes at a takeover); FIDELITY_GAPS A9 "Since M108" and the M104 text;
  README §4; TRACEABILITY; status (new "Safety / failover" section, M104
  rows).

## Against the plan (`M108.md`)

- Changes 1–3 done as planned.
- Added beyond the plan: `takeover_kept_writes_witness`,
  `restart_searcher_fields`, and the kept-write conjunct in
  `a4_failover_witness`, which is a reachable takeover where
  `takeover_keeps_covered_writes`'s premises hold.
- `restart_searcher_fields` is not a simp lemma, so restart proofs that
  unfold `restart_searcher` behave as before.

## Build

`Elasticsearch_Document_Write`, 40 theories: 0 errors (warnings ignored).
