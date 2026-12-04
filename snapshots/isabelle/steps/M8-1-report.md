# M8.1 report: the remote read-only reader

Outcome: `remote_observed_snapshot_restorable` is proved for the highest root of any (possibly stale) listing, with no new rule in `system_step` and no change to any earlier theorem. Full build green, no `sorry`, no locale hypotheses. Branch: main (`2026/11/27/snapshots-model`).

## Built
- `Remote_Reader_Contract`: `reader_local` (listing, data read, restore results), `highest_root_data` (the highest root blob above the empty generation: what a listing yields, A10), `reader_step store history local'` with `observe` (a pair of the history), `read_data` (enabled only when `index-g` holds the listed data: A18; an absent root is a clean failure), `restore` (result `restorable_data`); `reader_guarantee`; `reader_read_removed_root`, `reader_read_returns_listed_blob` (RR-G3, DC-G7). Footprint none: the step has no store output (RR-G1).
- `System_Remote_Reader`: the world `remote_world` (system, `world_history`, `world_deleted`, reader), `world_step`, `remote.reachable`, ghosts DERIVED from the states (`state_history`, `state_deleted`: no rule touched). `system_step_generation_pending` (the safe generation moves at most to the pending one), `root_data_stays` (a root at or above the safe generation keeps its data), `lives_on`, `lives_on_step`, `highest_root_lives_on`, `root_at_or_above_safe_intact`, `lives_on_restorable`, `world_ok` (initial and step), the theorems `remote_observed_snapshot_restorable`, `remote_restore_fails_only_after_delete`, `highest_root_intact` (RP-G8 restated).

## The argument (short; it proved at the first build, which is suspicious only until one sees why)
The invariant is `lives_on`: S of an observed data lives on in the data of a root at or above the safe generation, same shards and references. The root of a state's listing is the highest root, so it is at or above the safe root, hence intact and protected (`root_kept_roots`). The safe generation passes such a root only when it was the safe root (at most the pending, at most safe + 1), and then `finalized_snapshot_shards_immutable` carries S to the new safe data unless a delete of S started. All the weight is in the earlier invariants (`no_lost_updates`, `unresolved_intact`, `roots_not_above_pending`, K1 to K3); nothing new about the removals was needed because `lives_on` speaks of data, and persistence of blobs comes from `repository_never_corrupted` and `unresolved_intact` at each state.

## Restated against README section 4 (decision D107)
`restorable store g S` became `restorable_data store D S` (the root `g` may be removed since), and `not delete_started state S` the history `S not in world_deleted` (the state-based `delete_started` is false after a finished delete while an older root's data still names S).

## The stale-root question: a candidate Java issue (D108, A18)
Observing the HIGHEST root excludes the stale roots of late landings (A17: below the safe generation, never highest). But the READ after the listing is a separate step: the highest root `g` listed (for example a copy the resolution made at the generation of a failed write) can be removed by a cleanup and re-created by that failed write's late landing with the failed finalize's data (a snapshot never committed, blobs removed). Then the reader reads data naming a snapshot it cannot restore, and the theorem fails. Handled by the guard A18 (the read is enabled only for the listed data). NOT added to `JAVA_ISSUES.md`: the coordinator decides (options: keep A18; a theorem for a read atomic with the listing; forbid a late landing below the safe generation).

## Not done
`index.latest` (A10), the reader's own cluster state, restores that outlive a delete (M18), RR-R1 and RR-R2 exercised through `lives_on` only. The theory index is regenerated last.

Build: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`; last line `Finished Snapshots`.
