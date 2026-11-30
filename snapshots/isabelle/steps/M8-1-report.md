# M8.1 report: the remote read-only reader (PLAN, written first)

Status: plan. The sections below are updated as the work lands.

## Shape (decisions)
- **The reader is an actor of its own, in a world beside `system`** (the shape of `System_Zombies`), not a participant of `system_step`: its steps change no shared state, so adding a component to `system` would only add a stutter case to every `*_step` proof. `system` and every theorem over it stay unchanged.
- `Remote_Reader_Contract`: `reader_local` (the listing it took, the data it read, the restore results), `reader_step` over a READ-ONLY store view and a history set: `observe` (takes a pair from the history), `read_data` (reads `index-g`: enabled only when the blob holds the data listed, an absent root is a clean failure, RR-G3), `restore` (reads the footprint of a snapshot of the data it read; the result is `restorable_data`). It has no store output, so RR-G1 is its type.
- `System_Remote_Reader` (after `System_Zombies`): `remote_world` = system + `world_history` + `world_deleted` + reader. The two ghosts are DERIVED from the state at every system step, so no rule of `system_step` is touched: `world_history` collects `highest_root_data` of every state so far (the highest `index-g` of the root listing, A10; a stale listing is the listing of an earlier state), `world_deleted` collects every snapshot for which `delete_started` has held.
- Why `world_deleted` (ghost) instead of `delete_started` of the current state: `delete_started` is false again after a delete completed, and then the stale data at the observed root still lists the snapshot. The README theorem is restated with the history of deletes ('no delete of S has ever started').
- Why the HIGHEST root and not 'any root ever present': a stale root re-created by a late landing (A17) is never the greatest (the safe root is above it and stays), so a listing never yields it.

## The invariant
For every (g, data) of the history, every snapshot S of data with S not in `world_deleted`: some root r at or above the safe generation holds data' with S in it and the same shards and references. Persistence: a root at or above the safe generation stays (protected: `root_kept_roots`, `system_step_store`); when the safe generation passes r (by at most one: it is at most the pending generation, at most the safe one plus one) r was the safe generation, so `finalized_snapshot_shards_immutable` gives the safe data after. Intactness of such a root: `root_safe_generation_intact` and `unresolved_intact` (every root not above the pending generation, `roots_not_above_pending`). Then `intact_restorable`.

## The stale-root question and the candidate
The read after the listing can find a root re-created by a late landing (the root `g` was the safe root when listed, was removed by a cleanup, and a root request that had been reported failed lands later at `g` with the data of the failed finalize, which names a snapshot that was never committed and whose blobs are gone). The model allows it (the resolution copy and the failed write use the same generation). Handling: `read_data` is enabled only if the blob holds the data that the listing showed (assumption A18); the interleaving is reported to the coordinator as a candidate Java issue (not in JAVA_ISSUES.md).

## Steps
1. This plan, committed.
2. `Remote_Reader_Contract`, `System_Remote_Reader` (world, ghosts, `s' <= pending`, root persistence, the invariant, the theorem). One full build after each.
3. RP-G8, DC-G7 restated; docs, decisions (D107 on), README sections 4 and 5, `System_Headline` prose, CONVENTIONS, digest, status, fault-plan, theory index.
