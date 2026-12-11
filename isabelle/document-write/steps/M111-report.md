# M111 report — FIDELITY_GAPS A9, part 4 (the acting primary replicates to every started copy)

## Built

- `System`: four step premises, each one of Java's orders (D63).
  - `sys_replication_complete_mark_stale` and
    `sys_replication_complete_fail_shard` need the copy out of the master's
    in-sync set and not initializing.
  - `sys_promotion_activate` and `sys_tracker_activate_primary` need the
    tracker's in-sync set to hold the master's, other than the copy
    itself.
  - `sys_master_start_replica` no longer starts the routing's primary;
    only `sys_master_start_primary` does.
  - `sys_recovery_start` needs the source's pending term to be the
    routing's term.
  - The text on retired copies says when the primary retires one.
  - Existing proofs follow.
- New theory `Started_Copies` (after `Line_Copies`, imported by `Safety`).
  - Routing views:
    - `routing_known`: the master's in-sync set and its initializing
      copies.
    - `routing_recovering`: the initializing copies other than the
      routing's primary.
    - `routing_assigned_ok`: started copies and the relocation target are
      assigned.
  - Routing lemmas. Each master step either shrinks the known and
    recovering sets or adds only a fresh id. A term rise empties the
    recovering set. These steps are failing one copy, failing a node's
    copies in turn, unassigning, starting a replica or the primary,
    initializing a replica, a primary or an existing-store primary,
    starting and completing a relocation.
  - Tracker lemmas: which tracker steps keep `rt_tracked` and the mode, and
    `update_from_master_tracked` (in primary mode the update keeps every
    tracked copy the master still knows).
  - The invariant `system_started_copies_ok`, with parts
    `started_retired_ok`, `routing_assigned_ok`, `started_term_ok`,
    `started_replica_mode_ok` and `started_primary_mode_ok`. It is proved
    over every step (`system_step_preserves_started_copies_ok`, with the
    frame lemma `started_copies_ok_frame` and the routing-step lemma
    `started_copies_ok_routing_step`) and holds on reachable states
    (`system_reachable_started_copies_ok`).
  - Theorems `retired_copy_never_started`, `replica_mode_writes_nothing`,
    `primary_tracks_started_copies`, `system_reachable_serving_assigned`
    and `new_replication_targets_started_copies`.
- `Safety`: imports `Started_Copies`. `a3_replication_witnesses` gains
  conclusion (4), the step that creates the write's operation, and there is
  a new `a9_started_copies_witness`. The fail-shard run in
  `a3_replication_witnesses` (3) has the master fail `r` before the primary
  completes, as the new premise requires.
- Docs: D63; FIDELITY_GAPS A9 "Since M111" (and the M110 bullet now points
  at M112); README §4; TRACEABILITY; status (Safety / failover).

## Against the plan (`M111.md`)

- Changes 1–3 done as planned.
- Criterion (b) is weaker than planned, and enough: the invariant holds
  that the routing's term is at most the acting primary's pending term,
  not equal to it, whenever a recovering copy has a record. A promotion
  that has not activated has a pending term below the routing's, so in
  replica mode no recovering copy has a record.
- The primary-mode part also covers a relocation target the master knows,
  which the relocation handoff needs.
- `system_reachable_serving_assigned` was added: the operation's targets
  are the tracked copies that are assigned (`system_step_new_replication_group`).
- The plan's citation of the promotion's activation was off by two lines:
  `IndexShard.java:741`, not `:743`. Fixed in the plan, `System`, D63,
  FIDELITY_GAPS and TRACEABILITY.
- The witnesses build on the A3 run rather than a new one. Its step from
  `s7` to `s8` creates the operation; at `s7` both copies are started and
  `p` is the acting primary.

## Build

`Elasticsearch_Document_Write`, 43 theories: 0 errors (warnings ignored).
`Started_Copies` and `Safety` were checked one by one; every theory that
depends on `System` is in `Safety`'s imports.
