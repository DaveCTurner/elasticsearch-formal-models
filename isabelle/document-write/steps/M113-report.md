# M113 report — O3 (A9 follow-up): the primary's tracker keeps a removed copy until the routing update

## Built

- `System`:
  - `sys_replication_complete_mark_stale` and
    `sys_replication_complete_fail_shard` retire the copy and leave
    `sys_tracker` alone. `sys_tracker_update_from_master` has no retired-id
    premise.
  - `system_replication_ok` loses its third conjunct (no retired id in the
    tracker's in-sync set). Its helpers lose their in-sync premises:
    `system_replication_ok_cong`, `system_replication_ok_tracker_update`
    (now for any tracker), `system_replication_ok_processed_mono` and
    `system_replication_ok_update_op`.
  - `system_step_tracker_cases` loses its `remove` alternative, since no
    step calls `remove_in_sync` any more; the global-checkpoint and tracking
    preservation proofs drop that case.
  - `acked_write_replicated_or_removed` and `acked_write_durable_on_replicas`
    say a removed copy is retired, where they said "retired and out of the
    tracker's in-sync set".
- `Safety`:
  - `acked_write_on_in_sync_copies` quantifies over the master's in-sync
    set and is proved with `retired_copy_never_started`.
  - `acked_request_write_durable_in_replica_stores` and
    `acked_request_write_survives_replica_crash` take the copy in the
    master's in-sync set.
  - `a3_replication_witnesses` (3) now reaches the window: an acked write
    whose removed copy is out of the master's in-sync set and still in the
    tracker's. The new part (5) is the next step, the primary applying the
    master's routing, after which the copy is neither in-sync nor tracked.
  - `a5_replica_durability_witness` (2) and `a6_async_replica_loss_witness`
    show the replica in the master's in-sync set.
  - Three witness runs no longer prove the routing update's old premise.
- Docs: D65, plus the decision index rows D58–D64, which were missing; a
  note on D19; O3 resolved; O27 for the other retired-id refusals;
  FIDELITY_GAPS A3 (d), the A9 follow-up, B12 and B14; README §4;
  TRACEABILITY; status (A3, A5 and the REQUEST replica-store rows).

## Against the plan (`M113.md`)

- Changes 1–4 done as planned.
- `system_step_tracker_cases` lost its `remove` alternative, which the plan
  did not list; leaving it would have kept a dead case in two proofs.
- The REQUEST and ASYNC replica witnesses needed the routing threaded
  through their state facts (`sys_routing … = sys_routing s4`), appended at
  the end of each list so that indexed references keep their meaning.
- `Started_Copies`, `Acked_Copies`, `Line_Copies`, `Failover` and
  `Restart_Durability` needed no change. M111's and M112's invariants never
  relied on the tracker dropping the copy at the completion.

## Build

`Elasticsearch_Document_Write`, 44 theories: 0 errors (warnings ignored).
`System` (6,072 commands), `Restart_Durability` (3,318), `Failover` (874),
`Line_Copies` (1,633), `Started_Copies` (892), `Acked_Copies` (663),
`Predicates_System` (34) and `Safety` (4,927) were checked one by one.
