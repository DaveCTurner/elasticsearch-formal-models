# M11.2 report: new-master takeover with an operation in flight (PLAN; work in progress)

## Plan (stages)

1. Add the `system_step` rule `master_takeover` (participants Sip, Shard, Root, Finalize, Delete), unguarded:
   the slot becomes `Write_idle`; `system_finalize` and `system_delete` become `None`; the master's `Clone_write_*`
   records are dropped; the root write in flight is dropped, a write at `Write_root_blob`/`Commit_root` joins
   `root_inflight` (it may land late) and, above the safe generation, `system_unresolved`; the blobs the dropped
   finalize and delete may have written join `system_orphans` (`failed_finalize_orphans`, `failed_publish_orphans`,
   `failed_delete_orphans`, `failed_delete_publish_orphans`). Entries, deletions, cleanup, register, store are unchanged
   (a new master keeps no local state, entries are re-run by `begin_finalize_snapshot` / `begin_delete_snapshots`).
   `master_clone_position` moves to `System_Steps`.
2. Map the breakage with the temporary `Snapshots_Base` split and `wip/rest.sh`.
3. Repair the theories on branch `m11-2-wip`, committing after each; ff-merge to main when green.
4. Restate FN-R5 / `overwrote_blob` for the same snapshot's own `snap-`/`meta-` blobs (D128).
5. `master_takes_office` loses its guard; docs (master-takeover.md, status.md, invariants, digest, fault-plan,
   README, `System_Headline` prose, decisions), theory index last.

Late landing of the dropped operation's later blob writes (beyond root writes in flight) is the open modelling
question: see the status section below.

## Status
Not started beyond the plan.
