# M3.4 report: the blob-free SIP machine

Done. Work commits: 17f6df3 (machine), a5bc117 (queueing), 02a72ab (exclusion), d5209ea (guarantees), after ac72f6b
(Java notes, `steps/M3-4-java-notes.md`). The report commit follows.

## Built (no blob anywhere; imports only `Contract_Events`, `Boundary_Events`)

- `Snapshots_In_Progress.thy`: `sip_state` (entries in start order, delete entries, cleanup, restores, `write_task` slot,
  `safe_generation`, `repository_shard_generations`), `sip_event`, `sip_step` (13 rules, each names its Java method),
  `sip_rely_input` (SIP-R1 to R3), `interpretation sip: labelled_rely_guarantee` with `'shared = unit`.
- `Snapshots_In_Progress_Queueing.thy`, `_Commit.thy`: `shard_queueing` (G1), `queued_shards_follow_active`,
  `generation_hand_over` (G2), over `chain key entries` (statuses of one shard in start order). Lemmas `queueing_append_entry`,
  `queueing_update_shard`, `queueing_finalize`, `queueing_finish_delete`, `queueing_same_entries`.
- `Snapshots_In_Progress_Exclusion.thy`, `_Write_Slot.thy`: `deletion_queue_shape`, `delete_excludes_work` (G3),
  `write_slot_exclusion`, `operations_expect_safe_generation` (G5), `cleanup_excludes_operations` (G4),
  `restores_not_deleted` (G7), bundled as `exclusion`, with `exclusion_preserved`, `cleanup_not_with_write`.
- `Snapshots_In_Progress_Guarantees.thy`: `sip_guarantee`, the three obligations, `sip_guarantee_holds`, and
  `sip_g1_one_active_shard_snapshot`, `sip_g2_generation_hand_over`, `sip_g3_delete_excludes_work`,
  `sip_g4_cleanup_excludes_everything`, `sip_g5_one_root_writer`, `sip_g7_restore_and_delete_disjoint`,
  `sip_g7_restore_start_refused`, `sip_g10_finalize_done_removes_entry`.

## Decisions and abstractions

- No shared state: the other subsystems only choose the next event, so their well-behaviour is `sip_rely_input`, a hypothesis
  of each rule that consumes an event. Every step is a local step. `rely` on `unit` is trivial. No refinement proof: the machine
  is its own contract at this layer.
- `INIT` markers are not labelled events: one task publishes many; a shard with status `Shard_init` has its marker out.
- Write slot (`Write_idle`, `Write_finalizing`, `Write_deleting`, `Write_choosing`) models `repositoriesRunningRepositoryDataWriteTasks`;
  `begin_*` picks a started delete before the first completed entry, at any later time than the trigger.
- Delete end merges the commit task and the removal task into one step (explained at `finish_delete_state`).
- `Receive_delete_done` carries the new safe generation and the new shard generations: `Boundary_Events.delete_response`
  has no field for them and SIP needs them (the Java has them in the `RepositoryData` of the response).
- Delete requests name only snapshots not in progress (abort not modelled). Node, `WAITING`, `PAUSED`, `FAILED`, `ABORTED`,
  `MISSING`, clones, concurrency limit and name checks that need the blobs are not modelled.

## Rely conditions assumed (`sip_rely_input`)

R1: a shard result only for a shard whose entry has it `Shard_init` (success only). R2: `Finalize_done` only for the
finalization in the slot with a generation above the expected one; delete response only for the delete in the slot with a
generation not below it; cleanup response only while a cleanup runs; `Restore_finish` only for a restore in progress. R3: one
master, atomic tasks (no condition).

## Guarantees: proved and not

Proved: SIP-G1, G2, G3 (for an executing delete), G4, G5 (one write in the slot, expecting the safe generation; every entry
re-based to it), G7, G10 (the commit removes the entry; the machine has no tail state). Not modelled: SIP-G6, SIP-G8, SIP-G9 (across
the repository data) and abort (phase F, M6.4). Nothing suspiciously easy except G7's second half, which is the guard of `start_restore`
(the delete half is the guard of `delete_request_allowed`); the invariant `restores_not_deleted` is what survives every rule.

## Differences from the contract (details in the Java notes; no `JAVA_ISSUES.md` entry)

No `META_DATA` state. SIP-G3: only an executing delete queues new snapshots, a waiting one does not (the waiting delete then
waits for them). Cleanup is rejected, not queued, and checks "no snapshot entry, no delete entry" not the slot. Delete and
finalize use the repository data's generation, `repositoryStateId` is re-based by `BlobStoreRepository` in the commit task.

## For the use cases and the next steps

Reuse `sip_step`, `chain`, `exclusion`, `queueing`. A delete runs only with no entry writing, so SH-R1, FN-R1 and DC-R1 reduce
to `sip_g3` and `sip_g5`; RS-R2 and DC-R3 to `sip_g7`; SH-R2, FN-R4, RP-R5 to `sip_g1`, `sip_g2`, `sip_g5`. The abort case of a
delete (M6.4) needs a rule that changes `Shard_init` to an abort marker and the failed-shard outcomes (phase F). Extending the
machine means new shard statuses in `shard_status`: `chain_before` then needs the new unfinished statuses.

## Build

`isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .` after the formatter; final line:
`0:01:01 elapsed time, 0:00:58 cpu time, factor 0.95`.
