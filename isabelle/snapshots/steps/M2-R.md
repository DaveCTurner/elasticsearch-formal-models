# M2-R: review and refactor M2

Read [COMMON.md](COMMON.md) and then [REVIEW.md](REVIEW.md). Together they are your briefing. This
brief adds what is specific to M2. Do this step after M2.6 is done and committed. You did not write this
code: read it as a newcomer.

## What M2 consists of

`steps/M2-1-report.md` to `steps/M2-6-report.md`, then the theories. Since M1 the model gained: a shard
generation chain, deduplication, several indices and shards per snapshot, finalize's cleanup (the
first deletes, as a separate cleanup record), the history ghosts and `no_lost_updates` and
`generation_monotonic`, and three more invariant families (consistency, sound shard generations,
immutability). There are now about 32 theories and 16,900 lines. The last review (`steps/M1-R-report.md`)
is the model of what to do and what it measured.

## Hints for this review

- **Size.** These are over the 700-line guide and are the first candidates: `Protection_Invariants`
  (about 1800), `Restore_Finalized_Snapshots` (about 1360), `Repository_Data` (about 1190),
  `Blob_Store_Repository` (about 1030). `Generation_Preservation`, `Integrity_Snapshot_Shard`,
  `Restore_Invariants`, `Shard_Generation_Preservation` and `Shard_Generation_Master` are close.
  Split along the structure of CONVENTIONS.md section 2: one theory per property family, and within a
  component one theory per group of rules that follow one Java method. For `Repository_Data`, look at
  its sections: blob names and contents, the reference graph, `intact` and `restorable`, the cleanup
  lists, and the consistency definitions are different concerns. For `Blob_Store_Repository`, the
  in-flight records, the ghosts and the rules of `snapshotShard`, `finalizeSnapshot` and `writeIndexGen`
  are separable. Update CONVENTIONS.md section 2 and `ROOT`. Prefer splits that shorten an incremental
  rebuild. The next milestone (M3, delete) will touch `Repository_Data` and the protection clauses, so
  leave them in a shape where a delete rule has an obvious home.
- **Qualified imports.** The theories added in M2.6 import `Snapshots.X`; the others import `X`.
  Make them consistent.
- **Duplication.** M2 added many more per-rule preservation lemmas for each family, with frame lemmas
  that look alike across `Shard_Generation_Frames`, `Integrity_Snapshot_Shard`, `Generation_Preservation`
  and `Protection_Invariants`. Look for common structure (for example the effect of each step on the
  blobs, which `system_step_blob_effect` already captures) that several families can share instead of
  reproving. Keep one preservation lemma per rule per family.
- **Proof speed.** Report the slowest theories before and after. A full build takes about 50 s; see
  whether a split or a lemma extraction brings it down.
- **Naming and documentation.** Check that each new theory has an overview, that the names of the
  clauses say what they state, that `status_clauses_frame` taking the key `undefined` (M2.6 report) is
  explained or replaced by something clearer, and that no comment mentions how the model was built up.
  The record selectors (`blob_store`, `generation`, `repository_metadata`, `snapshots`, `shard_generations`)
  are Java names; the `repository_store`, `root_generation` convention is documented. Do **not** rename
  the selectors in this step.
- **Divergences between the model and the plan.** Bring README.md and DESIGN.md up to date where the model
  legitimately differs, and list the rest. Known ones to check: DESIGN.md section 15 says a shard generation
  blob lists *snapshots*, but the model's content lists *data files* and the lower bound is on files
  (`steps/M2-6-report.md`); the cleanup list and the order of the deletes (M2.4); the ghosts of M2.5 and
  what a stale master breaks (M2.5 report); `reset_step` is empty. Describe each in the report as an
  accurate statement of what the model does and, where the model is weaker than the plan, say so
  plainly. Do not change the model to match the plan.
- **Traceability.** `TRACEABILITY.md` was extended in each step. Check it is complete for every rule of
  the model (compare the list of rules in the theories with its rows), that every row has Java lines and
  an atomicity reason, and that the open questions are current. Add the rows that are missing.
- **Nitpick evidence.** The M2.6 report says almost every one-step goal was "outside Nitpick's supported
  fragment". Find out why (the records with several map fields, a large unfolded definition, the
  typedecls?) and whether a different formulation of the one-step goals would make them testable, for
  instance by stating each clause over a small projection. Do not spend more than a bounded effort on
  this. Record in the report what you found and whether a cheap fix exists; do not change any clause.
- **Smoke test.** Prove in a scratch session (not committed) that the rules still fire after the
  refactoring, for instance a run with two snapshots, the second reusing a blob, and its cleanup. Do not
  add it to the theories.
- **Theorems to protect.** `repository_never_corrupted`, `repository_never_marked_corrupted`,
  `index_blobs_write_once`, `blobs_never_overwritten`, `created_snapshot_restorable`,
  `restore_reads_succeed`, `no_lost_updates`, `generation_monotonic`, `generation_read_never_decreases`,
  the consistency, sound-shard-generation and immutability statements of `Safety.thy`, and the
  definitions `intact`, `restorable`, `system_step`, `initial_state`, `system_invariant`. Use the same kind of
  before-and-after comparison of statements that M1-R used, and say how.

## Acceptance

As in REVIEW.md. The full build passes with no `sorry`, the theorem statements and key definitions are
unchanged in meaning, every change is its own commit with a build before it, and
`steps/M2-R-report.md` is committed. Update M2-R in `steps/README.md` to done with the work commit hash.
