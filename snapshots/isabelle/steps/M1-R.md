# M1-R: review and refactor M1

Read [COMMON.md](COMMON.md) and then [REVIEW.md](REVIEW.md). Together they are your briefing. This
brief only adds what is specific to M1. Do this step after M1.4 is done and committed.

## What M1 consists of

Read `steps/M0-report.md`, `steps/M1-1-report.md` to `steps/M1-4-report.md`, then the theories.
The model so far: blob container, repository data and the reference graph, cluster state, one
master and one data node, the root protocol, shard snapshot, finalize, restore, the invariant
families and `Safety.thy`.

## Hints for this review

- **Size.** After M1.3 `Integrity_Invariants.thy` was about 2800 lines and
  `Generation_Invariants.thy` about 1000, `Blob_Store_Repository.thy` about 650 and
  `Repository_Data.thy` about 700. These are the first candidates for splitting. A natural split
  of the invariants is by what the clause is about (for example per-operation clauses for the
  snapshot shard, for finalize and for the root protocol, versus clauses about the blob store as a
  whole), consistent with the property families of CONVENTIONS.md section 2. Several families may
  be mixed in one file: look at the clause names. M2 will add deduplication, several snapshots and
  the shard generation chain, which grow the same files again, so leave room in the structure.
- **Duplication.** There is one preservation lemma per rule for each family, and they repeat
  similar frame reasoning (a rule changes the store at one blob, or the cluster state in one task,
  and leaves the rest). Look for an extractable lemma that makes each short.
- **Naming.** The record selectors `blob_store`, `generation`, `repository_metadata`, `snapshots` and
  `shard_generations` clash with natural variable names, and the steps worked around it with
  `repository_store` and `root_generation`. Make the naming consistent and documented in one place
  (a short note in the overview of `Repository_Data.thy` or `Blob_Store_Repository.thy`), without
  changing the meaning of any definition. If renaming the selectors would remove the clash, weigh
  the cost and either do it or record it as a proposal.
- **Documentation.** The M1.1 to M1.4 agents wrote comments as they went. Check that each theory
  opens with an overview, each rule names its Java method and phase and the reason for its
  atomicity, and no comment mentions milestones or how the model was built up. Check `Index_latest`
  handling, the placeholder-looking definitions from earlier steps (for instance anything that was
  empty when first defined) and the comments that explain them.
- **Traceability.** `TRACEABILITY.md` does not exist yet. Create it per REVIEW.md item 8 from the M0
  Java notes and the rules as they now are. This is the first one, so give it a clear layout that
  later milestones extend.
- **Smoke test.** The M1.3 agent proved an explicit 16-step run to a finalized snapshot in a scratch
  session and did not commit it. Run a similar check after your refactoring (a scratch session, not
  committed) to show the rules still fire. Do not add it to the theories.
- **Theorems to protect.** `repository_never_corrupted`, `index_blobs_write_once`,
  `blobs_never_overwritten`, `created_snapshot_restorable`, `restore_reads_succeed`, and the
  statement of the invariant `system_invariant`.

## Acceptance

As in REVIEW.md. In particular the full build passes, the theorem statements are unchanged in
meaning, every change is its own commit, and `steps/M1-R-report.md` and `TRACEABILITY.md` are
committed. Update M1-R in `steps/README.md` to done with the work commit hash.
