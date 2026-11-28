# M3-C: contract review of M3

Read [COMMON.md](COMMON.md) and then [CONTRACT-REVIEW.md](CONTRACT-REVIEW.md). Together they are your briefing. This
brief adds what is specific to M3. The previous review is `steps/M2-C-report.md`, and `doc/contracts/status.md` is the
table you maintain. You edit documents and read theories. You change no theory and you do not build. Current rules
apply: commit after every edit, titles start `M3-C:` with no `Co-Authored-By` line, no smoke tests, no liveness.

## What M3 built, against the contracts

Read `steps/M3-1-report.md` to `steps/M3-4-report.md`, `steps/M3-4-java-notes.md`, `steps/M3-R-report.md`, then the
contracts and the theories.

- **SIP (snapshots-in-progress.md).** The blob-free machine now exists (`Snapshots_In_Progress*.thy`, 13 rules, framework
  instance) and proves SIP-G1, G2, G3, G4, G5, G7 and G10. This is the first contract implemented from a systematic reading
  of the Java, and the reading found differences from the contract text. SIP-G6, G8 and abort are not modelled.
- **SH (shard-snapshotter.md) and FN, DC.** M3.1 changed the shard generation blob to a map from snapshot name to data
  files, strengthened the sound shard generation lower bound to per snapshot by name, and added name uniqueness and the
  name-in-use check at the start. Check SH-G1, SH-G5, the SIP-G9 row and the DC open question about the per-snapshot
  structure against that.
- **Framework and boundary events** (`framework.md`, the Events sections of every contract). New in M3.2 and M3.3: the rely
  may depend on the local state, and the event types with their failure outcomes.
- **Not built:** RR, MT, the snapshot delete, the blob-container fault outcomes.

## Hints for this review

- **The SIP contract against the Java.** `steps/M3-4-java-notes.md` has a "Differences from the contract" list. For each
  difference decide: is it an error of text in the contract (fix the text, keep the ids), or a substantive gap that needs a
  decision (propose, do not make the change)? At least these: the Java has no `META_DATA` deletion state; only an
  *executing* delete queues new snapshots, a waiting one does not; repository cleanup is *rejected* and not queued, and
  checks "no snapshot entry, no delete entry" and not the write slot; `repositoryStateId` is re-based by
  `BlobStoreRepository` in the commit task. Check that SIP-G3, SIP-G4 and SIP-G5 say what the Java does.
- **Interface mismatches.** The M3-R report proposes aligning `delete_response` with `Receive_delete_done` (the model's
  delete completion carries the new safe generation and shard generations, the event type has no fields for them). Decide
  whether this is a text fix, a proposed interface change, or a sign that the cut point is wrong, and say which. Do the same for
  "the machine reads shard results from its own state rather than from `finalize_start`" and for the missing no-op branch of
  `delete_snapshots_new_entry` (a delete already covered by an existing entry: the model allows a redundant second entry).
  Does SIP-G3 or a rely condition of DC need to say something about it?
- **The framework against its use.** The first use needed no shared state and no refinement. Does `framework.md` say what a
  subsystem with *no shared state* looks like, and that a contract which is its own machine needs no refinement proof? Is
  anything in the guide wrong or missing given M3.4?
- **Status table.** Update the SIP rows (proved, with the theory and lemma names), the SH rows for M3.1, SIP-G9 (names are now
  modelled in the monolith, not in the SIP machine: say precisely where each holds), and the notes on rely conditions that
  were "discharged by construction". Which of them are now discharged by a *proved* SIP guarantee (SH-R2, FN-R4, RP-R5 for
  serialisation; DC-R1, RS-R2 for the delete exclusion), and which still hold only because the monolith is sequential? The
  SIP machine is not yet connected to the monolith. Say so in each row, and do not mark a rely condition discharged by SIP
  until the system layer uses it (M6).
- **Cut points.** Does the SIP machine's interface match what SH, FN and DC need from it? In particular the shared event
  `report_shard_generation`, and whether the finalize hand-over (`finalize_start`) carries enough for FN. Propose changes,
  do not make them.
- **Open questions** of each contract that the milestone answered (for example META_DATA, the cleanup rule, "finalization
  done"): remove them with a note of the answer. Add the new ones.

## Acceptance

As in CONTRACT-REVIEW.md: `doc/contracts/status.md` updated for every row the milestone touched (no rows deleted),
the contract documents updated where M3 changed them, every edit its own commit, and `steps/M3-C-report.md`
committed with the proposed cut-point changes listed for the user. Update M3-C in `steps/README.md` to done with the work
commit hash.
