# M4-C: contract review of M4

Read [COMMON.md](COMMON.md) and then [CONTRACT-REVIEW.md](CONTRACT-REVIEW.md). Together they are your briefing. This brief adds
what is specific to M4. The previous review is `steps/M3-C-report.md`, and `doc/contracts/status.md` is the table you maintain. You
edit documents and read theories. You change no theory and you do not build. Current rules apply: commit after every edit, titles start
`M4-C:` with no `Co-Authored-By` line, no smoke tests, no liveness.

## What M4 built, against the contracts

Read `steps/M4-1-report.md`, `steps/M4-2-report.md`, `steps/M4-3-report.md`, `steps/M4-R-report.md`, then the contracts and the
components (`Shard_Snapshotter_*`, `Root_Protocol_*`, `Finalizer_*`). These are the first contracts built as primary components with their own
state types. Each component states its rely as named conjuncts with a table of which other component discharges each.

- **SH** (`shard-snapshotter.md`): SH-G1, G2, G4 proved, G3 not modelled, G5 stated by the rules.
- **RP** (`root-protocol.md`): RP-G1 to G6 and G8 proved, G7 and failures not modelled.
- **FN** (`finalizer.md`): FN-G1, G2, G4, G5 proved, G3 not modelled. Index-metadata deduplication, idempotent `add_snapshot`, and the
  cleanup-list event are new. `Boundary_Events` gained the cleanup-list type, which the DC and FN Events sections should name.

## Contract text that the M4 reports flag as wrong or missing

Fix the *text* (keep ids) where the component and the Java show it is wrong, and record each in the status table and in the report:

- **SH-G1** says the generation blob "lists the history of g plus S's entry". The component cannot state the history half (the record
  does not keep `g`'s history after the write); what is proved is that the entry for S's name equals S's files and the `snap-` blob's
  files. The history half belongs to the finalizer's contract. Rewrite SH-G1 and say where the history half lives.
- **SH-G2** should say explicitly that the report writes no blob (the system-level lemma `shard_result_accepted` needs it).
- **RP-G6** says the published data keeps every snapshot of the data it was built on. That is false for a delete. M4.2 proved the
  restated form: the published data is the caller's data and was built on the safe generation's data at the commit. Rewrite RP-G6
  accordingly, and say that "keeps snapshots" is FN's guarantee (FN-G1) and the delete's (DC) own statement of what it removes.
- **RP-G4** mentions the re-basing in the same task: that is the SIP side of the shared commit event. Say so.
- **RP-R3** is two obligations (before the write: a start guard; until the commit: `rely_references_stay`). Split the text, keep the id.
- **FN-R2**'s discharge is partly a guard on receiving `Published` and partly rely conjuncts (M4.3 report).

## Hints for this review

- **The rely tables.** Each component's report maps its rely conjuncts to the other components that discharge them. For every entry,
  check that the cited contract and guarantee exist, say what the rely needs, and will be a *proved* fact once that component exists. List
  the ones whose discharger does not exist yet (the removal component's DC-G2 and DC-G6, SIP's connection, the restore component). Do
  not mark any rely condition discharged: that is the composition's job (M5.3).
- **Component versus monolith.** The status table's "evidence" for SH, RP and FN rows should now cite the components, not the monolith.
  Where a monolith theorem is the only evidence for a row (for example `no_lost_updates`), say so and what component-level fact will
  replace it at the system layer (M6).
- **Interfaces.** Do the components' footprints match the contracts' **Owns**, **Events in** and **Events out**? Differences found by the
  components: SH reads and answers markers and carries two ghosts; FN reads a view of the shard results; the RP commit is the joint event with
  SIP. Say which are text fixes and which are proposals.
- **The framework.** The M4.1 report proposed changes (environment events as labelled steps, dropping the unused `reachable_state` premise,
  a library locale for components that change one keyed record), deferred to M5.3 by `doc/decisions.md` D5. Check that `framework.md` and the
  recipe section M4-R added are accurate for three components, and list what M5.3 needs from the framework as seen from the contracts.
- **Open questions** that M4 answered: remove with a note. New ones: add.

## Acceptance

As in CONTRACT-REVIEW.md: `doc/contracts/status.md` updated for every row the milestone touched (no rows deleted), the contract documents
updated where M4 changed them, every edit its own commit, and `steps/M4-C-report.md` committed with any proposed cut-point or id changes listed
for the user. Update M4-C in `steps/README.md` to done with the work commit hash and link the brief.
