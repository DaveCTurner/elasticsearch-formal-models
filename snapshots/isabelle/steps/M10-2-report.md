# M10.2 report: the repository cleanup operation (in progress)

STATUS: plan. The Java notes are `steps/M10-2-java-notes.md`. The prerequisite (the slow case analysis of `shard_step_flight_raw`, split by
rule; the full build dropped from about 3 minutes to about 1 minute) is committed on the main branch.

## What exists

SIP already has the cleanup entry and SIP-G4: `cleanup :: generation option`, events `Cleanup_repository` / `Cleanup_done`, rules
`start_repository_cleanup` (no entry, no deletion, no cleanup) and `finish_repository_cleanup`; `sip_alone` takes them as local events and
the cleanup reports the safe generation unchanged. The cleanup does no work in the model: no list, no removal.

## Plan

1. Java notes (done). The cleanup is a `SnapshotsDeletion` of no snapshots: list root and index containers, read the data at the safe
   generation, write the same data as the next generation (the fence; JAVA-6 resolves an unresolved root first and the write then fails,
   so nothing is deleted), then bulk-delete the stale root blobs and drop the stale containers, relative to the ORIGINAL data.
2. The work of the cleanup as a system step `repository_cleanup_list` (participant Removal only, no store write, no SIP move): while the
   cleanup entry is open, the safe generation is the entry's, the root write slot is idle and `pending = generation` (the Java's write
   succeeded; the identity rewrite of the root is an abstraction), the removal tails receive the list the Java computes from the store
   listing and the data at the safe generation (stale root blobs, stale containers) as a `Delete_list_received`. The tails are the
   existing component: a failed or partial bulk delete is `removal_abandon`; the entry's end is the existing `Cleanup_done`.
3. Staged method: add the rule unguarded on WIP branch `m10-2-wip`, map the breakage with `wip/rest.sh`, repair theory by theory.
4. Obligations for the new list: the record clauses of `live_set` (L1a, L1b, L3, L4, K-clauses), DC-G1 and DC-G2 for the cleanup.
5. Headline: a cleanup never removes a blob needed by a restorable snapshot (`System_Headline`); zombie, restore, reader and clone checks.
6. Docs, contracts, decisions, theory index.
