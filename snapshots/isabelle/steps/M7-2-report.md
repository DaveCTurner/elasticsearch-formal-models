# M7.2 report: a partial bulk delete (COMPLETE)

Status: `removal_abandon` is a rule of the removal component and so of `system_step` (through `removal_alone`). Full build green on the main branch, no sorry, no locale hypotheses. Every headline theorem holds with no change of statement.

## Built
- `Blob_Container`: `delete_response` gains `Delete_failed`. `delete_blobs_ignoring_if_not_exists` is the success (every named blob removed) or a failure with any subset of the named blobs removed. Lemmas for every outcome: `delete_blobs_cases`, `delete_blobs_frame` (BC-G1), `delete_blobs_named`, `delete_blobs_only_removes`, `delete_blobs_absent_unchanged` (BC-G4); `delete_blobs_absent` and `delete_blobs_single` need a success.
- `Removal_Tails_Contract`: `removal_remove_blob` takes only a success; the new rule `removal_abandon key blobs containers` (a failed bulk delete: a subset of `blobs` is removed, the record forgets `blobs` and `containers`; the blobs that stayed and the blobs of an abandoned container are leaked). `removal_step` has the extra disjunct.
- `Removal_Tails_Steps`/`_Guarantees`: `removal_abandon_effect`, `removal_abandon_guarantee`, `removal_step_cases` (case `abandon`), `removal_step_shared_cases` (a step leaves the shared state as it was or removes a SET of listed unprotected blobs), `dc_g3_abandon_leaves_orphans`; `dc_g1_removal_names_listed`, `dc_g2_removal_keeps_protected` and the record lemmas cover the new case.
- System layer: `system_step_store_removed`, `removal_step_store`, `generation_ok_removed`, `generation_blobs_shrink` now speak of a set `removed` with `delete_blobs_effect`; the case lemmas over `removal_step` (Live_Roots, Live_Uuids, Live_Set, Held_Containers, Dropping_Containers, Shard_Generation_Links, Frame) gained an abandon case.

## Decisions
D102 (the Java's tails catch the failure, log it and do not retry; the model abandons the record's blobs; a container drop that failed after removing some blobs is listing, single removals, abandonment). The partial removal inside one call is covered by single removals followed by the abandonment (the removal order is arbitrary), so the call's partial effect and the rule agree.

## Fault pass
No statement of `System_Headline` or the use-case theorems changed: each is over `system_step`. No clause says a listed blob is gone after the tail, so none needed 'or leaked'. A leaked blob needs no orphan class: the presence clauses speak of minted uuids, which stay true. A leaked blob is never named again: lists come from data differences and leaked blobs are in no data, names are fresh (A3), an abandoned container's index id is not live (L3). The only collector of leaked blobs is the repository cleanup (M10). `delete_started`, the create guards and the A13/A14 assumptions are untouched.

## Java findings
None. The tails' catch-and-log behaviour is as D81 recorded; no JAVA_ISSUES.md entry added.

## Docs
`doc/contracts/blob-container.md`, `delete-and-cleanup.md`, `status.md` (BC-G1, BC-G4, DC-G3, DC-G4), `doc/invariants.md` section 12, the digest, `fault-plan.md`, `doc/decisions.md` D102, README A9 note.

## What moves on
M7.3 to M7.5: zombie masters and takeover; the JAVA-6 session and the cluster-state tasks (CS-G2, CS-G3); the shard snapshotter's failure (SH-G3, M9). Orphans stay leaked (D81).

Build command: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`; last line `Finished Snapshots`.
