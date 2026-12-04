# M18-R report: review and refactor of M18.1

Branch `2026/11/27/snapshots-model`. Full build green (`Finished Snapshots (0:02:15 ...)`), no `sorry`. Meaning of every definition and theorem unchanged: the only theory edits are comments (listed below). `wip/build.sh` (untracked) deleted.

## Commits
- `5b0120e`: theory comments. `System_Restore_Safety` (overview and the 'every running restore' text still said the restore starts from the safe data by a guard of its start: now the marker task's check, A26), `System_Steps` (the requests text said the restore's start is a step of restore with the master's marker: now the request and the master's reads are steps of restore alone, the marker task is the step with the marker; the restart text says the master's unmarked reads end too), `System_Repository_View` ('when the restore is recorded' is 'when the marker task runs').
- Prose commit: README M18 paragraph (said the model sets the marker at the start; now says the two phases are built), DESIGN M18 entry (still said `restore_starts_safe` replaced 'by a proof'), `doc/system-digest.md` and CONVENTIONS layout list (the three new theorems were missing from `System_Restore_Safety`).
- `acbee50`: theory index regenerated.

## Checks
- `git diff m17 -- System_Unconditional.thy` is empty. `System_Headline.thy` differs in the overview prose only (the JAVA-9 item and the guards item now name `restore_task_checks`, A26): no restatement, no theorem or definition touched.
- Over the 461 added theory lines: no milestone or decision numbers, no `wf`, no single-character variable, no history comment. No theory comment says `restore_starts_safe` (other mentions are in decisions D42 and old step reports, which are history). Every added definition and lemma is used or is a stated theorem; `restore_shard_keys_master` is a simp rule.
- Dead code: none removed. One redundant conjunct noted, not changed (meaning): `restore_read_abandoned` requires `restore_run_master run \<noteq> Restoring_shards`, which every read record satisfies; removing it would change a definition's text and the proofs that unfold it.
- Prose accuracy: README section 4 (the restore theorems), A13 and A26 rows accurate; the README section 6 M18 paragraph fixed; `doc/invariants.md` (L3 note, guard list, JAVA-9 row) accurate; TRACEABILITY rows 49-50 give methods and lines, accurate; `System_Headline` overview accurate; CONVENTIONS fixed.

## Java line numbers (pinned `305a80f1d289`, `git show` in `~/src/elasticsearch`)
All correct: RestoreService 402 (`getRepositoryData(snapshotMetaExecutor`), 407-413 (the lookup by name; the `orElseThrow` is 414-419), 425 (`getSnapshotInfo`), 496, 639, 724 (`submitUnbatchedTask`), 2429 (`execute`), 2452 (`ensureSnapshotNotDeleted`), 2612 (`addAsRestore`), 2640-2649 (the entry and `putCustom`), 2689 (`reroute`), 2712-2723 (the check). BlobStoreRepository 2328, 2330, 2352, 2373, 2382, 2557, 3900, 3917, 3987, 4207; SnapshotDeletionStartBatcher 84, 311-317, 441-454, 455-460; StoreRecovery 557. 'RS 354-640' covers `restoreSnapshot` (354-) and `startRestore` (472-): loose but right. Nothing corrected.

## Observations
- The theorems for the fixed task are the old footprint theorems (the report says so); the content is the structure and that the check is the old guard.
- A26's table row cites `steps/M18-1-java-notes.md`, a step note: fine for a document, not a theory.

## Not done (needs the user)
- The unfixed variant is not a rule (argued). If wanted, see `fault-plan.md`.

## Build
`isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`: `Finished Snapshots`. Not re-timed per theory.
