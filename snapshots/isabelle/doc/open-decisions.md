# Open decisions for the reviewer

Everything earlier reviews proposed 'for the coordinator, user or maintainer to decide' that was not applied, and the
decisions the orchestrator made unsupervised that deserve a second look. Each item says what was proposed, where it
came from, and the orchestrator's recommendation. Nothing here blocks a result: the model stands as built.

## 1. Cut-point and contract proposals (documents only; no theory depends on them)

| # | Proposal | Source | Recommendation |
| --- | --- | --- | --- |
| 1 | Add rely rows MT-R5 (A21), MT-R6 (A22), FN-R6 (A23), FN-R7 (A24) and MR-R5 so the assumptions are tracked as rows | M11-C, M12-C, M14-C, M13-C | Do it when the contracts are next edited; today they are named in text |
| 2 | A contract row for `restart_copy`, `link_handed_copy`, `link_shard_copy` (the master's copy of the shard generations) | M16-C | Yes: it is what made the restart provable |
| 3 | An owner for `data_agreement`, `entries_ordered` and `copy_related`: clauses of no contract | M11-C, M12-C | Keep as system clauses and say so in `framework.md` (cheapest) |
| 4 | A finalizer guarantee 'the root loses nothing the data holds' with A24 as its assumption | M14-C | Only if A24 is kept as an assumption |
| 5 | DC-G8 (the cleanup's list is unreferenced and unprotected); SIP-G8 split (terminal statuses, abort) | M10-C, M9-C | Optional, ids only |
| 6 | MR-G1 restates BC-G1 and MR-R2 restates A4: keep MR-G1 as BC-G1 'for many containers' | M13-C | Yes |
| 7 | A row for the master's reads before the restore marker (no id names the window) and for A26, which spans RS, RP, SIP and RV | M18-C | Add one row, owned by RS |
| 8 | Parameterise the finalize rule by the store type (makes A23 a theorem for cloud stores; OPEN-14) | M14-C | Recommended against: about 30 theories (D123) for a file-store-only window |
| 9 | Restate the headline theorems over the view world (so the view is a participant, not a hypothetical read) | M17-C, M18-C | Against: about 30 theories case on `system_step` (D148); `view_restore_start_safe` states it for a read |
| 10 | Model the unfixed restore task as a rule, to show the failure the check prevents | M18-C | Against: a restore's shard recovery has no failing outcome in the model |
| 11 | A zombie finalize or delete slot, or a clone-dropping takeover, so A17, A19 and A22 become theorems (OPEN-8; D129, D140) | M11-C, M12-C | Against unless the reviewer distrusts A22: about 30 theories |
| 12 | Keep or restate A18 (the remote reader reads the listed data): keep as the named fix of JAVA-15 (D109) | M8.1 | Keep; ask Q7 |
| 13 | Cover the master's reads before the marker with a theorem (needs the data's age against the register) | M18-C | Only if JAVA-9 is not fixed as A26 assumes |
| 14 | M15 (two writer clusters A4, overlapping namespaces A7) was skipped (D145); reverse only if misuse behaviour matters | M14-C | Keep skipped |

## 2. Unsupervised decisions that deserve a second look

Most entries of `decisions.md` say 'my decision'; these changed what is proved or assumed, or closed a question by assumption.

| Decision | Why it deserves a look |
| --- | --- |
| D45 | Agents leave unfinished proofs in the shared tree; a process rule, but it shaped every later hand-over |
| D59, D67, D70, D74 | Obligations removed from a locale, a guard accepted as debt, then proved redundant and kept in the rule: confirm that no guard still excludes executions (the headline theorems have no locale hypothesis, checked at the end) |
| D80, D93, D100 | Statements weakened or behaviour fixed by the model (the next waiting write fails once; two statements weakened to what the users read; the not-held conjunct weakened) |
| D88 | WIP branches instead of patches; a process rule |
| D108, D109 | A18 kept as an assumption on the reader; JAVA-15 only a candidate |
| D123 | No mechanism makes a `system_step` rule cheap; this is why D128, D140, D144, D148 and proposals 8 to 11 above stop short |
| D128, D129 | The takeover is built in two steps; the old master's clone records are kept and not-yet-issued writes of a dropped operation are assumed not to land late |
| D131, D132 | Alternative B for the takeover with a finalize in flight, then a guard (A21, JAVA-16): the one assumption that excludes a reachable takeover interleaving |
| D138, D140, D141, D142 | OPEN-6 and OPEN-7 closed by A22 and not built; the overwrite window as a failed read with A23 excluding the destructive overwrite; the listing may miss blobs (A8 released) |
| D144 | Repositories are an independent product; registration and re-registration are not modelled (OPEN-13) |
| D145 | M15 skipped |
| D146 | Format versions and store types at the data level only; rolling upgrades are vacuous at this commit |
| D147, D148, D149 | The restart rule, the view as a world beside the system, the two-phase restore with the marker task check (A26) |

## 3. Java issues that need the maintainer's call

- Q1 to Q10 in `questions-for-maintainer.md`. The proofs assume the fixed behaviour for JAVA-6, 8, 9, 10, 12, 13, 14, 16, 17 and 18 (A3, A11, A13, A14, A21, A23, A24, A25, A26) and A18 for JAVA-15. If a question is answered 'the Java behaves as the model assumes today', the assumption becomes environment behaviour and no fix is needed.
- JAVA-12 and JAVA-9 now say the fix belongs at four places (create, clone start, delete start, the restore's marker task) and that the task must carry the generation it read (`JAVA_ISSUES.md`, updates).
- JAVA-1, JAVA-2 and JAVA-4 were read and found harmless in the model; they stay candidates until the maintainer closes them.
- `RestoreSourceProtection` (`SnapshotDeletionStartBatcher.java:319`, default `NOOP`) is an extension point that can protect a restore source beyond `RestoreInProgress`. It is not modelled; with the default the model is exact. A custom implementation can only add protection.
