# M16-C report: contract review of M16.1

Documents only; no theory changed, no build. Commit `4a3d31e` (titles `M16-C:`).

## What changed
- `doc/contracts/status.md`: new section 'M16-C' with rows CS-G5, MT-G5, MT-G6, MT-R4, RP-G7, OPEN-13 (three parts), A8, A17/A19/A22, counts, undischarged list, text fixes and one cut-point observation.
- Contract text: `cluster-state.md` (status line and two stale sentences), `root-protocol.md` (status line), `master-takeover.md` (MT-G6 'not claimed', MT-R4), `multi-repository.md` (OPEN-13), contracts `README.md` (restart no longer deferred), `steps/README.md` (stale M16.1 'todo' row), `fault-plan.md` ('State at the close of M16' with M17 and M18 watch lists).

## Row counts
CS-G5 and MT-G6: not modelled to proved (system layer). MT-G5: gains the restart (the unknown generation of an existing store stays open). MT-R4, A8, A17, A19, A22: unchanged (assumed). No contradictions. No id or cut point changed.

## OPEN-13
(a) existing store with unknown generation: open (`system_initial` has an empty store; registration not modelled). (b) joint restart of every key: closed, `repositories_restart_reachable`. (c) late writes of a former life into a re-registered container: still open (A17 root blob, A19, A22; the restart adds no new form).

## A8, MT-R4
No theorem uses A8 now: the model's restart resolves by RP-G7. The Java's first load (best-effort listing, maximum `index-N`, `max` with the register's hint) assumes the listing shows every finished write; if it misses the highest one the next write builds on older data. True for file systems and strongly consistent S3.

## Rely conditions still undischarged
FN-R3 across sessions, MT-G4 (A3, JAVA-8); RS-R2, RS-R5 (M18); RP-G1, RP-R5 and CS-G4's view (M17).

## Proposal for the user (not applied)
A row for the master's copy of the shard generations (`restart_copy`, `link_handed_copy`, `link_shard_copy`): it has no contract row and is what made the restart provable.

## For M17 and M18
In `fault-plan.md`. M17: a restart resets caches and views; the Java's first load is the same shape as a listed view with a gap. M18: a restart ends all restores; `restore_starts_safe` refuses while `pending > generation`; the overwrite-window point stands and recurs after a restart because the dropped finalize's entry is re-run (A22).

## Java-issue candidates
None new from reading. (Observation, not an issue: after a restart the Java's removal tails die with their processes while the model lets them run: the model is a superset.)
