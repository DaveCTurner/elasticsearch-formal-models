# M11.1 report: new-master takeover (first part: at a rest point of the old master)

Status: the first part is done and merged on `2026/11/27/snapshots-model`; the second part (takeover with an operation in flight) is recorded as M11.2 and not started in the model.

## Plan and why it divides

Java notes: `steps/M11-1-java-notes.md`. The finding that decides the split: a new master keeps no local state beyond the cluster state and the repository, and re-runs the first completed entry or STARTED deletion by the code of a fresh operation (`runNextRepositoryDataWriteTask`); the cleanup entry is removed; a same-node re-election keeps the slot and the in-flight operation. So
1. at a rest point of the old master (slot free, finalize, delete, root write and master clones at rest) the new master is the old master and the takeover is the identity on the model: **M11.1**, done;
2. with an operation in flight the old operation continues as a zombie beside the new master's re-run: that needs one instance of Finalize, Delete, Root per master or a rule that drops the old positions: **M11.2**, planned in `doc/contracts/fault-plan.md` ('State at the close of M11.1').

## Built

- `System_Zombies`: `takeover_free` replaced by `takeover_at_rest` (guard of `master_takes_office`) and `master_clone_position`. Entries, deletions and the cleanup entry may exist at the takeover. No other theory changed except the prose of `System_Headline`.
- No theorem changed or was added: `zombie_reachable_projects` holds because the takeover leaves the system alone, so `system_guarantee_holds_unconditional`, the headline theorems and every `zombie_*` theorem are unchanged and the list of what had to be strengthened is empty. This is suspiciously easy by design: the claim it carries is only that a new master at a rest point is the old master, which is the Java reading above, not a proof about recovery.
- Docs: README A16 row and prose, `master-takeover.md` (section 'M11.1'), `status.md` MT rows, `fault-plan.md`, D127, digest, TRACEABILITY, `steps/README.md`.

## Modelling decisions and abstractions

- `Cleanup_done` with the safe generation (an existing local master step) covers the new master's removal of a cleanup entry; it may happen at any time, not only at the takeover (over-approximation).
- The guard also excludes a shard record that is a master clone (`Clone_write_*`) or a report of a cloning entry, because the master's clone is master-local state.
- Restores: the restore's master position is not constrained (a restore runs on its own transport action and the in-use marker is cluster state); not examined further.

## Not done (M11.2), with the first design

A `system_step` rule `master_takeover` (participants Sip, Root, Finalize, Delete, Shard) resetting the slot, the finalize and delete positions, the root write (its data joins `root_inflight` and `system_unresolved`) and the master's clone records, leaving the blobs of dropped positions as orphans. Open design decision for it: a re-finalize overwrites the same snapshot's `snap-`/`meta-` blobs (A9, `failIfAlreadyExists=false`), which the model's no-overwrite guarantee (FN-R5, `overwrote_blob`) forbids: restate for the same snapshot or assume the names absent (next free assumption number A20). JAVA-11's second run of a delete and MT-G1/MT-G2 belong there. No Java issue found; none added to `JAVA_ISSUES.md`.

## Open questions about the Java

None that threatens safety. The assertion in `beginDeleteSnapshots` ("repository generation should not change as long as a ready delete is found") is the Java's statement of the JAVA-11 fence; it can fire if an old master's root write lands after the register's last commit and a new master loads (JAVA-6 resolution is what protects it).

## Build

`isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`: final line `Finished Snapshots (0:01:07 elapsed time, 0:05:49 cpu time, factor 5.18)` (134 theories, no sorry). Theory index regenerated.
