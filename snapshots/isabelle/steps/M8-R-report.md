# M8-R report: review and refactor of M8

Done. HEAD builds green (`Finished Snapshots (0:00:59 elapsed time ...)`), 133 theories, no `sorry`, no locale hypothesis. The two M8 theories are small (`Remote_Reader_Contract` 143 lines, `System_Remote_Reader` about 610); the largest theory is `System_Copy_Links` (1133), so no split.

## Changes (commits)
- `99b469e` dead code: the lemma `reader_world_step_store` (unused, and not the statement RR-G1 needs: RR-G1 is the type of `reader_step`) removed. A script over the M8 names found the others used or named by the documents (`highest_root_intact`, `reader_read_removed_root`, `reader_read_returns_listed_blob`, `remote_restore_fails_only_after_delete` are theorems cited by the status table).
- `ebd715a` prose: `System_Headline` now names JAVA-15 and A18 and says Q1 to Q7 (it said Q1 to Q6); `doc/system-digest.md` and README no longer say '(M8.1)', README status says M1 to M8 are built; `TRACEABILITY.md` has a section for the reader's three steps (listing, read, restore) with the Java methods (`latestIndexBlobId` 3442, `getRepositoryData` 2557 and 2952, `restoreShard` 3890; the Java file is unchanged from the pinned commit for what is cited).
- `76039f9` theory index regenerated (133 theories).

## Checks with no change needed
- (b) no comment in the two theories refers to a milestone, a decision number or the build history; both open with an overview; each disjunct of `reader_step` names its Java method in the text before it. (c) no `wf`, no single-character variable in the new statements (grep).
- (d) the restated form of `remote_observed_snapshot_restorable` (`restorable_data` of the data read; the history `world_deleted` instead of `delete_started`) agrees in README section 4, the contract `remote-reader.md`, `doc/invariants.md` section 17 and the status table. `System_Headline` does not state the theorem, it points to `System_Remote_Reader`.
- (e) CONVENTIONS section 2 lists both theories.

## Meaning preserved
Only one lemma removed and prose changed: no definition, `intact`, `restorable`, step relation or headline theorem is touched. The build is the evidence (the removed lemma had no users).

## Proposals, not made
- None that change meaning. A18 is still the coordinator's decision (keep, weaken the theorem, or forbid a late landing below the safe generation; JAVA-15, Q7).
- Imports of the split pieces from M7-R are still chains (not narrowed).

## For M9
`System_Copy_Links` (1133) and `System_Cleanup_Links` (1055) will grow with a shard-failure case per clause; split by clause when one passes 1300. `lives_on` mentions only data and not shard statuses, so M9 should not disturb it unless a failed shard makes a finalized snapshot's data change.

Build: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`
