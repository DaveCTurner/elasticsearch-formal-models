# M9.2 report: the missing shard, the node's departure, JAVA-2, the zombie data node

STATUS: DONE except the mechanical model of the zombie's late writes (assumption A19, D117) and node identity on the status (D114). Full build green, 134 theories, no sorry. Decisions D114 to D117.

## Java read first (commit pinned in README)
- `SnapshotsService.applyShardSnapshotUpdate` (~1759): an update is dropped when the entry's status for the shard is already completed ("data nodes resend after a disconnect") and applied otherwise. It does NOT compare `nodeId`; the update carries its snapshot, so an old node's report never reaches another snapshot's status.
- Node left (`SnapshotsServiceUtils.processWaitingShardsAndRemovedNodes`, ~495): a non-completed shard whose node is gone becomes FAILED "node left the cluster during snapshot" with the status's generation; a queued shard that waited on it copies the failure (`knownFailures`); a queued shard whose index routing is gone becomes MISSING (~421); unassigned at creation: MISSING.
- JAVA-2 verdict: the late success of a replaced node is rejected exactly when the master has already failed the shard. The trace the Java check does not stop (PAUSED_FOR_NODE_REMOVAL resumed on a second node, the first node's success in flight) needs the resume, which is not modelled: no model trace, no JAVA_ISSUES entry. It is the candidate for M9.3.

## Built
- `Snapshots_In_Progress`: rule `mark_shard_missing` (event none: a queued shard becomes `Shard_missing`, no hand-over, only while no delete executes so `executing_queued` is unchanged); lemma `has_init_missing`.
- SIP proofs repaired: `queueing_update_missing`, `chain_missing`, `generations_fresh_missing`, `held_missing`, the write-slot, exclusion and guarantee cases.
- `Shard_Snapshotter_Contract.abandon_shard_snapshot`: the node's departure, a fifth sub-rule of `fail_shard_snapshot` (the record at any position, or none, ends with no blob effect; the published status is answered). Its master side is M9.1's `update_shard_snapshot_failed`, so there is no new `system_step` rule. `fail_shard_snapshot_effect` now says the record is constrained only when it exists and that a missing record means an unchanged store; `guarantee_after_failure_general` (the old lemma is a corollary); `shard_chain_ok_missing`.
- System layer: the missing and abandon cases in `System_Entry_Links`, `System_Settled_Links` (two), `System_Delete_Listed`, `System_Shard_Chain(_Master)`, `System_Store_Typed`, `System_Minted_Indices`, `System_Write_Slot_Links`, `System_Writers`. No headline or use-case statement changed.

## Decisions (see doc/decisions.md)
- D114: the node is not on `Shard_init`/`Init_shard_snapshot_status` (about 250 pattern uses): within an entry a terminal status never becomes active again, so the Java's completed-status check is the whole of SIP-G6; a zombie's report has no step.
- D115: `mark_shard_missing`. D116: departure as `abandon_shard_snapshot`; the Java fails a queued shard with the copied failure, the model hands it over; the model fails one shard per step.
- D117 and README A19: the zombie's late writes (data blobs, shard generation blobs, `snap-<snapshot>` of its own failed shard snapshot) are not a step, in the form of A17. The interleavings (a) to (d) of the brief are argued there. A zombie cannot be a record of the model: `shard_guarantee` requires the status assigned and there is one slot per shard.

## Not done
- The `zombie_write` rule (a ghost set of abandoned shard snapshots and a store write under a fresh name): every `system_step.cases` proof (88 over 37 theories) would gain a case. The statements would not change. Moves to M9.3 if A19 is to be proved.
- Node identity on the status and a rule for a rejoining node with an old record (the id alone does not matter: the status is terminal).
- A missing shard at creation (the primary unassigned) and a started shard that becomes missing: the model treats both as failed shards.

## Java issues
None new. Differences recorded: `knownFailures` (queued shard fails with the copied failure) and the single-update failing of all shards of a node.

## Method
Temporary ROOT split (`Snapshots_Base` = theories before `Snapshots_In_Progress`), `wip/rest.sh`, `wip/errs.py`, `wip/dupm.py` (duplicate the failed case as the missing case), `wip/repl.py`, `wip/fixmiss.py`, `wip/pt.sh` (one thread, shows the failing line of a timeout). The real ROOT is restored. `wip/rest/` is scratch (not committed).

## Build
`isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`: Finished Snapshots, 134 theories.
