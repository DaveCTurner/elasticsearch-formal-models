# Questions for the maintainer

Open questions that the modelling work raised and that only someone who knows the Java's intent can settle. Each says what the model currently assumes, so the work can go on. Answer by editing the entry (status, answer, date) or in the decision log. Newest last.

## Summary for the maintainer (after M8)

Open questions (the entries below give the trace and the detail):

| Id | Question in one line | What the model assumes meanwhile | Settled by |
| --- | --- | --- | --- |
| Q1 | After an indeterminate root write failure, does the next waiting write fail once under the JAVA-6 fix (D80)? | Yes: it fails once, the caller retries on the adopted data | M11 (takeover and the new master's write queue), or your answer |
| Q2 | May a later shard history name a snapshot that is in no root data after a failed finalize hands its generations over? | Yes (superset allowed: histories name snapshots that were created) | M9 (the shard statuses and failures) |
| Q3 | After an ambiguously failed delete and the resolution, may a later shard history still name the deleted snapshot? | Yes, an accepted leak | M9 |
| Q4 | Can a restore start while a failed delete's root lies above the safe generation (JAVA-13)? | No: `restore_task_checks` requires `pending = generation` (A13) | M18 (restores that never fail) |
| Q5 | Can two snapshots of one name reach the repository data after an ambiguous finalize (JAVA-14)? | No: `create_name_ok` refuses names of unresolved data (A14) | Answered: yes, confirmed (#168223 comment); the fix is a create-side guard, with a finalize-time failure as the fallback. The model assumes the guard (A14) |
| Q6 | Is an overwrite with `failIfAlreadyExists = false` atomic on the file-system container (JAVA-5)? | Yes (A9); the model treats every store type as the weakest case only for creates | M12 (store-weakening sweep) |
| Q7 | Can an old root generation number be re-created with different content after its blob was removed (JAVA-15)? | Yes, confirmed (https://github.com/elastic/elasticsearch/issues/168440); the fix is a re-list by the reader. The model assumes it (A18); the writing cluster's theorems do not need it | Answered |
| Q8 | Can a new master that takes over while a finalize is in flight reset a shard to an older generation (JAVA-16)? | No: `takeover_allowed` (A21) refuses the takeover while a finalize is awaiting publication and an earlier entry has a success where the finalized snapshot has one | your answer |
| Q9 | Can a failed rewrite of `snap-S` or `meta-S` by a re-run finalize leave a listed snapshot without its blob on the file store (JAVA-17)? | Yes on the file store, confirmed (#168223 comment); the fix is that the finalize does no repository writes when S is already in the latest root with matching shard generations. The model assumes a failed overwrite leaves the old blob (A23) | Answered |
| Q10 | Can a create or clone that is accepted while a delete is writing finalize after the delete at the older repository format, so that the root omits shard generations or the metadata lookup (JAVA-18)? | No: A24 (the system theorems cover the one format at which writes are lossless) | your answer |

Which issues each question relates to, and which assumptions depend on the answer (if the answer is 'the Java already does what the model assumes', the assumption is environment behaviour and needs no fix; the settling milestones in the table above are all closed, so every open question waits for you):

| Q | Java issue | Assumptions that depend on it | Theorems that carry the assumption |
| --- | --- | --- | --- |
| Q1 | JAVA-6 | none (the model assumes the next write fails once, D80) | all (the resolution is a system step) |
| Q2 | none (JAVA-1 area) | none (superset allowed) | none |
| Q3 | JAVA-6, JAVA-13 | none (accepted leak) | none |
| Q4 | JAVA-13 | A13 (inside A26) | `restore_started_no_missing_object`, `created_snapshot_restorable` with a restore |
| Q5 | JAVA-14 | A14 | unique names, `delete_data_sound` |
| Q6 | JAVA-5 | A9 (A23 for the file store) | restorability, remote reader |
| Q7 | JAVA-15 | A18 | `remote_observed_snapshot_restorable` |
| Q8 | JAVA-16 | A21 | every headline theorem, across a takeover |
| Q9 | JAVA-17 | A23 (with A22) | restorability on the file store |
| Q10 | JAVA-18 | A24 | the root is faithful to what snapshots wrote |

JAVA-8 (A3), JAVA-9 (A26), JAVA-10 (A11 delete half) and JAVA-12 (A25) are confirmed or reported upstream and have no question.

Candidate Java issues (status in `JAVA_ISSUES.md`; the proofs assume the fixed behaviour where a fix is named):

| Id | One line | What the model assumes meanwhile | Settled by |
| --- | --- | --- | --- |
| JAVA-1 | shard generation recorded after a failed shard snapshot | not modelled | M9 |
| JAVA-2 | late status from a replaced or disconnected data node | not modelled | M9 |
| JAVA-4 | partial blobs under a final name (file-system container) | partial create allowed, referenced blobs complete by ordering; root blob atomic (A15) | M12 |
| JAVA-5 | overwrite of a blob named after a snapshot id (Q6) | atomic (A9) | M12 |
| JAVA-6 | root generation resolved before writes (confirmed upstream) | fixed (the resolution is a system step) | none |
| JAVA-7 | work lost in a full-cluster restart | not modelled | M16 |
| JAVA-8 | stale create retry with the request's uuid | fixed: the retry is a second create with a fresh id (A3) | none |
| JAVA-9 | a restore can fail when a delete races its reads | `restore_task_checks` | M18 |
| JAVA-10 | a create can reuse the index id of a container a delete drops | fixed (A11) | M17 |
| JAVA-12 | create data not checked against the repository metadata | `create_indices_ok` | M17 |
| JAVA-13 | a restore starts on data an ambiguous delete superseded (Q4) | guard (A13) | M18 |
| JAVA-14 | the snapshot name is checked at start, not at finalize (Q5) | guard (A14) | Answered, #168223 comment |
| JAVA-15 | an old root generation can be re-created with other content after its blob was removed, so a remote reader can read data its listing did not show (Q7) | guard (A18) on the reader's read: Java fix assumed (re-list after the read) | Answered, #168440 |
| JAVA-16 | a takeover with a finalize in flight lets the new master's finalize of an earlier entry reset a shard generation (Q8) | guard (A21) on the takeover | your answer; reported, #168223 |
| JAVA-17 | the finalize rewrites `snap-S`/`meta-S` before checking whether the data lists S, and the file store's overwrite deletes first, so a listed snapshot can lose its blobs (Q9) | guard (A23) on the failed overwrite | Answered, #168223 comment |
| JAVA-18 | a create or clone accepted while a delete is writing keeps the older repository format and finalizes after the delete advanced it, so the root silently omits shard generations or the metadata lookup, or the finalize throws 'lost uuid' (Q10) | assumption A24 (one format in the model) | your answer |

JAVA-3 and JAVA-11 are recorded as not an issue (JAVA-3's obligation is discharged by `lives_on_step` at M8; JAVA-11 at M11).

## Q1. After an indeterminate root write failure, does the next waiting write always fail once under the JAVA-6 fix? (raised in M7.1, D80)

The JAVA-6 fix from upstream issue #165731 resolves the root generation before any write when `pending > safe`: it lists the root blobs, takes the greatest generation in `[safe, pending]`, reads it and makes it the safe generation, copying forward
with `failIfAlreadyExists`. The model (D80) found that this has the consequence that **the next write that was already waiting always fails once**: its data was built on the old safe generation, and the resolution has moved the safe generation (the written-but-unreported generation is adopted),
so the expected-generation check fails and the caller retries on the new data. **Is that the intended behaviour of the fix** (a failed write followed by one more failure then success), or does the fix intend to re-base the waiting write onto the adopted generation? The model assumes the former (the safe, simpler behaviour).
Status: open. Model assumption: the next waiting write fails once (D80).

## Q2. A failed finalize hands over the failed snapshot's shard generations: may a later shard history name a snapshot that is in no root data? (raised in M7.1)

The finalizer's failure path in the Java (`removeFailedSnapshotFromClusterState` and the `UpdatedShardGenerations` it passes) hands the failed snapshot's shard generations to later shard snapshots, so a later shard generation blob can list an entry for a snapshot that never reached any `RepositoryData`. README section 3 already says the shard generation blob may be a superset of
the snapshots in `RepositoryData` ('sound, not exact'). The model's current `link_history_sound`, `link_shard_chain` and `delete_data_sound` say the history of a shard names only snapshots of the data (plus the master's entries); with a failed finalize that can be false. Is the superset the **intended** design (a leak that the delete of a later snapshot tolerates), or does the Java clean
those entries? The model will restate the three clauses as 'history entries are drawn from snapshots that were created', which allows the superset, unless you say otherwise.
Status: open. Model assumption: superset allowed. M9.1: no restatement was needed. As built, `link_history_sound` (`history_sound` is an inclusion: the entries list at least the recorded files; names are injective over the data and the entries), `link_shard_chain` (success entries only, a failed or missing shard is skipped) and `delete_data_sound` do not say that a history names only snapshots of the data, and `finalize_start_guards_implied` and `delete_start_guards_implied` are proved with them unchanged over executions with failed shards.

## Q3. After an ambiguously failed delete and the JAVA-6 resolution, may a later snapshot's shard history still name the deleted snapshot? (raised in M7.1, related to Q2)

Scenario found by the model: a delete fails ambiguously at publish and its root lands above the safe generation; snapshots queued behind it start from the old shard generations; the JAVA-6 resolution adopts the delete's root; their finalizes fail once (Q1); `removeFailedSnapshotFromClusterState` hands the failed snapshot's shard generations to the entries behind. A later snapshot's shard-level history can then name the deleted snapshot, which the adopted data no longer names. The model's `link_handed_copy` would fail because the delete's rewritten generation is not an extension of the old one.
Safety is not affected by this (`delete_is_all_or_nothing` and `no_lost_updates` should still hold, by Q1); it looks like a leak (a shard-level history entry for a snapshot that no longer exists, harmless until a later delete of the shard). Is that an accepted leak, or does the Java prevent or clean it? Standing assumption: it is an accepted leak, like Q2's superset. M9.1: as for Q2, the clauses already allow it and the start guards are re-proved with failed shards in the executions.
Status: open. Model assumption: accepted leak (history entries drawn from snapshots that were created, not only those in the data).

## Q4. Can a restore start while an ambiguously failed delete's root is above the safe generation, and what protects its blobs after the next write adopts that root? (raised in M7.1; JAVA-13 candidate)

See JAVA-13 in `JAVA_ISSUES.md` for the trace. The model assumes a restore only starts when no root blob lies above the safe generation (A13). Is the real behaviour that a restore reads the safe data while a later `index-N+1` exists? Does the restore's in-use marker protect blobs of snapshots that were deleted by an ambiguous delete? Status: open. Model assumption: A13.

## Q5. After an ambiguous finalize and the JAVA-6 resolution, can two snapshots of the same name reach the repository data? (raised in M7.1; JAVA-14)

See JAVA-14. The create-time name check is not repeated at finalize and `RepositoryData.addSnapshot` dedups by UUID only. Is it intended that a second create of a name whose first snapshot's root blob landed (ambiguous) can finalize, leaving two snapshots named alike? The model assumes (A14) that a create refuses the name of a snapshot in an unresolved root. Status: confirmed by the maintainer, raised upstream in a comment on #168223 (https://github.com/elastic/elasticsearch/issues/168223#issuecomment-7350783359). Answer: yes, it is a bug; the create should refuse the name, and if that is not enough the finalize should fail when the latest `RepositoryData` already holds a snapshot of that name with a different UUID. The model assumes the create-side guard (A14).

## Q6. On the file-system blob container, is an overwrite with `failIfAlreadyExists = false` atomic? (raised in M7.3; JAVA-5 note)

The M7.3 reading of `FsBlobContainer.writeBlob` found that an overwrite with `failIfAlreadyExists = false` deletes the existing blob and rewrites it, so on the file system it is not atomic (a crash between the delete and the rewrite leaves no blob, or a partial one). The model keeps A9 (overwrites are atomic) because the root generation blobs use `writeAtomic` (temp file and hard link) and the other overwrites are of derived-name blobs by a retried or stale writer. If A9 is false on the file system, a retried finalize of the same snapshot uuid or a stale writer can leave a partial `meta-<uuid>` or `snap-<uuid>` blob that is referenced. Is that a real exposure (and does JAVA-8's fresh uuid close it), or is the overwrite atomic enough in practice? Status: open. Model assumption: A9.

## Q7. Can an old root generation number be re-created, with different content, after its blob was removed (JAVA-15 candidate)?

See JAVA-15 for the trace. Only with a store whose client completes a request after reporting failure. If it is real, a remote reader that listed `index-g` and reads it later can get data that was never committed. The model assumes (A18) that the read finds the data the listing showed, or fails. Is it intended that old roots are removed while a timed-out write to the same generation may still land, or does the writing side protect against it? Status: confirmed and reported (https://github.com/elastic/elasticsearch/issues/168440). Answer: the writing side does not protect against it; the fix is on the reader, which lists the root again after reading `index-<g>` and accepts the read only if `g` is still the highest generation. Model assumption: A18 (a Java change).

## Q8. Can a new master that takes over while a finalize is in flight reset a shard to an older generation (JAVA-16)?

See JAVA-16 for the trace. Entries E0 < E with successes s0 and u (built on s0) at one shard; E's finalize writes the root and the master is lost before the cluster-state update that rewrites E0's s0 to u. The new master finalizes E0 (the first completed entry) on data that lists E, and `addSnapshot` puts the shard back to s0, which does not list E's files. **Is it intended that the finalize of an entry overwrites the data's shard generation with the entry's own, or should it keep the newer one (or should the entries be re-based on the data after a takeover)?** The model assumes the interleaving does not occur (A21). Status: reported (https://github.com/elastic/elasticsearch/issues/168223) with a reproducing test on a branch linked from the issue; open until the maintainers answer.

## Q9. Can a failed rewrite of `snap-S` or `meta-S` by a re-run finalize leave a listed snapshot without its blob (JAVA-17)?

See JAVA-17 for the trace. The format writes use `failIfAlreadyExists=false, atomic=false`; on the file store `FsBlobContainer.writeToPath` deletes the blob and writes a new one under the final name, and `finalizeSnapshot` does this before it looks at whether the data it read already lists S (after a takeover whose old root write landed late it does). **Is the overwrite meant to be atomic on the file store, or should the finalize skip the writes when S is listed (or write through a temporary file and an atomic move)?** The model assumes (A23) that a failed overwrite leaves the old blob.
Status: confirmed by the maintainer, raised upstream in a comment on #168223 (https://github.com/elastic/elasticsearch/issues/168223#issuecomment-7350783359). Answer: yes, the rewrite is harmful on the file store; after a failover the finalize should re-read `RepositoryData` and, if S is already finalized in the latest root with matching shard generations, do no repository writes and finish the `ClusterState` updates. Model assumption: a failed overwrite of an existing blob leaves the old blob (A23, a Java change).

## Q10. Can a create or clone finalize at an older repository format than the data it is written onto (JAVA-18 candidate)?

See JAVA-18 for the trace and the caveat on reachability. The entry's format is fixed when the entry is created, from the data at that moment (`SnapshotsService.java:2245-2253`, 505-509); a create can be accepted while a delete is writing (`executeConsistentStateUpdate`, 735-790, compares only the repository metadata), queues behind it, and finalizes after the delete has advanced the format by removing the oldest snapshots. `RepositoryData.snapshotsToXContent` then omits shard generations (below 7.6) and the metadata lookup (below 7.9) without a check, and throws 'lost uuid' below 7.12. The Java comment at the create says the format advances only in a delete 'never concurrent to other writes'. **Is that concurrency excluded somewhere I did not find, or should the finalize use the maximum of the entry's version and the data's?** It needs a repository that still holds snapshots from before 7.12, and is practically unreachable on one created at 7.12 or later.
Status: open. Model assumption: A24.
