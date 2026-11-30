# Questions for the maintainer

Open questions that the modelling work raised and that only someone who knows the Java's intent can settle. Each says what the model currently assumes, so the work can go on. Answer by editing the entry (status, answer, date) or in the decision log. Newest last.

## Q1. After an indeterminate root write failure, does the next waiting write always fail once under the JAVA-6 fix? (raised in M7.1, D80)

The JAVA-6 fix from upstream issue #165731 resolves the root generation before any write when `pending > safe`: it lists the root blobs, takes the greatest generation in `[safe, pending]`, reads it and makes it the safe generation, copying forward
with `failIfAlreadyExists`. The model (D80) found that this has the consequence that **the next write that was already waiting always fails once**: its data was built on the old safe generation, and the resolution has moved the safe generation (the written-but-unreported generation is adopted),
so the expected-generation check fails and the caller retries on the new data. **Is that the intended behaviour of the fix** (a failed write followed by one more failure then success), or does the fix intend to re-base the waiting write onto the adopted generation? The model assumes the former (the safe, simpler behaviour).
Status: open. Model assumption: the next waiting write fails once (D80).

## Q2. A failed finalize hands over the failed snapshot's shard generations: may a later shard history name a snapshot that is in no root data? (raised in M7.1)

The finalizer's failure path in the Java (`removeFailedSnapshotFromClusterState` and the `UpdatedShardGenerations` it passes) hands the failed snapshot's shard generations to later shard snapshots, so a later shard generation blob can list an entry for a snapshot that never reached any `RepositoryData`. README section 3 already says the shard generation blob may be a superset of
the snapshots in `RepositoryData` ('sound, not exact'). The model's current `link_history_sound`, `link_shard_chain` and `delete_data_sound` say the history of a shard names only snapshots of the data (plus the master's entries); with a failed finalize that can be false. Is the superset the **intended** design (a leak that the delete of a later snapshot tolerates), or does the Java clean
those entries? The model will restate the three clauses as 'history entries are drawn from snapshots that were created', which allows the superset, unless you say otherwise.
Status: open. Model assumption: superset allowed.

## Q3. After an ambiguously failed delete and the JAVA-6 resolution, may a later snapshot's shard history still name the deleted snapshot? (raised in M7.1, related to Q2)

Scenario found by the model: a delete fails ambiguously at publish and its root lands above the safe generation; snapshots queued behind it start from the old shard generations; the JAVA-6 resolution adopts the delete's root; their finalizes fail once (Q1); `removeFailedSnapshotFromClusterState` hands the failed snapshot's shard generations to the entries behind. A later snapshot's shard-level history can then name the deleted snapshot, which the adopted data no longer names. The model's `link_handed_copy` would fail because the delete's rewritten generation is not an extension of the old one.
Safety is not affected by this (`delete_is_all_or_nothing` and `no_lost_updates` should still hold, by Q1); it looks like a leak (a shard-level history entry for a snapshot that no longer exists, harmless until a later delete of the shard). Is that an accepted leak, or does the Java prevent or clean it? Standing assumption: it is an accepted leak, like Q2's superset.
Status: open. Model assumption: accepted leak (history entries drawn from snapshots that were created, not only those in the data).

## Q4. Can a restore start while an ambiguously failed delete's root is above the safe generation, and what protects its blobs after the next write adopts that root? (raised in M7.1; JAVA-13 candidate)

See JAVA-13 in `JAVA_ISSUES.md` for the trace. The model assumes a restore only starts when no root blob lies above the safe generation (A13). Is the real behaviour that a restore reads the safe data while a later `index-N+1` exists? Does the restore's in-use marker protect blobs of snapshots that were deleted by an ambiguous delete? Status: open. Model assumption: A13.

## Q5. After an ambiguous finalize and the JAVA-6 resolution, can two snapshots of the same name reach the repository data? (raised in M7.1; JAVA-14 candidate)

See JAVA-14. The create-time name check is not repeated at finalize and `RepositoryData.addSnapshot` dedups by UUID only. Is it intended that a second create of a name whose first snapshot's root blob landed (ambiguous) can finalize, leaving two snapshots named alike? The model assumes (A14) that a create refuses the name of a snapshot in an unresolved root. Status: open.

## Q6. On the file-system blob container, is an overwrite with `failIfAlreadyExists = false` atomic? (raised in M7.3; JAVA-5 note)

The M7.3 reading of `FsBlobContainer.writeBlob` found that an overwrite with `failIfAlreadyExists = false` deletes the existing blob and rewrites it, so on the file system it is not atomic (a crash between the delete and the rewrite leaves no blob, or a partial one). The model keeps A9 (overwrites are atomic) because the root generation blobs use `writeAtomic` (temp file and hard link) and the other overwrites are of derived-name blobs by a retried or stale writer. If A9 is false on the file system, a retried finalize of the same snapshot uuid or a stale writer can leave a partial `meta-<uuid>` or `snap-<uuid>` blob that is referenced. Is that a real exposure (and does JAVA-8's fresh uuid close it), or is the overwrite atomic enough in practice? Status: open. Model assumption: A9.

