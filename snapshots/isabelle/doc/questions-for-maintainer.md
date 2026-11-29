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
