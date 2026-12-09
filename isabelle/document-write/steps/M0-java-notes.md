# M0 Java notes (inventory)

Pin: `63c8c5e8a0cca33bcdb3b60e6a422e8783327666`. Paths under
`server/src/main/java/org/elasticsearch/`. Line numbers from that commit
(`git show 63c8c5e8a0cc:<path>`). Oriented to the README inventory — ordered
effects and loci for later milestones, not full proofs.

Shared objects used below: **Cluster_State** (routing/primary term), **Lucene**
(index/delete/refresh/flush/copy), **Translog**, **Live_Version_Map**,
**Local_Checkpoint_Tracker**, **Replication_Tracker**.

---

## Write ack spine (cross-cutting)

```
TransportShardBulkAction (action/bulk/TransportShardBulkAction.java:90)
  → IndexShard.apply*OnPrimary
  → InternalEngine.index/delete
  → ReplicationOperation (action/support/replication/ReplicationOperation.java:54)
  → TransportWriteAction.AsyncAfterWriteAction
       (translog sync if Durability.REQUEST + PostWriteRefresh)
```

**Differences from early plan drafts:** ack ≠ EXTERNAL search visibility unless
refresh policy says so (confirmed in `PostWriteRefresh` / `WriteRequest.RefreshPolicy`).

---

## Cluster_State (M2)

Not re-read as consensus. Document-write consumes cluster state via shard
routing / primary term on `IndexShard` and replication actions
(`TransportReplicationAction` primary/replica term checks). Model as linearizable
RMW register (DESIGN §2.1): success reliable; fail/throw leave prior value.

**Differences:** none vs plan convention; consensus stays in
`isabelle/cluster-coordination`.

---

## Lucene (M3) + Engine_Searcher (M7)

- `Engine.SearcherScope` (`index/engine/Engine.java:1223`): `EXTERNAL` vs
  `INTERNAL`. Default acquire for search uses EXTERNAL (`:1162`).
- Refresh / flush live on `InternalEngine` (refresh advances reference managers;
  flush commits durable point). Recovery uses store/directory copy then
  `recoverFromTranslog` (`InternalEngine.java:646`, `:673`).
- Abstract Lucene in the model: **flush**, **refresh**, **disk-to-disk copy**
  only. Engine_Searcher owns how INTERNAL/EXTERNAL generations are exposed.

**Differences:** plan splits Lucene (M3) from Engine_Searcher (M7); Java couples
them inside `InternalEngine` — boundary is modelling, not a Java type split.

---

## Local_Checkpoint_Tracker (M4)

- Class `LocalCheckpointTracker` (`index/seqno/LocalCheckpointTracker.java`).
- Primary assign: `generateSeqNo` after OCC plan succeeds
  (`InternalEngine` index path).
- `markSeqNoAsProcessed` / persisted marks; contiguous processed prefix.
- Commit user data: `SequenceNumbers` keys (`index/seqno/SequenceNumbers.java`).

**Characterize later:** processed contiguous; monotone; persisted ≤ processed.

---

## Live_Version_Map (M5)

- `LiveVersionMap` (`index/engine/LiveVersionMap.java`).
- Updated on successful primary/replica apply; realtime get consults under lock
  (`InternalEngine.get` / `realtimeGetUnderLock`).
- Unsafe/safe access interacts with refresh (`getVersionForRead` path).

**Characterize later:** ≤1 live entry/uid; delete vs index; unsafe→safe rules.

---

## Translog (M6)

- `Translog` (`index/translog/Translog.java`): `add` → location; sync; read by
  location for realtime get.
- `IndexShard.syncAfterWrite` → engine ensure-synced when REQUEST durability.
- Refresh listeners key off translog **location** (`RefreshListeners`).

**Characterize later:** location order; sync advances durability; read = appended op.

---

## Primary_Write (M8)

Ordered effects (primary index):

1. `planIndexingAsPrimary` / `planIndexingAsPrimaryWithVersion`
   (`InternalEngine.java:2067`, `:2099`) — OCC / version / create checks
   **before** seqno.  
2. On accept: `generateSeqNo`, Lucene index/update, translog add, version-map
   put, mark processed.  
3. On reject: conflict; no seqno; content unchanged.  
4. Delete analog: `planDeletionAsPrimary` (`:2615`).

`ifSeqNo`/`ifPrimaryTerm` only on PRIMARY origin (`Engine.Index`/`Delete` asserts).

---

## Replica_Apply (M9)

- `plan*AsNonPrimary`; `hasBeenProcessedBefore` (`InternalEngine.java:4111`) →
  skip Lucene.  
- Stale seqno vs Lucene/version map → soft-delete / tombstone path, not overwrite
  of newer.  
- No `ifSeqNo` on replica/recovery ops.

---

## Replication_Tracker (M10)

- `ReplicationTracker` (`index/seqno/ReplicationTracker.java`): in-sync set,
  GCP, `pendingInSync`, relocation handoff hooks.  
- GCP ≤ min in-sync local checkpoints; pendingInSync blocks advance.

---

## Replication_Operation (M11)

- `ReplicationOperation.execute`: fan-out to replicas; wait for active shards;
  update checkpoints from replica responses.  
- Client ack after primary post-replication actions
  (`TransportWriteAction` / `WritePrimaryResult`).

---

## Realtime_Get (M12)

- `TransportGetAction.asyncShardOperation` (`action/get/TransportGetAction.java:169`):
  realtime skips search-active wait; optional refresh for non-realtime.  
- `InternalEngine.get` → version map + `getFromTranslog` (`:989`, `:892`) or
  INTERNAL searcher after `refreshIfNeeded`.  
- Unpromotable path may fetch primary translog via
  `TransportGetFromTranslogAction`.

**Characterize later:** result independent of EXTERNAL generation.

---

## Refresh_Listeners (M13)

- `WriteRequest.RefreshPolicy`: `NONE` / `IMMEDIATE` / `WAIT_UNTIL`
  (`action/support/WriteRequest.java`).  
- `PostWriteRefresh` (`:31`, WAIT_UNTIL `:52`, `:86`): IMMEDIATE → external
  refresh; WAIT_UNTIL → `addRefreshListener(location)`.  
- `RefreshListeners.addOrNotify` / before/after refresh; force refresh on slot
  exhaustion (location); `IndexShard.addRefreshListener` gated on post-recovery
  + reads allowed.  
- Relocation: `forceRefreshes` so waiters complete.

---

## Primary_Promotion (M14 / M21)

- Primary term bump via cluster state / shard routing.  
- `InternalEngine.fillSeqNoGaps` (`:607`).  
- `PrimaryReplicaSyncer` resync after promotion (`index/shard/PrimaryReplicaSyncer`).

---

## Recovery (M15 / M22)

- `RecoverySourceHandler` / `RecoveryTarget` /
  `PeerRecoveryTargetService` (`indices/recovery/`).  
- Phase: file/disk copy (Lucene disk-copy) + `indexTranslogOperations` +
  `finalizeRecovery`.  
- `IndexShard.postRecovery`: refresh; enable listeners/reads.  
- `Engine.recoverFromTranslog` / `InternalEngine.recoverFromTranslogInternal`.

---

## Relocation (M16 / M23)

- `IndexShard.relocated`: block ops, `forceRefreshes`, hand off
  `ReplicationTracker` primary context.  
- During handoff in-sync set growth restricted.

---

## Pin / tree notes

- Working tree at pin time was on feature branch; inventory dirs clean of local
  edits; vs `main` merge-base only small unrelated diffs in bulk request /
  recovery throttling.  
- No JAVA-\* candidates opened at M0 (read for loci only).

---

## Phase H fidelity targets (M44–M71)

Invented from independent audit of write/recovery/refresh/engine +
fine-grained shared-state interleavings (not only named examples). Full
gap table: store `internal/document-write-phase-h-fidelity-audit.md`.

### Engine / replica planning (M50–M54, M58)

- `maxSeqNoOfUpdatesOrDeletes` (`InternalEngine` ~202, ~4425–4436;
  `Engine.java` I1/I2 javadoc ~2670–2700); advance on update/delete;
  replica append-only iff `MSU ≤ processedCheckpoint`.  
- `planIndexingAsNonPrimary` (~2172–2208): `processButSkipLucene` /
  `optimizedAppendOnly` / `processAsStaleOp` / `processNormally` via
  `OpVsLuceneDocStatus`.  
- `LocalCheckpointTracker` processed/persisted bitsets
  (`LocalCheckpointTracker.java`); out-of-order `markSeqNoAsProcessed`.  
- `Operation.Origin` + tragic doc failure (~2275–2282).  
- `innerNoOp` / `fillSeqNoGaps` (~611–615, ~2856+).  
- `VersionType` / MATCH_* primary OCC beyond ifSeqNo.

### Auto-generated IDs (M45–M47) — done

- `autoGeneratedIdTimestamp` / maxSeen/maxUnsafe / isRetry / commit userData
  `MAX_UNSAFE_AUTO_ID_TIMESTAMP_COMMIT_ID`; peer-recovery propagate.

### Safe commits (M48–M49 done; M55 recovery wire)

- `findSafeCommitPoint` / `trimUnsafeCommits` / `SafeCommitInfo`.  
- Recovery start = safeCommit.localCheckpoint+1 (`IndexShard` ~2271–2318).

### Public refresh / rare (M56–M57, M62)

- `TransportShardRefreshAction` / `IndexShard.refresh(source)` /
  `externalRefresh` / `scheduledRefresh`; WAIT_UNTIL forceRefresh.  
- Soft-deletes recovery `autoGeneratedIdTimestamp = -1`; optimize-auto-id
  off; unpromotable refresh.

### Durability / retention / LVM (M59–M61)

- Dual LiveVersionMap current/old; `lastUnsafeSegmentGenerationForGets`.  
- Translog `Durability.REQUEST` vs `ASYNC` + `syncAfterWrite`.  
- Retention leases / `SoftDeletesPolicy.minRetainedSeqNo`.

### Fine-grained shared-state interleavings (M63–M69)

- `ReplicationTracker`: `primaryMode` / `handoffInProgress` / `relocated`;
  `markAllocationIdAsInSync` wait/notify; `updateFromMaster` during handoff
  (~1158–1218, ~1248–1350, ~1398–1477).  
- `IndexShard`: `pendingPrimaryTerm` vs `operationPrimaryTerm`;
  `bumpPrimaryTerm` + `blockOperations` (~4425–4483); lock order
  `engineMutex → engineResetLock → mutex`.  
- `IndexShardOperationPermits` acquire primary/replica / blockOperations.  
- `ReplicationOperation` pendingActions RefCountingListener fan-out.  
- Replica permit: term check + `updateGlobalCheckpointOnReplica` +
  `advanceMaxSeqNoOfUpdatesOrDeletes` before engine apply.
