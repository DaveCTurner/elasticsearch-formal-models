# M16.1 report: the full-cluster restart (JAVA-7)

Status: IN PROGRESS (plan). Branch `m16-1-wip` (not yet merged). Java notes: `steps/M16-1-java-notes.md`.

## Plan (decided after reading the Java)

What persists: the register (`generation`, `pending_generation`) and the repository UUID; the four queues are lost; no process of the former life survives (data nodes' shard snapshots and restores die; restored shards recover from their store, not from the snapshot).

The step `full_cluster_restart`: a new `system_step` rule, participants Sip, Root, Finalize, Delete, Restore (D123: the entries, the statuses and the restores change). Defined by `system_restart`:
- Guard: every data-node record is already ended (`system_shard sys = (λ_. None)`): the data nodes' departure is the existing step `abandon_shard_snapshot`, available at any time for any record, so the restart needs no new shard step; their blobs are orphans as for a departure (A19). No A21: no entry survives, so the JAVA-16 interleaving cannot arise.
- Sip: `entries`, `deletions`, `cleanup`, `restores` empty, write slot idle, safe generation and register kept. The master's copy of the shard generations becomes the generation a create would start from now (`inflight_generation copy entries`), recorded in `system_handed` as a failed finalize's hand-over is (the Java rereads the generations from the repository data it loads; the model's master must not start a shard from an older generation than a root that may still be adopted, see 'Late landing' below).
- Root, Finalize, Delete, orphans, unresolved: exactly the takeover's (`takeover_inflight`, `takeover_orphans`, `takeover_failed_data`): the root write in flight may still land (A17), the dropped finalize's and delete's blobs are orphans.
- Restore: no run (their reads end with the processes). Published statuses: none (they were part of `SnapshotsInProgress`). Removal tails: kept (the old life's tails may be abandoned at any time by `removal_abandon`).
- Registers, store, `system_created`, `system_minted_indices` (A3: UUID freshness is persistent): kept.

Shapes: (1) `pending > generation`: kept, resolved by the existing RP-G7 machinery at the next write; the Java resolves by listing at first load (A8, see notes). (2) delete leak: orphans (confirmed, notes). (3) landed root, lost entry: a complete snapshot in the unresolved data, adopted by the next resolution; blobs of a not landed one are orphans. (4) restores: no run, marker gone, nothing reads. (5) statuses and clone records: gone, blobs orphans. (6) `repositoryStateId`: lost with the entries. (7) late writes: A17, A19, A22 as in the takeover; OPEN-13(c) stays open.

Late landing: a restart with `pending > generation` and a landed-later `index-pending` of the dead process is the stale root of JAVA-6/A17; the model's master starts new shard snapshots from the generations of the entries it dropped, so a later adoption of that root does not lose a snapshot's shard generations. The Java at restart reads the listing's maximum at the first load, which agrees when the root has landed and loses it (like JAVA-6's stale root) when it lands later.

Proof plan: add the rule unguarded; temporary `Snapshots_Base` split (`wip/rest.sh`); repair each theory; lift (`repositories_joint_step`: restart is a local step of each key, the master change precedent); zombie world gets a restart step from either tenure; docs.
