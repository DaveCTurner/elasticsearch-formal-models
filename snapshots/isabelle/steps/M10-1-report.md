# M10.1 report: clone a snapshot

STATUS: done. Full build green (134 theories), no sorry, no locale hypothesis, no new assumption, no Java issue.

## What was built

- SIP: the entry has `clone_source`; `Create_snapshot snapshot_id source keys`; `create_snapshot` refuses a source that a delete entry holds; `delete_request_allowed` refuses a target that is the source of an entry (SIP-G7 for clones; `sip_g7_clone_of_deleted_refused`, `sip_g7_delete_of_clone_source_refused`). No new `system_step` rule (D123, D125).
- System: `create_source_ok` (source in the safe data, keys are shards of the source) as a guard of the create rule in `sip_alone`.
- Boundary: `Clone_shard_status target source index shard`, published with the `INIT` status of a clone shard.
- Shard snapshotter (D124): positions `Clone_write_snapshot`, `Clone_write_generation`; rules `start_shard_clone`, `write_clone_snapshot_blob`, `write_clone_generation_blob`, `fail_write_clone_snapshot_blob`, `fail_write_clone_generation_blob`; the result is the existing `Report_result`. The single record slot per key makes a clone exclusive with a shard snapshot of the shard.
- Finalizer: unchanged (a clone entry is finalized by the same rule; the source's metadata reads are not modelled).

## Re-proof

38 theories gained cases for the new positions or the new create argument (SIP machine 6, shard snapshotter 5, System_* 22). `System_Unconditional.system_guarantee_holds_unconditional` and `System_Headline` statements are unchanged (text of the prose extended). `System_Flight_Removals.shard_step_flight` keeps its statement: the clone's generation blob is the case reused = the source's files, new files = none, via `shard_step_flight_raw`.

Method: the staged one of M9-2 (temporary `Snapshots_Base` split, `wip/rest.sh`, WIP branch `m10-1-wip`). Traps: `primrec` over `shard_snapshot` accepts a missing equation silently (every function on the type was checked by name: target, written, uuids, blobs, relied blobs, read blobs, `shard_position_ok`, entries agree, history, previous, generation); an unbalanced parenthesis in a long disjunction put the third disjunct inside the second one's existential.

## Fault pass

The clone positions use the existing failure outcomes: an ambiguous or partial write of `snap-<target>` or the new generation blob (orphans, as D81), a failed clone shard makes a partial snapshot (as D112, not a failed clone), `abandon_shard_snapshot` and the zombie master (`System_Zombies`, no extra rule), the delete of the source or the target (SIP-G7 guards, `abort_entries` for a target in progress). All are covered by the re-run theorems.

## Not modelled

The two cluster-state tasks of the request (merged), the metadata reads of the source, the idempotent retry branch of `cloneShardSnapshot` (unreachable with UUID generations), the find of the source by name (by id).

## Docs

Decisions D124, D125; contracts (shard-snapshotter, snapshots-in-progress, finalizer, fault-plan, status); `doc/invariants.md` section 20; `doc/system-digest.md`; README milestone, layout and assumptions notes; `System_Headline` prose; theory index.

## Next

M10.2: the repository cleanup operation (SIP-G4, DC-G1, DC-G2, DC-R1, DC-R3).
