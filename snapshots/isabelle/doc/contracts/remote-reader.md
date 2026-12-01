# Remote reader (RR)

Status: built (M8.1), as a world beside the system. Subsystem layer. Per-row status: [status.md](status.md).

## Java

A repository registered **read-only** in another cluster: `BlobStoreRepository` with `isReadOnly()`,
`getRepositoryData` in best-effort mode (it lists the root; the Java falls back to `index.latest` when listing is
unsupported, which the model excludes, A10), and the same
restore path as RS.

## Owns

Nothing in the observed repository. It has its own local view and its own cluster state, which are not the
observed cluster's.

## The view from outside

An actor with no access to the writing cluster's cluster state and no write access to the repository. It
discovers a generation by listing the root, reads the data of that generation, and
may much later read the blobs of a snapshot in it.

## Events in

- **`observe`**: find a generation `g` **by listing the repository root** and taking the highest
  `index-<generation>` in the listing. A stale listing is allowed (the listing is the root blobs of the store at some instant, A10 as restated in M12.2: `world_history`; A8 is released for the model and never applied to the reader), so `g` is a generation that was written and was present at some time, not necessarily the latest and
  possibly written but not committed. Under A10 this finds a *valid* root: reading it either fails cleanly (the
  blob has been removed since) or returns data that is intact (RP-G8). `index.latest` is excluded from the model
  until much later.
- **`read_data(g)`**: read `index-g`.
- **`restore(S)`** later, with the data it read.

## Events out

- The data it read, and the result of the restore.

## Guarantees

- **RR-G1 (read-only).** It writes and deletes nothing.
- **RR-G2 (observed snapshots stay restorable).** If it has read a generation `g` whose data contains `S`, then it
  can restore `S` at any later time, as long as no delete of `S` has started **and no finalize is rewriting the metadata of `S`** (M12.2, D143: the restore's read may fail in the overwrite window; `remote_restore_fails_only_after_delete_or_rewrite`). The data read stays restorable in the store (`remote_observed_snapshot_restorable`).
- **RR-G3 (clean failure).** After a delete of `S` has started, a read of one of `S`'s blobs, or of a removed root
  blob, either fails (a blob is missing) or returns correct content. It never returns the content of a different
  blob. This follows from write-once names, whole contents or a failed read (A9 restated, BC-G2), and content identity.
- **RR-G4 (any stale view).** RR-G2 holds for any generation that was ever written, not only the safe one,
  including a generation that was written but not committed.

## Rely conditions

- **RR-R1 (no lost updates).** A finalized snapshot is in every generation written after its finalization, until
  a delete of it starts. Discharged by: RP-G6.
- **RR-R2 (indeterminate writes resolved).** A written but uncommitted generation does not lose snapshots, since
  the next write resolves the root generation first. Discharged by: RP-G7 (JAVA-6). **Required Java change.**
- **RR-R3 (removal only of unreferenced blobs).** A blob a snapshot references is removed only after a root
  without that snapshot is committed. Discharged by: DC-G4, DC-G1, DC-G6.
- **RR-R4 (no retention window needed).** The remote does not need old root generations to stay: its read of a
  removed root fails cleanly (RR-G3). Discharged by: DC-G7.
- **RR-R5 (whole contents or a clean failure).** Was A9 (atomic reads), restated in M12.2. The reader reads `index-<generation>`, which is create-if-absent and never overwritten (A15, A18). Discharged by: BC-G2.
- **RR-R6 (blobs of observed snapshots stay).** The blobs of a snapshot not being deleted are present. Discharged
  by: FN-G1, DC-G2.

## Independence

Readers commute with everything except removals of the blobs they read. By RR-R3 those happen only after the
snapshot is out of the committed data, which is the point after which RR-G2 says nothing.

## Faults and zombies

The reader is untrusted in time: it may hold a very old view. That is covered by RR-G4. A zombie master of the
writing cluster is covered by RP.

## Existing model

`Remote_Reader_Contract` (the actor: `reader_local`, `reader_step` over a read-only store and a history of listings, `highest_root_data`, `reader_guarantee`) and `System_Remote_Reader` (the world: `remote_world` = system + `world_history` + `world_deleted` + reader; `world_step`, `remote.reachable`). The reader is not a participant of `system_step` (its steps change no shared state, RR-G1): `system` and every earlier theorem are unchanged. The ghosts are derived from the states (`state_history`: the highest root blob of every state so far; `state_deleted`: every snapshot for which `delete_started` has held), so no rule was touched.

- **RR-G2, RR-G4**: `remote_observed_snapshot_restorable`: reader holds data D from a root it listed, S in D, no delete of S ever started ==> `restorable_data store D S`. Core invariant `lives_on sys D S`: S is in the data of a root at or above the safe generation with the same shards and references (`lives_on_step`: roots at or above the safe generation stay, `root_data_stays`; the safe generation passes a root only when that root was the safe one, `system_step_generation_pending`, then `finalized_snapshot_shards_immutable`); `highest_root_lives_on`; `lives_on_restorable` with `root_at_or_above_safe_intact` (RP-G8 restated: safe root and `unresolved_intact`). `remote_restore_fails_only_after_delete`.
- **RR-G1**: the reader step has no store output.
- **RR-G3**: `reader_read_removed_root`, `reader_read_returns_listed_blob`.
- **A18 (new, candidate Java issue)**: the reader's read of `index-g` is enabled only when the blob holds the data the listing showed. Without it: the root `g` listed as the highest (a copy by the resolution) is removed by a cleanup and re-created by the late landing (A17) of the failed write at `g`, whose data names a snapshot never committed whose blobs are removed; the reader then reads that data. See the report.
- The statement differs from README section 4: `restorable store g S` is replaced by `restorable_data store D S` for the data read (the root `g` may be gone), and `not delete_started state S` by the history `S not in world_deleted`.

## Open questions

- `index.latest` (the Java fallback when listing is unsupported, for example a URL repository) is excluded until
  much later because a stuck master can overwrite it with an older number (A10). Whether a read of an absent root
  is always a clean failure on every repository type.
- The best-effort listing on a store with a weaker listing guarantee than A8: answered for the model (M12.2): the reader uses the highest root of some instant, and a listing that misses roots is within it; a listing that shows a root removed long ago is the one hazard A18 guards.

**M12.2.** The reader's restore may also fail while a finalize is rewriting the metadata of the snapshot (the file store's delete-then-write overwrite, or a resumed cloud read that finds another version): `reader_step` has a fourth disjunct, the world keeps the ghost `world_rewritten` (the snapshots a finalize has been at `Write_snapshot_metadata` for in some state), and `remote_restore_fails_only_after_delete_or_rewrite` replaces `remote_restore_fails_only_after_delete`. The theorem `remote_observed_snapshot_restorable` (the data the reader read is restorable in the store, no delete ever started) is unchanged: the store holds whole contents (A23).
