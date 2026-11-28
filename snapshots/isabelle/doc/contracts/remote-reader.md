# Remote reader (RR)

Status: draft. Subsystem layer. Built in a later milestone (M8). Per-row status: [status.md](status.md).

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
  `index-<generation>` in the listing. A stale listing is allowed (A8 applies only to the writing cluster's
  recovery), so `g` is a generation that was written and was present at some time, not necessarily the latest and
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
  can restore `S` at any later time, as long as no delete of `S` has started.
- **RR-G3 (clean failure).** After a delete of `S` has started, a read of one of `S`'s blobs, or of a removed root
  blob, either fails (a blob is missing) or returns correct content. It never returns the content of a different
  blob. This follows from write-once names, atomic reads (A9), and content identity.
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
- **RR-R5 (atomic reads).** A9. Discharged by: BC-G2.
- **RR-R6 (blobs of observed snapshots stay).** The blobs of a snapshot not being deleted are present. Discharged
  by: FN-G1, DC-G2.

## Independence

Readers commute with everything except removals of the blobs they read. By RR-R3 those happen only after the
snapshot is out of the committed data, which is the point after which RR-G2 says nothing.

## Faults and zombies

The reader is untrusted in time: it may hold a very old view. That is covered by RR-G4. A zombie master of the
writing cluster is covered by RP.

## Existing model

None. A `remote_reader` actor and the theorem `remote_observed_snapshot_restorable` (README.md section 4) are
planned. The M2.5 history ghost `written_repository_data` is what `observe` ranges over. The nearest proved facts are
`finalized_snapshot_blobs_present` (the restore blobs of a finalized snapshot stay present, in the data it was finalized
with), `no_lost_updates` and `written_data_keeps_finalized`. They do not say that an old *root* is intact, only that every
snapshot of the data written at it is restorable (RP-G8 corrected).

## Open questions

- `index.latest` (the Java fallback when listing is unsupported, for example a URL repository) is excluded until
  much later because a stuck master can overwrite it with an older number (A10). Whether a read of an absent root
  is always a clean failure on every repository type.
- The best-effort listing on a store with a weaker listing guarantee than A8.
