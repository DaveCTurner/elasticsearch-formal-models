# M0 report

## Built

- Pinned the elasticsearch commit `305a80f1d289cbe341f93bd2719ffbc873b6b5ce` (2026-11-27, branch
  `reviews/2026/11/27/lkts/fix_166034`) in `README.md` and `JAVA_ISSUES.md`. The branch changes nothing
  under `snapshots`, `repositories` or `cluster` relative to its merge base with `main`
  (`0fe71f7576f3...`), and the working tree is clean for those directories (the uncommitted changes are
  in x-pack and untracked files only), so the pin is effectively plain `main`.
- `ROOT` (session `Snapshots = HOL + sessions "HOL-Library"`, theory `Identifiers`) and an empty
  `Identifiers.thy`. The formatter runs; the build passes. Nothing to add to `.gitignore` (the build
  produced no untracked files).
- `steps/M0-java-notes.md`: ordered effects for the six items, with differences from the plan.

## Findings M1 must use (details in the notes)

- Shard order in the Java is: new shard `index-<uuid>` blob, then data blobs (concurrent), then shard
  `snap-<snapshot uuid>.dat`, then report. DESIGN.md section 7 lists a different order.
- `finalizeSnapshot` writes root `meta-`, per-index `meta-` and root `snap-` concurrently, then runs
  `writeIndexGen`. Index metadata blobs are deduplicated across snapshots by identifier.
- `writeIndexGen` step 4 also applies the finalize state filter and re-bases other operations'
  `repositoryStateId` in the same cluster-state update. It is preceded by a `blobExists(index-<expected>)`
  check that can mark the repository corrupted. The `index-<gen>` write is create-if-absent.
- In consistent mode the master reads the cluster-state safe generation. It never lists and never reads
  `index.latest`. Listing and `index.latest` serve best-effort mode and read-only registrations.
- Restore reads the root `snap-`, optionally `meta-`, the index `meta-` blob found through
  `indexMetaDataGenerations`, the shard `snap-<uuid>.dat`, and the non-virtual data blobs. It does not
  read the shard `index-<gen>` blob. Virtual `v__` data blobs are never stored.
- `RepositoryData.addSnapshot` is idempotent for an existing snapshot UUID (returns `this`).

## Open questions and Java issues

- Added `JAVA-5` (non-atomic overwriting writes of blobs named after the snapshot id) and `JAVA-6`
  (`metadata.pendingGeneration()` read from the repository object's cache, line 3093), both candidates.
- JAVA-1 to JAVA-4 not investigated. JAVA-4 is confirmed as a question: data blobs and format writes use
  `failIfAlreadyExists=false` and non-atomic writes.

## Build

```
cd snapshots/isabelle && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .
```
Final line: `0:00:04 elapsed time`
