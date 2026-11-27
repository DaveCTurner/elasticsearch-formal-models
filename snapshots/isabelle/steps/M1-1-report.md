# M1.1 report

## Built

- `Identifiers.thy`: `typedecl snapshot_id`, `index_id`; `shard_id = nat`; `generation = int` with
  `empty_repo_gen` (-1), `unknown_repo_gen` (-2), `corrupted_repo_gen` (-3); `datatype uuid = Uuid nat`
  with `uuid_infinite` and `fresh_uuid_exists` (a finite used set leaves a fresh uuid).
- `Transition_System.thy`: locale `transition_system initial step`, inductive `reachable`,
  `invariant_rule` (initial + preserved by every step from a reachable state).
- `Blob_Container.thy`: `blob_store = 'name => 'content option`; `write_blob`, `read_blob`,
  `blob_exists`, `list_blobs_by_prefix`; responses `write_response` (`Write_succeeded | Already_exists`)
  and `'content read_response` (`Blob_content | No_such_blob`). Lemmas: `write_blob_frame`,
  `write_blob_frame_exists`, `write_blob_create_if_absent_exists` / `_missing` / `_keeps_content`,
  `write_blob_overwrite`, `write_blob_succeeded`, `read_blob_after_write_blob`, `read_blob_response`,
  `blob_exists_response`, `list_blobs_by_prefix_response`, and `*_store` (reads do not change the store).
- `Repository_Data.thy`: `blob_name = Index_generation_blob generation | Index_latest_blob`;
  `record repository_data = snapshots :: snapshot_id set`; `blob_content = Repository_data_blob ...`;
  `repository_blob_store`; `snapshot_blobs` (empty for now); `reachable_blobs` (union over snapshots);
  `intact`. Sanity: `intact_empty_repository`, `not_intact_missing_root`, `not_intact_empty_store`,
  `write_blob_root_intact`. A root blob pointing at a missing blob is not expressible yet because
  `snapshot_blobs` is empty. Nitpick was not run: the lemmas are proved outright.

## Decisions

- Outcomes: every operation returns a set of `(response, store')` pairs, a singleton while the store is
  reliable. A fault mode is another element of the set, so definitions are extended in place. Frame lemmas
  hold for every element and stay as proved. Lemmas that need success (`write_blob_succeeded`,
  `read_blob_after_write_blob`) already take the response as a premise. Lemmas that currently pin the
  response (`..._create_if_absent_*`, `write_blob_overwrite`) will need restating under faults.
- Create-if-absent write of an existing blob: store unchanged, response `Already_exists` (Java
  `FileAlreadyExistsException`).
- No `write_blob_atomic` yet (differs only under partial writes).
- Prefixes: `list_blobs_by_prefix` takes a `has_prefix` predicate and returns a set of names, since names
  are structured. `Repository_Data` has no string form of names yet.
- UUID freshness: stated as a ghost used set in the state, not a locale assumption (see comment in
  `Identifiers.thy`); `uuid` is infinite so `fresh_uuid_exists` supports the generating rule.
- `repository_data` has one field. The record is extended in place later (shard generations, index
  metadata generations, per M0 notes item 6). `genId` is not a field.
- `snapshot_blobs` is a placeholder that is empty; M1.3 fills it with the snapshot-level and shard-level
  names.

## Open questions

None for the Java. No `JAVA_ISSUES.md` entries.

## For the next step

Reuse: `transition_system`, `blob_store`/`repository_blob_store`, `write_blob True/False`, `Index_generation_blob`,
`Index_latest_blob`, `intact`, `fresh_uuid_exists`. `Index_latest_blob` has no content constructor yet
(its content is a generation), so M1.2 must add one to `blob_content` to model the best-effort write.

## Build

`isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .` (from `snapshots/isabelle`):
`Finished Snapshots (0:00:02 elapsed time)`.
