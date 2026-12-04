# M4-R report: review and refactor of M4

## What changed (each its own commit, each after a full build)
- bc98931 Extract: new `Repository_Data_References.thy` (66 lines, in `ROOT` before `Shard_Snapshotter_Contract`) holds `references_present`,
  `referenced_blobs_not_root`, `referenced_blobs_reachable`, `reachable_blobs_same`, `root_blob_data`. RP and FN each stated them with the same
  text (FN under `finalize_*` names); FN's copies are gone and both Contract theories import the new one. These are the only exact duplicates.
- 709ce26 Rename: fourteen component names that were also defined in a monolithic theory (`shard_snapshot_target`, `shard_snapshot_written`,
  `initial_shard_position`(`_target`), `shard_chosen_uuids`, `shard_record_blobs`, `shard_record_own_shard`(`_target`, `_key`), `write_shard_snapshot_blob`,
  `get_repository_data`, `safe_generation_intact`, and the theorems `generation_monotonic` and `index_blobs_write_once`) now have distinct names
  (`shard_position_*`, `shard_start_position`, `shard_record_matches_key`, `write_shard_level_snapshot_blob`, `root_get_repository_data`,
  `root_safe_generation_intact`, `root_generation_monotonic`, `root_index_blobs_write_once`). A theory importing a component and a monolith can use both.
- b3c09a0 rely conjuncts are now `rely_<component>_<what>` in all three (`rely_shard_*`, `rely_root_*`, `rely_finalize_*`); SH shared fields
  `shared_*` became `shard_*` (92c386f); an overview for `Shard_Snapshotter_Rely`, build-order wording removed (4b48de5).
- 964aea6 `TRACEABILITY.md`: a section for the three components, one row per rule (Java lines, atomicity, abstraction, "Ported from" the monolithic rule,
  name), and per component the rules and ghosts that exist only there. Open abstractions marked in the rows and in "Open questions".
- Docs: the recipe as it now stands, 29 lines in `doc/contracts/framework.md`; the layout in `CONVENTIONS.md` lists the new theory and the new theorem
  names; two Java line ranges added to RP comments. README.md and DESIGN.md already describe the components correctly, no change.
- No theory was split: the largest component theory is `Finalizer_Contract` (663), the largest of the model `Shard_Generation_Preservation` (805), unchanged.
  Component sizes 5430 lines before, 5376 after (plus 66). No unused definition or lemma was found in the components (every non-final lemma is used;
  the final theorems are the named guarantees).
## Times
The full build is 1:09 before and after (session 65.2 s before, 66 s after; `isabelle build` here prints no per-theory times, so I have no slowest-command table).
No proof was rewritten, so no command changed speed. The extraction touches the dependency order: a change in `Repository_Data_References` rechecks RP and FN only.
## Evidence that meaning is unchanged
A script took the text of every `lemma`, `theorem`, `definition`, `primrec`, `fun`, `datatype`, `record`, `type_synonym`, `abbreviation`, `inductive`, `locale`
up to its proof (comments removed) at 1994046 and at HEAD. The baseline got the same mechanical renames applied, then the two were compared: 1035 declarations
on each side, no declaration added or removed, and the only differences are the five that were merged (two identical copies before, one now, as sets equal).
So all rules, step relations, rely definitions, guarantee clauses, framework instances and guarantee theorems are text-identical up to the renames.
`git diff 1994046 HEAD` touches no monolithic theory, and not `Boundary_Events.thy` or `Safety.thy` (only `ROOT`, component theories, the new theory and documents).
`intact`, `restorable`, `system_step`, `Safety.thy`: unchanged.
## Independence from the monolith (script, `imports` of every theory, transitive)
No component theory reaches any `Blob_Store_Repository*`, `Snapshot_Shards_Service`, `Snapshots_Service`, `Restore_*`, `System*`, `Integrity_*`, `Generation_*`,
`Protection_*`, `Shard_Generation_*` or `Snapshots_In_Progress*` theory: 0 violations in 13 theories. Imports: `Shard_Snapshotter_Contract` <- Contract_Events,
Boundary_Events, Repository_Data_Cleanup; `Root_Protocol_Contract` <- Contract_Events, Boundary_Events, Cluster_State, Repository_Data_References;
`Finalizer_Contract` <- Contract_Events, Boundary_Events, Repository_Data_Cleanup, Repository_Data_References; then a chain Rely, Steps, (Writes), Guarantees
inside each component (SH Guarantees imports Writes and Rely). The data-level closure is Identifiers, Transition_System, Rely_Guarantee, Contract_Events,
Blob_Container, Repository_Data, Boundary_Events, Cluster_State, Repository_Data_Cleanup, Repository_Data_References. The components do not import each other.

## Proposals not made
- Near duplicates remain, not exact: the three `*_kept_content`, `*_reachable_stays` and `*_data_at_stays` lemmas differ in the accessor of the store
  (`root_store`, `finalize_store`, `shard_store`) and in the rely conjunct they use. A store-generic version over `repository_blob_store` with the
  write-once condition as a hypothesis would remove the three copies; it needs the three `rely_*_blobs_write_once` to be stated as one predicate (a change of definitions).
- The per-rule frame lemmas (`guarantee_after_record_step`, `guarantee_with_operation`, `finalizer_guarantee_with_position`) have one shape, "one position changes, the store
  extends or stays". A library locale over (local type, shared type, store accessor) would serve DC and RS; it is the D5 question for M5.3 and I left it.
- A common write-once rely predicate and one record for the used-UUID and overwrite ghosts (SH and FN carry the same two fields) would be the library DC and RS use;
  define them in one basics theory before M5.1.
- Local-state type names are not uniform (`shard_records`, `root_local`, `finalize_local`). Left: used in hundreds of places.

## Discrepancies between model and plan, not resolved
- Contract text still says RP-G6 (data keeps snapshots), SH-G1 (history of g) and FN-G5 (list fixed from old and new data) in forms the components prove only in part;
  the M4 reports list them for M4-C. The SH contract adds two ghosts and reads/answers markers, which the contract's Owns list does not mention.
- `DESIGN.md` M4 says RP's contract is the interface "not a copy": FN has its own `Root_write_sent`/`Root_published` events, which M5.3 must connect to `Root_requested`/`Root_answered`.

## For M5
Delete (DC) and restore (RS) will each want the same rely conjuncts (write once, references stay, fresh) and the same step lemmas: extract the proposals above first. `Finalizer_Contract` (663)
is close to the 700-line mark; the next component should keep the rule definitions and the guarantee clauses in separate theories from the start.

Build: `cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .`
final line: `0:01:09 elapsed time, 0:01:06 cpu time, factor 0.96`. No `sorry`.
