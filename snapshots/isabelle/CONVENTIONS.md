# Snapshot model: conventions

Naming, theory layout, fidelity checks and the bug workflow for the Isabelle
model of the snapshot state machine. See [README.md](README.md) for the plan
and [DESIGN.md](DESIGN.md) for how the model is built.

## 1. Naming conventions

- **Names follow the Java.** A model type, function or field carries the Java
  concept's name in Isabelle's `snake_case` (or `Camel_Case` for theories and
  types): `repository_data`, `shard_generations`, `index_id`, `snapshot_id`,
  `snapshot_info`, `repository_metadata` with fields `generation` and
  `pending_generation`, `snapshots_in_progress`, `snapshot_deletions_in_progress`,
  `repository_cleanup_in_progress`. Operations are named after the methods they
  model: `write_index_gen`, `finalize_snapshot`, `snapshot_shard`,
  `delete_snapshots`, `clone_snapshot`, `cleanup`, `ensure_safe_generation_exists`,
  `mark_repo_corrupted`. Blob-store operations are named after `BlobContainer`:
  `read_blob`, `write_blob`, `write_blob_atomic`,
  `delete_blobs_ignoring_if_not_exists`, `list_blobs_by_prefix`, `blob_exists`.
- **Deliberate deviations are noted.** If a model name differs from the Java
  name (for example because Isabelle already uses it), the traceability table
  in section 3 says so.
- **Spell out `wellformed`; never abbreviate it to `wf`.** In Isabelle `wf` also means well-founded (`wf` is the library predicate for well-founded relations), so a name like `data_wf` is ambiguous. Use `data_wellformed`, `link_data_wellformed`, `System_Data_Wellformed` and so on. In general, avoid abbreviations that have another meaning in Isabelle or the Java.
- **No single-character variables.** Use `repository_data`, `snapshot_id`,
  `index_id`, `shard_id`, `generation`, `blob_name`, `blob_store`, `state`,
  and so on. This includes the prose below: the root blob is written as
  `index-<generation>`, never `index-N`.

## 2. Layout and conventions

```
snapshots/isabelle/
  README.md               this plan, later the results and traceability tables
  JAVA_ISSUES.md          suspected and confirmed Java bugs the proofs depend on (section 4)
  ROOT                    session Snapshots = HOL + sessions "HOL-Library", theories in dependency order

  Identifiers.thy         snapshot_id, index_id, shard_id, node_id, fresh UUID supply (A3)
  Transition_System.thy   generic locale: step relation, reachable, invariant-by-induction rule
  Rely_Guarantee.thy      a subsystem under a rely condition: local and shared state, composite steps,
                          the three guarantee obligations and their induction principle
  Contract_Events.thy     labelled local steps, refinement of a contract machine, the joint step of an
                          event shared by two subsystems
  Shard_Snapshot_Status.thy  the common datatype shard_snapshot_status (Shard_queued, Shard_init, Shard_success), imported by SIP and others
  Boundary_Events.thy     the events at the boundaries between subsystems, with their failure outcomes
  Snapshots_In_Progress.thy   the blob-free scheduling layer of one repository (SnapshotsInProgress,
                          SnapshotDeletionsInProgress, RepositoryCleanupInProgress, the in-use markers
                          of restores, the write slot): state, events and rules, the environment's
                          rely conditions, and the instance of the labelled rely-guarantee locale
  Snapshots_In_Progress_Queueing.thy, Snapshots_In_Progress_Commit.thy
                          queueing of shard snapshots and the hand-over of generations (SIP-G1,
                          SIP-G2): the clauses and their preservation by creation, a shard result,
                          the commit of a finalization and the end of an executing delete
  Snapshots_In_Progress_Exclusion.thy, Snapshots_In_Progress_Write_Slot.thy
                          what cannot run together (SIP-G3, SIP-G4, SIP-G5, SIP-G7): the delete
                          entries, the write slot, the repository cleanup and the restores
  Snapshots_In_Progress_Guarantees.thy   the guarantee, the three obligations of the framework and
                          the named guarantees of the contract for every reachable state
  Repository_Data_References.thy   the reference-graph lemmas the root protocol and the finalizer share: references_present,
                          the references of data are never root blobs, what the data reaches depends only on the blobs it references
  Shard_Snapshotter_Contract.thy   the shard snapshotter as a primary component: its state (the data node's
                          shard snapshots, the shared footprint with the INIT markers), its rules, the abstract
                          rely, the guarantee clauses and the instance of the labelled rely-guarantee locale
  Shard_Snapshotter_Rely.thy   a step that satisfies the rely keeps the guarantee (the environment obligation)
  Shard_Snapshotter_Steps.thy, Shard_Snapshotter_Writes.thy   the generic step lemmas and one preservation lemma
                          per rule (the local-step obligation)
  Shard_Snapshotter_Guarantees.thy   the three obligations, the guarantee in every reachable state, SH-G1, SH-G2,
                          SH-G4 and the system-level lemma
  Root_Protocol_Contract.thy   the root protocol (writeIndexGen, the master's reader) as a primary component: its state (the
                          write in flight and the history ghosts, the blob store and the repository metadata register), its
                          rules, the named rely conjuncts, the guarantee clauses and the labelled rely-guarantee instance
  Root_Protocol_Rely.thy  a step that satisfies the rely keeps the guarantee (the environment obligation)
  Root_Protocol_Steps.thy   one preservation lemma per rule (the local-step obligation)
  Root_Protocol_Guarantees.thy   the three obligations, the guarantee in every reachable state, RP-G1 to RP-G6, RP-G8,
                          root_generation_monotonic and root_index_blobs_write_once for the component
  Finalizer_Contract.thy  the finalizer (finalizeSnapshot) as a primary component: its state (the finalize in flight, the blob
                          store, the UUID and overwrite ghosts, a read-only view of the shard results), its rules, the named
                          rely conjuncts, the guarantee clauses and the labelled rely-guarantee instance
  Finalizer_Rely.thy      a step that satisfies the rely keeps the guarantee (the environment obligation)
  Finalizer_Steps.thy     one preservation lemma per rule (the local-step obligation), FN-G4
  Finalizer_Guarantees.thy   the three obligations, the guarantee in every reachable state, FN-G1, FN-G2, FN-G5 and the
                          facts about what the finalizer writes
  Repository_Ghosts.thy   the two ghosts of the proofs that every component writing blobs carries: the UUIDs chosen so far (A3) and
                          the overwrite flag (A9), as one record that the components' shared states extend
  Repository_Data_Remove.thy   removing snapshots from the repository data (RepositoryData.removeSnapshots), the shards a delete
                          rewrites, and the pieces of the list of blobs it removes, with the lemmas that the list names nothing the new
                          data reaches (roots, index metadata, containers) and that the new data keeps every remaining snapshot
  Repository_Data_Remove_History.thy   the soundness of shard histories under a delete: a rewritten shard has the entries of the
                          snapshots that stay, the new data keeps a sound history and present references, and the blobs of the list for a
                          rewritten shard are not named by the new data
  Delete_Snapshots_Contract.thy   the snapshot delete (deleteSnapshots, up to the report) as a primary component: its state (the delete
                          in flight, the blob store, the shared ghosts), its rules, the named rely conjuncts, the guarantee clauses and
                          the labelled rely-guarantee instance
  Delete_Snapshots_Rely.thy   a step that satisfies the rely keeps the guarantee (the environment obligation)
  Delete_Snapshots_Steps.thy, Delete_Snapshots_Writes.thy   one preservation lemma per rule (the local-step obligation)
  Delete_Snapshots_Guarantees.thy   the three obligations, the guarantee in every reachable state, DC-G4, DC-G5, the removal list
                          (DC-G1, DC-G6) and the facts about what the delete writes
  Removal_Tails_Contract.thy   the removal tails as a primary component: the records, the rules (receive a list, remove a blob, list a
                          container, finish), the protected set as a locale parameter, the three rely conjuncts and the guarantee clauses
  Removal_Tails_Rely.thy   a step that satisfies the rely keeps the guarantee (the environment obligation)
  Removal_Tails_Steps.thy   one preservation lemma per rule (the local-step obligation)
  Removal_Tails_Guarantees.thy   the three obligations, the guarantee in every reachable state, DC-G1 (local), DC-G2, DC-G3, DC-G6 (local),
                          the fixed list
  Restore_Snapshot_Contract.thy   restore as a primary component: the restores in flight, the read rules in the order of the Java, the
                          footprint `restore_protects` (D14), the two rely conjuncts and the guarantee clauses
  Restore_Snapshot_Rely.thy   a step that satisfies the rely keeps the guarantee, and the footprint is the same set after it
  Restore_Snapshot_Steps.thy   one preservation lemma per rule (the local-step obligation), a read never grows the footprint
  Restore_Snapshot_Guarantees.thy   the three obligations, the guarantee in every reachable state, RS-G1 to RS-G5, the facts restore_reads_succeed needs
  Repository_Data_Footprints.thy   store lemmas the footprints share: removal never grows what a set of blobs reaches, a step that
                          keeps the named blobs leaves their closure unchanged, a write outside the shard containers changes no blob_children
  Shard_Snapshotter_Footprint.thy   the footprint `shard_protects` of the shard snapshotter (D14): where it changes, stable under the rely,
                          never grown by removal, equal to the rely's stay conjunct
  Root_Protocol_Footprint.thy   the footprint `root_protects` of the root protocol: the same four facts
  Finalizer_Footprint.thy   the footprint `finalize_protects` of the finalizer: the same four facts
  Delete_Snapshots_Footprint.thy   the footprint `delete_protects` of the delete: the same four facts
  System_State.thy        the state of the system: the components' own local states, one shared part (store, register, markers, shard results, the two
                          ghosts), the view the protected set reads, the components
  System_Views.thy        each component's view of the shared part and its injection, the protected set (the union of the footprints and the marker blobs),
                          its shrinking under removal, and the instance of the removal tails' locale
  System_Steps.thy        the initial state, the system guarantee and the step relation: one component's step lifted through its view, or a joint event
                          with its participants named
  System_Frame.thy        the frame lemmas (an idle component keeps its local state, the shared part is changed only by its writers) and that a component
                          that moves keeps its guarantee
  System_Writers.thy      which component writes the shared part in a step (`system_step_writer`), and what each writer does to the store and the ghosts
  System_Step_Writes.thy  what any step does to each blob, the used UUIDs and the overwrite flag (`system_step_store`)
  System_Discharge.thy    the obligations that follow from `system_step_store` and the removal guarantee, as theorems `obligation_<component>_<conjunct>`; DC-G2
                          for the system (`system_dc_g2`)
  System_Entry_Links.thy, System_Write_Slot_Links.thy, System_Snapshot_Status_Links.thy, System_Store_Links.thy
                          the links between the master's entries, the finalize and delete in flight, the markers and the store, preserved by every step
                          (`snapshot_links`, `snapshot_links_step`); one theory per link family, in a chain
  System_Delete_Listed.thy   the blobs a delete has listed are named after minted snapshots without an entry (`live_delete_listed`)
  System_Live_Clauses.thy, System_Live_Roots.thy, System_Live_Uuids.thy, System_Live_Set.thy
                          the live set: named clauses (used identifiers, containers, root blobs, fresh snapshot ids) that say what a removal can still
                          remove is dead, the lemmas that carry each clause through the steps, and `live_set` with its induction
  System_Container_Links.thy, System_Index_Growth.thy, System_Root_Data_Link.thy, System_Register_Indices.thy
                          the links from the components' index ids to the entries and the data, and the growth of `live_indices` (in progress)
  System_Shard_History.thy  the chain of shard generations along the master's entries (`shard_chain_ok`, SH-G6 at the system layer, `link_shard_chain`) and its step lemma; `chain_covered`
  System_Success_Blobs.thy  the presence of the shard-level blob of an entry's success (`link_success_blobs`), `chain_results_ok`, and `live_set` (`live_set_held`, the chain and these blobs)
  System_Obligations.thy  the obligations that remain, as the hypotheses of a locale (each takes the live set as a premise), and the marker conjuncts derived from the publication fact
  System_Closure.thy      the closure theorem: every step preserves every component's guarantee given the live set, and guarantee and live set hold together in every reachable state
  System_Create_Safety.thy  the use-case theorems of the create use case at the system layer, each from `system_guarantee_and_live_set`
  System_Sound_History.thy  `link_history_sound` (sound shard history and distinct names at the safe generation), over the reachable states; `delete_start_guards_implied`
  System_Snapshot_Safety.thy  `finalized`, `delete_started`, `created_snapshot_restorable`, `finalized_stays`, `no_lost_updates`, `finalize_start_blobs_absent`
  System_Delete_Safety.thy  the delete use case: `delete_is_all_or_nothing`, `snapshot_leaves_only_by_delete`, `delete_leaves_others`, `delete_publishes_removed_data`, the protected set covers the safe data, `removal_keeps_safe_data_blobs`
  System_Concurrent_Safety.thy  concurrent snapshots: `at_most_one_active_shard_snapshot`, `generation_hand_over`, `shard_generations_fresh`, `finalizes_serialised`, `concurrent_snapshots_safe`
  System_Scheduling_Safety.thy  `scheduling_exclusion` (four predicates over the system), `delete_waits_for_snapshots`, `snapshot_during_delete_queued`, `held_generation_never_listed`, `dedup_blobs_not_removed`
  System_Restore_Safety.thy  the restore use case: `restore_writes_nothing`, `restore_footprint_present_and_kept`, `restore_reads_present_blobs`, `restoring_snapshot_not_delete_target`, `restoring_snapshot_stays`
  Map_Utilities.thy       map restriction, update and domain lemmas (only if shared by several theories)

  Blob_Container.thy      BlobContainer: blobs, operations and their outcomes
  Repository_Data.thy     RepositoryData, ShardGenerations, IndexMetaDataGenerations, SnapshotInfo,
                          blob layout, reference graph, intact and restorable
  Repository_Data_Cleanup.thy   the kinds of blob a restore reads and a cleanup removes, the cleanup
                          list of a finalize, deleting such blobs, stores that only grow
  Cluster_State.thy       RepositoryMetadata, SnapshotsInProgress, SnapshotDeletionsInProgress,
                          RepositoryCleanupInProgress, RestoreInProgress, node membership,
                          the compare-and-set register, keyed by project_repo
  Blob_Store_Repository.thy   BlobStoreRepository: getRepositoryData, writeIndexGen, snapshotShard,
                          finalizeSnapshot, deleteSnapshots, cloneSnapshot, cleanup
  Blob_Store_Repository_Snapshot_Shard.thy, Blob_Store_Repository_Finalize.thy (with the cleanup),
  Blob_Store_Repository_Write_Index_Gen.thy, Blob_Store_Repository_Restore_Reads.thy
                          the rules of BlobStoreRepository, one theory per group of Java methods;
                          Blob_Store_Repository.thy holds the in-flight records and the state
  Snapshot_Shards_Service.thy SnapshotShardsService: the data-node side, including abort and failure
  Snapshots_Service.thy   SnapshotsService: the master side, scheduling, node events, takeover
  Restore_Service.thy     RestoreService, FileRestoreContext, restore from a read-only repository
  Repositories_Service.thy    RepositoriesService: register, update, unregister (introduced at M13)
  System.thy              global state, actors (masters, data nodes, remote readers), environment
                          steps, the per-repository step lifted to the whole system
  Generation_Invariants.thy (clauses and helpers), Generation_Preservation_Data_Node.thy and
  Generation_Preservation.thy (one lemma per rule: the data node's, then the master's),
  Integrity_Invariants.thy, Restore_Invariants.thy,
  Repository_Data_Consistency.thy, Shard_Generation_Invariants.thy, Snapshot_Immutability.thy,
  Scheduling_Invariants.thy, Protection_Invariants.thy
                          the invariant, factored by property family (see below). This
                          family list is a first guess, and is revised when M5 and M6
                          show where the real boundaries are.
                          Restore_Invariants holds the clauses about restores in flight and
                          the clauses that say finalized snapshots stay in the safe generation's
                          data. Restore_Invariants (the clauses and the preservation of
                          the restore records) is followed by one theory per finalized-snapshot
                          clause: Restore_Finalize_Extends, Restore_Finalization_History,
                          Restore_In_Progress_Snapshots and Restore_Later_Snapshots, and by
                          Restore_Step (the family's preservation lemma for every step). The integrity family is large, so it is split into a chain
                          of theories: Integrity_Invariants (the clauses and helper lemmas),
                          Integrity_Snapshot_Shard (start of a snapshot, the frame lemmas for the
                          shard records, helpers on the blobs an operation has still to write),
                          Integrity_Data_Node_Writes (the data node's blob writes),
                          Integrity_Data_Node_Report (the data node's report to the master),
                          Integrity_Finalize (the master's finalize),
                          Integrity_Write_Index_Gen (the root-blob protocol) and Integrity_Step
                          (the preservation lemma for every step). The protection family (no
                          pending cleanup lists a blob that a readable generation or an operation
                          in flight needs) is its own chain: Protection_Invariants (the protected
                          blobs, the clauses, helper lemmas), Protection_Data_Node,
                          Protection_Finalize, Protection_Write_Index_Gen, Protection_Cleanup (the
                          preservation lemmas by group of rules) and Protection_Step (the lemma for
                          every step); Integrity_Step comes after it.
                          The sound shard generation family is a chain of five theories:
                          Shard_Generation_Invariants (definitions, data-level facts, clauses),
                          Shard_Generation_Steps (what every step does to the blobs and the UUIDs),
                          Shard_Generation_Frames (transfer and frame lemmas),
                          Shard_Generation_Master (the rules of the master) and
                          Shard_Generation_Preservation (the rules of the data node and the lemma
                          for every step). Repository_Data_Consistency and Snapshot_Immutability
                          are single theories, each with its clauses and one lemma per rule.
  System_Invariant.thy    the conjunction of the families and its preservation by every step
  Safety.thy              the headline theorems of README.md section 4, derived from System_Invariant
```

The list is the end state and is fixed now. A theory is created when its
component first has content (so `Repositories_Service.thy` appears at M13), but
its name and role are decided here, and no theory is ever added for a feature
that belongs to one of these components.

- **Basics theories are few and created on need.** `Identifiers.thy` and
  `Transition_System.thy` are expected at M1, `Map_Utilities.thy` only if the
  same lemmas appear in more than one theory. Each is named for what it
  contains, with no catch-all `Utils`. Types that belong to a component
  (`repository_data`, `repository_metadata`, and so on) stay in that
  component's theory, and a basics theory exists only for things used by
  theories that cannot import each other.
- **Invariants are factored by property family, not by component or milestone.**
  Each family theory holds its clauses and one preservation lemma per rule, and
  each lemma assumes the clauses it depends on in the pre-state. The
  dependencies form a DAG that sets the theory order. Clauses that need each
  other are proved together as one family. Families are named for what they say
  (generations, integrity, shard generations, scheduling, protection of
  referenceable blobs). `System_Invariant.thy` is only the conjunction, and
  `Safety.thy` only derives the README.md section 4 theorems from it, split by
  the groups in DESIGN.md section 15 and DESIGN.md section 16 if it grows.
  Cross-component clauses, such as the dedup-versus-delete invariant, live in
  the family they belong to and import the component theories they mention.
- Build from the repository root with Isabelle2025-2:
  `isabelle build -D snapshots/isabelle -o quick_and_dirty=false`.
  No `sorry` is allowed to be committed.
- This is a standalone session. `ZenWithTerms/isabelle-simple/ROOT` is a
  convenient template for the file layout, and `format_isabelle.py` there can
  be copied for formatting, but nothing is imported from it.
- Keep theories layered along the component dependencies above, so a failing
  proof does not invalidate unrelated ones. Do not split a component only to
  isolate a feature. Mention the model in the top-level `README.md` once M1 lands.
- No TLA+ model is planned. Counterexample search in Isabelle (Nitpick, Quickcheck) has proved too weak on the
  state record to be a routine step, and failed proofs find wrong invariants. If a concurrency question needs
  exhaustive exploration, a small TLC model of just that rule set is a reasonable tool, and it can sit beside the
  Isabelle sources in `snapshots/tla/`.

## 3. Fidelity: how we know the model matches the code

The model proves things about itself, so the risk is a model that is correct
but not Elasticsearch. Mitigations:

- **Traceability table** per layer, as in `ZenWithTerms/isabelle/README.md`: one
  row per model rule giving the Java method and the line range it abstracts, the
  Java reason for the rule's step atomicity (see Step granularity in DESIGN.md
  section 3), and noting any deliberate name deviation (see Naming conventions).
  Updated at every milestone. Rows whose abstraction we cannot defend are listed
  as open questions.
- **Faithful ordering.** The thing that matters is the *order* of blob-store
  and cluster-state effects. Model each Java method as the exact sequence of
  atomic effects in the code. Do not merge steps unless a lemma shows the
  merge is sound.

**Deferred, not planned for now.** The model is first of all a working
artefact, so the following checks are left for later work and no milestone
depends on them:

- Seeded bugs: adding plausible mutants of each rule to confirm the proofs
  fail.
- An executable model (`export_code`) with generated traces replayed against
  the Elasticsearch snapshot tests.
- A search of issues and git history for past snapshot-repository corruption
  bugs, to check the model reproduces them when the fix is removed.

## 4. When the Java blocks a proof: the bug workflow

We accept that the code may have bugs that make a safety property false. When
a proof cannot be completed because of one, we do not weaken the theorem, and
we do not stop. Instead:

1. **Establish that it is a real bug.** Reduce the failed proof goal to a
   concrete trace of model steps, then check that trace against the Java by
   reading the code and, where possible, writing a test. Distinguish three
   outcomes and record which one applies: a **confirmed bug** (the trace is
   reachable in the Java), a **model artefact** (the model is too permissive,
   so fix the model, which is not a Java bug), and **unresolved** (we cannot
   tell yet).
2. **Document it** as an entry in [`JAVA_ISSUES.md`](JAVA_ISSUES.md) using the
   template there: the property it breaks, the minimal trace, the Java
   location, a proposed fix, and its status.
3. **Model the fixed behaviour.** The main theories encode the code *as it
   would be once fixed*, and say so at the point of deviation with a comment
   `(* FIX JAVA-<number> *)` and a row in the traceability table. Every
   theorem is therefore a claim about the fixed system, and the README must
   state that next to the headline theorems, along with the list of fixes they
   depend on.
4. **Mark dependence.** Each fix is a named hypothesis group in a locale
   (`fix_java_<number>`) rather than being scattered through the rules, where
   that is possible. Then "the theorems hold given fixes 1 to n" is literally
   a theorem statement, and a fix that is found unnecessary, or rejected by
   the Java owners with a different remedy, can be revisited in one place.
5. **Report out.** Entries go back to the Elasticsearch repository as issues,
   once the user agrees they should be filed. Until an entry is resolved in
   the Java, the theorems carry its dependency.

Milestones are not blocked by an open entry. A milestone is done when its
theorems are proved *relative to the recorded fixes*, with the entries
listed in the README's status line.

## Shared types between components (D64)

Components never import other components (D1). A type that two components both use, because it is one concept of the Java, lives in a common base theory (data-level, imported by both and listed before them in `ROOT`), for example the shard snapshot status of
`SnapshotsInProgress` that SIP keeps per shard and the shard snapshotter is handed. Do not duplicate the datatype in each component under two names. The data node's published view, `data_node_status` (`Init_shard_snapshot_status`, the former `Init_marker`), is still a separate datatype with an abort constructor (proposal in `steps/M5-R-report.md`). The old-model theories (`Cluster_State`, which has its own `shard_snapshot_status`) are not renamed: that monolith is deleted at M6.6.
