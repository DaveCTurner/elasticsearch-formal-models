# Reader's guide: the Isabelle/HOL model of Elasticsearch snapshots

Read this first. It links to the detail and does not repeat it. Pinned Java: Elasticsearch `305a80f1d28` (snapshot code identical to `main` at `0fe71f7576f`); the Java is read-only.

## 1. What the model is and what it proves

A labelled transition system of the snapshot machinery of one repository, with the failure model of the Java (ambiguous and partial writes, a stale master, node loss, takeover, restart). Components: shard snapshotter, root-blob protocol,
finalizer, delete, removal tails (cleanup, clone), restore, snapshots in progress, composed into one system with rely/guarantee contracts. Safety only, proved with inductive invariants; **no liveness, no `sorry`, no axioms, no locale hypothesis behind any headline theorem**
(`system_guarantee_holds_unconditional` and the theorems below have an empty `thm_oracles`; see `steps/F-report.md`). Assumptions are guards of rules or modelling choices, listed in section 4.

Every restorability statement means: the blobs a restore reads are present and were written by the snapshot. It does not say a restore succeeds (version compatibility, allocation and metadata transformation are outside).

| In plain words | Theorem (theory) |
| --- | --- |
| The repository is never corrupted: every readable root has all its referenced blobs | `repository_never_corrupted`, `written_before_referenced`, `complete_blobs_stay` (`System_Headline`) |
| A snapshot whose creation was acknowledged stays restorable until a delete of it starts | `created_snapshot_restorable` (`System_Headline`) |
| Root generation blobs are written once; a stale master cannot clobber a newer one | `index_blobs_write_once`, `no_lost_updates`, `generation_monotonic` (`System_Headline`) |
| A delete, even an ambiguous one, leaves a snapshot fully restorable or absent, and touches no other | `delete_is_all_or_nothing` (`System_Headline`) |
| Create, delete, clone, cleanup do not overlap where they must not | `scheduling_exclusion` (`System_Headline`) |
| Delete, clone and cleanup remove only blobs nothing live references or protects | `repository_cleanup_list_unreferenced`, `repository_cleanup_containers_unprotected`, `repository_cleanup_keeps_restorable_blobs` (`System_Headline`) |
| All of the above hold in executions with a deposed master that keeps writing, and across takeover | `repositories_zombie_*` (`Repositories_Headline`, from `System_Zombies`) |
| All of the above hold across a full-cluster restart | `restart_reachable`, `restart_repository_never_corrupted` (`System_Zombies`); `repositories_restart_reachable` |
| A restore with its marker set never reads a missing blob; no shard is created for stale data | `restore_started_no_missing_object`, `restore_shards_only_after_task_check` (`System_Restore_Safety`); `repositories_restore_*` |
| A remote read-only cluster can restore any snapshot it observed unless a delete started | `remote_observed_snapshot_restorable`, `highest_root_intact` (`System_Remote_Reader`); `repositories_remote_*` |
| The local view reads the safe data at the register's generation (create, finalize, restore start) | `view_create_indices_ok`, `view_restore_start_safe` (`System_Repository_View`, a world beside the system) |
| Many repositories and projects are independent; every theorem lifts | `repositories_isolation`, `repositories_guarantee_holds`, `repositories_*` (`Repositories_Headline`) |

The full list, with the lifted names, is in README.md section 4 ('The headline theorems as built').

## 2. How to build and check

```sh
cd isabelle/snapshots
/Applications/Isabelle2025-2.app/bin/isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .
```

142 theories, about 2 minutes from scratch (8 threads), no warnings. Never use `-f` with a timeout (`isabelle/CLAUDE.md`). To find a definition: `grep -rn NAME doc/index`, then read that line range (`doc/theory-index.md`).
To check that a theorem stands on nothing: a scratch theory in `wip/` with `thm_oracles Theory.name`, run with `process_theories` (`isabelle/CLAUDE.md`, 'The fast loop').

## 3. The theory session

1. Foundations: `Identifiers`, `Transition_System`, `Rely_Guarantee`, `Contract_Events`, `Blob_Container` (with the fault model of the store), `Repository_Format`, `Repository_Data` and its references, ghosts and removal theories.
2. Components, each as `<Component>_Contract` (state, rules, local invariants under an explicit rely) plus `_Rely`, `_Guarantees`, `_Steps`, `_Faults`, `_Footprint`: `Shard_Snapshotter_*`, `Root_Protocol_*`, `Finalizer_*`, `Delete_Snapshots_*`, `Removal_Tails_*`, `Restore_Snapshot_*`, `Snapshots_In_Progress_*`.
3. System layer: `System_State`, `System_Steps` (`system_step`, one rule per component step and joint event, with the guards that are assumptions), then 77 `System_*` theories of links and the live set; `System_Unconditional` closes it (`system_guarantee_holds_unconditional`).
4. Use-case theories (`System_Create_Safety`, `System_Delete_Safety`, `System_Restore_Safety`, ...) and the headline (`System_Headline`).
5. World layer: worlds beside the system, none imported by `system_step`: `System_Zombies` (deposed master, restart), `System_Remote_Reader`, `System_Repository_View`; and `Repositories_Service`/`Repositories_Headline`, the independent product of systems keyed by project and name.
6. Documents: [DESIGN.md](DESIGN.md) (how the model is built, atomicity of steps, failure model), [CONVENTIONS.md](CONVENTIONS.md) (naming, fidelity), [doc/system-digest.md](doc/system-digest.md) (what each `System_*` theory holds), [doc/theory-index.md](doc/theory-index.md),
   [doc/invariants.md](doc/invariants.md), [TRACEABILITY.md](TRACEABILITY.md) (rule to Java), [doc/contracts/](doc/contracts/README.md) (the contract of each component; `status.md` has one row per guarantee and rely; `fault-plan.md` the state at each milestone's close).

## 4. Assumptions (README.md section 5 has the full text; each is a guard or a modelling choice)

| A | In one line | Depends on |
| --- | --- | --- |
| A1 | Nobody else alters the repository; a successful write is durable | environment |
| A2 | Cluster-state updates are linearizable compare-and-set; responses may be ambiguous | environment |
| A3 | UUIDs never collide; a create task generates its snapshot UUID afresh | Java fix JAVA-8 |
| A4 | One cluster writes a repository | environment (documented requirement) |
| A5 | Names resolve to ids through the data, no aliasing | modelling abstraction |
| A6 | A data node uploads faithfully or fails | environment (checksums) |
| A7 | Container paths of distinct repositories are disjoint (hypothesis `container_paths_disjoint`) | modelling abstraction |
| A8 | Lost cluster state is recovered by listing; unused by the model | environment (the Java's own first load) |
| A9 | Overwrites and reads of metadata blobs are atomic or fail cleanly | environment (see A23 for the file store) |
| A10 | A remote reader's listing shows the root blobs of some instant | environment |
| A11 | A delete preserves index ids of in-flight entries; a create resolves ids on current data | Java fix JAVA-10 (delete half), JAVA-12 via A25 (create half) |
| A12 | (a theorem since D73, `chain_covered`) | none |
| A13 | A restore marker task runs only when `pending = generation` | Java fix JAVA-13 / JAVA-9 (inside A26) |
| A14 | No create of a name an unresolved root may adopt | Java fix JAVA-14 (candidate) |
| A15 | Root generation blobs are written atomically | environment (`writeAtomic`) |
| A16, A20 | (dropped; numbers unused) | none |
| A17 | Only the late root write of a failed write is a step; other late writes are orphans | environment |
| A18 | The remote reader's read returns the listed data or fails | JAVA-15 (candidate), or environment |
| A19 | A departed data node's late writes are fresh-named orphans | environment |
| A21 | No takeover during a finalize in flight with an earlier entry having a success at the same shard | Java fix JAVA-16 (candidate) |
| A22 | Late writes of a dropped operation are idempotent rewrites or orphans | environment |
| A23 | A failed overwrite of an existing metadata blob leaves it (file store) | Java fix JAVA-17 (candidate; cloud stores atomic) |
| A24 | A snapshot is finalized at a format no older than the data's | Java fix JAVA-18 (candidate; rare) |
| A25 | The create's task checks the data's generation against the metadata it captured | Java fix JAVA-12 |
| A26 | The restore's marker task checks the data the master read is still the safe data | Java fix JAVA-9 |

## 5. Java issues and questions

[JAVA_ISSUES.md](JAVA_ISSUES.md) has a status table at the top. Questions Q1 to Q10 (with the A-numbers that depend on each answer) are in [doc/questions-for-maintainer.md](doc/questions-for-maintainer.md).

| Issue | One line | Status |
| --- | --- | --- |
| JAVA-1, JAVA-2 | Failed shard generation; late status of a replaced node | candidates, read, no model trace |
| JAVA-3, JAVA-5, JAVA-11 | Previous root retention; overwrite by snapshot id; delete across mastership | not an issue (maintainer) |
| JAVA-4 | Partial blob under a final name | modelled; safe by write-before-reference |
| JAVA-6 | Root generation not resolved before write | confirmed, https://github.com/elastic/elasticsearch/issues/165731 |
| JAVA-7 | Work lost in a full restart | modelled, no bug found |
| JAVA-8 | Create retry reuses the request's UUID | confirmed in review of https://github.com/elastic/elasticsearch/pull/167743 |
| JAVA-9 | Restore can fail (shards created, then red) when a delete races its reads | genuine, https://github.com/elastic/elasticsearch/issues/167976 |
| JAVA-10 | Create reuses the index id a delete drops | confirmed, https://github.com/elastic/elasticsearch/issues/167974 |
| JAVA-12 | Create's data not checked against the repository metadata (also clone and delete start) | candidate, maintainer says genuine, not filed |
| JAVA-13 to JAVA-18 | Restore on superseded data (Q4); name check at start only (Q5); root number re-created (Q7); takeover resets a shard (Q8); finalize rewrite on file store (Q9); format across a delete (Q10) | candidates from reading, not run, not filed |

## 6. What is not modelled

- Liveness (a snapshot finishes, a restore succeeds), space reclamation, Lucene-level content, authorization, throttling, metrics, searchable snapshots (only their in-use protection), legacy numeric shard generations and pre-`index-N` formats.
- `index.latest` (A10); two writer clusters (A4) and overlapping namespaces (A7): M15 skipped, D145; registration and re-registration of a repository, and a start with an existing store and unknown generation (OPEN-13).
- The unfixed Java variants of JAVA-6, 8, 9, 10, 12 are argued from the Java in `JAVA_ISSUES.md` and are not rules; the theorems are about the fixed behaviour. The master's reads of a restore before its marker are unprotected and covered by no theorem.
- The open rows of `doc/contracts/status.md` and `fault-plan.md`: OPEN-2 (late fresh-named blob in a named container, space only), OPEN-8 (late writes of a dropped operation, node or old life: A17, A19, A22), OPEN-9 (extra names in a listing), OPEN-10 (A23), OPEN-11, OPEN-12 (no torn content), OPEN-14 (the format version is not a state field).
- The removal tails of a former life are kept after a restart (a superset of the Java). `RestoreSourceProtection` (`SnapshotDeletionStartBatcher.java:319`, default no protection) is not modelled.

## 7. Decisions and what is left for you

[doc/decisions.md](doc/decisions.md): D1 to D149 with an index at the top. [doc/open-decisions.md](doc/open-decisions.md): proposals not applied and unsupervised decisions worth a second look. Per-step reports: `steps/*-report.md`; status: `steps/README.md`; final report: `steps/F-report.md`.
