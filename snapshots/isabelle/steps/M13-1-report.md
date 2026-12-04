# M13.1 report: several repositories and projects

## Design choice (written before building)

Java read (pinned commit 305a80f; `RepositoriesService`, `SnapshotsInProgress` unchanged since): every entry is keyed by `ProjectRepo(projectId, name)` (`SnapshotsInProgress.entries` is a map from it to its entries; deletions, cleanups and `RepositoryMetadata` carry the same project and name). `ensureRepositoryNotInUse` refuses an unregister or update while that key has an entry, a deletion, a cleanup (writes) or any restore of the repository name.

**Chosen: an independent product of systems, generic in the transition system.** A world is a function from `project_repo` (a project id and a repository name) to a local state. A world step changes ONE key by a step of the local transition system; every other key is unchanged (the frame holds by construction). The product is defined once for any `initial` and `step` (`repositories_initial`, `repositories_step`, `repositories_reachable`), and the lifting lemma says every key of a reachable world is reachable in the local system. The headline theorems are lifted by one instantiation each, for three local systems: `system_step` (plain), `zombie_step` (master tenure) and `remote_world` (the remote reader). Nothing existing changes (D123).

- **Physical store.** Each local system already owns its blob container (`system_store`), so the shared physical store is the family indexed by key: the blob at `(key, blob_name)`. The frame of BC-G1 is a lemma of the product (`repositories_step_other_store`). A7 stops being an assumption: what is left is a predicate on the layout, `container_paths_disjoint`: no key's container path is a prefix of another's (so two keys never reach one object). Under it the address of a blob is injective in `(key, blob_name)`.
- **Master change and node departure** are steps of every repository. The independent product over-approximates the joint behaviour: `repositories_joint_step` (a finite set of keys move at once, each by a local step, the others stay) is decomposed into single-key steps (`joint_step_rtranclp`), so `joint_reachable` implies `repositories_reachable`. Safety for the independent product holds for the joint one.
- **Per-project cluster state.** A repository's entries, deletions, cleanup, restore and register already live in its local `system` (the model's cluster state is per repository); a project scope adds no cross-key state.
- **Registration.** Not modelled as steps. An unregister needs no entry, deletion, cleanup or restore for the key, so an unregistered key is idle, and an idle key is a legal stutter of every safety statement. Re-registering the same container with its existing blobs and a fresh cluster state (generation unknown) is NOT covered: `system_initial` has an empty store. Recorded as OPEN-13.

## Rejected alternatives
1. **Rewrite `system` as a map, `system_step` as a lift** (DESIGN.md section 13 as written): costs the ~30 theories that case on `system_step` (D123), for a frame that the product gives for free.
2. **One shared blob store keyed by (key, blob name) inside a joint state**: forces every rule to read and write through a projection (a rewrite of `System_Views`), and the per-repository invariants are then proved again.
3. **A joint master change only** (no independent step): needs a new rule over all keys; the independent product is a safe over-approximation and the joint step is derived (`joint_step_rtranclp`).
4. **A generic locale with `sublocale` per instance**: no gain over plain definitions; the instances differ only in `initial` and `step`.

## What was built
- `Repositories_Service.thy`: `project_repo`; generic `repositories_initial`, `repositories_step`, `repositories_reachable`; `repositories_step_frame`; the lifting lemma `repositories_reachable_local`; `repositories_joint_step`, `joint_step_rtranclp`, `joint_reachable_independent`; `physical_blob`, `repositories_step_physical_other`; `container_paths_disjoint`, `physical_address_injective`.
- `Repositories_Headline.thy`: `repositories_isolation`, `repositories_guarantee_holds`, `repositories_*` for each headline theorem (never_corrupted, written_before_referenced, complete_blobs_stay, created_snapshot_restorable, index_blobs_write_once, delete_is_all_or_nothing, no_lost_updates, generation_monotonic, scheduling_exclusion, the four cleanup theorems), `repositories_zombie_*` (five) and `repositories_remote_*` (two), `repositories_joint_never_corrupted`.
- Docs: `doc/contracts/multi-repository.md` (MR-G1..3, MR-R1..2), status, fault-plan, invariants, digest, README (A5, A7, headline prose), CONVENTIONS, TRACEABILITY, D144, steps/README.

## Notes
- The theorems are easy by design (a generic lifting; the single-repository proofs are reused). The physical layout predicate is a hypothesis, not used inside a proof other than `physical_address_injective`.
- A zombie or remote product has one tenure or reader per repository (an over-approximation of a cluster-wide tenure).
- Open: OPEN-13 (re-registration with existing blobs). No `JAVA_ISSUES.md` change.
- Build: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .` finished `Finished Snapshots (0:01:10 elapsed time ...)`.
