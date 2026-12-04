# Several repositories and projects (MR)

Status: modelled (`Repositories_Service`, `Repositories_Headline`), except the lifecycle of a registration (see Not covered). Per-row status: [status.md](status.md).

## Java

Entries (`SnapshotsInProgress`), deletions, cleanups and repository metadata are keyed by `ProjectRepo(projectId, name)`; each repository has its own `BlobStoreRepository` and blob container. The master, the cluster state and the data nodes are shared. `RepositoriesService.ensureRepositoryNotInUse` refuses to unregister or update a repository while its key has an entry, a deletion, a cleanup or a restore.

## Model

A world is a function from `project_repo` (project id, repository name) to the state of that repository's own system (generic in the local transition system: `system_step`, `zombie_step`, `world_step` of the remote reader). A world step moves one key; the master change and the departure of a node are steps of each key, and `repositories_joint_step` (finitely many keys at once) is a sequence of single steps (a theorem about that definition; that the cluster's own master change has that shape is an argument).

## Guarantees

- **MR-G1 (isolation).** A step of one repository changes only that repository's system, hence only its own blob container: `repositories_step_frame`, `repositories_isolation` (this is BC-G1 for the product).
- **MR-G2 (per-repository invariants).** Every repository of every reachable world satisfies `system_guarantee`, and every headline, zombie and remote reader theorem: `repositories_reachable_local`, `repositories_guarantee_holds`, `repositories_*`.
- **MR-G3 (joint behaviour).** Every state reachable when repositories move together (each key stays or takes a local step) is reachable in the independent product: `joint_reachable_independent`. Proved for `repositories_joint_step` and for `system_step` only; the cluster-wide master tenure as a restriction of one tenure per key is argued.

## Rely conditions

- **MR-R1 (disjoint layout, A7).** The container paths of two distinct keys are disjoint, neither a prefix of the other (`container_paths_disjoint`; `physical_address_injective`). Assumed as a hypothesis; no theorem depends on it (the safety theorems hold per key), it says the per-key containers are faithful to one object store. A violation is the two-writer case of A4 (M15). BC-R1 (no outside writer) is read per container.
- **MR-R2 (A4 per repository).** One writing cluster per repository. A project scope adds nothing (A5: the same name in two projects is two keys).

## Not covered

- Registration, unregistration and re-registration. Unregistering needs no entry, deletion, cleanup or restore of the key, so an unregistered key is idle, a stutter. Re-registering a container with its existing blobs and a fresh cluster state (unknown generation) has no model (`system_initial` has an empty store): OPEN-13, with MT-G5.
- Shared scheduling (concurrency limits, queueing on the master and the data nodes): no proof uses a fairness or capacity fact, so it affects safety nowhere.
- A repository read by another registration of its container is the remote reader, per key.
- The unregister guard (`RepositoriesService.ensureRepositoryNotInUse`) waits for entries, deletions, cleanups and restores, not for the late writes of a zombie master, a departed data node or a failed write (A17, A19, A22); these can land in the next registration of the same location. A key has one life in the model.

## Existing model

`Repositories_Service` (`project_repo`, the product, `repositories_step_frame`, `repositories_reachable_local`, `joint_step_rtranclp`, `joint_reachable_independent`, `container_paths_disjoint`, `physical_address_injective`), `Repositories_Headline` (one `repositories_*` theorem per headline, zombie and remote theorem).

## Open questions

- OPEN-13: re-registration of a container with existing blobs, and late writes of a former life across a registration (still open after M16.1; the joint restart of every key is a theorem, `repositories_restart_reachable`).
- Whether M15's overlapping layout needs one shared store state instead of a function of the key.
