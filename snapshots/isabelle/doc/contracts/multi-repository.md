# Several repositories and projects (MR)

Status: built (`Repositories_Service`, `Repositories_Headline`). Per-row status: [status.md](status.md).

## Java

Entries (`SnapshotsInProgress`), deletions, cleanups and repository metadata are keyed by `ProjectRepo(projectId, name)`; each repository has its own `BlobStoreRepository` and blob container. The master, the cluster state and the data nodes are shared. `RepositoriesService.ensureRepositoryNotInUse` refuses to unregister or update a repository while its key has an entry, a deletion, a cleanup or a restore.

## Model

A world is a function from `project_repo` (project id, repository name) to the state of that repository's own system (generic in the local transition system: `system_step`, `zombie_step`, `world_step` of the remote reader). A world step moves one key; the master change and the departure of a node are steps of each key, and `repositories_joint_step` (finitely many keys at once) is shown to be a sequence of single steps.

## Guarantees

- **MR-G1 (isolation).** A step of one repository changes only that repository's system, hence only its own blob container: `repositories_step_frame`, `repositories_isolation` (this is BC-G1 for the product).
- **MR-G2 (per-repository invariants).** Every repository of every reachable world satisfies `system_guarantee`, and every headline, zombie and remote reader theorem: `repositories_reachable_local`, `repositories_guarantee_holds`, `repositories_*`.
- **MR-G3 (joint behaviour).** Every state reachable when repositories move together is reachable in the independent product: `joint_reachable_independent`.

## Rely conditions

- **MR-R1 (disjoint layout, A7).** The container paths of two distinct keys are disjoint, neither a prefix of the other (`container_paths_disjoint`; `physical_address_injective`). Discharged by hypothesis; a violation is the two-writer case of A4 (M15). BC-R1 (no outside writer) is read per container.
- **MR-R2 (A4 per repository).** One writing cluster per repository. A project scope adds nothing (A5: the same name in two projects is two keys).

## Not covered

- Registration, unregistration and re-registration. Unregistering needs no entry, deletion, cleanup or restore of the key, so an unregistered key is idle, a stutter. Re-registering a container with its existing blobs and a fresh cluster state (unknown generation) has no model (`system_initial` has an empty store): OPEN-13, with MT-G5 (M16).
- Shared scheduling (concurrency limits, queueing on the master and the data nodes): no proof uses a fairness or capacity fact, so it affects safety nowhere.
- A repository read by another registration of its container is the remote reader, per key.
