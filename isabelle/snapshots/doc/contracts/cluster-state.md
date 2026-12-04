# Cluster state (CS)

Status: partly modelled (tasks, sessions, ambiguity and the full-cluster restart; no views). Shared object. Per-row status: [status.md](status.md).

## Java

Cluster-state update tasks run on the master service (`submitUnbatchedTask`, `execute(currentState)`),
`RepositoryMetadata` inside `RepositoriesMetadata`, and the per-repository entries of
`SnapshotsInProgress`, `SnapshotDeletionsInProgress`, `RepositoryCleanupInProgress` and
`RestoreInProgress`. Master sessions and membership events (`ClusterChangedEvent#masterChanged`,
`#localNodeIsNewMaster`).

## Owns

A single linearizable register holding, per repository: `RepositoryMetadata` (`generation`,
`pending_generation`, repository UUID), and the four in-progress collections. Each collection is *written*
by exactly one subsystem (see the table) but lives here.

| Field | Written by |
| --- | --- |
| `generation`, `pending_generation` | RP |
| `SnapshotsInProgress`, `SnapshotDeletionsInProgress`, `RepositoryCleanupInProgress` | SIP, with the shard results and completions that other subsystems send |
| `RestoreInProgress` | RS (start and finish), read by SIP |

## Events in

- **`task(update)`**: a master submits an atomic read-compute-write of the register. Each task is one
  step. It applies only if its own precondition holds on the current state, else it fails and leaves
  the state unchanged.
- **`publish(state)`**: every node's view is some past state of the single sequence (A2). A data node acts
  on its latest received state.

## Events out

- **`task_result`**: applied, failed, or **ambiguous**. An ambiguous result (`FailedToCommitClusterStateException`,
  `NotMasterException`) means the update may still take effect, and **always accompanies a master change**:
  the submitting master's session ends, a new election follows, and a retry runs in a later session.
- **`master_changed`, `new_master_elected`**: observed by every node and by the winner
  (`localNodeIsNewMaster`).
- **`full_cluster_restart`** (modelled, M16.1, see CS-G5): the cluster comes back with its persistent state only.

**Alphabet** (`Boundary_Events.thy`). Out: `task_result` (`Task_applied` | `Task_failed` | `Task_ambiguous`), shared
by SIP, RP and MT. `Task_failed` and `Task_ambiguous` are in the type and are not taken in the happy path;
`Task_ambiguous` always accompanies a master change. The task bodies and `publish` are not boundary events and have
no type here.

## Guarantees

- **CS-G1 (atomic, linearizable).** Tasks apply one at a time in a single global order. A task's
  precondition is evaluated against the state it modifies.
- **CS-G2 (superseded master).** A task submitted by a master that has been superseded fails and has no
  effect. This is how a zombie master's late cluster-state steps are rejected.
- **CS-G3 (ambiguity implies master change).** The response of a task is never "applied" when it was not.
  If it is "failed" but the task later takes effect, a master change occurs, and the old session ends.
- **CS-G4 (views are past states).** A node's view is some earlier state of the sequence, and views only
  advance.
- **CS-G5 (full-cluster restart, proved at the system layer, M16.1: `system_restart`).** After a full-cluster restart the cluster state keeps
  `RepositoryMetadata` (`generation`, `pending_generation`, the repository UUID) but **loses the ephemeral
  in-progress work queues**: `SnapshotsInProgress`, `SnapshotDeletionsInProgress`,
  `RepositoryCleanupInProgress` and `RestoreInProgress`. This can only happen when a new master is elected,
  so it is a special case of a master change (MT). **It is deliberately not modelled until a much later
  milestone**: it is suspected to expose genuine Java bugs (JAVA-7), and we want the rest of the model in place
  first. When it is built, the queues are replaced by empty ones in that one step, and everything they
  recorded (shard snapshot statuses, deletions, expected generations, in-use markers) is gone while the blobs they were
  working on remain.

## Rely conditions

None beyond the coordination layer. Cluster coordination is out of scope: A2 states what the model takes
from it.

## Independence

Tasks on different repositories (and different projects) commute, because each only reads and writes its own
repository's entry.

## Faults and zombies

A zombie master can submit tasks, which fail (CS-G2). A zombie data node acts on a stale view (CS-G4) and sends
messages (see SIP) that the master may accept or reject. In the model the data node reads the state directly; the stale view of a
departed node is covered by two facts: the master's status is already terminal, so its report is rejected (SIP-G6, D114), and its
late blob writes are fresh-named orphans (A19). The node's departure is `abandon_shard_snapshot` (D116).

## Existing model

`Cluster_State.thy`: `repository_metadata`, the tasks `set_pending_generation_task`, `set_safe_generation_task`,
`mark_repo_corrupted_task`, `create_snapshot_task`, `report_shard_success_task`, `complete_snapshot_task` as functions that
report whether they applied. CS-G1 is how the rules use them (one task, one step). Views are not modelled (sessions and ambiguity are, M7): the data node reads the state directly (M9-C: CS-G4's writes are assumption A19, its reports are dropped by the terminal status; the view itself is still open). The model's cluster state is a record of
`RepositoryMetadata`, the entries, the deletions, the cleanup and the restores (the four collections the restart loses).

## Open questions

- CS-G5: what a restart leaves behind in each state: modelled (status.md 'M16.1').
- Whether `RepositoryMetadata` and the in-progress collections are updated in the same task in every
  case (the final step of the root protocol also applies the finalize state filter and re-bases the
  expected generation of other operations, see RP-G4).

## M7.4: CS-G2 and CS-G3 for a deposed master

CS-G2 (a task submitted by a superseded master fails and has no effect) is `System_Zombies.cluster_state_frozen`: a step taken while the master is deposed changes no entry, no deletion, no write slot, no register generation and no published status (`deposed_step_cluster_state_frozen`). CS-G3 (an ambiguous task implies a master change) and the new master's own tasks beside an older session's entry are M11: A16 lets a new master take office only on an empty cluster state (`takeover_free`). Java: `applyClusterState` fails only the local listeners; `handleFinalizationFailure` leaves the entry for the next master.

M7.4 (D105): no change to the cluster-state tasks; the adoption task keeps the unresolved set when the candidate is the safe generation.

## M7.5: CS-G3 as a modelled property (D106)

An ambiguous task (applied on the cluster state, reported failed to its submitter) is a step of the system that submits the task, followed by `master_deposed` and then only the zombie's steps. Java (`SnapshotsService.handleFinalizationFailure`, `SnapshotsService.java:2651`): a `NotMasterException` or `FailedToCommitClusterStateException` fails the completion listeners, calls `failAllListenersOnMasterFailOver` and `endRepositoryDataWriteTask`, and does NOT remove the entry ('the next master will try ending this snapshot again'); the same for the delete's and for `UpdateNodeIdsForRemovalTask` (`SnapshotsService.java:1397`, 'the new master will retry'). The submitter's local state after such a report differs from the success path only by NOT doing the post-commit work (the stale-blob cleanup, the response), which can only leak. The model lets the component continue with the success path and lets it stop anywhere (no liveness): an over-approximation that contains the failure. So `root_publish_finalize`, `root_publish_delete`, `delete_report` and `shard_result` followed by `master_deposed` ARE the ambiguous outcomes; no new rule. What is new is the world after the step: the cluster state advanced and the submitter's local state is the old session's. A16 (`takeover_free`) keeps the new master out while an entry, deletion or cleanup exists; the finalize that applied removed its entry, so a takeover is possible beside the old finalizer's cleanup tail, whose removals check the protected set of their own state (`zombie_removal_removes_only_unprotected`).
