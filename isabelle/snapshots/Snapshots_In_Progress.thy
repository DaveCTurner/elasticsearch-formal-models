theory Snapshots_In_Progress
  imports Contract_Events Boundary_Events Shard_Snapshot_Status
begin

section \<open>The snapshots-in-progress machine\<close>

text \<open>
  The scheduling layer of one repository: the master's state machine over the entries of
  @{text SnapshotsInProgress}, @{text SnapshotDeletionsInProgress} and
  @{text RepositoryCleanupInProgress}, the restores in progress, and the one slot that serialises
  writes of a root generation (@{text repositoriesRunningRepositoryDataWriteTasks}). There is no
  blob in it. This machine is its own contract at this layer, so there is no separate contract
  machine and no refinement proof.

  Java methods and line ranges are in @{text "TRACEABILITY.md"}. A shard may fail, be missing or be
  abandoned by a node that leaves, a delete that covers a snapshot in progress aborts it, and there
  is one master.

  \<^descr>[Shared state.] There is none. Everything the machine reads or writes is its own: the
  entries, the delete and cleanup entries, the in-use markers of restores, the write slot, the safe
  generation and the shard generations of the repository data as seen by the master. The type of
  the shared state is @{type unit} and the rely on it is trivial. The other subsystems (shard
  snapshotter, finalizer, delete, restore, cleanup) are not actors with state of their own as far
  as this machine can tell: each of them only chooses which event reaches the master next. Their
  well-behaviour (SIP-R1 to SIP-R3) is therefore a condition on the events that may arrive in a
  state, @{text sip_rely_input}, and is a hypothesis of each rule that consumes an event.

  \<^descr>[Local steps and environment steps.] Every step is a local step. Steps that consume an event
  of another subsystem are the steps that the environment triggers (their enabling condition
  includes @{text sip_rely_input}). Steps that emit a request (@{text Send_finalize_request},
  @{text Send_delete_request}) and the step that frees the write slot are the master's own. The
  @{text INIT} marker that the data node reacts to is not a labelled event: one cluster-state task
  may publish many markers at once, and the published state is the marker, so a shard whose status
  is @{text Shard_init} has its marker out.
\<close>

subsection \<open>Entries\<close>

text \<open>The key of a shard of a repository, @{text RepositoryShardId}: an index and a shard number.\<close>

type_synonym shard_key = "index_id \<times> shard_id"

text \<open>
  A snapshot entry (@{text SnapshotsInProgress.Entry}), one per snapshot in start order in a
  list. @{text shards} has a status for each shard of the snapshot and none for any other key.
  @{text repository_state_id} is the root generation the entry expects. The state of the entry
  (@{text STARTED}, then @{text SUCCESS}) is derived: the entry is @{text completed} when every
  shard is terminal. @{text aborted} is the entry state @{text ABORTED}: a delete request named the
  snapshot while it was in progress (@{text abort_entry}). @{text clone_source} is
  @{text SnapshotsInProgress.Entry.source}: the entry of a clone names the snapshot it copies, and a
  snapshot that is the source of an entry cannot be deleted (SIP-G7). The shards of a clone are the
  shards of the source's indices; a shard status is the same as for a snapshot (the clone runs on the
  master, which plays the data node).
\<close>

record snapshot_entry =
  snapshot :: snapshot_id
  shards :: "shard_key \<Rightarrow> Shard_Snapshot_Status.shard_snapshot_status option"
  repository_state_id :: generation
  aborted :: bool
  clone_source :: "snapshot_id option"

text \<open>
  The shard generations that an entry holds as @{text SUCCESS}: the generations that the
  finalization of the snapshot builds its shard generations from
  (@{text "SnapshotsServiceUtils.buildGenerations"}).
\<close>

definition entry_shard_results :: "snapshot_entry \<Rightarrow> shard_results"
  where "entry_shard_results entry key =
    (case shards entry key of Some (Shard_success reported) \<Rightarrow> Some reported | _ \<Rightarrow> None)"

text \<open>
  A shard snapshot is complete when its status is terminal (@{text ShardState.completed}): a success,
  a failure or a missing shard.
\<close>

definition terminal_status :: "Shard_Snapshot_Status.shard_snapshot_status \<Rightarrow> bool"
  where "terminal_status status =
    (case status of
       Shard_success _ \<Rightarrow> True
     | Shard_failed \<Rightarrow> True
     | Shard_missing \<Rightarrow> True
     | _ \<Rightarrow> False)"

text \<open>
  The entry is @{text completed} when every shard is terminal (@{text SnapshotsInProgress.completed}).
  An entry with a failed or a missing shard is finalized all the same: the snapshot is then partial.
\<close>

definition completed :: "snapshot_entry \<Rightarrow> bool"
  where "completed entry \<longleftrightarrow>
    (\<forall>key status. shards entry key = Some status \<longrightarrow> terminal_status status)"

lemma completed_terminal: "completed entry \<Longrightarrow> shards entry key = Some status \<Longrightarrow> terminal_status status"
  unfolding completed_def by blast

lemma completed_not_init: "completed entry \<Longrightarrow> shards entry key \<noteq> Some (Shard_init generation)"
  using completed_terminal by (fastforce simp: terminal_status_def)

lemma completed_not_queued: "completed entry \<Longrightarrow> shards entry key \<noteq> Some Shard_queued"
  using completed_terminal by (fastforce simp: terminal_status_def)

text \<open>The entry has a shard that is active, which in the happy path means @{text Shard_init}.\<close>

definition has_init :: "snapshot_entry \<Rightarrow> bool"
  where "has_init entry \<longleftrightarrow> (\<exists>key generation. shards entry key = Some (Shard_init generation))"

lemma has_init_missing:
  "has_init (entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_missing)\<rparr>)
   \<Longrightarrow> shards entry key = Some Shard_queued \<Longrightarrow> has_init entry"
  by (auto simp: has_init_def split: if_splits)

text \<open>
  @{text "SnapshotsServiceUtils.isWritingToRepository"}: the entry is finalizing on the master
  (completed) or has an active shard.
\<close>

definition writing_to_repository :: "snapshot_entry \<Rightarrow> bool"
  where "writing_to_repository entry \<longleftrightarrow> completed entry \<or> has_init entry"

subsection \<open>Deletions\<close>

text \<open>
  @{text SnapshotDeletionsInProgress.State} has two states. The contract's @{text META_DATA} does
  not exist at the pinned commit.
\<close>

datatype deletion_state = Delete_waiting | Delete_started

record deletion_entry =
  deletion_snapshots :: "snapshot_id set"
  deletion_state :: deletion_state
  deletion_repository_state_id :: generation

text \<open>@{text SnapshotDeletionsInProgress.hasExecutingDeletion}.\<close>

definition executing_deletion :: "deletion_entry list \<Rightarrow> bool"
  where "executing_deletion deletion_list \<longleftrightarrow> (\<exists>deletion \<in> set deletion_list. deletion_state deletion = Delete_started)"

subsection \<open>The write slot\<close>

text \<open>
  The master runs at most one write of a root generation at a time: a finalization or a delete
  (@{text repositoriesRunningRepositoryDataWriteTasks}, @{text "SnapshotsService.java:2766-2815"}).
  The slot is free (@{text Write_idle}), held by a finalization of a snapshot or by a delete, each
  with the root generation it expects, or held between two writes (@{text Write_choosing}), when a
  write has been committed and the task is about to pick the next one
  (@{text runNextRepositoryDataWriteTask}).
\<close>

datatype write_task =
    Write_idle
  | Write_finalizing snapshot_id generation
  | Write_deleting generation
  | Write_choosing

subsection \<open>The state\<close>

text \<open>
  @{text entries} are the snapshot entries in start order, @{text deletions} the delete entries in
  the order of the Java list, @{text cleanup} the repository cleanup entry (present with the
  generation it expects, there is at most one), and @{text restores} the in-use markers of the
  restores in progress, with one element per restore (several restores of one snapshot are
  possible). @{text safe_generation} is the repository's safe root generation, as the committing
  steps report it. @{text repository_shard_generations} gives for each shard the generation that
  the repository data of the safe generation records, a blob-free view: the shard generation that
  a snapshot starts from when no earlier snapshot of the shard has a result. It is updated by the
  steps that commit a root generation.
\<close>

record sip_state =
  entries :: "snapshot_entry list"
  deletions :: "deletion_entry list"
  cleanup :: "generation option"
  restores :: "snapshot_id list"
  write_task :: write_task
  safe_generation :: generation
  repository_shard_generations :: "shard_key \<Rightarrow> shard_generation"

definition initial_sip_state :: sip_state
  where "initial_sip_state =
    \<lparr>
      entries                      = [],
      deletions                    = [],
      cleanup                      = None,
      restores                     = [],
      write_task                   = Write_idle,
      safe_generation              = empty_repo_gen,
      repository_shard_generations = (\<lambda>_. New_shard_generation)
    \<rparr>"

subsection \<open>Events\<close>

text \<open>
  The alphabet. Events in come from the other subsystems and use the types of
  @{text Boundary_Events}: the shard results (@{type shard_snapshot_result}), the finalization
  response, the restore markers. The requests that start things have no boundary type, and
  the cleanup result carries the data the master reads from the new repository data. Events out
  are the requests to the finalizer and the delete.

  \<^item> @{text Create_snapshot}: the snapshot, the snapshot it clones (none for a snapshot) and its shards. In the Java the shards come from the
    index metadata and the routing table, and their generations from the repository data of the safe
    generation. The model takes the shards as the request's parameter and the generations from
    @{text repository_shard_generations}.
  \<^item> @{text Delete_snapshots}: the ids of the snapshots to delete, as the Java resolves them from
    the repository data and the request's names.
  \<^item> @{text Receive_delete_published}: the commit of the delete's new root generation, with the new
    shard generations of the repository data (which the Java has in the @{text RepositoryData} that
    the delete's response carries). @{text Receive_delete_done}: the delete's report, a later task.
    @{text Receive_delete_failed}: the delete failed before it committed. A failed finalize arrives as
    @{text Receive_finalize_response} with @{const Finalize_failed}.
  \<^item> @{text Receive_root_resolved}: the cluster-state task that makes the root generation found by the
    resolution of an indeterminate write the safe generation, while a write holds the slot.
  \<^item> @{text Cleanup_done}: the root generation after the cleanup, equal to the expected one when
    the cleanup had nothing to write.
\<close>

datatype sip_event =
    Create_snapshot snapshot_id "snapshot_id option" "shard_key set"
  | Delete_snapshots "snapshot_id set"
  | Cleanup_repository
  | Cleanup_done generation
  | Receive_restore_marker restore_marker
  | Receive_shard_result shard_snapshot_result
  | Receive_finalize_response finalize_response
  | Receive_delete_published generation "shard_key \<Rightarrow> shard_generation"
  | Receive_delete_done generation
  | Receive_delete_failed
  | Receive_root_resolved generation
  | Send_finalize_request finalize_request
  | Send_delete_request delete_request

subsection \<open>Shard chains\<close>

text \<open>
  The statuses of one shard across the entries, in start order. Queueing and the hand-over of
  generations are rules about this list.
\<close>

text \<open>
  What a status contributes to a chain. A missing shard has no place in the chain: it holds no
  generation and nothing waits on it. A failed shard is a completed shard snapshot that left the
  generation as it was.
\<close>

primrec chain_status ::
  "Shard_Snapshot_Status.shard_snapshot_status \<Rightarrow> Shard_Snapshot_Status.shard_snapshot_status option"
  where
    "chain_status Shard_queued = Some Shard_queued"
  | "chain_status (Shard_init generation) = Some (Shard_init generation)"
  | "chain_status (Shard_success generation) = Some (Shard_success generation)"
  | "chain_status Shard_failed = Some Shard_failed"
  | "chain_status Shard_missing = None"

primrec chain :: "shard_key \<Rightarrow> snapshot_entry list \<Rightarrow> Shard_Snapshot_Status.shard_snapshot_status list"
  where
    "chain key [] = []"
  | "chain key (entry # rest) =
      (case shards entry key of
         None \<Rightarrow> chain key rest
       | Some status \<Rightarrow> (case chain_status status of None \<Rightarrow> chain key rest | Some link \<Rightarrow> link # chain key rest))"

text \<open>
  The generation that a shard snapshot started now builds on: the generation of the latest
  @{text Shard_success} in the list, else the given base (@{text InFlightShardSnapshotStates.generationForShard}).
\<close>

primrec latest_generation :: "shard_generation \<Rightarrow> Shard_Snapshot_Status.shard_snapshot_status list \<Rightarrow> shard_generation"
  where
    "latest_generation base [] = base"
  | "latest_generation base (status # rest) =
      latest_generation (case status of Shard_success generation \<Rightarrow> generation | _ \<Rightarrow> base) rest"

definition inflight_generation ::
  "(shard_key \<Rightarrow> shard_generation) \<Rightarrow> snapshot_entry list \<Rightarrow> shard_key \<Rightarrow> shard_generation"
  where "inflight_generation base entry_list key = latest_generation (base key) (chain key entry_list)"

subsection \<open>Starting shard work\<close>

text \<open>
  The status of a shard of a snapshot created now (@{text "SnapshotsServiceUtils.shards"},
  @{text "SnapshotsServiceUtils.java:999-1060"}): queued if a delete is executing or an entry has
  the shard active, else started from the generation in flight.
\<close>

definition initial_shard_status :: "sip_state \<Rightarrow> shard_key \<Rightarrow> Shard_Snapshot_Status.shard_snapshot_status"
  where "initial_shard_status state key =
    (if executing_deletion (deletions state)
        \<or> (\<exists>entry \<in> set (entries state). \<exists>generation. shards entry key = Some (Shard_init generation))
     then Shard_queued
     else Shard_init (inflight_generation (repository_shard_generations state) (entries state) key))"

text \<open>
  The hand-over of a shard whose snapshot just reported (@{text tryStartNextTaskAfterSnapshotUpdated},
  @{text "SnapshotsService.java:1842-1900"}): the first of the entries after it whose status for the
  shard is queued is started from the reported generation, and no later one is.
\<close>

primrec hand_over_shard :: "shard_key \<Rightarrow> shard_generation \<Rightarrow> snapshot_entry list \<Rightarrow> snapshot_entry list"
  where
    "hand_over_shard key generation [] = []"
  | "hand_over_shard key generation (entry # rest) =
      (if shards entry key = Some Shard_queued
       then entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_init generation)\<rparr> # rest
       else entry # hand_over_shard key generation rest)"

text \<open>
  The queued shards started when an executing delete is removed
  (@{text RemoveSnapshotDeletionAndContinueTask.updatedSnapshotsInProgress},
  @{text "SnapshotsService.java:1202-1318"}): walking the entries in order, the first queued entry of
  each shard is started, with the generation @{text start_generation} gives, and the keys already
  started are not started again (@{text markShardReassigned}).
\<close>

primrec start_queued_shards ::
  "(shard_key \<Rightarrow> shard_generation) \<Rightarrow> shard_key set \<Rightarrow> snapshot_entry list \<Rightarrow> snapshot_entry list"
  where
    "start_queued_shards start_generation started [] = []"
  | "start_queued_shards start_generation started (entry # rest) =
      (let newly_started = {key. shards entry key = Some Shard_queued \<and> key \<notin> started}
       in entry\<lparr>shards := \<lambda>key. if key \<in> newly_started then Some (Shard_init (start_generation key))
                                else shards entry key\<rparr>
          # start_queued_shards start_generation (started \<union> newly_started) rest)"

subsection \<open>Committing a root generation\<close>

text \<open>
  The effect of removing a finalized snapshot on the entries before it
  (@{text "SnapshotsServiceUtils.stateWithoutSnapshot"}, @{text "SnapshotsServiceUtils.java:695-810"}):
  the generation of an earlier success of a shard the finished snapshot also covers becomes the
  finished snapshot's, since its shard generation blob includes the earlier shard snapshot. The
  entries after it are untouched.
\<close>

definition rewrite_generations :: "snapshot_entry \<Rightarrow> snapshot_entry \<Rightarrow> snapshot_entry"
  where "rewrite_generations finished entry =
    entry\<lparr>shards := \<lambda>key.
      (case (shards finished key, shards entry key) of
        (Some (Shard_success new_generation), Some (Shard_success _)) \<Rightarrow> Some (Shard_success new_generation)
      | _ \<Rightarrow> shards entry key)\<rparr>"

text \<open>
  @{text "SnapshotsServiceUtils.startReadyDeletions"} (@{text "SnapshotsServiceUtils.java:635-690"}):
  the first delete entry, if it is waiting and no entry is writing to the repository, starts.
\<close>

definition start_ready_deletions :: "snapshot_entry list \<Rightarrow> deletion_entry list \<Rightarrow> deletion_entry list"
  where "start_ready_deletions entry_list deletion_list =
    (case deletion_list of
      deletion # rest \<Rightarrow>
        if deletion_state deletion = Delete_waiting
           \<and> (\<forall>entry \<in> set entry_list. \<not> writing_to_repository entry)
        then deletion\<lparr>deletion_state := Delete_started\<rparr> # rest
        else deletion_list
    | [] \<Rightarrow> [])"

text \<open>
  @{text "BlobStoreRepository.updateRepositoryGenerationsIfNecessary"} (@{text "BlobStoreRepository.java:3388-3425"}):
  at each commit the entries, snapshot and delete, that expect the old safe generation expect the
  new one.
\<close>

definition rebase_entries :: "generation \<Rightarrow> generation \<Rightarrow> snapshot_entry list \<Rightarrow> snapshot_entry list"
  where "rebase_entries old_generation new_generation =
    map (\<lambda>entry. if repository_state_id entry = old_generation
                  then entry\<lparr>repository_state_id := new_generation\<rparr> else entry)"

definition rebase_deletions :: "generation \<Rightarrow> generation \<Rightarrow> deletion_entry list \<Rightarrow> deletion_entry list"
  where "rebase_deletions old_generation new_generation =
    map (\<lambda>deletion. if deletion_repository_state_id deletion = old_generation
                     then deletion\<lparr>deletion_repository_state_id := new_generation\<rparr> else deletion)"

text \<open>
  The commit of a finalization, one cluster-state task (@{text "BlobStoreRepository.java:3221-3283"},
  step 3 of @{text writeIndexGen}): the snapshot entry is removed with the rewriting of earlier
  entries, a ready delete is started, the root generation is the new one, the shard generations of
  the repository are those of the finalized snapshot and the entries are re-based. The write slot
  stays held until the next task is picked.
\<close>

definition finalize_snapshot_state ::
  "sip_state \<Rightarrow> snapshot_entry list \<Rightarrow> snapshot_entry \<Rightarrow> snapshot_entry list \<Rightarrow> generation \<Rightarrow> sip_state"
  where "finalize_snapshot_state state before finished after new_generation =
    (let remaining = map (rewrite_generations finished) before @ after;
         old_generation = safe_generation state
     in state\<lparr>
       entries                      := rebase_entries old_generation new_generation remaining,
       deletions                    := rebase_deletions
                                           old_generation
                                           new_generation
                                           (start_ready_deletions remaining (deletions state)),
       repository_shard_generations := (\<lambda>key. case shards finished key of
           Some (Shard_success generation) \<Rightarrow> generation
         | _ \<Rightarrow> repository_shard_generations state key),
       safe_generation              := new_generation,
       write_task                   := Write_choosing
     \<rparr>)"

text \<open>
  @{text SnapshotDeletionsInProgress.deletionsWithoutSnapshots}: the deleted ids are removed from
  the remaining delete entries. An entry left with no ids stays.
\<close>

definition deletions_without_snapshots :: "snapshot_id set \<Rightarrow> deletion_entry list \<Rightarrow> deletion_entry list"
  where "deletions_without_snapshots deleted =
    map (\<lambda>deletion. deletion\<lparr>deletion_snapshots := deletion_snapshots deletion - deleted\<rparr>)"

text \<open>
  The commit of a delete's new root generation, the master's cluster-state task of
  @{text "BlobStoreRepository.java:3221-3262"} (the state filter of a delete is the identity): the
  entries and the delete entries that expect the old safe generation expect the new one, the
  repository's shard generations are those of the new repository data and the safe generation is the
  new one. The delete entry stays: it is removed in a later task (@{text finish_delete_state}).
  The write slot stays held by the delete, now at the new generation.
\<close>

definition publish_delete_state ::
  "sip_state \<Rightarrow> generation \<Rightarrow> (shard_key \<Rightarrow> shard_generation) \<Rightarrow> sip_state"
  where "publish_delete_state state new_generation new_shard_generations =
    (let old_generation = safe_generation state
     in state\<lparr>
       entries                      := rebase_entries old_generation new_generation (entries state),
       deletions                    := rebase_deletions
                                           old_generation
                                           new_generation
                                           (deletions state),
       repository_shard_generations := new_shard_generations,
       safe_generation              := new_generation,
       write_task                   := Write_deleting new_generation
     \<rparr>)"

text \<open>
  The end of an executing delete, the master's later task that removes the delete entry
  (@{text RemoveSnapshotDeletionAndContinueTask}, @{text "SnapshotsService.java:1115-1330"}), run
  after the delete's response. It removes the delete entry and its ids from the other deletes,
  starts the first queued entry of each shard from the shard generation of the repository (the
  new repository data, set by the commit) and starts a ready delete. At most one delete is
  executing, so none remains when the shards are started (the Java starts none if one did). The
  write slot stays held until the next task is picked.
\<close>

definition finish_delete_state ::
  "sip_state \<Rightarrow> deletion_entry list \<Rightarrow> deletion_entry \<Rightarrow> deletion_entry list \<Rightarrow> sip_state"
  where "finish_delete_state state before deleted after =
    (let remaining = deletions_without_snapshots (deletion_snapshots deleted) (before @ after);
         started = start_queued_shards
                       (inflight_generation (repository_shard_generations state) (entries state))
                       {}
                       (entries state)
     in state\<lparr>
       entries    := started,
       deletions  := start_ready_deletions started remaining,
       write_task := Write_choosing
     \<rparr>)"

text \<open>
  The end of a delete that failed before its commit, the same later task without the removal of the
  deleted ids from the other deletes (@{text RemoveSnapshotDeletionAndContinueTask} with the
  identity @{text filterDeletions}, @{text "SnapshotsService.java:1040-1050"}): the snapshots are still
  in the repository. The queued shards start from the shard generations of the repository, which a
  failed delete did not change.
\<close>

definition fail_delete_state ::
  "sip_state \<Rightarrow> deletion_entry list \<Rightarrow> deletion_entry list \<Rightarrow> sip_state"
  where "fail_delete_state state before after =
    (let remaining = before @ after;
         started = start_queued_shards
                       (inflight_generation (repository_shard_generations state) (entries state))
                       {}
                       (entries state)
     in state\<lparr>
       entries    := started,
       deletions  := start_ready_deletions started remaining,
       write_task := Write_choosing
     \<rparr>)"

subsection \<open>The environment: SIP-R1 to SIP-R3\<close>

text \<open>
  The events that may arrive in a state. This is the rely: every event the environment sends is
  truthful and well-formed.

  \<^item> SIP-R1: a shard result arrives only for a shard of a snapshot whose entry has the shard
    started, a shard whose marker the data node holds. The shard generation it carries is chosen by
    the data node and is not constrained here.
  \<^item> SIP-R2: a finalization response arrives only for the finalization in the write slot, and
    reports a generation above the safe generation (the write claimed the safe generation, and the
    resolution of an earlier indeterminate write may have raised it since the master recorded the
    write). A delete response arrives only for a delete in the slot and reports a generation not
    below the safe generation (a delete with nothing to write leaves it); its report that it is done
    names the safe generation. A cleanup response arrives only while a cleanup is in progress. A restore finishes only if
    a restore is in progress.
  \<^item> SIP-R3: tasks are atomic and there is one master, so no event is lost or repeated, and
    there is nothing to state: every step is one task.

  A failure report is taken for a shard that is started.
\<close>

primrec sip_rely_input :: "sip_state \<Rightarrow> sip_event \<Rightarrow> bool"
  where
    "sip_rely_input state (Create_snapshot _ _ _) = True"
  | "sip_rely_input state (Delete_snapshots _) = True"
  | "sip_rely_input state Cleanup_repository = True"
  | "sip_rely_input state (Cleanup_done generation) =
      (\<exists>expected. cleanup state = Some expected \<and> expected \<le> generation)"
  | "sip_rely_input state (Receive_restore_marker marker) =
      (case marker of Restore_in_use _ \<Rightarrow> True | Restore_finish snapshot_id \<Rightarrow> snapshot_id \<in> set (restores state))"
  | "sip_rely_input state (Receive_shard_result result) =
      (case result of Shard_snapshot_result snapshot_id index shard outcome \<Rightarrow>
        (case outcome of
          Shard_snapshot_success _ \<Rightarrow>
            (\<exists>entry \<in> set (entries state). snapshot entry = snapshot_id
                                           \<and> (\<exists>previous. shards entry (index, shard) = Some (Shard_init previous)))
        | Shard_snapshot_failure \<Rightarrow>
            (\<exists>entry \<in> set (entries state). snapshot entry = snapshot_id
                                           \<and> (\<exists>previous. shards entry (index, shard) = Some (Shard_init previous)))))"
  | "sip_rely_input state (Receive_finalize_response response) =
      (case response of
        Finalize_done snapshot_id generation \<Rightarrow>
          (\<exists>expected. write_task state = Write_finalizing snapshot_id expected
                      \<and> safe_generation state < generation)
      | Finalize_failed _ \<Rightarrow> False)"
  | "sip_rely_input state (Receive_delete_published generation _) =
      (\<exists>expected. write_task state = Write_deleting expected \<and> safe_generation state \<le> generation)"
  | "sip_rely_input state (Receive_delete_done generation) =
      (write_task state = Write_deleting generation \<and> generation = safe_generation state)"
  | "sip_rely_input state Receive_delete_failed = False"
  | "sip_rely_input state (Receive_root_resolved generation) =
      (((\<exists>snapshot_id expected. write_task state = Write_finalizing snapshot_id expected)
        \<or> (\<exists>expected. write_task state = Write_deleting expected))
       \<and> safe_generation state \<le> generation)"
  | "sip_rely_input state (Send_finalize_request _) = False"
  | "sip_rely_input state (Send_delete_request _) = False"

subsection \<open>The rules\<close>

text \<open>
  The abort of a snapshot by a delete request (@{text "SnapshotsInProgress.Entry.abort"}, called by
  @{text "SnapshotDeletionStartBatcher.abortRunningSnapshots"}). An entry that is not completed and not
  aborted yet is aborted: its entry state becomes @{text ABORTED} (@{const aborted}), its active
  shards stay @{const Shard_init} (the Java's @{text ABORTED} status: the data node stops the shard
  snapshot and reports its failure, or reports the success of one that finished first, and the master
  applies either report as for an @{text INIT} shard), and its queued shards become terminal with no
  generation and no place in a chain. The Java marks them @{text FAILED} with a null generation; the
  model uses @{const Shard_missing}, which has the same two properties and is skipped by the chain.
\<close>

definition abort_status ::
  "Shard_Snapshot_Status.shard_snapshot_status \<Rightarrow> Shard_Snapshot_Status.shard_snapshot_status"
  where "abort_status status = (if status = Shard_queued then Shard_missing else status)"

definition abort_entry :: "snapshot_entry \<Rightarrow> snapshot_entry"
  where "abort_entry entry =
    (if completed entry \<or> aborted entry then entry
     else entry\<lparr>aborted := True, shards := \<lambda>key. map_option abort_status (shards entry key)\<rparr>)"

text \<open>
  An entry whose shards are all queued has done no work and is removed from the cluster state without
  finalization (@{text "Entry.abort"} returns @{text null}).
\<close>

definition abort_removes :: "snapshot_entry \<Rightarrow> bool"
  where "abort_removes entry \<longleftrightarrow>
    \<not> completed entry
    \<and> \<not> aborted entry
    \<and> (\<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued)"

definition abort_entries :: "snapshot_id set \<Rightarrow> snapshot_entry list \<Rightarrow> snapshot_entry list"
  where "abort_entries targets entry_list =
    concat (map (\<lambda>entry. if snapshot entry \<in> targets
                          then (if abort_removes entry then [] else [abort_entry entry])
                          else [entry]) entry_list)"

text \<open>
  The targets that still need a delete entry: those whose entry was removed outright need none
  (@{text snapshotIdsRequiringCleanup}).
\<close>

definition cleanup_targets :: "snapshot_id set \<Rightarrow> snapshot_entry list \<Rightarrow> snapshot_id set"
  where "cleanup_targets targets entry_list =
    targets - {snapshot_id. \<exists>entry \<in> set entry_list. snapshot entry = snapshot_id
                                                     \<and> abort_removes entry}"

lemma abort_entry_shards:
  assumes "shards (abort_entry entry) key = Some status"
  shows "shards entry key = Some status
         \<or> (status = Shard_missing \<and> shards entry key = Some Shard_queued)"
  using assms by (auto simp: abort_entry_def abort_status_def split: if_splits)

lemma abort_entry_has_init: "has_init (abort_entry entry) \<Longrightarrow> has_init entry"
  by (auto simp: has_init_def dest!: abort_entry_shards)

lemma abort_entry_snapshot [simp]: "snapshot (abort_entry entry) = snapshot entry"
  by (simp add: abort_entry_def)

lemma abort_entry_repository_state_id [simp]:
  "repository_state_id (abort_entry entry) = repository_state_id entry"
  by (simp add: abort_entry_def)

lemma abort_entries_member:
  assumes "entry \<in> set (abort_entries targets entry_list)"
  shows "\<exists>original \<in> set entry_list. entry = original \<or> entry = abort_entry original"
  using assms by (auto simp: abort_entries_def split: if_splits)

lemma abort_entries_has_init:
  "\<forall>entry \<in> set entry_list. \<not> has_init entry \<Longrightarrow> \<forall>entry \<in> set (abort_entries targets entry_list). \<not> has_init entry"
  by (auto dest!: abort_entries_member abort_entry_has_init)

lemma abort_entries_completed:
  assumes "completed entry" and "entry \<in> set entry_list"
  shows "entry \<in> set (abort_entries targets entry_list)"
  using assms by (auto simp: abort_entries_def abort_removes_def abort_entry_def)

lemma abort_entries_keep_init:
  assumes "entry \<in> set entry_list" and "has_init entry"
  shows "\<exists>kept \<in> set (abort_entries targets entry_list). has_init kept"
proof -
  from assms(2) obtain key generation where init: "shards entry key = Some (Shard_init generation)"
    by (auto simp: has_init_def)
  have "\<not> abort_removes entry" unfolding abort_removes_def using init by blast
  with assms(1) have "abort_entry entry \<in> set (abort_entries targets entry_list)
                      \<or> entry \<in> set (abort_entries targets entry_list)"
    by (induct entry_list) (auto simp: abort_entries_def)
  moreover have "has_init (abort_entry entry)"
  proof -
    have "shards (abort_entry entry) key = Some (Shard_init generation)" by (simp add: abort_entry_def abort_status_def init)
    then show ?thesis unfolding has_init_def by blast
  qed
  ultimately show ?thesis using assms(2) by blast
qed

lemma abort_entries_init:
  assumes "entry \<in> set entry_list" and "shards entry key = Some (Shard_init generation)"
  shows "\<exists>kept \<in> set (abort_entries targets entry_list).
           snapshot kept = snapshot entry \<and> shards kept key = Some (Shard_init generation)"
  using assms
proof (induction entry_list)
  case Nil
  then show ?case by simp
next
  case (Cons head rest)
  have unfold: "abort_entries targets (head # rest) =
        (if snapshot head \<in> targets then (if abort_removes head then [] else [abort_entry head]) else [head])
        @ abort_entries targets rest"
    by (simp add: abort_entries_def)
  from Cons.prems(1) have "entry = head \<or> entry \<in> set rest" by simp
  then show ?case
  proof
    assume "entry = head"
    with Cons.prems(2) have init: "shards head key = Some (Shard_init generation)" by simp
    have "\<not> abort_removes head" unfolding abort_removes_def using init by blast
    moreover have "shards (abort_entry head) key = Some (Shard_init generation)"
      by (simp add: abort_entry_def abort_status_def init)
    ultimately show ?thesis using unfold \<open>entry = head\<close> init by (auto split: if_splits)
  next
    assume "entry \<in> set rest"
    from Cons.IH[OF this Cons.prems(2)] show ?thesis using unfold by auto
  qed
qed

lemma abort_entries_snapshots:
  "snapshot ` set (abort_entries targets entry_list) \<subseteq> snapshot ` set entry_list"
  by (auto simp: abort_entries_def split: if_splits)

lemma abort_entries_distinct:
  "distinct (map snapshot entry_list) \<Longrightarrow> distinct (map snapshot (abort_entries targets entry_list))"
proof (induction entry_list)
  case Nil
  then show ?case by (simp add: abort_entries_def)
next
  case (Cons entry rest)
  have "abort_entries targets (entry # rest) =
        (if snapshot entry \<in> targets then (if abort_removes entry then [] else [abort_entry entry]) else [entry])
        @ abort_entries targets rest"
    by (simp add: abort_entries_def)
  moreover have "snapshot entry \<notin> snapshot ` set (abort_entries targets rest)"
    using Cons.prems abort_entries_snapshots[of targets rest] by auto
  ultimately show ?case using Cons by (auto simp: image_iff)
qed

lemma abort_entries_queued:
  assumes "\<forall>entry \<in> set entry_list. \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
  shows "\<forall>entry \<in> set (abort_entries targets entry_list). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
  using assms
proof (induction entry_list)
  case Nil
  then show ?case by (simp add: abort_entries_def)
next
  case (Cons head rest)
  have head: "\<forall>key status. shards head key = Some status \<longrightarrow> status = Shard_queued" using Cons.prems by simp
  have same: "\<not> abort_removes head \<Longrightarrow> abort_entry head = head"
  proof -
    assume "\<not> abort_removes head"
    with head have "completed head \<or> aborted head" by (auto simp: abort_removes_def)
    then show ?thesis by (auto simp: abort_entry_def)
  qed
  have "abort_entries targets (head # rest) =
        (if snapshot head \<in> targets then (if abort_removes head then [] else [abort_entry head]) else [head])
        @ abort_entries targets rest"
    by (simp add: abort_entries_def)
  then show ?case using Cons head same by (auto split: if_splits)
qed

lemma chain_append: "chain key (xs @ ys) = chain key xs @ chain key ys"
  by (induction xs) (auto split: option.splits)

inductive drops_queued ::
  "Shard_Snapshot_Status.shard_snapshot_status list \<Rightarrow> Shard_Snapshot_Status.shard_snapshot_status list \<Rightarrow> bool"
  where
    drops_nil: "drops_queued [] []"
  | drops_keep: "drops_queued xs ys \<Longrightarrow> drops_queued (x # xs) (x # ys)"
  | drops_drop: "drops_queued xs ys \<Longrightarrow> drops_queued (Shard_queued # xs) ys"

lemma drops_queued_refl: "drops_queued xs xs"
  by (induction xs) (auto intro: drops_queued.intros)

lemma drops_queued_append: "drops_queued xs ys \<Longrightarrow> drops_queued xs' ys' \<Longrightarrow> drops_queued (xs @ xs') (ys @ ys')"
  by (induction rule: drops_queued.induct) (auto intro: drops_queued.intros)

lemma abort_entries_chain:
  "drops_queued (chain key entry_list) (chain key (abort_entries targets entry_list))"
proof (induction entry_list)
  case Nil
  then show ?case by (simp add: abort_entries_def drops_nil)
next
  case (Cons head rest)
  have unfold: "abort_entries targets (head # rest) =
        (if snapshot head \<in> targets then (if abort_removes head then [] else [abort_entry head]) else [head])
        @ abort_entries targets rest"
    by (simp add: abort_entries_def)
  have step: "drops_queued (chain key [head]) (chain key (if snapshot head \<in> targets
         then (if abort_removes head then [] else [abort_entry head]) else [head]))"
  proof (cases "snapshot head \<in> targets")
    case False
    then show ?thesis by (simp add: drops_queued_refl)
  next
    case True
    show ?thesis
    proof (cases "abort_removes head")
      case True
      then have all_queued: "\<forall>status. shards head key = Some status \<longrightarrow> status = Shard_queued"
        by (cases key) (auto simp: abort_removes_def)
      show ?thesis
      proof (cases "shards head key")
        case None
        with True \<open>snapshot head \<in> targets\<close> show ?thesis by (simp add: drops_nil)
      next
        case (Some status)
        with all_queued have "status = Shard_queued" by blast
        with Some True \<open>snapshot head \<in> targets\<close> show ?thesis
          by (simp add: drops_queued.intros)
      qed
    next
      case False
      with \<open>snapshot head \<in> targets\<close> show ?thesis
        by (cases "shards head key")
           (auto simp: abort_entry_def abort_status_def drops_queued_refl intro: drops_queued.intros split: if_splits option.splits)
    qed
  qed
  have lhs: "chain key (head # rest) = chain key [head] @ chain key rest"
    by (metis chain_append append_Cons append_Nil)
  have rhs: "chain key (abort_entries targets (head # rest)) =
      chain key (if snapshot head \<in> targets then (if abort_removes head then [] else [abort_entry head]) else [head])
      @ chain key (abort_entries targets rest)"
    by (metis unfold chain_append)
  from drops_queued_append[OF step Cons.IH] lhs rhs
  show ?case by simp
qed

text \<open>
  A request to delete is allowed (@{text "SnapshotDeletionStartBatcher.Executor.execute"},
  @{text "SnapshotDeletionStartBatcher.java:516-600"}) when it targets something, no repository
  cleanup is in progress (@{text ensureNoCleanupInProgress}), and no target has a restore in
  progress (@{text checkConcurrentClonesAndRestores}, SIP-G7), and no target is the source of an entry (a clone). A target that is in progress is aborted by the same task (@{const abort_entries}).
\<close>

definition delete_request_allowed :: "sip_state \<Rightarrow> snapshot_id set \<Rightarrow> bool"
  where "delete_request_allowed state targets \<longleftrightarrow>
    targets \<noteq> {}
    \<and> cleanup state = None
    \<and> (\<forall>snapshot_id \<in> targets. snapshot_id \<notin> set (restores state))
    \<and> (\<forall>entry \<in> set (entries state). \<forall>source_id \<in> targets. clone_source entry \<noteq> Some source_id)"

text \<open>
  An executing delete already covers the request: its entry is @{const Delete_started} and holds
  every target. The Java resolves the request against the started delete before it touches the
  cluster state (@{text "SnapshotDeletionStartBatcher.resolveItemAndAddSnapshotIds"},
  @{text "SnapshotDeletionStartBatcher.java:384-395"}), so the request is a no-op: it adds no entry
  and does not join a waiting one, whatever the other entries are. A request that only some of the
  started delete holds is not covered, and joins the waiting entry or makes one with all its
  targets, repeating those the started delete holds.
\<close>

definition delete_covered :: "sip_state \<Rightarrow> snapshot_id set \<Rightarrow> bool"
  where "delete_covered state targets \<longleftrightarrow>
    (\<exists>deletion \<in> set (deletions state).
       deletion_state deletion = Delete_started \<and> targets \<subseteq> deletion_snapshots deletion)"

text \<open>
  Each rule is one master-service task, or one step of the write slot, and names the Java method
  it models. The label is the event of the alphabet the step consumes or emits.
\<close>

inductive sip_step :: "sip_state \<Rightarrow> sip_event option \<Rightarrow> sip_state \<Rightarrow> bool"
  where
    create_snapshot:
      "\<lbrakk> sip_rely_input state (Create_snapshot snapshot_id source keys);
         cleanup state = None;
         \<forall>entry \<in> set (entries state). snapshot_name_of (snapshot entry) \<noteq> snapshot_name_of snapshot_id;
         \<forall>source_id. source = Some source_id
           \<longrightarrow> (\<forall>deletion \<in> set (deletions state). source_id \<notin> deletion_snapshots deletion) \<rbrakk> \<Longrightarrow>
       sip_step
           state
           (Some (Create_snapshot snapshot_id source keys))
           (state\<lparr>entries := entries state @
               [\<lparr>
                 snapshot            = snapshot_id,
                 shards              = (\<lambda>key. if key \<in> keys then Some (initial_shard_status state key) else None),
                 repository_state_id = safe_generation state,
                 aborted             = False,
                 clone_source        = source
               \<rparr>]\<rparr>)"
  | update_shard_snapshot_status:
      "\<lbrakk> sip_rely_input state (Receive_shard_result
           (Shard_snapshot_result snapshot_id index shard (Shard_snapshot_success generation)));
         entries state = before @ entry # after;
         snapshot entry = snapshot_id; \<forall>earlier \<in> set before. snapshot earlier \<noteq> snapshot_id;
         shards entry (index, shard) = Some (Shard_init previous) \<rbrakk> \<Longrightarrow>
       sip_step
           state
           (Some (Receive_shard_result (Shard_snapshot_result
                                            snapshot_id
                                            index
                                            shard
                                            (Shard_snapshot_success generation))))
           (state\<lparr>entries := before
               @ entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_success generation)\<rparr>
                 # hand_over_shard (index, shard) generation after\<rparr>)"
  | update_shard_snapshot_failed:
      "\<lbrakk> sip_rely_input state (Receive_shard_result
           (Shard_snapshot_result snapshot_id index shard Shard_snapshot_failure));
         entries state = before @ entry # after;
         snapshot entry = snapshot_id; \<forall>earlier \<in> set before. snapshot earlier \<noteq> snapshot_id;
         shards entry (index, shard) = Some (Shard_init previous) \<rbrakk> \<Longrightarrow>
       sip_step
           state
           (Some (Receive_shard_result (Shard_snapshot_result
                                            snapshot_id
                                            index
                                            shard
                                            Shard_snapshot_failure)))
           (state\<lparr>entries := before
               @ entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_failed)\<rparr>
                 # hand_over_shard (index, shard) previous after\<rparr>)"
  | mark_shard_missing:
      "\<lbrakk> entries state = before @ entry # after; shards entry (index, shard) = Some Shard_queued;
         \<not> executing_deletion (deletions state) \<rbrakk> \<Longrightarrow>
       sip_step
           state
           None
           (state\<lparr>entries := before
               @ entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_missing)\<rparr> # after\<rparr>)"
  | delete_snapshots_add_to_waiting:
      "\<lbrakk> sip_rely_input state (Delete_snapshots targets); delete_request_allowed state targets;
         \<not> delete_covered state targets;
         cleanup_targets targets (entries state) \<noteq> {};
         deletions state = before @ deletion # after; deletion_state deletion = Delete_waiting;
         \<forall>earlier \<in> set before. deletion_state earlier \<noteq> Delete_waiting \<rbrakk> \<Longrightarrow>
       sip_step
           state
           (Some (Delete_snapshots targets))
           (state\<lparr>
             entries   := abort_entries targets (entries state),
             deletions := before
          @ deletion\<lparr>deletion_snapshots := deletion_snapshots deletion
                                              \<union> cleanup_targets targets (entries state)\<rparr> # after
           \<rparr>)"
  | delete_snapshots_new_entry:
      "\<lbrakk> sip_rely_input state (Delete_snapshots targets); delete_request_allowed state targets;
         \<not> delete_covered state targets;
         cleanup_targets targets (entries state) \<noteq> {};
         \<forall>deletion \<in> set (deletions state). deletion_state deletion \<noteq> Delete_waiting \<rbrakk> \<Longrightarrow>
       sip_step
           state
           (Some (Delete_snapshots targets))
           (state\<lparr>
             entries   := abort_entries targets (entries state),
             deletions := deletions state @
          [\<lparr>
            deletion_snapshots           = cleanup_targets targets (entries state),
            deletion_state               = (if (\<forall>entry \<in> set (abort_entries targets (entries state)). \<not> writing_to_repository entry)
                                               \<and> \<not> executing_deletion (deletions state)
                                            then Delete_started else Delete_waiting),
            deletion_repository_state_id = safe_generation state
          \<rparr>]
           \<rparr>)"
  | delete_snapshots_aborted_only:
      "\<lbrakk> sip_rely_input state (Delete_snapshots targets); delete_request_allowed state targets;
         \<not> delete_covered state targets;
         cleanup_targets targets (entries state) = {} \<rbrakk> \<Longrightarrow>
       sip_step
           state
           (Some (Delete_snapshots targets))
           (state\<lparr>entries := abort_entries targets (entries state)\<rparr>)"
  | delete_snapshots_covered:
      "\<lbrakk> sip_rely_input state (Delete_snapshots targets); targets \<noteq> {}; delete_covered state targets \<rbrakk> \<Longrightarrow>
       sip_step state (Some (Delete_snapshots targets)) state"
  | begin_delete_snapshots:
      "\<lbrakk> write_task state \<in> {Write_idle, Write_choosing};
         deletion \<in> set (deletions state); deletion_state deletion = Delete_started \<rbrakk> \<Longrightarrow>
       sip_step
           state
           (Some (Send_delete_request (Delete_start (deletion_snapshots deletion) (safe_generation state))))
           (state\<lparr>write_task := Write_deleting (safe_generation state)\<rparr>)"
  | begin_finalize_snapshot:
      "\<lbrakk> write_task state \<in> {Write_idle, Write_choosing}; \<not> executing_deletion (deletions state);
         entries state = before @ entry # after; completed entry;
         \<forall>earlier \<in> set before. \<not> completed earlier \<rbrakk> \<Longrightarrow>
       sip_step
           state
           (Some (Send_finalize_request (Finalize_start
                                             (snapshot entry)
                                             (safe_generation state)
                                             (entry_shard_results entry))))
           (state\<lparr>write_task := Write_finalizing (snapshot entry) (safe_generation state)\<rparr>)"
  | end_repository_data_write_task:
      "\<lbrakk> write_task state = Write_choosing; \<not> executing_deletion (deletions state);
         \<forall>entry \<in> set (entries state). \<not> completed entry \<rbrakk> \<Longrightarrow>
       sip_step state None (state\<lparr>write_task := Write_idle\<rparr>)"
  | finalize_snapshot_done:
      "\<lbrakk> sip_rely_input state (Receive_finalize_response (Finalize_done snapshot_id generation));
         entries state = before @ entry # after;
         snapshot entry = snapshot_id; \<forall>earlier \<in> set before. snapshot earlier \<noteq> snapshot_id;
         completed entry \<rbrakk> \<Longrightarrow>
       sip_step
           state
           (Some (Receive_finalize_response (Finalize_done snapshot_id generation)))
           (finalize_snapshot_state state before entry after generation)"
  | publish_delete_snapshots:
      "\<lbrakk> sip_rely_input state (Receive_delete_published generation new_shard_generations);
         executing_deletion (deletions state) \<rbrakk> \<Longrightarrow>
       sip_step
           state
           (Some (Receive_delete_published generation new_shard_generations))
           (publish_delete_state state generation new_shard_generations)"
  | finish_delete_snapshots:
      "\<lbrakk> sip_rely_input state (Receive_delete_done generation);
         deletions state = before @ deletion # after; deletion_state deletion = Delete_started;
         \<forall>earlier \<in> set before. deletion_state earlier \<noteq> Delete_started \<rbrakk> \<Longrightarrow>
       sip_step
           state
           (Some (Receive_delete_done generation))
           (finish_delete_state state before deletion after)"
  | finalize_snapshot_failed:
      "\<lbrakk> write_task state = Write_finalizing snapshot_id expected;
         entries state = before @ entry # after;
         snapshot entry = snapshot_id; \<forall>earlier \<in> set before. snapshot earlier \<noteq> snapshot_id;
         completed entry \<rbrakk> \<Longrightarrow>
       sip_step
           state
           (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
           (finalize_snapshot_state state before entry after (safe_generation state))"
  | finish_delete_failed:
      "\<lbrakk> write_task state = Write_deleting expected;
         deletions state = before @ deletion # after; deletion_state deletion = Delete_started;
         \<forall>earlier \<in> set before. deletion_state earlier \<noteq> Delete_started \<rbrakk> \<Longrightarrow>
       sip_step state (Some Receive_delete_failed) (fail_delete_state state before after)"
  | resolve_safe_generation:
      "sip_rely_input state (Receive_root_resolved generation) \<Longrightarrow>
       sip_step
           state
           (Some (Receive_root_resolved generation))
           (state\<lparr>
             entries         := rebase_entries (safe_generation state) generation (entries state),
             deletions       := rebase_deletions
                                    (safe_generation state)
                                    generation
                                    (deletions state),
             safe_generation := generation
           \<rparr>)"
  | start_repository_cleanup:
      "\<lbrakk> sip_rely_input state Cleanup_repository; cleanup state = None; deletions state = [];
         entries state = [] \<rbrakk> \<Longrightarrow>
       sip_step state (Some Cleanup_repository) (state\<lparr>cleanup := Some (safe_generation state)\<rparr>)"
  | finish_repository_cleanup:
      "\<lbrakk> sip_rely_input state (Cleanup_done generation); cleanup state = Some expected \<rbrakk> \<Longrightarrow>
       sip_step
           state
           (Some (Cleanup_done generation))
           (state\<lparr>cleanup := None, safe_generation := generation\<rparr>)"
  | start_restore:
      "\<lbrakk> sip_rely_input state (Receive_restore_marker (Restore_in_use snapshot_id));
         \<forall>deletion \<in> set (deletions state). snapshot_id \<notin> deletion_snapshots deletion \<rbrakk> \<Longrightarrow>
       sip_step
           state
           (Some (Receive_restore_marker (Restore_in_use snapshot_id)))
           (state\<lparr>restores := snapshot_id # restores state\<rparr>)"
  | finish_restore:
      "sip_rely_input state (Receive_restore_marker (Restore_finish snapshot_id)) \<Longrightarrow>
       sip_step
           state
           (Some (Receive_restore_marker (Restore_finish snapshot_id)))
           (state\<lparr>restores := remove1 snapshot_id (restores state)\<rparr>)"

text \<open>
  What each rule models.

  \<^item> @{text create_snapshot}: the create task of @{text "SnapshotsService.SnapshotTaskExecutor.createSnapshot"}
    (@{text "SnapshotsService.java:2119-2318"}). It fails if a snapshot of the name is running or a
    repository cleanup is in progress. The new entry is appended, each shard queued or started as
    @{text initial_shard_status} says. The checks that need the blobs (the name in the repository
    data, the concurrency limit, the index metadata) only restrict.
  \<^item> @{text update_shard_snapshot_status}: the shard update task
    (@{text "SnapshotShardsUpdateContext"}, @{text "SnapshotsService.java:1496-1900"}). The reported
    shard becomes a success, and the first later entry that has the shard queued is started in the
    same task.
  \<^item> @{text update_shard_snapshot_failed}: the same task for a failure report: the shard becomes
    failed, and the first later entry that has the shard queued
    is started from that generation (@{text tryStartNextTaskAfterSnapshotUpdated}).
  \<^item> @{text mark_shard_missing}: the shard of an entry that is still queued becomes missing because its index
    is gone (the model does it only while no delete executes: the marking is delayed, not lost) (@{text processWaitingShardsAndRemovedNodes}: the index routing of a queued shard is absent after a
    delete). It was never active, so no later entry is handed anything: a later entry's queued shard waited on
    the active shard, not on this one. A shard that is missing at creation (@{text initShardSnapshotStatus}, the
    primary is unassigned) and a started shard whose node left are failed shards, see
    @{text update_shard_snapshot_failed} and the node's departure in @{text Shard_Snapshotter_Contract}.
  \<^item> @{text delete_snapshots_add_to_waiting}, @{text delete_snapshots_new_entry} and
    @{text delete_snapshots_covered}: the delete task of
    @{text "SnapshotDeletionStartBatcher.Executor.execute"}. A request that an executing delete
    already covers changes nothing. Otherwise a new delete joins the first waiting delete, or is a
    new entry, started if no entry is writing to the repository and no delete is executing,
    waiting otherwise.
  \<^item> @{text begin_delete_snapshots} and @{text begin_finalize_snapshot}: the choice of the next write
    in @{text runNextRepositoryDataWriteTask} (@{text "SnapshotsService.java:2783-2815"}), from a free
    slot (@{text ensureRepositoryDataWriteTaskRunning}) or one just released. An executing delete
    comes before a completed entry, and the first completed entry is the one finalized. The slot
    carries the generation the write expects, which is the safe generation.
  \<^item> @{text end_repository_data_write_task}: the same method frees the slot when there is nothing to
    run (@{text endRepositoryDataWriteTask}).
  \<^item> @{text finalize_snapshot_done}: the commit task of the finalization (SIP-G10: the snapshot
    entry is removed here, and nothing waits for the cleanup tail that follows, which SIP has no
    state for).
  \<^item> @{text publish_delete_snapshots} and @{text finish_delete_snapshots}: the two tasks of a delete's end, see
    @{text publish_delete_state} and @{text finish_delete_state}.
  \<^item> @{text delete_snapshots_add_to_waiting}, @{text delete_snapshots_new_entry} and
    @{text delete_snapshots_aborted_only}: the delete request task of
    @{text "SnapshotDeletionStartBatcher.Executor.execute"}. It aborts the target entries that are in
    progress (@{const abort_entries}) in the same cluster-state update that adds the targets that
    still need cleanup to a delete entry (@{const cleanup_targets}); when every target was removed
    outright there is no delete entry to add. An aborted entry whose shards are all terminal is
    @{const completed} and is finalized by the usual write-slot rules. The Java also removes a
    snapshot whose finalization failed from the delete entries
    (@{text "removeFailedSnapshotFromClusterState"}); the model leaves the ids in, so a delete that
    names a snapshot that never reached the repository data is not startable (its guard needs the
    targets in the data).
  \<^item> @{text finalize_snapshot_failed} and @{text finish_delete_failed}: the failure of the write that holds
    the slot, before its commit (@{text removeFailedSnapshotFromClusterState},
    @{text "SnapshotsService.java:2683-2740"}, and the removal after a failed delete). The failed
    finalization is the commit of a finalization at the safe generation: the entry is removed, the shard
    generations of its successful shards go to the entries behind it and to the repository's copy, because
    the Java hands over the updated shard generations even on failure (they may be in a root blob that
    landed), and the safe generation stays.
  \<^item> @{text start_repository_cleanup} and @{text finish_repository_cleanup}: the two tasks of
    @{text "TransportCleanupRepositoryAction.cleanupRepo"} (@{text "TransportCleanupRepositoryAction.java:156-300"}).
    It fails unless there is no cleanup, no delete and no snapshot entry, whatever their states, and
    it does not look at the write slot.
  \<^item> @{text start_restore} and @{text finish_restore}: the restore task and its end in
    @{text "RestoreService.java"} (@{text "ensureSnapshotNotDeleted"}, line 2712). The restore fails if
    any delete entry, waiting or executing, has the snapshot.
\<close>

subsection \<open>The machine in the framework\<close>

definition sip_initial :: "sip_state \<Rightarrow> unit \<Rightarrow> bool"
  where "sip_initial state shared \<longleftrightarrow> state = initial_sip_state"

definition sip_labelled_step :: "sip_state \<Rightarrow> unit \<Rightarrow> sip_event option \<Rightarrow> sip_state \<Rightarrow> unit \<Rightarrow> bool"
  where "sip_labelled_step state shared event state' shared' \<longleftrightarrow> sip_step state event state'"

text \<open>The rely on the (empty) shared state: the environment changes nothing the machine can see.\<close>

definition sip_rely :: "sip_state \<Rightarrow> unit \<Rightarrow> unit \<Rightarrow> bool"
  where "sip_rely state shared shared' \<longleftrightarrow> True"

interpretation sip: labelled_rely_guarantee sip_initial sip_labelled_step sip_rely .

end
