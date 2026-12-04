theory System_Steps
  imports System_Views Finalizer_Faults Delete_Snapshots_Faults Root_Protocol_Faults Snapshots_In_Progress_Held
begin

section \<open>The steps of the system\<close>

text \<open>
  A system step is one component's step lifted through its view, or a joint event: an event that
  two components take together, each with its own side. The step names the set of components that
  move. Every other component is in the environment of the step: its local state does not change,
  and what its view of the shared part does is what its rely is a statement about.

  A lifted step takes the component's local state and its view of the shared part to the
  component's after-state, and the system's shared part after the step is the injection of the
  after-state. Where two components take a step together, their sides agree on the shared part
  because at most one side writes it: the shard snapshotter's report writes the markers, the root
  protocol's commit writes the register, and the other side of each joint event leaves the shared
  part as it was. A joint event is generalised to any number of participants by naming them in the
  set. The framework's @{const joint_event_step} has two sides and fixes the shared part
  once. Here each side is a labelled step of the component, with the event of the pair.

  The joint events, with their participants:

  \<^item> @{text shard_result}: the data node's report (SH) and the master's update of the entry (SIP).
    The master also records the result for the finalizer to read.
  \<^item> @{text finalize_request}: the master starts the finalize (SIP, FN).
  \<^item> @{text root_request_finalize}, @{text root_request_delete}: the finalizer or the delete hands
    the data to the root protocol (FN or DC, RP).
  \<^item> @{text root_publish_finalize}, @{text root_publish_delete}: the commit of the new root
    generation in the register (RP), the caller's receipt of it (FN or DC) and the master's task that
    sets its safe generation (SIP): the finalize's task also removes the snapshot entry, the delete's
    task re-bases the entries and keeps the delete entry. One joint step each, as one cluster-state task
    in the Java.
  \<^item> @{text delete_request}, @{text delete_report}: the master's request to the delete and the delete's
    response, after which the master removes the delete entry.
  \<^item> @{text finalize_list}, @{text delete_list}: the list of blobs to remove, from the finalizer or
    the delete to the removal tails (FN or DC, RT).
  \<^item> @{text restore_marker}: the in-use marker of a restore, set and cleared (RS, SIP).

  The shared part is written by one component at a time, so one step changes at most one shared
  object, apart from the joint events above, where the other side changes none.

  Abstractions and what is not a step of any component.
  \<^item> The commit of a root generation and the master's update of its safe generation are not an
    abstraction: they are one joint step, as the one cluster-state task of @{text "BlobStoreRepository.java:3221-3262"},
    so the register's generation is the master's safe generation in every state. A delete's response
    and the master's removal of its entry (@{text RemoveSnapshotDeletionAndContinueTask}) are a later
    step (@{text delete_report}).
  \<^item> The master publishes an @{text INIT} marker in a step of its own (@{text publish_snapshot_statuses}),
    after the step that started the shard. In the Java the marker is the status of the entry, so
    the data node sees it as soon as the cluster state reaches it. The model lets the data node
    see it later, which is the asynchrony of cluster-state application.
  \<^item> The repository cleanup (@{text TransportCleanupRepositoryAction}) is not a component of the
    model. Its list of stale blobs and containers is fixed by the rule @{text repository_cleanup_list}
    and removed by the removal tails; its identity rewrite of the root is not a step. Its end
    (@{const Cleanup_done}) is a step of the master only when it reports the generation that it
    expected (the root was not rewritten).
  \<^item> The requests that start things (a create, a delete request, a cleanup, a restore) come from
    outside the model. The create, the delete request and the cleanup request are steps of the
    master alone. A restore's request and the master's reads are steps of restore alone (read
    records, no marker); the marker task is a step of restore with the master's marker.
\<close>

subsection \<open>The initial state and the guarantee\<close>

text \<open>
  Initially every component is initial. The components' initial states constrain disjoint parts of
  the system, and agree on the shared part (an empty store, no marker, unused UUIDs, the initial
  register). The shard results are empty.
\<close>

definition system_initial :: "system \<Rightarrow> bool"
  where "system_initial sys \<longleftrightarrow>
    sip_initial (system_sip sys) ()
    \<and> shard_initial (system_shard sys) (shard_view (system_common sys))
    \<and> root_initial (system_root sys) (root_view (system_common sys))
    \<and> finalizer_initial (system_finalize sys) (finalize_view (system_common sys))
    \<and> delete_initial (system_delete sys) (delete_view (system_common sys))
    \<and> system_removal.removal_initial (system_removal sys) (removal_shared_of sys)
    \<and> restore_initial (system_restore sys) (restore_view (system_common sys))
    \<and> system_created sys = {}
    \<and> system_minted_indices sys = {}
    \<and> system_orphans sys = {}
    \<and> system_handed sys = {}
    \<and> system_unresolved sys = {}"

text \<open>
  The guarantee of the system is the conjunction of the guarantees of the components, each on its
  own state and its own view. The closure theorem says that every step preserves it, given the
  obligations.
\<close>

definition system_guarantee :: "system \<Rightarrow> bool"
  where "system_guarantee sys \<longleftrightarrow>
    sip_guarantee (system_sip sys) ()
    \<and> shard_guarantee (system_shard sys) (shard_view (system_common sys))
    \<and> root_guarantee (system_root sys) (root_view (system_common sys))
    \<and> finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))
    \<and> delete_guarantee (system_delete sys) (delete_view (system_common sys))
    \<and> system_removal.removal_guarantee (system_removal sys) (removal_shared_of sys)
    \<and> restore_guarantee (system_restore sys) (restore_view (system_common sys))
    \<and> root_fault_clauses (system_root sys) (root_view (system_common sys))"

subsection \<open>Events of the master that no other component takes\<close>

text \<open>
  The events of the master's machine that come from outside the model, and so are steps of the
  master alone: its own internal step, a create, a delete request, the start of a repository
  cleanup and, with the reservation above, its end. Every other event of the machine is the
  other side of a joint event.
\<close>

definition sip_local_event :: "sip_state \<Rightarrow> sip_event option \<Rightarrow> bool"
  where "sip_local_event state event \<longleftrightarrow>
    (case event of
       None \<Rightarrow> True
     | Some (Create_snapshot _ _ _) \<Rightarrow> True
     | Some (Delete_snapshots _) \<Rightarrow> True
     | Some Cleanup_repository \<Rightarrow> True
     | Some (Cleanup_done reported) \<Rightarrow> reported = safe_generation state
     | Some _ \<Rightarrow> False)"

text \<open>A local event of the master is not the report of a failed finalize or of a failed delete.\<close>

lemma sip_local_event_no_failure:
  assumes "sip_local_event state event"
  shows "(\<forall>snapshot_id. event \<noteq> Some (Receive_finalize_response (Finalize_failed snapshot_id)))
         \<and> event \<noteq> Some Receive_delete_failed"
  using assms by (auto simp: sip_local_event_def)

text \<open>
  The snapshot id that an event of the master introduces: the id of a create. A3 for snapshot ids
  (JAVA-8, @{text system_created}): the create task generates the snapshot UUID afresh each time it
  executes, so the id of a create is not one that any create has used, and the rule
  @{text sip_alone} requires the id of a create to be outside @{text system_created}. A retried
  create gets a new id. The fix is a change to the Java; at the pinned commit the id comes from the
  request, so a retry reuses it.

  The index ids of a create are resolved as the Java does (@{text RepositoryData.resolveNewIndices},
  @{text "RepositoryData.java:584-598"}): an index name that is in the safe data keeps the id of
  that data, a name that an entry in flight has takes that entry's id, and any other name gets a
  fresh id. The model has index ids, not names, so the rule @{text sip_alone} requires each index id
  of a create to be an id of the safe data, an id of an entry, or an id outside
  @{text system_minted_indices} (A3 for index ids), and adds the ids of the create to that ghost.
  A11 (JAVA-10, delete-side fix): the create may therefore reuse the id of an index that a running
  delete is about to drop, and the delete's commit preserves every index id of the entries at that
  moment (@{text Delete_published}). The commit of a root generation is one cluster-state task, and
  a create that resolved its ids against the data before it is resubmitted with the new data
  (@{text "SnapshotsService.java:2073-2093"}), so no create resolves against the old safe data once
  the register has the new generation: the rule does not take a create between the commit in the
  register and the master's update of its safe generation.
\<close>

definition event_snapshots :: "sip_event option \<Rightarrow> snapshot_id set"
  where "event_snapshots event =
    (case event of
       Some (Create_snapshot snapshot_id _ _) \<Rightarrow> {snapshot_id}
     | _ \<Rightarrow> {})"

text \<open>
  The index ids that an event of the master introduces: the indices of the shards of a create.
\<close>

definition event_indices :: "sip_event option \<Rightarrow> index_id set"
  where "event_indices event =
    (case event of
       Some (Create_snapshot _ _ keys) \<Rightarrow> fst ` keys
     | _ \<Rightarrow> {})"

text \<open>The indices of the shards of the entries of the master.\<close>

definition entry_indices :: "sip_state \<Rightarrow> index_id set"
  where "entry_indices state =
    {index. \<exists>entry \<in> set (entries state). \<exists>shard. shards entry (index, shard) \<noteq> None}"

text \<open>The indices of the repository data of a generation (none if the blob is absent).\<close>

definition safe_data_indices :: "repository_blob_store \<Rightarrow> generation \<Rightarrow> index_id set"
  where "safe_data_indices repository_store safe =
    (case repository_data_at repository_store safe of
       Some repository_data \<Rightarrow> data_indices repository_data
     | None \<Rightarrow> {})"

text \<open>
  The indices of the data of the root blobs above the safe generation (the unresolved roots, which a
  failed root write leaves): the resolution can make one of them the safe data, so its indices are
  live.
\<close>

definition unresolved_data_indices :: "repository_blob_store \<Rightarrow> repository_metadata \<Rightarrow> index_id set"
  where "unresolved_data_indices repository_store metadata =
    (\<Union>root_generation \<in> {root_generation. generation metadata < root_generation
                         \<and> root_generation \<le> pending_generation metadata}.
       safe_data_indices repository_store root_generation)"

text \<open>
  The indices of the data of the root writes that were reported failed and that may still land as a
  root blob above the safe generation (@{const root_inflight}): the data the late root would hold
  has its indices live until the safe generation passes the write's generation.
\<close>

definition inflight_data_indices :: "root_local \<Rightarrow> repository_metadata \<Rightarrow> index_id set"
  where "inflight_data_indices local metadata =
    (\<Union>(root_generation, repository_data) \<in> {(root_generation, repository_data).
         (root_generation, repository_data) \<in> root_inflight local
                                            \<and> generation metadata < root_generation
                                            \<and> root_generation \<le> pending_generation metadata}.
       data_indices repository_data)"

text \<open>
  The index ids a create may take: each is an id of the safe data, an id of an entry in flight, or
  fresh (never minted, A3 for index ids).
\<close>

definition create_indices_ok :: "system \<Rightarrow> sip_event option \<Rightarrow> bool"
  where "create_indices_ok sys event =
    (\<forall>index \<in> event_indices event.
        index \<in> safe_data_indices (system_store (system_common sys)) (safe_generation (system_sip sys))
        \<or> index \<in> entry_indices (system_sip sys)
        \<or> index \<notin> system_minted_indices sys)"

text \<open>
  The name of a create is not the name of a snapshot of the repository data
  (@{text SnapshotsServiceUtils.ensureSnapshotNameAvailableInRepo}, called by the create task at
  @{text "SnapshotsService.java:2132"} on the data that the task was created with, and again at
  @{text "SnapshotsService.java:457"} for a clone). The model reads the data of the safe
  generation at the step (the JAVA-12 assumption: the data the task carries is the safe data
  current when the task runs); the entries are checked by the rule @{text create_snapshot} itself
  (@{text ensureSnapshotNameNotRunning}). The Java throws @{text SnapshotNameAlreadyInUseException},
  a failure that the model does not run on, as for the other guards of a create.

  Assumption A14 (JAVA-14, Q5): the name of a create is also not the name of a snapshot in
  @{const system_unresolved}, the data of a root blob that an ambiguous failure may have left above
  the safe generation. The resolution adopts such a blob; without this guard a second create of
  the name could finalize before the adoption and leave two snapshots with one name in the data.
\<close>

definition create_name_ok :: "system \<Rightarrow> sip_event option \<Rightarrow> bool"
  where "create_name_ok sys event =
    (\<forall>snapshot_id source keys. event = Some (Create_snapshot snapshot_id source keys)
       \<longrightarrow> (\<forall>repository_data.
              repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                = Some repository_data
              \<longrightarrow> snapshot_name_of snapshot_id \<notin> snapshot_name_of ` snapshots repository_data)
         \<and> (\<forall>snapshot_id source keys. event = Some (Create_snapshot snapshot_id source keys)
              \<longrightarrow> (\<forall>repository_data \<in> system_unresolved sys.
                    snapshot_name_of snapshot_id \<notin> snapshot_name_of ` snapshots repository_data)))"

text \<open>
  The source of a clone is a snapshot of the repository data of the safe generation
  (@{text cloneSnapshot}, @{text "SnapshotsService.java:464-468"}: the source is found in the data the task
  carries) and the shards of the clone are shards of that snapshot in the data (the shard counts of the
  source's indices, @{text "SnapshotsService.java:576-587"}; the clone has no other shards). The refusal to
  clone a snapshot that a delete entry holds is a guard of the rule @{text create_snapshot}.
\<close>

definition create_source_ok :: "system \<Rightarrow> sip_event option \<Rightarrow> bool"
  where "create_source_ok sys event =
    (\<forall>snapshot_id source_id keys. event = Some (Create_snapshot snapshot_id (Some source_id) keys)
       \<longrightarrow> (\<exists>repository_data.
              repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                = Some repository_data
              \<and> source_id \<in> snapshots repository_data
              \<and> keys \<subseteq> snapshot_shards repository_data source_id))"

text \<open>
  The result that the master records when it accepts a shard's report: the generation the shard
  reported, for the snapshot and the shard.
\<close>

text \<open>
  The marker task of a restore (@{text "RestoreService.RestoreSnapshotStateTask.execute"},
  @{text "RestoreService.java:2429"}) runs on the data the master read earlier
  (@{text "RestoreService.java:402"}), which may be stale: a delete of the snapshot may have started
  and finished since, and its tail removed the snapshot's blobs (JAVA-9). The task as it is checks
  only that no delete entry names the snapshot (@{text ensureSnapshotNotDeleted}, which SIP's
  @{text start_restore} models). The fix assumed here (A26) is the task's check that the data the
  master read is still the safe data: it is the data of the register's generation, the register's
  generation is the safe generation, and no root blob lies above it (the pending generation is the
  register's, A13, JAVA-13), so that the snapshot found in it is still in the data. A restore entry
  that is new in a step (a marker task that ran) satisfies the check. An unfixed task has no such
  check, the restore shards are created for stale data and their recoveries fail.
\<close>

definition restore_task_checks :: "system \<Rightarrow> restore_local \<Rightarrow> bool"
  where "restore_task_checks sys restore_after =
    (\<forall>key run. restore_runs restore_after key = Some run
       \<longrightarrow> restore_runs (system_restore sys) key \<noteq> Some run
       \<longrightarrow> repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
             = Some (restore_run_data run)
         \<and> pending_generation (system_metadata (system_common sys))
             = generation (system_metadata (system_common sys)))"

text \<open>
  The blobs that a failed finalize may leave behind: the metadata blobs of the snapshot that it was
  writing (some written, the one that failed possibly written). Nothing references them any more,
  so the system records them as orphans.
\<close>

definition failed_finalize_orphans :: "finalize_local \<Rightarrow> blob_name set"
  where "failed_finalize_orphans local = (case local of
    Some (Write_snapshot_metadata snapshot_id results expected existing metas outstanding) \<Rightarrow>
      snapshot_metadata_blobs snapshot_id metas
    | _ \<Rightarrow> {})"

text \<open>
  The shard generations that a failed finalize hands over: the successful generations of the entry of
  the failed snapshot.
\<close>

definition failed_finalize_handed ::
  "sip_state \<Rightarrow> snapshot_id \<Rightarrow> (shard_key \<times> shard_generation) set"
  where "failed_finalize_handed state snapshot_id =
    {(key, generation) | key generation entry. entry \<in> set (entries state)
                         \<and> snapshot entry = snapshot_id
                         \<and> shards entry key = Some (Shard_Snapshot_Status.Shard_success generation)}"

text \<open>
  The shard generations that the adoption of a root blob hands over: where the master's copy differs
  from the generation of the adopted data (the data of a failed delete names the rewritten
  generations while the copy still holds the old ones), the copy is a handed-over generation of the
  new safe data, as after a failed finalize.
\<close>

definition adopted_handed ::
  "sip_state \<Rightarrow> repository_data \<Rightarrow> (shard_key \<times> shard_generation) set"
  where "adopted_handed state repository_data =
    {(key, repository_shard_generations state key) | key. repository_shard_generations state key \<noteq> delete_done_shard_generations repository_data key}"

text \<open>
  The blobs that a failed delete may leave behind: the shard generation blobs it wrote before the
  failure, and the blob whose write failed, which may have landed (the blobs that the failing step
  added to the store). Nothing references them, so the system records them as orphans.
\<close>

text \<open>
  The blobs that a finalize whose root write failed leaves behind: the blobs its new data reaches
  that the data it read did not reach (the snapshot's metadata blobs and data blobs). No root names
  them; they are leaked.
\<close>

definition failed_publish_orphans :: "finalize_local \<Rightarrow> repository_blob_store \<Rightarrow> blob_name set"
  where "failed_publish_orphans local repository_store = (case local of
    Some (Finalizer_Contract.Await_publication snapshot_id expected existing new_data) \<Rightarrow>
      reachable_blobs repository_store new_data - reachable_blobs repository_store existing
    | _ \<Rightarrow> {})"

definition failed_delete_orphans ::
  "delete_local \<Rightarrow> repository_blob_store \<Rightarrow> repository_blob_store \<Rightarrow> blob_name set"
  where "failed_delete_orphans local before after =
    ({Shard_generation_blob (fst key) (snd key) uuid | key
                                                           rewrite_map
                                                           uuid
                                                           files
                                                           names.
                                                           (\<exists>run. local = Some (Rewrite_shards run rewrite_map))
                                                       \<and> rewrite_map key = Some (Shard_rewritten
                                                                                     (Updated_shard_generation uuid)
                                                                                     files
                                                                                     names)}
     \<union> {blob. after blob \<noteq> None \<and> before blob = None})"

text \<open>
  The blobs that a delete whose root write failed leaves behind: the shard generation blobs it wrote.
  No root names them (the old root names the old generations); they are leaked.
\<close>

definition failed_delete_publish_orphans :: "delete_local \<Rightarrow> blob_name set"
  where "failed_delete_publish_orphans local =
    {Shard_generation_blob (fst key) (snd key) uuid | key
                                                          rewrite_map
                                                          uuid
                                                          files
                                                          names.
                                                          (\<exists>run new_data. local = Some (Delete_Snapshots_Contract.Await_publication
                                                                                            run
                                                                                            rewrite_map
                                                                                            new_data))
                                                      \<and> rewrite_map key = Some (Shard_rewritten
                                                                                    (Updated_shard_generation uuid)
                                                                                    files
                                                                                    names)}"

text \<open>
  The root write that a change of master leaves in flight. The old master's write goes on (its blob
  write may land late) but the new master has no record of it: a write at the position of the blob
  write or of the commit is a write in flight of the generation it was going to write, and its data
  may become the root blob above the safe generation. Every other position leaves nothing behind.
\<close>

definition takeover_inflight :: "root_local \<Rightarrow> (generation \<times> repository_data) set"
  where "takeover_inflight local = (case root_operation local of
      Some (Write_root_blob repository_data expected new) \<Rightarrow> {(new, repository_data)}
    | Some (Commit_root repository_data expected new) \<Rightarrow> {(new, repository_data)}
    | _ \<Rightarrow> {})"

text \<open>
  The blobs that the finalize and the delete of the old master may have left behind, which the new
  master does not know: the same as the blobs that a failed finalize and a failed delete leave.
\<close>

text \<open>The snapshot a finalize is for.\<close>

primrec finalize_position_snapshot :: "finalize_position \<Rightarrow> snapshot_id"
  where "finalize_position_snapshot (Read_existing_data snapshot_id results expected) = snapshot_id"
  | "finalize_position_snapshot (Write_snapshot_metadata
                                     snapshot_id
                                     results
                                     expected
                                     existing
                                     metas
                                     outstanding)
     =
      snapshot_id"
  | "finalize_position_snapshot (Finalizer_Contract.Await_publication
                                     snapshot_id
                                     expected
                                     existing
                                     new_data)
     =
      snapshot_id"
  | "finalize_position_snapshot (Emit_cleanup_list
                                     snapshot_id
                                     expected
                                     existing
                                     new_data
                                     published
                                     cleanup_list)
     =
      snapshot_id"

definition takeover_finalize_blobs :: "finalize_local \<Rightarrow> blob_name set"
  where "takeover_finalize_blobs local = (case local of
    Some position \<Rightarrow> {Snapshot_info_blob (finalize_position_snapshot position),
                      Global_metadata_blob (finalize_position_snapshot position)}
  | None \<Rightarrow> {})"

definition takeover_orphans ::
  "finalize_local \<Rightarrow> delete_local \<Rightarrow> repository_blob_store \<Rightarrow> blob_name set"
  where "takeover_orphans finalize_position delete_position repository_store =
    takeover_finalize_blobs finalize_position
    \<union> failed_finalize_orphans finalize_position
    \<union> failed_publish_orphans finalize_position repository_store
    \<union> failed_delete_orphans delete_position repository_store repository_store
    \<union> failed_delete_publish_orphans delete_position"

text \<open>
  The data that the finalize or the delete of the old master awaits while its root write is in progress or
  was reported failed with the answer not yet processed: the root blob the write may have left above the
  safe generation is a candidate for the adoption by the resolution of the new master.
\<close>

definition takeover_failed_data :: "system \<Rightarrow> repository_data set"
  where "takeover_failed_data sys =
    {data. (\<exists>snapshot_id expected existing.
              system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              data))
     \<or> (\<exists>run rewrite_map.
          system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map data))}
    \<inter> (case root_operation (system_root sys) of
          None \<Rightarrow> {}
        | Some Fail_publish \<Rightarrow> UNIV
        | Some (Mark_root_corrupted corrupted) \<Rightarrow> UNIV
        | Some operation \<Rightarrow> if root_write_in_progress operation then UNIV else {})"

text \<open>
  A change of master while the old master's operations are in flight
  (@{text SnapshotsService.applyClusterState}, @{text runNextRepositoryDataWriteTask}). The new master
  has no local state beyond the cluster state and the repository: the slot of the write tasks is
  free, the finalize, the delete and the root write in flight are not its own (the data nodes' shard snapshots and the clones of the old master are not dropped:
  they go on, and report to the master of the day), and the entries, the deletions, the cleanup and the register stay as they are. The
  entries are run again from the cluster state by the ordinary rules.
\<close>

definition system_takeover :: "system \<Rightarrow> system \<Rightarrow> bool"
  where "system_takeover sys sys' \<longleftrightarrow>
    sys' = sys\<lparr>
      system_sip        := (system_sip sys)\<lparr>write_task := Write_idle\<rparr>,
      system_root       := (system_root sys)\<lparr>
        root_operation := None,
        root_inflight  := root_inflight (system_root sys)
                          \<union> takeover_inflight (system_root sys)
      \<rparr>,
      system_finalize   := None,
      system_delete     := None,
      system_orphans    := system_orphans sys
                           \<union> takeover_orphans
                                 (system_finalize sys)
                                 (system_delete sys)
                                 (system_store (system_common sys)),
      system_unresolved := (if generation (system_metadata (system_common sys))
                            < pending_generation (system_metadata (system_common sys))
                         then system_unresolved sys
                              \<union> takeover_failed_data sys
                         else system_unresolved sys)
    \<rparr>"

declare system_takeover_def [simp]

text \<open>
  The takeover the model allows. The new master finalizes the first completed entry (@{text runNextRepositoryDataWriteTask}) from
  the repository data it reads, and @{text RepositoryData.addSnapshot} sets each shard of that snapshot to the generation the
  snapshot names. When the old master's finalize of a snapshot is in flight and its root write lands before the takeover, the
  cluster state still holds the earlier entries with their old shard generations (the rewrite after the finalize never ran):
  if an earlier entry has a success at a shard where the finalized snapshot has one, the new master's finalize of that earlier
  entry sets the shard back to the earlier generation, which does not list the later snapshot's files. The model assumes this
  interleaving does not occur (A21: the Java is assumed fixed).
\<close>

definition takeover_allowed :: "system \<Rightarrow> bool"
  where "takeover_allowed sys \<longleftrightarrow>
    (\<forall>snapshot_id expected existing new_data before entry after.
       system_finalize sys = Some (Finalizer_Contract.Await_publication
                                       snapshot_id
                                       expected
                                       existing
                                       new_data)
       \<and> entries (system_sip sys) = before @ entry # after
       \<and> snapshot entry = snapshot_id
       \<longrightarrow> (\<forall>earlier \<in> set before. \<forall>key shard_gen earlier_gen.
              shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
              \<longrightarrow> shards earlier key \<noteq> Some (Shard_Snapshot_Status.Shard_success earlier_gen)))"

text \<open>
  The full-cluster restart: every node goes down and the cluster comes back with its persistent
  cluster state only (@{text "GatewayMetaState.java:186-196"}). The repository metadata register
  (@{text RepositoriesMetadata}, @{text API_AND_GATEWAY}) is persistent. The four queues are not:
  @{text SnapshotsInProgress}, @{text SnapshotDeletionsInProgress}, @{text RepositoryCleanupInProgress}
  and @{text RestoreInProgress} are @{text ClusterState.Custom}s outside the metadata. No process of the
  former life survives: the data nodes' shard snapshots and clones end (the step
  @{const abandon_shard_snapshot} ends a record at any time, so the restart takes place once every record
  has ended), the restores end, and so do the master's reads of a restore that has no marker (a restored shard recovers from its store, not from the snapshot,
  @{text RoutingTable.addAsRecovery}), and the finalize, the delete and the root write in flight of the
  master are dropped as in a change of master. The root write may still land (a request already issued),
  and the blobs that the dropped operations wrote are orphans. The removal tails of the former life stay:
  they may run, under the protected set, or be abandoned at any time.

  The new master reads the shard generations from the repository data it loads. The model keeps the
  copy of the shard generations at the generation a create would have started from just before the
  restart (the latest success of the entries' chain), recorded as handed over, as a failed finalize
  hands over the generations of its entry: a root that the restart leaves in flight, with the snapshot
  those generations belong to, may be adopted by the resolution of the next write, and a shard
  snapshot started from an older generation would drop that snapshot's files from the shard
  generation.
\<close>

definition restart_copy :: "sip_state \<Rightarrow> shard_key \<Rightarrow> shard_generation"
  where "restart_copy state key
         = inflight_generation (repository_shard_generations state) (entries state) key"

definition restart_handed :: "sip_state \<Rightarrow> (shard_key \<times> shard_generation) set"
  where "restart_handed state =
    {(key, restart_copy state key) | key. restart_copy state key \<noteq> repository_shard_generations state key}"

definition system_restart :: "system \<Rightarrow> system \<Rightarrow> bool"
  where "system_restart sys sys' \<longleftrightarrow>
    (\<forall>key. system_shard sys key = None)
    \<and> sys' = sys\<lparr>
      system_sip        := \<lparr>
        entries                      = [],
        deletions                    = [],
        cleanup                      = None,
        restores                     = [],
        write_task                   = Write_idle,
        safe_generation              = safe_generation (system_sip sys),
        repository_shard_generations = restart_copy (system_sip sys)
      \<rparr>,
      system_root       := (system_root sys)\<lparr>
        root_operation := None,
        root_inflight  := root_inflight (system_root sys)
                          \<union> takeover_inflight (system_root sys)
      \<rparr>,
      system_finalize   := None,
      system_delete     := None,
      system_restore    := (system_restore sys)\<lparr>
        restore_runs  := (\<lambda>_. None),
        restore_reads := (\<lambda>_. None)
      \<rparr>,
      system_orphans    := system_orphans sys
                           \<union> takeover_orphans
                                 (system_finalize sys)
                                 (system_delete sys)
                                 (system_store (system_common sys)),
      system_unresolved := (if generation (system_metadata (system_common sys))
                            < pending_generation (system_metadata (system_common sys))
                         then system_unresolved sys
                              \<union> takeover_failed_data sys
                         else system_unresolved sys),
      system_handed     := system_handed sys \<union> restart_handed (system_sip sys),
      system_common     := (system_common sys)\<lparr>system_snapshot_statuses := {}\<rparr>
    \<rparr>"

declare system_restart_def [simp]

text \<open>
  The restart as a fact that the simplifier does not unfold, for statements where its unfolded
  equation would make the goal large.
\<close>

definition restarted :: "system \<Rightarrow> system \<Rightarrow> bool"
  where "restarted sys sys' \<longleftrightarrow> system_restart sys sys'"

text \<open>The published statuses are in the view of the shard snapshotter only.\<close>

lemma views_statuses [simp]:
  "root_view (shared\<lparr>system_snapshot_statuses := statuses\<rparr>) = root_view shared"
  "finalize_view (shared\<lparr>system_snapshot_statuses := statuses\<rparr>) = finalize_view shared"
  "delete_view (shared\<lparr>system_snapshot_statuses := statuses\<rparr>) = delete_view shared"
  "restore_view (shared\<lparr>system_snapshot_statuses := statuses\<rparr>) = restore_view shared"
  by (simp_all add: root_view_def finalize_view_def delete_view_def restore_view_def)

text \<open>
  Two states of the master that differ at most in the slot of the write tasks: the entries, the
  deletions, the cleanup, the restores, the safe generation and the copy of the shard generations
  are the same.
\<close>

definition same_except_slot :: "sip_state \<Rightarrow> sip_state \<Rightarrow> bool"
  where "same_except_slot state state' \<longleftrightarrow>
    entries state' = entries state
    \<and> deletions state' = deletions state
    \<and> cleanup state' = cleanup state
    \<and> restores state' = restores state
    \<and> safe_generation state' = safe_generation state
    \<and> repository_shard_generations state' = repository_shard_generations state"

lemma same_except_slot_refl [simp]: "same_except_slot state state"
  by (simp add: same_except_slot_def)

subsection \<open>The step relation\<close>

text \<open>
  The statuses that the master publishes for a started shard of an entry: the @{text INIT} status the
  data node starts from and, for the entry of a clone, the @{const Clone_shard_status} that names the
  snapshot the shard is copied from. The master runs the clone of a shard itself
  (@{text runReadyShardClone}), in the shard snapshotter's record of the model.
\<close>

definition publish_statuses ::
  "snapshot_entry \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> shard_generation \<Rightarrow> data_node_status set \<Rightarrow> data_node_status set"
  where "publish_statuses entry index shard previous statuses =
    insert (Init_shard_snapshot_status (snapshot entry) index shard previous)
      (case clone_source entry of
         None \<Rightarrow> statuses
       | Some source_id \<Rightarrow> insert (Clone_shard_status (snapshot entry) source_id index shard) statuses)"

lemma publish_statuses_init [simp]:
  "Init_shard_snapshot_status snapshot_id index' shard' previous' \<in> publish_statuses
                                                                        entry
                                                                        index
                                                                        shard
                                                                        previous
                                                                        statuses
   \<longleftrightarrow> Init_shard_snapshot_status snapshot_id index' shard' previous'
     = Init_shard_snapshot_status (snapshot entry) index shard previous
     \<or> Init_shard_snapshot_status snapshot_id index' shard' previous' \<in> statuses"
  by (cases "clone_source entry") (auto simp: publish_statuses_def)

lemma init_status_not_clone:
  "\<forall>snapshot_id' source_id index' shard'.
     Init_shard_snapshot_status snapshot_id index shard previous \<noteq> Clone_shard_status
                                                                       snapshot_id'
                                                                       source_id
                                                                       index'
                                                                       shard'"
  by simp

text \<open>
  The list that a repository cleanup fixes (@{text "BlobStoreRepository.cleanup"}, @{text runCleanup},
  @{text "BlobStoreRepository.java:1274-1297"} and @{text cleanupUnlinkedRootAndIndicesBlobs},
  @{text "1619-1668"}): from the listing of the repository root and of the index containers, the stale root
  blobs and the stale index containers, relative to the data it read, which is the data at the
  generation it expected, not a data it wrote. The Java lists first and deletes after its root write; the model fixes the
  list at the state of the write and the tails delete later, which includes every interleaving that the
  exclusion of the entry leaves (an earlier operation's tail and a zombie).
\<close>

text \<open>
  The indices of which the master holds a shard generation (the copy of the shard generations of the data and, with
  an entry, the generations of its statuses). The model never drops the container of such an index
  (a generation that a failed write handed over may name an index that the data at the safe generation lacks).
  This is an abstraction: the Java drops every container the data does not name, and so leaves less behind.
\<close>

definition held_indices :: "sip_state \<Rightarrow> index_id set"
  where "held_indices state = {index. \<exists>shard uuid. shard_held
                                                       state
                                                       (index, shard)
                                                       (Shard_generation uuid)}"

definition repository_cleanup_removals ::
  "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> generation \<Rightarrow> index_id set \<Rightarrow>
    blob_name set \<times> index_id set"
  where "repository_cleanup_removals repository_store old expected held =
    (stale_root_blobs
         old
         expected
         {blob_name. root_container_blob blob_name \<and> repository_store blob_name \<noteq> None},
     removed_containers
         old
         {index. \<exists>blob_name. blob_index blob_name = Some index \<and> repository_store blob_name \<noteq> None}
       - held)"

text \<open>
  The state in which a cleanup's removals are fixed: the entry is open for the safe generation, the finalize and the delete
  of the master are at rest (an operation's tail has been handed to the tails before the entry opened, the master having run
  the task that reports it first), no root write is in flight and the pending generation is the safe one, so that the cleanup's own write of the data it read
  succeeds (JAVA-6: a write over a pending generation resolves it first and fails, and then the Java
  removes nothing), and the data at that generation can be read. The write itself, which writes the same data
  under the next generation, is not a step of the model: its only effects are the fence, which the
  exclusion of the entry gives here, and the number of the generation.
\<close>

definition repository_cleanup_ready :: "system \<Rightarrow> repository_data \<Rightarrow> bool"
  where "repository_cleanup_ready sys old =
    (cleanup (system_sip sys) = Some (safe_generation (system_sip sys))
     \<and> system_finalize sys = None
     \<and> system_delete sys = None
     \<and> root_operation (system_root sys) = None
     \<and> pending_generation (system_metadata (system_common sys))
         = generation (system_metadata (system_common sys))
     \<and> repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some old)"

inductive system_step :: "component set \<Rightarrow> system \<Rightarrow> system \<Rightarrow> bool"
  where
    sip_alone:
      "\<lbrakk> sip_step (system_sip sys) event sip_after;
         sip_local_event (system_sip sys) event;
         event_snapshots event \<inter> system_created sys = {};
         create_indices_ok sys event;
         create_name_ok sys event;
         create_source_ok sys event;
         sys' = sys\<lparr>
           system_sip            := sip_after,
           system_created        := system_created sys \<union> event_snapshots event,
           system_minted_indices := system_minted_indices sys \<union> event_indices event
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Sip_component} sys sys'"
  | publish_snapshot_statuses:
      "\<lbrakk> snapshot_status_entry \<in> set (entries (system_sip sys)); \<not> aborted snapshot_status_entry;
         shards snapshot_status_entry (snapshot_status_index, snapshot_status_shard) = Some (Shard_Snapshot_Status.Shard_init snapshot_status_previous);
         sys' = sys\<lparr>system_common := (system_common sys)\<lparr>system_snapshot_statuses :=
                   publish_statuses
                       snapshot_status_entry
                       snapshot_status_index
                       snapshot_status_shard
                       snapshot_status_previous
                       (system_snapshot_statuses (system_common sys))\<rparr>\<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Sip_component} sys sys'"
  | shard_alone:
      "\<lbrakk> shard_snapshotter_step (system_shard sys) (shard_view (system_common sys)) None shard_after shared_after;
         sys' = sys\<lparr>
           system_shard  := shard_after,
           system_common := shard_inject shared_after (system_common sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Shard_component} sys sys'"
  | root_alone:
      "\<lbrakk> root_protocol_step (system_root sys) (root_view (system_common sys)) None root_after shared_after;
         sys' = sys\<lparr>
           system_root   := root_after,
           system_common := root_inject shared_after (system_common sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Root_component} sys sys'"
  | root_fault_alone:
      "\<lbrakk> root_fault_alone_step (system_root sys) (root_view (system_common sys)) root_after shared_after;
         sys' = sys\<lparr>
           system_root   := root_after,
           system_common := root_inject shared_after (system_common sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Root_component} sys sys'"
  | finalize_alone:
      "\<lbrakk> finalizer_step
             (system_finalize sys)
             (finalize_view (system_common sys))
             None
             finalize_after shared_after;
         sys' = sys\<lparr>
           system_finalize := finalize_after,
           system_common   := finalize_inject shared_after (system_common sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Finalize_component} sys sys'"
  | delete_alone:
      "\<lbrakk> delete_step (system_delete sys) (delete_view (system_common sys)) None delete_after shared_after;
         sys' = sys\<lparr>
           system_delete := delete_after,
           system_common := delete_inject shared_after (system_common sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Delete_component} sys sys'"
  | removal_alone:
      "\<lbrakk> system_removal.removal_step (system_removal sys) (removal_shared_of sys) None removal_after shared_after;
         sys' = sys\<lparr>
           system_removal := removal_after,
           system_common  := removal_inject shared_after (system_common sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Removal_component} sys sys'"
  | restore_alone:
      "\<lbrakk> restore_step (system_restore sys) (restore_view (system_common sys)) None restore_after shared_after;
         sys' = sys\<lparr>
           system_restore := restore_after,
           system_common  := restore_inject shared_after (system_common sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Restore_component} sys sys'"
  | shard_result:
      "\<lbrakk> shard_snapshotter_step
             (system_shard sys)
             (shard_view (system_common sys))
             (Some result)
             shard_after shared_after;
         sip_step (system_sip sys) (Some (Receive_shard_result result)) sip_after;
         sys' = sys\<lparr>
           system_sip    := sip_after,
           system_shard  := shard_after,
           system_common := shard_inject shared_after (system_common sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Shard_component, Sip_component} sys sys'"
  | finalize_request:
      "\<lbrakk> sip_step (system_sip sys) (Some (Send_finalize_request request)) sip_after;
         finalizer_step
             (system_finalize sys)
             (finalize_view (system_common sys))
             (Some (Finalize_requested request))
             finalize_after (finalize_view (system_common sys));
         sys' = sys\<lparr>system_sip := sip_after, system_finalize := finalize_after\<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Sip_component, Finalize_component} sys sys'"
  | finalize_write_failed:
      "\<lbrakk> finalizer_fault_step
             (system_finalize sys)
             (finalize_view (system_common sys))
             (Some (Finalize_failure_reported snapshot_id))
             finalize_after shared_after;
         sip_step (system_sip sys) (Some (Receive_finalize_response (Finalize_failed snapshot_id))) sip_after;
         sys' = sys\<lparr>
           system_finalize := finalize_after,
           system_sip      := sip_after,
           system_orphans  := system_orphans sys \<union> failed_finalize_orphans (system_finalize sys),
           system_handed   := system_handed sys \<union> failed_finalize_handed (system_sip sys) snapshot_id,
           system_common   := finalize_inject shared_after (system_common sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Finalize_component, Sip_component} sys sys'"
  | root_fail_answer_finalize:
      "\<lbrakk> root_fault_step
             (system_root sys)
             (root_view (system_common sys))
             (Some (Root_answered Publish_failed))
             root_after (root_view (system_common sys));
         system_finalize sys = Some (Finalizer_Contract.Await_publication
                                         snapshot_id
                                         expected
                                         existing
                                         new_data);
         finalizer_fault_step
             (system_finalize sys)
             (finalize_view (system_common sys))
             (Some (Root_published Publish_failed))
             finalize_after (finalize_view (system_common sys));
         sip_step (system_sip sys) (Some (Receive_finalize_response (Finalize_failed snapshot_id))) sip_after;
         sys' = sys\<lparr>
           system_root       := root_after,
           system_finalize   := finalize_after,
           system_sip        := sip_after,
           system_orphans    := system_orphans sys
                                \<union> failed_publish_orphans
                                      (system_finalize sys)
                                      (finalize_store (finalize_view (system_common sys))),
           system_handed     := system_handed sys \<union> failed_finalize_handed (system_sip sys) snapshot_id,
           system_unresolved := (if generation (system_metadata (system_common sys))
                                 < pending_generation (system_metadata (system_common sys))
                              then insert new_data (system_unresolved sys)
                              else system_unresolved sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Root_component, Finalize_component, Sip_component} sys sys'"
  | delete_write_failed:
      "\<lbrakk> delete_write_shard_generation_failed
             key
             (system_delete sys)
             (delete_view (system_common sys))
             delete_after shared_after;
         sip_step (system_sip sys) (Some Receive_delete_failed) sip_after;
         sys' = sys\<lparr>
           system_delete  := delete_after,
           system_sip     := sip_after,
           system_orphans := system_orphans sys
                             \<union> failed_delete_orphans
                                   (system_delete sys)
                                   (delete_store (delete_view (system_common sys)))
                                   (delete_store shared_after),
           system_common  := delete_inject shared_after (system_common sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Delete_component, Sip_component} sys sys'"
  | root_fail_answer_delete:
      "\<lbrakk> root_fault_step
             (system_root sys)
             (root_view (system_common sys))
             (Some (Root_answered Publish_failed))
             root_after (root_view (system_common sys));
         system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                       run
                                       rewrite_map
                                       new_data);
         delete_fault_step
             (system_delete sys)
             (delete_view (system_common sys))
             (Some (Delete_published Publish_failed (entry_indices (system_sip sys))))
             delete_after (delete_view (system_common sys));
         sip_step (system_sip sys) (Some Receive_delete_failed) sip_after;
         sys' = sys\<lparr>
           system_root       := root_after,
           system_delete     := delete_after,
           system_sip        := sip_after,
           system_orphans    := system_orphans sys \<union> failed_delete_publish_orphans (system_delete sys),
           system_unresolved := (if generation (system_metadata (system_common sys))
                                 < pending_generation (system_metadata (system_common sys))
                              then insert new_data (system_unresolved sys)
                              else system_unresolved sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Root_component, Delete_component, Sip_component} sys sys'"
  | root_resolve_adopt:
      "\<lbrakk> root_fault_step
             (system_root sys)
             (root_view (system_common sys))
             (Some (Root_resolved candidate repository_data))
             root_after shared_after;
         sip_step (system_sip sys) (Some (Receive_root_resolved candidate)) sip_after;
         sys' = sys\<lparr>
           system_root       := root_after,
           system_sip        := sip_after,
           system_handed     := system_handed sys \<union> adopted_handed (system_sip sys) repository_data,
           system_unresolved := (if candidate = generation (system_metadata (system_common sys))
                                 then system_unresolved sys
                                 else {}),
           system_common     := root_inject shared_after (system_common sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Root_component, Sip_component} sys sys'"
  | root_request_finalize:
      "\<lbrakk> finalizer_step
             (system_finalize sys)
             (finalize_view (system_common sys))
             (Some (Root_write_sent request))
             finalize_after (finalize_view (system_common sys));
         root_protocol_step
             (system_root sys)
             (root_view (system_common sys))
             (Some (Root_requested request))
             root_after (root_view (system_common sys));
         sys' = sys\<lparr>system_finalize := finalize_after, system_root := root_after\<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Finalize_component, Root_component} sys sys'"
  | root_publish_finalize:
      "\<lbrakk> root_protocol_step
             (system_root sys)
             (root_view (system_common sys))
             (Some (Root_answered (Published new_generation)))
             root_after shared_after;
         system_finalize sys = Some (Finalizer_Contract.Await_publication
                                         snapshot_id
                                         expected
                                         existing
                                         new_data);
         finalizer_step
             (system_finalize sys)
             (finalize_view (system_common sys))
             (Some (Root_published (Published new_generation)))
             finalize_after (finalize_view (system_common sys));
         sip_step (system_sip sys) (Some (Receive_finalize_response (Finalize_done snapshot_id new_generation))) sip_after;
         sys' = sys\<lparr>
           system_root     := root_after,
           system_finalize := finalize_after,
           system_sip      := sip_after,
           system_common   := root_inject shared_after (system_common sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Root_component, Finalize_component, Sip_component} sys sys'"
  | delete_request:
      "\<lbrakk> sip_step (system_sip sys) (Some (Send_delete_request request)) sip_after;
         delete_step
             (system_delete sys)
             (delete_view (system_common sys))
             (Some (Delete_requested request))
             delete_after (delete_view (system_common sys));
         sys' = sys\<lparr>system_sip := sip_after, system_delete := delete_after\<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Sip_component, Delete_component} sys sys'"
  | root_request_delete:
      "\<lbrakk> delete_step
             (system_delete sys)
             (delete_view (system_common sys))
             (Some (Delete_write_sent request))
             delete_after (delete_view (system_common sys));
         root_protocol_step
             (system_root sys)
             (root_view (system_common sys))
             (Some (Root_requested request))
             root_after (root_view (system_common sys));
         sys' = sys\<lparr>system_delete := delete_after, system_root := root_after\<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Delete_component, Root_component} sys sys'"
  | root_publish_delete:
      "\<lbrakk> root_protocol_step
             (system_root sys)
             (root_view (system_common sys))
             (Some (Root_answered (Published new_generation)))
             root_after shared_after;
         system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                       run
                                       rewrite_map
                                       new_data);
         delete_step
             (system_delete sys)
             (delete_view (system_common sys))
             (Some (Delete_published (Published new_generation) (entry_indices (system_sip sys))))
             delete_after (delete_view (system_common sys));
         sip_step
             (system_sip sys)
             (Some (Receive_delete_published new_generation (delete_done_shard_generations new_data)))
             sip_after;
         sys' = sys\<lparr>
           system_root   := root_after,
           system_delete := delete_after,
           system_sip    := sip_after,
           system_common := root_inject shared_after (system_common sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Root_component, Delete_component, Sip_component} sys sys'"
  | delete_report:
      "\<lbrakk> delete_step
             (system_delete sys)
             (delete_view (system_common sys))
             (Some (Delete_reported (Delete_done reported_generation reported_shards)))
             delete_after (delete_view (system_common sys));
         sip_step (system_sip sys) (Some (Receive_delete_done reported_generation)) sip_after;
         sys' = sys\<lparr>system_sip := sip_after, system_delete := delete_after\<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Delete_component, Sip_component} sys sys'"
  | finalize_list:
      "\<lbrakk> finalizer_step
             (system_finalize sys)
             (finalize_view (system_common sys))
             (Some (Cleanup_emitted request))
             finalize_after (finalize_view (system_common sys));
         system_removal.removal_step
             (system_removal sys)
             (removal_shared_of sys)
             (Some (Finalize_list_received request))
             removal_after (removal_shared_of sys);
         sys' = sys\<lparr>system_finalize := finalize_after, system_removal := removal_after\<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Finalize_component, Removal_component} sys sys'"
  | delete_list:
      "\<lbrakk> delete_step
             (system_delete sys)
             (delete_view (system_common sys))
             (Some (Removal_emitted request))
             delete_after (delete_view (system_common sys));
         system_removal.removal_step
             (system_removal sys)
             (removal_shared_of sys)
             (Some (Delete_list_received request))
             removal_after (removal_shared_of sys);
         sys' = sys\<lparr>system_delete := delete_after, system_removal := removal_after\<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Delete_component, Removal_component} sys sys'"
  | restore_marker:
      "\<lbrakk> restore_step
             (system_restore sys)
             (restore_view (system_common sys))
             (Some (Restore_marker_sent marker))
             restore_after (restore_view (system_common sys));
         sip_step (system_sip sys) (Some (Receive_restore_marker marker)) sip_after;
         restore_task_checks sys restore_after;
         sys' = sys\<lparr>system_sip := sip_after, system_restore := restore_after\<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Restore_component, Sip_component} sys sys'"
  | repository_cleanup_list:
      "\<lbrakk> repository_cleanup_ready sys old;
         repository_cleanup_removals
             (system_store (system_common sys))
             old
             (safe_generation (system_sip sys))
             (held_indices (system_sip sys))
       =
        (blobs, containers);
         system_removal.removal_step
             (system_removal sys)
             (removal_shared_of sys)
             (Some (Delete_list_received (Delete_cleanup_list blobs containers)))
             removal_after (removal_shared_of sys);
         sys' = sys\<lparr>system_removal := removal_after\<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Removal_component} sys sys'"
  | master_takeover:
      "system_takeover sys sys' \<Longrightarrow> takeover_allowed sys \<Longrightarrow>
       system_step {Sip_component, Root_component, Finalize_component, Delete_component} sys sys'"
  | full_cluster_restart:
      "system_restart sys sys' \<Longrightarrow>
       system_step
           {Sip_component, Root_component, Finalize_component, Delete_component, Restore_component}
           sys
           sys'"

subsection \<open>Reachable states and the steps of the others\<close>

definition system_any_step :: "system \<Rightarrow> system \<Rightarrow> bool"
  where "system_any_step sys sys' \<longleftrightarrow> (\<exists>participants. system_step participants sys sys')"

interpretation system: transition_system system_initial system_any_step .

abbreviation system_reachable :: "system \<Rightarrow> bool"
  where "system_reachable \<equiv> system.reachable"

text \<open>
  A step of the others, from the point of view of one component: a step from a reachable state that
  satisfies every component's guarantee, in which the component does not move. Each rely conjunct
  of a component that is not one of its own guarantees is an obligation about such steps
  (@{text System_Obligations}).
\<close>

definition others_step :: "component \<Rightarrow> system \<Rightarrow> system \<Rightarrow> bool"
  where "others_step component sys sys' \<longleftrightarrow>
    system_reachable sys
    \<and> system_guarantee sys
    \<and> (\<exists>participants. component \<notin> participants \<and> system_step participants sys sys')"

end
