theory System_Steps
  imports System_Views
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
  set (D8). The framework's @{const joint_event_step} has two sides and fixes the shared part
  once. Here each side is a labelled step of the component, with the event of the pair.

  The joint events, with their participants:

  \<^item> @{text shard_result}: the data node's report (SH) and the master's update of the entry (SIP).
    The master also records the result for the finalizer to read.
  \<^item> @{text finalize_request}: the master starts the finalize (SIP, FN).
  \<^item> @{text root_request_finalize}, @{text root_request_delete}: the finalizer or the delete hands
    the data to the root protocol (FN or DC, RP).
  \<^item> @{text root_publish_finalize}, @{text root_publish_delete}: the commit of the new root
    generation in the register (RP) and the caller's receipt of it (FN or DC).
  \<^item> @{text finalize_report}, @{text delete_request}, @{text delete_report}: the finalizer's and the
    delete's reports to the master (FN or DC, SIP) and the master's request to the delete.
  \<^item> @{text finalize_list}, @{text delete_list}: the list of blobs to remove, from the finalizer or
    the delete to the removal tails (FN or DC, RT).
  \<^item> @{text restore_marker}: the in-use marker of a restore, set and cleared (RS, SIP).

  The shared part is written by one component at a time, so one step changes at most one shared
  object, apart from the joint events above, where the other side changes none.

  Abstractions and what is not a step of any component.
  \<^item> The master publishes an @{text INIT} marker in a step of its own (@{text publish_markers}),
    after the step that started the shard. In the Java the marker is the status of the entry, so
    the data node sees it as soon as the cluster state reaches it. The model lets the data node
    see it later, which is the asynchrony of cluster-state application.
  \<^item> The commit of a root generation and the master's update of its entries are one cluster-state
    task in the Java. The model has the register change with the root protocol's commit and the
    entries change with the finalizer's report that follows (@{text finalize_report}), so for
    that interval the register is ahead of the master's safe generation. The write slot is held
    throughout, so no operation starts in it.
  \<^item> The repository cleanup (@{text TransportCleanupRepositoryAction}) is not a component of the
    model: it writes a root generation through the root protocol and nothing here models that.
    Its end (@{const Cleanup_done}) is a step of the master only when it reports the generation
    that it expected (the cleanup had nothing to write).
  \<^item> The requests that start things (a create, a delete request, a cleanup, a restore) come from
    outside the model. The create, the delete request and the cleanup request are steps of the
    master alone, the restore's start is a step of restore with the master's marker.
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
    \<and> system_results (system_common sys) = (\<lambda>snapshot_id index_shard. None)
    \<and> system_created sys = {}"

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
    \<and> restore_guarantee (system_restore sys) (restore_view (system_common sys))"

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
     | Some (Create_snapshot _ _) \<Rightarrow> True
     | Some (Delete_snapshots _) \<Rightarrow> True
     | Some Cleanup_repository \<Rightarrow> True
     | Some (Cleanup_done reported) \<Rightarrow> reported = safe_generation state
     | Some _ \<Rightarrow> False)"

text \<open>
  The snapshot id that an event of the master introduces: the id of a create. A3 for snapshot ids
  (JAVA-8, @{text system_created}): the create task generates the snapshot UUID afresh each time it
  executes, so the id of a create is not one that any create has used, and the rule
  @{text sip_alone} requires the id of a create to be outside @{text system_created}. A retried
  create gets a new id. The fix is a change to the Java; at the pinned commit the id comes from the
  request, so a retry reuses it.

  A11 (JAVA-10) is the guard on the index ids of the same event: the rule @{text sip_alone} also
  requires the indices of the shards of a create to avoid the containers that the delete in flight
  will drop (@{text delete_dropped_indices}) and the containers that a removal still has to drop
  (@{text removal_dropped_indices}). At the pinned commit a create resolves an index id against the
  safe data, which still names an index that a running delete is about to remove, so the model
  needs this guard to be assumed fixed in the Java. The guards remove steps only.
\<close>

definition event_snapshots :: "sip_event option \<Rightarrow> snapshot_id set"
  where "event_snapshots event =
    (case event of
       Some (Create_snapshot snapshot_id _) \<Rightarrow> {snapshot_id}
     | _ \<Rightarrow> {})"

text \<open>
  The index ids that an event of the master introduces: the indices of the shards of a create.
\<close>

definition event_indices :: "sip_event option \<Rightarrow> index_id set"
  where "event_indices event =
    (case event of
       Some (Create_snapshot _ keys) \<Rightarrow> fst ` keys
     | _ \<Rightarrow> {})"

text \<open>
  The index ids of the containers that hold a blob.
\<close>

definition present_indices :: "repository_blob_store \<Rightarrow> index_id set"
  where "present_indices repository_store =
    {index. \<exists>blob_name. repository_store blob_name \<noteq> None \<and> blob_index blob_name = Some index}"

text \<open>
  The index containers that the delete in flight will drop, as far as the delete has fixed them
  (JAVA-10, A11). The delete drops a listed container that the new data does not name
  (@{const removed_containers}). Once it has listed the containers (@{text Rewrite_shards}) the
  set is the listing without the indices of the data without the targets; before that, the
  listing is not known, and the model takes the containers that are present now, without the
  indices of the data that the delete read (or will read, at the expected generation) without the
  targets. After the new data is built, and after it is reported, the set is fixed. A model of a
  delete that does not exist is empty.
\<close>

definition remaining_indices ::
  "snapshot_id set \<Rightarrow> repository_data \<Rightarrow> index_id set"
  where "remaining_indices targets old =
    data_indices (remove_snapshots targets (\<lambda>shard_key. None) old)"

definition delete_dropped_indices :: "repository_blob_store \<Rightarrow> delete_local \<Rightarrow> index_id set"
  where "delete_dropped_indices repository_store position =
    (case position of
       None \<Rightarrow> {}
     | Some (List_root_blobs targets expected) \<Rightarrow>
         present_indices repository_store
           - (case repository_data_at repository_store expected of
                Some old \<Rightarrow> remaining_indices targets old
              | None \<Rightarrow> {})
     | Some (Read_old_data targets expected root_blobs) \<Rightarrow>
         present_indices repository_store
           - (case repository_data_at repository_store expected of
                Some old \<Rightarrow> remaining_indices targets old
              | None \<Rightarrow> {})
     | Some (List_index_containers targets expected root_blobs old) \<Rightarrow>
         present_indices repository_store - remaining_indices targets old
     | Some (Rewrite_shards run rewrite_map) \<Rightarrow>
         run_containers run - remaining_indices (run_targets run) (run_old run)
     | Some (Await_publication run rewrite_map new_data) \<Rightarrow>
         removed_containers new_data (run_containers run)
     | Some (Report_deleted run rewrite_map new_data published removals) \<Rightarrow> snd removals
     | Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> snd removals)"

text \<open>
  Between the moment the master has started a delete (its entry is @{const Delete_started}) and the
  moment the delete has its request, a create can resolve an index id against the safe data. The
  delete will read that data (the master's safe generation is the one it expects) and drop what it
  has no snapshot for, so the guard of that interval is the same expression as at the start of the
  delete, for the targets of the started entry.
\<close>

definition started_delete_dropped_indices :: "repository_blob_store \<Rightarrow> sip_state \<Rightarrow> index_id set"
  where "started_delete_dropped_indices repository_store state =
    (\<Union>deletion \<in> {deletion \<in> set (deletions state). deletion_state deletion = Delete_started}.
       present_indices repository_store
         - (case repository_data_at repository_store (safe_generation state) of
              Some old \<Rightarrow> remaining_indices (deletion_snapshots deletion) old
            | None \<Rightarrow> {}))"

definition delete_guard_indices ::
  "repository_blob_store \<Rightarrow> sip_state \<Rightarrow> delete_local \<Rightarrow> index_id set"
  where "delete_guard_indices repository_store state position =
    (case position of
       None \<Rightarrow> started_delete_dropped_indices repository_store state
     | Some _ \<Rightarrow> delete_dropped_indices repository_store position)"

text \<open>
  The index containers that a removal still has to drop.
\<close>

definition removal_dropped_indices :: "removal_local \<Rightarrow> index_id set"
  where "removal_dropped_indices local =
    (\<Union>record \<in> ran (removal_records local). removal_containers_left record)"

text \<open>
  The result that the master records when it accepts a shard's report: the generation the shard
  reported, for the snapshot and the shard.
\<close>

definition record_shard_result ::
  "shard_snapshot_result \<Rightarrow> (snapshot_id \<Rightarrow> shard_results) \<Rightarrow> (snapshot_id \<Rightarrow> shard_results)"
  where "record_shard_result result results =
    (case result of
       Shard_snapshot_result
           reported_snapshot
           reported_index
           reported_shard
           (Shard_snapshot_success reported) \<Rightarrow>
         results(reported_snapshot := (results reported_snapshot)((reported_index, reported_shard) \<mapsto> reported))
     | _ \<Rightarrow> results)"

subsection \<open>The step relation\<close>

inductive system_step :: "component set \<Rightarrow> system \<Rightarrow> system \<Rightarrow> bool"
  where
    sip_alone:
      "\<lbrakk> sip_step (system_sip sys) event sip_after;
         sip_local_event (system_sip sys) event;
         event_snapshots event \<inter> system_created sys = {};
         event_indices event
           \<inter> (delete_guard_indices
                  (system_store (system_common sys))
                  (system_sip sys)
                  (system_delete sys)
                \<union> removal_dropped_indices (system_removal sys))
       =
        {};
         sys' = sys\<lparr>
           system_sip     := sip_after,
           system_created := system_created sys \<union> event_snapshots event
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Sip_component} sys sys'"
  | publish_markers:
      "\<lbrakk> marker_entry \<in> set (entries (system_sip sys));
         shards marker_entry (marker_index, marker_shard) = Some (Snapshots_In_Progress.Shard_init marker_previous);
         sys' = sys\<lparr>system_common := (system_common sys)\<lparr>system_markers :=
                   insert (Init_marker
                               (snapshot marker_entry)
                               marker_index
                               marker_shard
                               marker_previous)
                     (system_markers (system_common sys))\<rparr>\<rparr> \<rbrakk> \<Longrightarrow>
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
           system_common := (shard_inject shared_after (system_common sys))\<lparr>
             system_results := record_shard_result result (system_results (system_common sys))\<rparr>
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
             (Some (Root_answered result))
             root_after shared_after;
         finalizer_step
             (system_finalize sys)
             (finalize_view (system_common sys))
             (Some (Root_published result))
             finalize_after (finalize_view (system_common sys));
         sys' = sys\<lparr>
           system_root     := root_after,
           system_finalize := finalize_after,
           system_common   := root_inject shared_after (system_common sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Root_component, Finalize_component} sys sys'"
  | finalize_report:
      "\<lbrakk> finalizer_step
             (system_finalize sys)
             (finalize_view (system_common sys))
             (Some (Finalize_reported response))
             finalize_after (finalize_view (system_common sys));
         sip_step (system_sip sys) (Some (Receive_finalize_response response)) sip_after;
         sys' = sys\<lparr>system_sip := sip_after, system_finalize := finalize_after\<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Finalize_component, Sip_component} sys sys'"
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
             (Some (Root_answered result))
             root_after shared_after;
         delete_step
             (system_delete sys)
             (delete_view (system_common sys))
             (Some (Delete_published result))
             delete_after (delete_view (system_common sys));
         sys' = sys\<lparr>
           system_root   := root_after,
           system_delete := delete_after,
           system_common := root_inject shared_after (system_common sys)
         \<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Root_component, Delete_component} sys sys'"
  | delete_report:
      "\<lbrakk> delete_step
             (system_delete sys)
             (delete_view (system_common sys))
             (Some (Delete_reported (Delete_done reported_generation reported_shards)))
             delete_after (delete_view (system_common sys));
         sip_step (system_sip sys) (Some (Receive_delete_done reported_generation reported_shards)) sip_after;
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
         sys' = sys\<lparr>system_sip := sip_after, system_restore := restore_after\<rparr> \<rbrakk> \<Longrightarrow>
       system_step {Restore_component, Sip_component} sys sys'"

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
