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
    \<and> system_created sys = {}
    \<and> system_minted_indices sys = {}"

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
  The index ids a create may take: each is an id of the safe data, an id of an entry in flight, or
  fresh (never minted, A3 for index ids). A create does not run between the commit of a root
  generation in the register and the master's update of its safe generation.
\<close>

definition create_indices_ok :: "system \<Rightarrow> sip_event option \<Rightarrow> bool"
  where "create_indices_ok sys event =
    ((\<forall>index \<in> event_indices event.
        index \<in> safe_data_indices (system_store (system_common sys)) (safe_generation (system_sip sys))
        \<or> index \<in> entry_indices (system_sip sys)
        \<or> index \<notin> system_minted_indices sys)
     \<and> (event_indices event \<noteq> {}
         \<longrightarrow> generation (system_metadata (system_common sys)) = safe_generation (system_sip sys)))"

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

text \<open>
  The data that a restore resolves its snapshot in is the repository data of the master's safe
  generation, the data current when the restore is started (RS-R5, the generation of
  @{text restore_start} fixed by the composition). A restore that is new in a step (a record that
  is not in the restores before) holds the data at the safe generation, and the restore is not
  started between the commit of a root generation in the register and the master's update of its
  safe generation, as for a create (@{text create_indices_ok}): the commit and the update are one
  cluster-state task in the Java.
\<close>

definition restore_starts_safe :: "system \<Rightarrow> restore_local \<Rightarrow> bool"
  where "restore_starts_safe sys restore_after =
    (\<forall>key run. restore_runs restore_after key = Some run
       \<longrightarrow> restore_runs (system_restore sys) key \<noteq> Some run
       \<longrightarrow> repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
             = Some (restore_run_data run)
         \<and> generation (system_metadata (system_common sys)) = safe_generation (system_sip sys))"

subsection \<open>The step relation\<close>

inductive system_step :: "component set \<Rightarrow> system \<Rightarrow> system \<Rightarrow> bool"
  where
    sip_alone:
      "\<lbrakk> sip_step (system_sip sys) event sip_after;
         sip_local_event (system_sip sys) event;
         event_snapshots event \<inter> system_created sys = {};
         create_indices_ok sys event;
         sys' = sys\<lparr>
           system_sip            := sip_after,
           system_created        := system_created sys \<union> event_snapshots event,
           system_minted_indices := system_minted_indices sys \<union> event_indices event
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
             (Some (Delete_published result (entry_indices (system_sip sys))))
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
         restore_starts_safe sys restore_after;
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
