theory Shard_Failure
  imports Cluster_State Replication_Tracker
begin

section \<open>Shard copy failure\<close>

text \<open>
  Fail one shard copy (M33): remove it from serving / in-sync sets and record
  failure via cluster-state RMW. Characterizes that a failed copy does not keep
  silently serving.
\<close>

text \<open>
  M94: the routing view carries the shard's primary term
  (\<^verbatim>\<open>IndexMetadata.primaryTerm\<close>), which the master bumps when it initializes
  a primary (M97) or an active primary fails (M99).

  M95: it also carries the target of the primary's relocation, if any. The
  target is assigned but not serving (Java: an initializing relocation target)
  until the master starts it.
\<close>

record shard_routing_view =
  srv_assigned :: "allocation_id set"
  srv_serving :: "allocation_id set"
  srv_failed :: "allocation_id set"
  srv_primary :: "allocation_id option"
  srv_primary_term :: primary_term
  srv_relocation_target :: "allocation_id option"
  srv_tracker :: replication_tracker
  srv_cluster :: cluster_state_register

definition shard_routing_initial ::
  "seq_no \<Rightarrow> cluster_state \<Rightarrow> primary_term \<Rightarrow> shard_routing_view"
  where
  "shard_routing_initial initial_gcp initial_cs term =
     \<lparr>
       srv_assigned = {},
       srv_serving = {},
       srv_failed  = {},
       srv_primary = None,
       srv_primary_term = term,
       srv_relocation_target = None,
       srv_tracker = replication_tracker_initial initial_gcp,
       srv_cluster = \<lparr>cluster_state_value = initial_cs\<rparr>
     \<rparr>"

text \<open>
  When a copy leaves the routing, Java \<^verbatim>\<open>RoutingNodes.failShard\<close>
  (\<^verbatim>\<open>RoutingNodes.java:623-719\<close>) also removes the target of a relocating
  primary, and cancels the relocation whose target it is. M96: failing the
  primary first fails every initializing replica, whose recovery source it was
  (\<^verbatim>\<open>:637-663\<close>).
\<close>

definition copies_failed_with :: "allocation_id \<Rightarrow> shard_routing_view \<Rightarrow> allocation_id set" where
  "copies_failed_with aid st =
     (if srv_primary st = Some aid
      then set_option (srv_relocation_target st)
           \<union> (srv_assigned st - srv_serving st - srv_failed st - {aid})
      else {})"

definition relocation_after_removal ::
  "allocation_id \<Rightarrow> shard_routing_view \<Rightarrow> allocation_id option"
  where
  "relocation_after_removal aid st =
     (if srv_primary st = Some aid \<or> srv_relocation_target st = Some aid then None
      else srv_relocation_target st)"

definition remove_from_in_sync ::
  "allocation_id \<Rightarrow> replication_tracker \<Rightarrow> replication_tracker"
  where
  "remove_from_in_sync aid tracker =
     tracker\<lparr>
       rt_in_sync           := rt_in_sync tracker - {aid},
       rt_local_checkpoints := (rt_local_checkpoints tracker)(aid := None),
       rt_pending_in_sync   := rt_pending_in_sync tracker - {aid}
     \<rparr>"

text \<open>
  M97: the master never writes an empty in-sync set once it is non-empty,
  and keeps the id of a failed active primary when no other copy is active
  (\<^verbatim>\<open>IndexMetadataUpdater.updateInSyncAllocations\<close>,
  \<^verbatim>\<open>IndexMetadataUpdater.java:262-276\<close>). Otherwise the copy leaves the set, as
  for a failure marked stale (\<^verbatim>\<open>AllocationService.applyFailedShards\<close>).
\<close>

definition in_sync_after_removal ::
  "allocation_id \<Rightarrow> shard_routing_view \<Rightarrow> replication_tracker"
  where
  "in_sync_after_removal aid st =
     (if rt_in_sync (srv_tracker st) \<subseteq> {aid}
         \<or> (srv_primary st = Some aid \<and> srv_serving st = {aid})
      then srv_tracker st
      else remove_from_in_sync aid (srv_tracker st))"

lemma in_sync_after_removal_subset:
  "rt_in_sync (in_sync_after_removal aid st) \<subseteq> rt_in_sync (srv_tracker st)"
  by (auto simp: in_sync_after_removal_def remove_from_in_sync_def)

lemma in_sync_after_removal_keeps:
  "rt_in_sync (srv_tracker st) - {aid} \<subseteq> rt_in_sync (in_sync_after_removal aid st)"
  by (auto simp: in_sync_after_removal_def remove_from_in_sync_def)

lemma in_sync_after_removal_nonempty:
  "rt_in_sync (srv_tracker st) \<noteq> {} \<Longrightarrow> rt_in_sync (in_sync_after_removal aid st) \<noteq> {}"
  by (auto simp: in_sync_after_removal_def remove_from_in_sync_def)

definition fail_shard_copy ::
  "allocation_id \<Rightarrow> cluster_state_modify \<Rightarrow> cluster_state_outcome \<Rightarrow>
     shard_routing_view \<Rightarrow> shard_routing_view"
  where
  "fail_shard_copy aid modify_step outcome st =
     (if aid \<notin> srv_assigned st \<or> aid \<in> srv_failed st then st
      else if \<not> cluster_state_rmw_allowed
                  (cluster_state_value (srv_cluster st)) modify_step outcome
           then st
      else if outcome = Cluster_state_failed \<or> outcome = Cluster_state_thrown
           then st
      else
        st\<lparr>
          srv_serving := srv_serving st - insert aid (copies_failed_with aid st),
          srv_failed  := insert aid (srv_failed st) \<union> copies_failed_with aid st,
          srv_primary :=
            (if srv_primary st = Some aid then None else srv_primary st),
          srv_relocation_target := relocation_after_removal aid st,
          srv_tracker := in_sync_after_removal aid st,
          srv_cluster :=
            srv_cluster st\<lparr>cluster_state_value :=
              apply_cluster_state_rmw
                (cluster_state_value (srv_cluster st)) modify_step outcome\<rparr>
        \<rparr>)"

definition shard_copy_may_serve ::
  "shard_routing_view \<Rightarrow> allocation_id \<Rightarrow> bool"
  where
  "shard_copy_may_serve st aid \<longleftrightarrow>
     aid \<in> srv_serving st \<and> aid \<notin> srv_failed st"

lemma fail_removes_from_serving:
  assumes "aid \<in> srv_assigned st"
    and "aid \<notin> srv_failed st"
    and "cluster_state_rmw_allowed
           (cluster_state_value (srv_cluster st))
           modify_step
           (Cluster_state_success new_state)"
  shows "aid \<notin> srv_serving
           (fail_shard_copy aid modify_step (Cluster_state_success new_state) st)"
    and "aid \<in> srv_failed
           (fail_shard_copy aid modify_step (Cluster_state_success new_state) st)"
  using assms by (simp_all add: fail_shard_copy_def)

lemma fail_implies_not_serving:
  assumes "aid \<in> srv_assigned st"
    and "aid \<notin> srv_failed st"
    and "cluster_state_rmw_allowed
           (cluster_state_value (srv_cluster st))
           modify_step
           (Cluster_state_success new_state)"
  shows "\<not> shard_copy_may_serve
           (fail_shard_copy aid modify_step (Cluster_state_success new_state) st)
           aid"
  using assms
  by (simp add: shard_copy_may_serve_def fail_shard_copy_def)

lemma fail_clears_primary_if_same:
  assumes "aid \<in> srv_assigned st"
    and "aid \<notin> srv_failed st"
    and "srv_primary st = Some aid"
    and "cluster_state_rmw_allowed
           (cluster_state_value (srv_cluster st))
           modify_step
           (Cluster_state_success new_state)"
  shows "srv_primary
           (fail_shard_copy aid modify_step (Cluster_state_success new_state) st) =
         None"
  using assms by (simp add: fail_shard_copy_def)

lemma fail_removes_from_in_sync:
  assumes "aid \<in> srv_assigned st"
    and "aid \<notin> srv_failed st"
    and "cluster_state_rmw_allowed
           (cluster_state_value (srv_cluster st))
           modify_step
           (Cluster_state_success new_state)"
    and "\<not> rt_in_sync (srv_tracker st) \<subseteq> {aid}"
    and "\<not> (srv_primary st = Some aid \<and> srv_serving st = {aid})"
  shows "aid \<notin> rt_in_sync
           (srv_tracker
              (fail_shard_copy aid modify_step
                 (Cluster_state_success new_state) st))"
  using assms
  by (auto simp: fail_shard_copy_def in_sync_after_removal_def remove_from_in_sync_def)

lemma fail_shard_copy_in_sync_nonempty:
  "rt_in_sync (srv_tracker st) \<noteq> {} \<Longrightarrow>
   rt_in_sync (srv_tracker (fail_shard_copy aid modify_step outcome st)) \<noteq> {}"
  using in_sync_after_removal_nonempty[of st aid] by (simp add: fail_shard_copy_def)

lemma fail_shard_copy_serving_in_sync:
  "srv_serving st \<subseteq> rt_in_sync (srv_tracker st) \<Longrightarrow>
   srv_serving (fail_shard_copy aid modify_step outcome st)
     \<subseteq> rt_in_sync (srv_tracker (fail_shard_copy aid modify_step outcome st))"
  using in_sync_after_removal_keeps[of st aid] by (auto simp: fail_shard_copy_def)

lemma fail_failed_or_thrown_noop:
  assumes "outcome = Cluster_state_failed \<or> outcome = Cluster_state_thrown"
  shows "fail_shard_copy aid modify_step outcome st = st"
  using assms by (auto simp: fail_shard_copy_def)

lemma remove_from_in_sync_not_member:
  "aid \<notin> rt_in_sync (remove_from_in_sync aid tracker)"
  by (simp add: remove_from_in_sync_def)

subsection \<open>Unassign shard (M35)\<close>

text \<open>
  Remove an assignment from routing without necessarily marking failed:
  copy leaves assigned / serving sets, and the in-sync set as for a failure
  (cluster RMW). Java removes only replicas this way
  (\<^verbatim>\<open>IndexRoutingTable.java:692-720\<close>, \<^verbatim>\<open>:712\<close>); a primary leaves the
  routing only by failing, so the system step takes a copy other than the
  routing's primary (M99).
\<close>

definition unassign_shard_copy ::
  "allocation_id \<Rightarrow> cluster_state_modify \<Rightarrow> cluster_state_outcome \<Rightarrow>
     shard_routing_view \<Rightarrow> shard_routing_view"
  where
  "unassign_shard_copy aid modify_step outcome st =
     (if aid \<notin> srv_assigned st then st
      else if \<not> cluster_state_rmw_allowed
                  (cluster_state_value (srv_cluster st)) modify_step outcome
           then st
      else if outcome = Cluster_state_failed \<or> outcome = Cluster_state_thrown
           then st
      else
        st\<lparr>
          srv_assigned := srv_assigned st - insert aid (copies_failed_with aid st),
          srv_serving  := srv_serving st - insert aid (copies_failed_with aid st),
          srv_primary :=
            (if srv_primary st = Some aid then None else srv_primary st),
          srv_relocation_target := relocation_after_removal aid st,
          srv_tracker := in_sync_after_removal aid st,
          srv_cluster :=
            srv_cluster st\<lparr>cluster_state_value :=
              apply_cluster_state_rmw
                (cluster_state_value (srv_cluster st)) modify_step outcome\<rparr>
        \<rparr>)"

lemma unassign_leaves_serving:
  assumes "aid \<in> srv_assigned st"
    and "cluster_state_rmw_allowed
           (cluster_state_value (srv_cluster st))
           modify_step
           (Cluster_state_success new_state)"
  shows "aid \<notin> srv_assigned
           (unassign_shard_copy aid modify_step
              (Cluster_state_success new_state) st)"
    and "aid \<notin> srv_serving
           (unassign_shard_copy aid modify_step
              (Cluster_state_success new_state) st)"
    and "\<not> shard_copy_may_serve
           (unassign_shard_copy aid modify_step
              (Cluster_state_success new_state) st)
           aid"
  using assms
  by (simp_all add: unassign_shard_copy_def shard_copy_may_serve_def)

lemma unassign_failed_or_thrown_noop:
  assumes "outcome = Cluster_state_failed \<or> outcome = Cluster_state_thrown"
  shows "unassign_shard_copy aid modify_step outcome st = st"
  using assms by (auto simp: unassign_shard_copy_def)

lemma unassign_shard_copy_in_sync:
  "rt_in_sync (srv_tracker st) \<noteq> {} \<Longrightarrow>
   rt_in_sync (srv_tracker (unassign_shard_copy aid modify_step outcome st)) \<noteq> {}"
  "srv_serving st \<subseteq> rt_in_sync (srv_tracker st) \<Longrightarrow>
   srv_serving (unassign_shard_copy aid modify_step outcome st)
     \<subseteq> rt_in_sync (srv_tracker (unassign_shard_copy aid modify_step outcome st))"
  using in_sync_after_removal_nonempty[of st aid] in_sync_after_removal_keeps[of st aid]
  by (auto simp: unassign_shard_copy_def)

subsection \<open>Replica allocation (M96)\<close>

text \<open>
  Once the primary is active (\<^verbatim>\<open>ReplicaAfterPrimaryActiveAllocationDecider\<close>,
  \<^verbatim>\<open>ReplicaAfterPrimaryActiveAllocationDecider.java:29-38\<close>) the master
  initializes a replica with a fresh allocation id
  (\<^verbatim>\<open>RoutingNodes.initializeShard\<close>, \<^verbatim>\<open>RoutingNodes.java:467-488\<close>;
  \<^verbatim>\<open>ShardRouting.initialize\<close>, \<^verbatim>\<open>ShardRouting.java:526-534\<close>). The copy is
  initializing until the master starts it, which adds its id to the in-sync set
  (\<^verbatim>\<open>RoutingNodes.startShard\<close>, \<^verbatim>\<open>RoutingNodes.java:552-559\<close>;
  \<^verbatim>\<open>IndexMetadataUpdater.shardStarted\<close>, \<^verbatim>\<open>IndexMetadataUpdater.java:71\<close>). This
  replaces M36's \<open>reassign_shard_copy\<close>, which made a new copy serving and
  in-sync at once.
\<close>

definition initialize_replica :: "allocation_id \<Rightarrow> shard_routing_view \<Rightarrow> shard_routing_view" where
  "initialize_replica aid st = st\<lparr>srv_assigned := insert aid (srv_assigned st)\<rparr>"

definition start_replica :: "allocation_id \<Rightarrow> shard_routing_view \<Rightarrow> shard_routing_view" where
  "start_replica aid st =
     st\<lparr>srv_serving := insert aid (srv_serving st),
        srv_tracker := add_in_sync aid (srv_tracker st)\<rparr>"

lemma initialize_replica_fields [simp]:
  "srv_assigned (initialize_replica aid st) = insert aid (srv_assigned st)"
  "srv_serving (initialize_replica aid st) = srv_serving st"
  "srv_failed (initialize_replica aid st) = srv_failed st"
  "srv_primary (initialize_replica aid st) = srv_primary st"
  "srv_primary_term (initialize_replica aid st) = srv_primary_term st"
  "srv_relocation_target (initialize_replica aid st) = srv_relocation_target st"
  "srv_tracker (initialize_replica aid st) = srv_tracker st"
  "srv_cluster (initialize_replica aid st) = srv_cluster st"
  by (simp_all add: initialize_replica_def)

lemma start_replica_fields [simp]:
  "srv_assigned (start_replica aid st) = srv_assigned st"
  "srv_serving (start_replica aid st) = insert aid (srv_serving st)"
  "srv_failed (start_replica aid st) = srv_failed st"
  "srv_primary (start_replica aid st) = srv_primary st"
  "srv_primary_term (start_replica aid st) = srv_primary_term st"
  "srv_relocation_target (start_replica aid st) = srv_relocation_target st"
  "rt_in_sync (srv_tracker (start_replica aid st)) = insert aid (rt_in_sync (srv_tracker st))"
  "srv_cluster (start_replica aid st) = srv_cluster st"
  by (simp_all add: start_replica_def add_in_sync_def clear_pending_in_sync_def)

subsection \<open>Primary allocation (M97)\<close>

text \<open>
  With no primary and no active copy, the master initializes a copy with a
  fresh allocation id as the primary (\<^verbatim>\<open>RoutingNodes.initializeShard\<close>) and
  bumps the primary term (\<^verbatim>\<open>IndexMetadataUpdater.shardInitialized\<close>,
  \<^verbatim>\<open>IndexMetadataUpdater.java:53-56\<close>). The master starts it with
  \<^const>\<open>start_replica\<close>, the start of any initializing copy
  (\<^verbatim>\<open>RoutingNodes.startShard\<close>).
\<close>

definition initialize_primary :: "allocation_id \<Rightarrow> shard_routing_view \<Rightarrow> shard_routing_view" where
  "initialize_primary aid st =
     st\<lparr>srv_assigned := insert aid (srv_assigned st), srv_primary := Some aid,
        srv_primary_term := Suc (srv_primary_term st)\<rparr>"

lemma initialize_primary_fields [simp]:
  "srv_assigned (initialize_primary aid st) = insert aid (srv_assigned st)"
  "srv_serving (initialize_primary aid st) = srv_serving st"
  "srv_failed (initialize_primary aid st) = srv_failed st"
  "srv_primary (initialize_primary aid st) = Some aid"
  "srv_primary_term (initialize_primary aid st) = Suc (srv_primary_term st)"
  "srv_relocation_target (initialize_primary aid st) = srv_relocation_target st"
  "srv_tracker (initialize_primary aid st) = srv_tracker st"
  "srv_cluster (initialize_primary aid st) = srv_cluster st"
  by (simp_all add: initialize_primary_def)

text \<open>
  M102: with an in-sync set but no active copy, the master allocates the
  primary to a node that holds an in-sync copy, from that copy's store and
  under its allocation id (\<^verbatim>\<open>PrimaryShardAllocator\<close>,
  \<^verbatim>\<open>PrimaryShardAllocator.java:60-66, 103-123, 162\<close>;
  \<^verbatim>\<open>RoutingNodes.initializeShard\<close>, \<^verbatim>\<open>RoutingNodes.java:467-478\<close>;
  \<^verbatim>\<open>ShardRouting.initialize\<close>, \<^verbatim>\<open>ShardRouting.java:526-533\<close>). The id is
  initializing again, so it is no longer failed, and the term rises as for any
  initialized primary.
\<close>

definition initialize_existing_primary ::
  "allocation_id \<Rightarrow> shard_routing_view \<Rightarrow> shard_routing_view"
  where
  "initialize_existing_primary aid st =
     st\<lparr>srv_assigned := insert aid (srv_assigned st), srv_failed := srv_failed st - {aid},
        srv_primary := Some aid, srv_primary_term := Suc (srv_primary_term st)\<rparr>"

lemma initialize_existing_primary_fields [simp]:
  "srv_assigned (initialize_existing_primary aid st) = insert aid (srv_assigned st)"
  "srv_serving (initialize_existing_primary aid st) = srv_serving st"
  "srv_failed (initialize_existing_primary aid st) = srv_failed st - {aid}"
  "srv_primary (initialize_existing_primary aid st) = Some aid"
  "srv_primary_term (initialize_existing_primary aid st) = Suc (srv_primary_term st)"
  "srv_relocation_target (initialize_existing_primary aid st) = srv_relocation_target st"
  "srv_tracker (initialize_existing_primary aid st) = srv_tracker st"
  "srv_cluster (initialize_existing_primary aid st) = srv_cluster st"
  by (simp_all add: initialize_existing_primary_def)

subsection \<open>Primary relocation (M95)\<close>

text \<open>
  Java \<^verbatim>\<open>RoutingNodes.relocateShard\<close> (\<^verbatim>\<open>RoutingNodes.java:519-541\<close>) moves
  a started shard to relocating and assigns an initializing target with a fresh
  allocation id. \<^verbatim>\<open>RoutingNodes.startShard\<close> (\<^verbatim>\<open>RoutingNodes.java:552-572\<close>)
  starts the target and removes the source; \<^verbatim>\<open>IndexMetadataUpdater\<close> adds the
  target's id to the in-sync set (\<^verbatim>\<open>shardStarted\<close>, line 71) and removes the
  source's (\<^verbatim>\<open>relocationCompleted\<close>, lines 102-103). The primary term does not
  change.
\<close>

definition start_primary_relocation ::
  "allocation_id \<Rightarrow> shard_routing_view \<Rightarrow> shard_routing_view"
  where
  "start_primary_relocation target st =
     st\<lparr>srv_assigned := insert target (srv_assigned st),
        srv_relocation_target := Some target\<rparr>"

definition complete_primary_relocation :: "shard_routing_view \<Rightarrow> shard_routing_view" where
  "complete_primary_relocation st =
     (case (srv_primary st, srv_relocation_target st) of
        (Some source, Some target) \<Rightarrow>
          st\<lparr>
            srv_primary := Some target,
            srv_assigned := srv_assigned st - {source},
            srv_serving := insert target (srv_serving st - {source}),
            srv_relocation_target := None,
            srv_tracker := add_in_sync target (remove_from_in_sync source (srv_tracker st))
          \<rparr>
      | _ \<Rightarrow> st)"

lemma complete_primary_relocation_fields:
  assumes "srv_primary st = Some source"
    and "srv_relocation_target st = Some target"
  shows "srv_primary (complete_primary_relocation st) = Some target"
    and "srv_assigned (complete_primary_relocation st) = srv_assigned st - {source}"
    and "srv_serving (complete_primary_relocation st) = insert target (srv_serving st - {source})"
    and "srv_relocation_target (complete_primary_relocation st) = None"
    and "srv_primary_term (complete_primary_relocation st) = srv_primary_term st"
  using assms by (simp_all add: complete_primary_relocation_def)

lemma complete_primary_relocation_in_sync:
  "rt_in_sync (srv_tracker st) \<noteq> {} \<Longrightarrow>
   rt_in_sync (srv_tracker (complete_primary_relocation st)) \<noteq> {}"
  "srv_serving st \<subseteq> rt_in_sync (srv_tracker st) \<Longrightarrow>
   srv_serving (complete_primary_relocation st)
     \<subseteq> rt_in_sync (srv_tracker (complete_primary_relocation st))"
  by (auto simp: complete_primary_relocation_def add_in_sync_def clear_pending_in_sync_def
                 remove_from_in_sync_def split: option.splits)

lemma complete_primary_relocation_term:
  "srv_primary_term (complete_primary_relocation st) = srv_primary_term st"
  by (simp add: complete_primary_relocation_def split: option.splits)

lemma routing_term_unchanged [simp]:
  "srv_primary_term (fail_shard_copy aid modify_step outcome st) = srv_primary_term st"
  "srv_primary_term (unassign_shard_copy aid modify_step outcome st) = srv_primary_term st"
  "srv_primary_term (start_primary_relocation target st) = srv_primary_term st"
  by (simp_all add: fail_shard_copy_def unassign_shard_copy_def start_primary_relocation_def)

lemma removal_keeps_primary:
  "srv_primary (fail_shard_copy aid modify_step outcome st) = Some a \<Longrightarrow> srv_primary st = Some a"
  "srv_primary (unassign_shard_copy aid modify_step outcome st) = Some a \<Longrightarrow>
   srv_primary st = Some a"
  by (auto simp: fail_shard_copy_def unassign_shard_copy_def split: if_splits)

lemma fail_shard_copy_shrinks:
  "srv_serving (fail_shard_copy aid modify_step outcome st) \<subseteq> srv_serving st"
  "rt_in_sync (srv_tracker (fail_shard_copy aid modify_step outcome st))
     \<subseteq> rt_in_sync (srv_tracker st)"
  using in_sync_after_removal_subset[of aid st] by (auto simp: fail_shard_copy_def)

subsection \<open>Failure with promotion (M99)\<close>

text \<open>
  Java fails a copy and promotes a replica in one routing change
  (\<^verbatim>\<open>RoutingNodes.failShard\<close>, \<^verbatim>\<open>RoutingNodes.java:623-719\<close>). When the
  failed copy is the active primary,
  \<^verbatim>\<open>unassignPrimaryAndPromoteActiveReplicaIfExists\<close> (\<^verbatim>\<open>:705-707\<close>,
  \<^verbatim>\<open>:721-756\<close>) promotes an active replica if there is one. Java picks the
  replica on the newest node version (\<^verbatim>\<open>:410-427\<close>), which the model does not
  have, so any active in-sync copy may be promoted.
  \<^verbatim>\<open>IndexMetadataUpdater.shardFailed\<close> raises the term when an active primary
  fails, whether or not a replica is promoted, and not when an initializing
  one does (\<^verbatim>\<open>IndexMetadataUpdater.java:90-99\<close>). Java also promotes when an
  initializing primary fails (\<^verbatim>\<open>RoutingNodes.java:684-686\<close>), but no copy is
  active then: replicas are allocated only once the primary is active and fail
  with it. The caller names the copy to promote; if that copy cannot be
  promoted, another candidate is, so a copy is promoted exactly when Java
  promotes one.
\<close>

definition copy_failure_applies ::
  "allocation_id \<Rightarrow> cluster_state_modify \<Rightarrow> cluster_state_outcome \<Rightarrow>
     shard_routing_view \<Rightarrow> bool"
  where
  "copy_failure_applies aid modify_step outcome st \<longleftrightarrow>
     aid \<in> srv_assigned st \<and> aid \<notin> srv_failed st
     \<and> cluster_state_rmw_allowed (cluster_state_value (srv_cluster st)) modify_step outcome
     \<and> outcome \<noteq> Cluster_state_failed \<and> outcome \<noteq> Cluster_state_thrown"

definition active_primary_fails ::
  "allocation_id \<Rightarrow> cluster_state_modify \<Rightarrow> cluster_state_outcome \<Rightarrow>
     shard_routing_view \<Rightarrow> bool"
  where
  "active_primary_fails aid modify_step outcome st \<longleftrightarrow>
     copy_failure_applies aid modify_step outcome st
     \<and> srv_primary st = Some aid \<and> aid \<in> srv_serving st"

definition promotion_candidates :: "allocation_id \<Rightarrow> shard_routing_view \<Rightarrow> allocation_id set" where
  "promotion_candidates aid st =
     srv_serving st \<inter> rt_in_sync (srv_tracker st) - insert aid (srv_failed st)"

definition promoted_copy ::
  "allocation_id \<Rightarrow> allocation_id option \<Rightarrow> shard_routing_view \<Rightarrow> allocation_id option"
  where
  "promoted_copy aid choice st =
     (if promotion_candidates aid st = {} then None
      else if (\<exists>r. choice = Some r \<and> r \<in> promotion_candidates aid st) then choice
      else Some (SOME r. r \<in> promotion_candidates aid st))"

definition fail_and_promote ::
  "allocation_id \<Rightarrow> allocation_id option \<Rightarrow> cluster_state_modify \<Rightarrow> cluster_state_outcome \<Rightarrow>
     shard_routing_view \<Rightarrow> shard_routing_view"
  where
  "fail_and_promote aid choice modify_step outcome st =
     (if active_primary_fails aid modify_step outcome st
      then (fail_shard_copy aid modify_step outcome st)\<lparr>
             srv_primary := promoted_copy aid choice st,
             srv_primary_term := Suc (srv_primary_term st)\<rparr>
      else fail_shard_copy aid modify_step outcome st)"

lemma promoted_copy_candidate:
  assumes "promoted_copy aid choice st = Some r"
  shows "r \<in> promotion_candidates aid st"
proof (cases "promotion_candidates aid st = {}")
  case True
  with assms show ?thesis by (simp add: promoted_copy_def)
next
  case False
  then obtain x where x: "x \<in> promotion_candidates aid st" by blast
  show ?thesis
  proof (cases "\<exists>r'. choice = Some r' \<and> r' \<in> promotion_candidates aid st")
    case True
    with assms False show ?thesis by (auto simp: promoted_copy_def)
  next
    case none: False
    with assms False have "r = (SOME r. r \<in> promotion_candidates aid st)"
      by (simp add: promoted_copy_def)
    with x show ?thesis using someI[of "\<lambda>r. r \<in> promotion_candidates aid st" x] by simp
  qed
qed

lemma promoted_copy_None:
  "promoted_copy aid choice st = None \<longleftrightarrow> promotion_candidates aid st = {}"
  by (auto simp: promoted_copy_def)

lemma promoted_copy_named:
  "r \<in> promotion_candidates aid st \<Longrightarrow> promoted_copy aid (Some r) st = Some r"
  by (auto simp: promoted_copy_def)

lemma fail_and_promote_fields [simp]:
  "srv_assigned (fail_and_promote aid choice modify_step outcome st) =
     srv_assigned (fail_shard_copy aid modify_step outcome st)"
  "srv_serving (fail_and_promote aid choice modify_step outcome st) =
     srv_serving (fail_shard_copy aid modify_step outcome st)"
  "srv_failed (fail_and_promote aid choice modify_step outcome st) =
     srv_failed (fail_shard_copy aid modify_step outcome st)"
  "srv_relocation_target (fail_and_promote aid choice modify_step outcome st) =
     srv_relocation_target (fail_shard_copy aid modify_step outcome st)"
  "srv_tracker (fail_and_promote aid choice modify_step outcome st) =
     srv_tracker (fail_shard_copy aid modify_step outcome st)"
  "srv_cluster (fail_and_promote aid choice modify_step outcome st) =
     srv_cluster (fail_shard_copy aid modify_step outcome st)"
  by (simp_all add: fail_and_promote_def)

lemma fail_and_promote_primary:
  "srv_primary (fail_and_promote aid choice modify_step outcome st) =
     (if active_primary_fails aid modify_step outcome st then promoted_copy aid choice st
      else srv_primary (fail_shard_copy aid modify_step outcome st))"
  "srv_primary_term (fail_and_promote aid choice modify_step outcome st) =
     (if active_primary_fails aid modify_step outcome st then Suc (srv_primary_term st)
      else srv_primary_term st)"
  by (simp_all add: fail_and_promote_def)

lemma fail_and_promote_term:
  "srv_primary_term st \<le> srv_primary_term (fail_and_promote aid choice modify_step outcome st)"
  "srv_primary_term (fail_and_promote aid choice modify_step outcome st) \<le>
     Suc (srv_primary_term st)"
  by (simp_all add: fail_and_promote_primary(2))

lemma fail_and_promote_in_sync:
  "rt_in_sync (srv_tracker st) \<noteq> {} \<Longrightarrow>
   rt_in_sync (srv_tracker (fail_and_promote aid choice modify_step outcome st)) \<noteq> {}"
  "srv_serving st \<subseteq> rt_in_sync (srv_tracker st) \<Longrightarrow>
   srv_serving (fail_and_promote aid choice modify_step outcome st)
     \<subseteq> rt_in_sync (srv_tracker (fail_and_promote aid choice modify_step outcome st))"
  using fail_shard_copy_in_sync_nonempty[of st aid modify_step outcome]
    fail_shard_copy_serving_in_sync[of st aid modify_step outcome]
  by simp_all

lemma fail_and_promote_new_primary:
  assumes "srv_primary (fail_and_promote aid choice modify_step outcome st) = Some a"
    and "srv_primary st \<noteq> Some a"
  shows "a \<in> srv_serving st \<and> a \<in> rt_in_sync (srv_tracker st)
         \<and> srv_primary_term (fail_and_promote aid choice modify_step outcome st) =
             Suc (srv_primary_term st)"
proof (cases "active_primary_fails aid modify_step outcome st")
  case True
  with assms(1) have "promoted_copy aid choice st = Some a"
    by (simp add: fail_and_promote_primary(1))
  then have "a \<in> promotion_candidates aid st" by (rule promoted_copy_candidate)
  with True show ?thesis
    by (simp add: promotion_candidates_def fail_and_promote_primary(2))
next
  case False
  with assms(1) have "srv_primary (fail_shard_copy aid modify_step outcome st) = Some a"
    by (simp add: fail_and_promote_primary(1))
  then have "srv_primary st = Some a" by (rule removal_keeps_primary(1))
  with assms(2) show ?thesis by simp
qed

subsection \<open>Node failure (M34, M99)\<close>

text \<open>
  Lose every shard copy hosted on a node: for each allocation id on that node
  (presented as a list), apply \<^const>\<open>fail_and_promote\<close>, with the caller's
  choice of copy to promote if that id is the failing primary. Java fails the
  copies of departed nodes one at a time in one routing change
  (\<^verbatim>\<open>AllocationService.disassociateDeadNodes\<close>,
  \<^verbatim>\<open>AllocationService.java:778-814\<close>), so a replica on another departed node
  can be promoted and fail in the same change; the term rises at most once per
  change (\<^verbatim>\<open>IndexMetadataUpdater.java:141-149\<close>).
\<close>

typedecl node_id

abbreviation fail_copies_in_turn ::
  "allocation_id list \<Rightarrow> (allocation_id \<Rightarrow> allocation_id option) \<Rightarrow> cluster_state_modify \<Rightarrow>
     cluster_state_outcome \<Rightarrow> shard_routing_view \<Rightarrow> shard_routing_view"
  where
  "fail_copies_in_turn aids choice modify_step outcome st \<equiv>
     fold (\<lambda>aid s. fail_and_promote aid (choice aid) modify_step outcome s) aids st"

definition fail_node_copies ::
  "allocation_id list \<Rightarrow> (allocation_id \<Rightarrow> allocation_id option) \<Rightarrow> cluster_state_modify \<Rightarrow>
     cluster_state_outcome \<Rightarrow> shard_routing_view \<Rightarrow> shard_routing_view"
  where
  "fail_node_copies aids choice modify_step outcome st =
     (let st' = fail_copies_in_turn aids choice modify_step outcome st
      in st'\<lparr>srv_primary_term := min (srv_primary_term st') (Suc (srv_primary_term st))\<rparr>)"

lemma fail_copies_in_turn_props:
  "srv_serving (fail_copies_in_turn aids choice modify_step outcome st) \<subseteq> srv_serving st
   \<and> rt_in_sync (srv_tracker (fail_copies_in_turn aids choice modify_step outcome st))
       \<subseteq> rt_in_sync (srv_tracker st)
   \<and> srv_primary_term st
       \<le> srv_primary_term (fail_copies_in_turn aids choice modify_step outcome st)
   \<and> (rt_in_sync (srv_tracker st) \<noteq> {} \<longrightarrow>
        rt_in_sync (srv_tracker (fail_copies_in_turn aids choice modify_step outcome st)) \<noteq> {})
   \<and> (srv_serving st \<subseteq> rt_in_sync (srv_tracker st) \<longrightarrow>
        srv_serving (fail_copies_in_turn aids choice modify_step outcome st)
          \<subseteq> rt_in_sync (srv_tracker (fail_copies_in_turn aids choice modify_step outcome st)))
   \<and> (\<forall>a. srv_primary (fail_copies_in_turn aids choice modify_step outcome st) = Some a
          \<longrightarrow> srv_primary st \<noteq> Some a
          \<longrightarrow> a \<in> srv_serving st \<and> a \<in> rt_in_sync (srv_tracker st)
             \<and> srv_primary_term st
                 < srv_primary_term (fail_copies_in_turn aids choice modify_step outcome st))"
proof (induction aids arbitrary: st)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  define s1 where "s1 = fail_and_promote x (choice x) modify_step outcome st"
  define F where "F = fail_copies_in_turn xs choice modify_step outcome s1"
  have F: "fail_copies_in_turn (x # xs) choice modify_step outcome st = F"
    by (simp add: F_def s1_def)
  have serv1: "srv_serving s1 \<subseteq> srv_serving st"
    using fail_shard_copy_shrinks(1)[of x modify_step outcome st] by (simp add: s1_def)
  have sync1: "rt_in_sync (srv_tracker s1) \<subseteq> rt_in_sync (srv_tracker st)"
    using fail_shard_copy_shrinks(2)[of x modify_step outcome st] by (simp add: s1_def)
  have term1: "srv_primary_term st \<le> srv_primary_term s1"
    unfolding s1_def by (rule fail_and_promote_term(1))
  have ne1: "rt_in_sync (srv_tracker st) \<noteq> {} \<Longrightarrow> rt_in_sync (srv_tracker s1) \<noteq> {}"
    unfolding s1_def by (rule fail_and_promote_in_sync(1))
  have si1: "srv_serving st \<subseteq> rt_in_sync (srv_tracker st) \<Longrightarrow>
             srv_serving s1 \<subseteq> rt_in_sync (srv_tracker s1)"
    unfolding s1_def by (rule fail_and_promote_in_sync(2))
  have new1: "srv_primary s1 = Some a \<Longrightarrow> srv_primary st \<noteq> Some a \<Longrightarrow>
              a \<in> srv_serving st \<and> a \<in> rt_in_sync (srv_tracker st)
              \<and> srv_primary_term s1 = Suc (srv_primary_term st)" for a
    unfolding s1_def by (rule fail_and_promote_new_primary)
  note IH = Cons.IH[of s1, folded F_def]
  have new: "\<forall>a. srv_primary F = Some a \<longrightarrow> srv_primary st \<noteq> Some a \<longrightarrow>
               a \<in> srv_serving st \<and> a \<in> rt_in_sync (srv_tracker st)
               \<and> srv_primary_term st < srv_primary_term F"
  proof (intro allI impI)
    fix a
    assume fa: "srv_primary F = Some a" and old: "srv_primary st \<noteq> Some a"
    show "a \<in> srv_serving st \<and> a \<in> rt_in_sync (srv_tracker st)
          \<and> srv_primary_term st < srv_primary_term F"
    proof (cases "srv_primary s1 = Some a")
      case True
      from new1[OF True old] have a: "a \<in> srv_serving st" "a \<in> rt_in_sync (srv_tracker st)"
        and t1: "srv_primary_term s1 = Suc (srv_primary_term st)" by simp_all
      from IH have "srv_primary_term s1 \<le> srv_primary_term F" by blast
      with t1 a show ?thesis by (simp add: Suc_le_eq)
    next
      case False
      with IH fa have "a \<in> srv_serving s1 \<and> a \<in> rt_in_sync (srv_tracker s1)
                         \<and> srv_primary_term s1 < srv_primary_term F" by blast
      with serv1 sync1 term1 show ?thesis by auto
    qed
  qed
  from IH serv1 sync1 term1 ne1 si1 new show ?case unfolding F by auto
qed

lemma fail_node_copies_in_sync:
  "rt_in_sync (srv_tracker st) \<noteq> {} \<Longrightarrow>
   rt_in_sync (srv_tracker (fail_node_copies aids choice modify_step outcome st)) \<noteq> {}"
  "srv_serving st \<subseteq> rt_in_sync (srv_tracker st) \<Longrightarrow>
   srv_serving (fail_node_copies aids choice modify_step outcome st)
     \<subseteq> rt_in_sync (srv_tracker (fail_node_copies aids choice modify_step outcome st))"
  using fail_copies_in_turn_props[where aids = aids and choice = choice and st = st
                                    and modify_step = modify_step and outcome = outcome]
  by (simp_all add: fail_node_copies_def Let_def)

lemma fail_node_copies_term:
  "srv_primary_term st \<le> srv_primary_term (fail_node_copies aids choice modify_step outcome st)"
  "srv_primary_term (fail_node_copies aids choice modify_step outcome st) \<le>
     Suc (srv_primary_term st)"
  using fail_copies_in_turn_props[where aids = aids and choice = choice and st = st
                                    and modify_step = modify_step and outcome = outcome]
  by (simp_all add: fail_node_copies_def Let_def min_def)

lemma fail_node_copies_new_primary:
  assumes "srv_primary (fail_node_copies aids choice modify_step outcome st) = Some a"
    and "srv_primary st \<noteq> Some a"
  shows "a \<in> srv_serving st \<and> a \<in> rt_in_sync (srv_tracker st)
         \<and> srv_primary_term st
             < srv_primary_term (fail_node_copies aids choice modify_step outcome st)"
  using fail_copies_in_turn_props[where aids = aids and choice = choice and st = st
                                    and modify_step = modify_step and outcome = outcome] assms
  by (auto simp: fail_node_copies_def Let_def min_def)

lemma fail_node_empty:
  "fail_node_copies [] choice modify_step outcome st = st"
  by (simp add: fail_node_copies_def min_def)

lemma fail_node_singleton_success:
  assumes "aid \<in> srv_assigned st"
    and "aid \<notin> srv_failed st"
    and "cluster_state_rmw_allowed
           (cluster_state_value (srv_cluster st))
           modify_step
           (Cluster_state_success new_state)"
  shows "\<not> shard_copy_may_serve
           (fail_node_copies [aid] choice modify_step
              (Cluster_state_success new_state) st)
           aid"
  using assms
  by (simp add: fail_node_copies_def Let_def shard_copy_may_serve_def fail_shard_copy_def)

lemma fail_node_failed_outcome_noop:
  assumes "outcome = Cluster_state_failed \<or> outcome = Cluster_state_thrown"
  shows "fail_node_copies aids choice modify_step outcome st = st"
proof -
  have "fail_copies_in_turn aids choice modify_step outcome s = s" for s
  proof (induction aids arbitrary: s)
    case Nil
    then show ?case by simp
  next
    case (Cons a aids)
    have "fail_and_promote a (choice a) modify_step outcome s = s"
      using assms fail_failed_or_thrown_noop[OF assms]
      by (auto simp: fail_and_promote_def active_primary_fails_def copy_failure_applies_def)
    with Cons.IH show ?case by simp
  qed
  then show ?thesis by (simp add: fail_node_copies_def min_def)
qed

subsection \<open>A promoted copy stays started (M99)\<close>

text \<open>
  A relocation target is an initializing copy until the relocation completes,
  and the routing's primary is its source (\<^verbatim>\<open>RoutingNodes.relocateShard\<close>).
  Then the copy a failure promotes is not one that fails with the primary,
  so it stays started, as Java's promoted replica does
  (\<^verbatim>\<open>RoutingNodes.java:721-756\<close>).
\<close>

definition relocation_target_ok :: "shard_routing_view \<Rightarrow> bool" where
  "relocation_target_ok st \<longleftrightarrow>
     (\<forall>t. srv_relocation_target st = Some t \<longrightarrow>
        t \<notin> srv_serving st \<and> t \<notin> srv_failed st
        \<and> (\<exists>s. srv_primary st = Some s \<and> s \<noteq> t))"

lemma fail_and_promote_relocation_target_ok:
  assumes "relocation_target_ok st"
  shows "relocation_target_ok (fail_and_promote aid choice modify_step outcome st)"
  using assms
  by (auto simp: relocation_target_ok_def fail_and_promote_def active_primary_fails_def
                 copy_failure_applies_def fail_shard_copy_def relocation_after_removal_def
                 copies_failed_with_def
           split: if_splits)

lemma fail_and_promote_promoted_started:
  assumes ok: "relocation_target_ok st"
    and new: "srv_primary (fail_and_promote aid choice modify_step outcome st) = Some a"
    and old: "srv_primary st \<noteq> Some a"
  shows "a \<in> srv_serving (fail_and_promote aid choice modify_step outcome st)
         \<and> a \<notin> srv_failed (fail_and_promote aid choice modify_step outcome st)"
proof -
  have act: "active_primary_fails aid modify_step outcome st"
  proof (rule ccontr)
    assume "\<not> active_primary_fails aid modify_step outcome st"
    with new have "srv_primary (fail_shard_copy aid modify_step outcome st) = Some a"
      by (simp add: fail_and_promote_primary(1))
    then have "srv_primary st = Some a" by (rule removal_keeps_primary(1))
    with old show False by simp
  qed
  with new have "promoted_copy aid choice st = Some a"
    by (simp add: fail_and_promote_primary(1))
  then have cand: "a \<in> promotion_candidates aid st" by (rule promoted_copy_candidate)
  have "a \<notin> insert aid (copies_failed_with aid st)"
    using cand ok act
    by (auto simp: promotion_candidates_def copies_failed_with_def relocation_target_ok_def
                   active_primary_fails_def)
  with act cand show ?thesis
    by (auto simp: active_primary_fails_def copy_failure_applies_def fail_shard_copy_def
                   promotion_candidates_def)
qed

lemma fail_and_promote_keeps_started_primary:
  assumes prim: "srv_primary st = Some a"
    and kept: "srv_primary (fail_and_promote aid choice modify_step outcome st) = Some a"
    and serving: "a \<in> srv_serving st" and not_failed: "a \<notin> srv_failed st"
  shows "a \<in> srv_serving (fail_and_promote aid choice modify_step outcome st)
         \<and> a \<notin> srv_failed (fail_and_promote aid choice modify_step outcome st)"
proof (cases "active_primary_fails aid modify_step outcome st")
  case act: True
  with kept have "promoted_copy aid choice st = Some a"
    by (simp add: fail_and_promote_primary(1))
  then have "a \<in> promotion_candidates aid st" by (rule promoted_copy_candidate)
  moreover from act prim have "aid = a" by (simp add: active_primary_fails_def)
  ultimately show ?thesis by (simp add: promotion_candidates_def)
next
  case inact: False
  show ?thesis
  proof (cases "aid = a")
    case eq: True
    from inact prim serving eq have "\<not> copy_failure_applies aid modify_step outcome st"
      by (simp add: active_primary_fails_def)
    then have "fail_shard_copy aid modify_step outcome st = st"
      by (auto simp: copy_failure_applies_def fail_shard_copy_def)
    with serving not_failed show ?thesis by simp
  next
    case ne: False
    with prim have "copies_failed_with aid st = {}" by (simp add: copies_failed_with_def)
    with ne serving not_failed show ?thesis by (simp add: fail_shard_copy_def)
  qed
qed

lemma fail_copies_in_turn_relocation_target_ok:
  "relocation_target_ok st \<Longrightarrow>
   relocation_target_ok (fail_copies_in_turn aids choice modify_step outcome st)"
proof (induction aids arbitrary: st)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have "relocation_target_ok (fail_and_promote x (choice x) modify_step outcome st)"
    using Cons.prems by (rule fail_and_promote_relocation_target_ok)
  then show ?case using Cons.IH by simp
qed

lemma fail_copies_in_turn_started_primary:
  assumes "relocation_target_ok st"
    and "srv_primary (fail_copies_in_turn aids choice modify_step outcome st) = Some a"
    and "srv_primary st = Some a \<longrightarrow> a \<in> srv_serving st \<and> a \<notin> srv_failed st"
  shows "a \<in> srv_serving (fail_copies_in_turn aids choice modify_step outcome st)
         \<and> a \<notin> srv_failed (fail_copies_in_turn aids choice modify_step outcome st)"
  using assms
proof (induction aids arbitrary: st)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  define s1 where "s1 = fail_and_promote x (choice x) modify_step outcome st"
  have ok1: "relocation_target_ok s1"
    unfolding s1_def using Cons.prems(1) by (rule fail_and_promote_relocation_target_ok)
  have p1: "srv_primary s1 = Some a \<longrightarrow> a \<in> srv_serving s1 \<and> a \<notin> srv_failed s1"
  proof
    assume a1: "srv_primary s1 = Some a"
    show "a \<in> srv_serving s1 \<and> a \<notin> srv_failed s1"
    proof (cases "srv_primary st = Some a")
      case True
      with Cons.prems(3) have "a \<in> srv_serving st" "a \<notin> srv_failed st" by simp_all
      from fail_and_promote_keeps_started_primary[OF True a1[unfolded s1_def] this]
      show ?thesis unfolding s1_def .
    next
      case False
      from fail_and_promote_promoted_started[OF Cons.prems(1) a1[unfolded s1_def] False]
      show ?thesis unfolding s1_def .
    qed
  qed
  have "srv_primary (fail_copies_in_turn xs choice modify_step outcome s1) = Some a"
    using Cons.prems(2) by (simp add: s1_def)
  with Cons.IH[OF ok1] p1 have
    "a \<in> srv_serving (fail_copies_in_turn xs choice modify_step outcome s1)
     \<and> a \<notin> srv_failed (fail_copies_in_turn xs choice modify_step outcome s1)"
    by blast
  then show ?case by (simp add: s1_def)
qed

lemma fail_node_copies_relocation_target_ok:
  "relocation_target_ok st \<Longrightarrow>
   relocation_target_ok (fail_node_copies aids choice modify_step outcome st)"
  using fail_copies_in_turn_relocation_target_ok[where aids = aids and choice = choice
          and st = st and modify_step = modify_step and outcome = outcome]
  by (simp add: fail_node_copies_def Let_def relocation_target_ok_def)

lemma fail_node_copies_promoted_started:
  assumes "relocation_target_ok st"
    and "srv_primary (fail_node_copies aids choice modify_step outcome st) = Some a"
    and "srv_primary st \<noteq> Some a"
  shows "a \<in> srv_serving (fail_node_copies aids choice modify_step outcome st)
         \<and> a \<notin> srv_failed (fail_node_copies aids choice modify_step outcome st)"
  using fail_copies_in_turn_started_primary[where aids = aids and choice = choice
          and st = st and modify_step = modify_step and outcome = outcome and a = a] assms
  by (simp add: fail_node_copies_def Let_def)

text \<open>
  Java allocates a replica only once its primary is active
  (\<^verbatim>\<open>ReplicaAfterPrimaryActiveAllocationDecider.java:29-38\<close>) and replaces a
  failing active primary in the same change, so a started copy, or an
  initializing copy other than the primary, exists only while the primary is
  started. Started copies are not failed.
\<close>

definition started_primary_ok :: "shard_routing_view \<Rightarrow> bool" where
  "started_primary_ok st \<longleftrightarrow>
     srv_serving st \<inter> srv_failed st = {}
     \<and> (srv_serving st \<union> (srv_assigned st - srv_failed st - set_option (srv_primary st)) \<noteq> {}
        \<longrightarrow> (\<exists>p. srv_primary st = Some p \<and> p \<in> srv_serving st))"

lemma fail_and_promote_started_primary_ok:
  assumes sp: "started_primary_ok st" and ok: "relocation_target_ok st"
    and si: "srv_serving st \<subseteq> rt_in_sync (srv_tracker st)"
  shows "started_primary_ok (fail_and_promote aid choice modify_step outcome st)"
proof (cases "copy_failure_applies aid modify_step outcome st")
  case False
  then have "fail_and_promote aid choice modify_step outcome st = st"
    by (auto simp: fail_and_promote_def active_primary_fails_def copy_failure_applies_def
                   fail_shard_copy_def)
  with sp show ?thesis by simp
next
  case app: True
  let ?C = "copies_failed_with aid st"
  let ?st' = "fail_and_promote aid choice modify_step outcome st"
  let ?F = "fail_shard_copy aid modify_step outcome st"
  have serv: "srv_serving ?F = srv_serving st - insert aid ?C"
    and failed: "srv_failed ?F = insert aid (srv_failed st) \<union> ?C"
    and assigned: "srv_assigned ?F = srv_assigned st"
    using app by (simp_all add: copy_failure_applies_def fail_shard_copy_def)
  have disj: "srv_serving ?st' \<inter> srv_failed ?st' = {}"
    using sp by (auto simp: serv failed started_primary_ok_def)
  show ?thesis
  proof (cases "active_primary_fails aid modify_step outcome st")
    case act: True
    then have prim: "srv_primary st = Some aid" by (simp add: active_primary_fails_def)
    show ?thesis
    proof (cases "promoted_copy aid choice st")
      case None
      then have "promotion_candidates aid st = {}" by (simp add: promoted_copy_None)
      with si have rest: "srv_serving st - insert aid (srv_failed st) = {}"
        by (auto simp: promotion_candidates_def)
      have "srv_serving ?st' = {}"
        using rest sp by (auto simp: serv started_primary_ok_def)
      moreover have "srv_assigned ?st' - srv_failed ?st' = {}"
        using rest by (auto simp: assigned failed copies_failed_with_def prim)
      ultimately show ?thesis
        using disj by (auto simp: started_primary_ok_def)
    next
      case (Some r)
      have new: "srv_primary ?st' = Some r"
        using act Some by (simp add: fail_and_promote_primary(1))
      have "r \<noteq> aid"
        using promoted_copy_candidate[OF Some] by (simp add: promotion_candidates_def)
      with prim have old: "srv_primary st \<noteq> Some r" by simp
      from fail_and_promote_promoted_started[OF ok new old] new disj show ?thesis
        by (auto simp: started_primary_ok_def)
    qed
  next
    case inact: False
    have prim': "srv_primary ?st' = (if srv_primary st = Some aid then None else srv_primary st)"
      using app inact
      by (simp add: fail_and_promote_primary(1) copy_failure_applies_def fail_shard_copy_def)
    show ?thesis
    proof (cases "srv_primary st = Some aid")
      case True
      with inact app have "aid \<notin> srv_serving st" by (simp add: active_primary_fails_def)
      with sp True have s0: "srv_serving st = {}" and a0: "srv_assigned st - srv_failed st - {aid} = {}"
        by (auto simp: started_primary_ok_def)
      have "srv_serving ?st' = {}" using s0 by (simp add: serv)
      moreover have "srv_assigned ?st' - srv_failed ?st' = {}"
        using a0 by (auto simp: assigned failed)
      ultimately show ?thesis using disj by (auto simp: started_primary_ok_def)
    next
      case False
      then have C: "?C = {}" by (simp add: copies_failed_with_def)
      have p': "srv_primary ?st' = srv_primary st" using prim' False by simp
      show ?thesis
        unfolding started_primary_ok_def
      proof (intro conjI impI)
        show "srv_serving ?st' \<inter> srv_failed ?st' = {}" by (rule disj)
      next
        assume ne: "srv_serving ?st' \<union>
                      (srv_assigned ?st' - srv_failed ?st' - set_option (srv_primary ?st')) \<noteq> {}"
        have "srv_serving st \<union> (srv_assigned st - srv_failed st - set_option (srv_primary st))
                \<noteq> {}"
          using ne by (auto simp: serv failed assigned p' C)
        with sp obtain p where "srv_primary st = Some p" "p \<in> srv_serving st"
          by (auto simp: started_primary_ok_def)
        with False show "\<exists>p. srv_primary ?st' = Some p \<and> p \<in> srv_serving ?st'"
          by (auto simp: p' serv C)
      qed
    qed
  qed
qed

lemma fail_copies_in_turn_started_primary_ok:
  "started_primary_ok st \<Longrightarrow> relocation_target_ok st \<Longrightarrow>
   srv_serving st \<subseteq> rt_in_sync (srv_tracker st) \<Longrightarrow>
   started_primary_ok (fail_copies_in_turn aids choice modify_step outcome st)"
proof (induction aids arbitrary: st)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  let ?s1 = "fail_and_promote x (choice x) modify_step outcome st"
  have "started_primary_ok ?s1"
    using Cons.prems by (rule fail_and_promote_started_primary_ok)
  moreover have "relocation_target_ok ?s1"
    using Cons.prems(2) by (rule fail_and_promote_relocation_target_ok)
  moreover have "srv_serving ?s1 \<subseteq> rt_in_sync (srv_tracker ?s1)"
    using Cons.prems(3) by (rule fail_and_promote_in_sync(2))
  ultimately show ?case using Cons.IH by simp
qed

lemma fail_node_copies_started_primary_ok:
  "started_primary_ok st \<Longrightarrow> relocation_target_ok st \<Longrightarrow>
   srv_serving st \<subseteq> rt_in_sync (srv_tracker st) \<Longrightarrow>
   started_primary_ok (fail_node_copies aids choice modify_step outcome st)"
  using fail_copies_in_turn_started_primary_ok[where aids = aids and choice = choice
          and st = st and modify_step = modify_step and outcome = outcome]
  by (simp add: fail_node_copies_def Let_def started_primary_ok_def)

lemma unassign_started_primary_ok:
  assumes sp: "started_primary_ok st" and other: "srv_primary st \<noteq> Some aid"
  shows "started_primary_ok (unassign_shard_copy aid modify_step outcome st)"
proof -
  let ?st' = "unassign_shard_copy aid modify_step outcome st"
  have C: "copies_failed_with aid st = {}" using other by (simp add: copies_failed_with_def)
  have p': "srv_primary ?st' = srv_primary st" and f': "srv_failed ?st' = srv_failed st"
    and s': "srv_serving ?st' \<subseteq> srv_serving st - {aid} \<or> ?st' = st"
    and a': "srv_assigned ?st' \<subseteq> srv_assigned st"
    using other C by (auto simp: unassign_shard_copy_def)
  show ?thesis
    unfolding started_primary_ok_def
  proof (intro conjI impI)
    show "srv_serving ?st' \<inter> srv_failed ?st' = {}"
      using sp s' f' by (auto simp: started_primary_ok_def)
  next
    assume ne: "srv_serving ?st' \<union>
                  (srv_assigned ?st' - srv_failed ?st' - set_option (srv_primary ?st')) \<noteq> {}"
    show "\<exists>p. srv_primary ?st' = Some p \<and> p \<in> srv_serving ?st'"
    proof (cases "?st' = st")
      case True
      with ne sp show ?thesis by (auto simp: started_primary_ok_def)
    next
      case False
      with s' have s'': "srv_serving ?st' = srv_serving st - {aid}"
        using other C by (auto simp: unassign_shard_copy_def split: if_splits)
      have "srv_serving st \<union> (srv_assigned st - srv_failed st - set_option (srv_primary st))
              \<noteq> {}"
        using ne a' by (auto simp: s'' p' f')
      with sp obtain p where "srv_primary st = Some p" "p \<in> srv_serving st"
        by (auto simp: started_primary_ok_def)
      with other show ?thesis by (auto simp: p' s'')
    qed
  qed
qed

subsection \<open>Allocation ids in the routing (M96)\<close>

text \<open>
  The ids the routing refers to, and those it treats as in-sync: the
  in-sync set and the primary.
\<close>

definition routing_ids :: "shard_routing_view \<Rightarrow> allocation_id set" where
  "routing_ids st =
     rt_in_sync (srv_tracker st) \<union> srv_assigned st \<union> srv_serving st
     \<union> set_option (srv_primary st) \<union> set_option (srv_relocation_target st)"

definition routing_in_sync_ids :: "shard_routing_view \<Rightarrow> allocation_id set" where
  "routing_in_sync_ids st = rt_in_sync (srv_tracker st) \<union> set_option (srv_primary st)"

lemma routing_in_sync_ids_subset: "routing_in_sync_ids st \<subseteq> routing_ids st"
  by (auto simp: routing_in_sync_ids_def routing_ids_def)

lemma routing_ids_cluster_update [simp]:
  "routing_ids (st\<lparr>srv_cluster := c\<rparr>) = routing_ids st"
  "routing_in_sync_ids (st\<lparr>srv_cluster := c\<rparr>) = routing_in_sync_ids st"
  by (simp_all add: routing_ids_def routing_in_sync_ids_def)

lemma fail_shard_copy_ids:
  "routing_ids (fail_shard_copy aid modify_step outcome st) \<subseteq> routing_ids st"
  "routing_in_sync_ids (fail_shard_copy aid modify_step outcome st) \<subseteq> routing_in_sync_ids st"
  using in_sync_after_removal_subset[of aid st]
  by (auto simp: fail_shard_copy_def routing_ids_def routing_in_sync_ids_def
                 relocation_after_removal_def split: if_splits)

lemma unassign_shard_copy_ids:
  "routing_ids (unassign_shard_copy aid modify_step outcome st) \<subseteq> routing_ids st"
  "routing_in_sync_ids (unassign_shard_copy aid modify_step outcome st) \<subseteq>
     routing_in_sync_ids st"
  using in_sync_after_removal_subset[of aid st]
  by (auto simp: unassign_shard_copy_def routing_ids_def routing_in_sync_ids_def
                 relocation_after_removal_def split: if_splits)

lemma fail_and_promote_ids:
  "routing_ids (fail_and_promote aid choice modify_step outcome st) \<subseteq> routing_ids st"
  "routing_in_sync_ids (fail_and_promote aid choice modify_step outcome st) \<subseteq>
     routing_in_sync_ids st"
proof -
  have p: "set_option (promoted_copy aid choice st) \<subseteq> srv_serving st"
    "set_option (promoted_copy aid choice st) \<subseteq> rt_in_sync (srv_tracker st)"
    using promoted_copy_candidate[of aid choice st] by (auto simp: promotion_candidates_def)
  show "routing_ids (fail_and_promote aid choice modify_step outcome st) \<subseteq> routing_ids st"
    using fail_shard_copy_ids(1)[of aid modify_step outcome st] p
    by (auto simp: fail_and_promote_def routing_ids_def)
  show "routing_in_sync_ids (fail_and_promote aid choice modify_step outcome st) \<subseteq>
          routing_in_sync_ids st"
    using fail_shard_copy_ids(2)[of aid modify_step outcome st] p
    by (auto simp: fail_and_promote_def routing_in_sync_ids_def)
qed

lemma fail_node_copies_ids:
  "routing_ids (fail_node_copies aids choice modify_step outcome st) \<subseteq> routing_ids st"
  "routing_in_sync_ids (fail_node_copies aids choice modify_step outcome st) \<subseteq>
     routing_in_sync_ids st"
proof -
  have "routing_ids (fail_copies_in_turn aids choice modify_step outcome st) \<subseteq> routing_ids st
        \<and> routing_in_sync_ids (fail_copies_in_turn aids choice modify_step outcome st)
          \<subseteq> routing_in_sync_ids st"
  proof (induction aids arbitrary: st)
    case Nil
    then show ?case by simp
  next
    case (Cons a aids)
    from Cons.IH[of "fail_and_promote a (choice a) modify_step outcome st"]
      fail_and_promote_ids[of a "choice a" modify_step outcome st]
    show ?case by auto
  qed
  moreover have
    "routing_ids (fail_node_copies aids choice modify_step outcome st) =
       routing_ids (fail_copies_in_turn aids choice modify_step outcome st)"
    "routing_in_sync_ids (fail_node_copies aids choice modify_step outcome st) =
       routing_in_sync_ids (fail_copies_in_turn aids choice modify_step outcome st)"
    by (simp_all add: fail_node_copies_def Let_def routing_ids_def routing_in_sync_ids_def)
  ultimately show
    "routing_ids (fail_node_copies aids choice modify_step outcome st) \<subseteq> routing_ids st"
    "routing_in_sync_ids (fail_node_copies aids choice modify_step outcome st) \<subseteq>
       routing_in_sync_ids st"
    by simp_all
qed

lemma initialize_replica_ids [simp]:
  "routing_ids (initialize_replica aid st) = insert aid (routing_ids st)"
  "routing_in_sync_ids (initialize_replica aid st) = routing_in_sync_ids st"
  by (auto simp: routing_ids_def routing_in_sync_ids_def)

lemma initialize_primary_ids:
  "routing_ids (initialize_primary aid st) \<subseteq> insert aid (routing_ids st)"
  "routing_in_sync_ids (initialize_primary aid st) \<subseteq> insert aid (routing_in_sync_ids st)"
  by (auto simp: routing_ids_def routing_in_sync_ids_def)

lemma initialize_existing_primary_ids:
  assumes "aid \<in> rt_in_sync (srv_tracker st)"
  shows "routing_ids (initialize_existing_primary aid st) \<subseteq> routing_ids st"
    and "routing_in_sync_ids (initialize_existing_primary aid st) \<subseteq> routing_in_sync_ids st"
  using assms by (auto simp: routing_ids_def routing_in_sync_ids_def)

lemma start_replica_ids:
  assumes "aid \<in> srv_assigned st"
  shows "routing_ids (start_replica aid st) = routing_ids st"
    and "routing_in_sync_ids (start_replica aid st) = insert aid (routing_in_sync_ids st)"
  using assms by (auto simp: routing_ids_def routing_in_sync_ids_def)

lemma start_primary_relocation_ids:
  "routing_ids (start_primary_relocation target st) \<subseteq> insert target (routing_ids st)"
  "routing_in_sync_ids (start_primary_relocation target st) = routing_in_sync_ids st"
  by (auto simp: start_primary_relocation_def routing_ids_def routing_in_sync_ids_def)

lemma complete_primary_relocation_ids:
  "routing_ids (complete_primary_relocation st) \<subseteq> routing_ids st"
  "routing_in_sync_ids (complete_primary_relocation st) \<subseteq>
     routing_in_sync_ids st \<union> set_option (srv_relocation_target st)"
  by (auto simp: complete_primary_relocation_def routing_ids_def routing_in_sync_ids_def
                 add_in_sync_def clear_pending_in_sync_def remove_from_in_sync_def
           split: option.splits)

end
