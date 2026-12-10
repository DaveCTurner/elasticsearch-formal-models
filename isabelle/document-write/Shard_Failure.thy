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
  (\<^verbatim>\<open>IndexMetadata.primaryTerm\<close>), which the master bumps when it promotes a
  replica.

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

subsection \<open>Node failure (M34)\<close>

text \<open>
  Lose every shard copy hosted on a node: for each allocation id on that node
  (presented as a list), apply \<^const>\<open>fail_shard_copy\<close>.
\<close>

typedecl node_id

definition fail_node_copies ::
  "allocation_id list \<Rightarrow> cluster_state_modify \<Rightarrow> cluster_state_outcome \<Rightarrow>
     shard_routing_view \<Rightarrow> shard_routing_view"
  where
  "fail_node_copies aids modify_step outcome st =
     fold (\<lambda>aid s. fail_shard_copy aid modify_step outcome s) aids st"

lemma fail_node_empty:
  "fail_node_copies [] modify_step outcome st = st"
  by (simp add: fail_node_copies_def)

lemma fail_node_singleton_success:
  assumes "aid \<in> srv_assigned st"
    and "aid \<notin> srv_failed st"
    and "cluster_state_rmw_allowed
           (cluster_state_value (srv_cluster st))
           modify_step
           (Cluster_state_success new_state)"
  shows "\<not> shard_copy_may_serve
           (fail_node_copies [aid] modify_step
              (Cluster_state_success new_state) st)
           aid"
  using assms
  by (simp add: fail_node_copies_def fail_implies_not_serving)

lemma fail_node_failed_outcome_noop:
  assumes "outcome = Cluster_state_failed \<or> outcome = Cluster_state_thrown"
  shows "fail_node_copies aids modify_step outcome st = st"
  using assms
  by (induction aids) (simp_all add: fail_node_copies_def fail_failed_or_thrown_noop)

lemma fail_node_cons_applies_head:
  "fail_node_copies (aid # aids) modify_step outcome st =
     fail_node_copies aids modify_step outcome
       (fail_shard_copy aid modify_step outcome st)"
  by (simp add: fail_node_copies_def)

lemma fail_node_copies_in_sync:
  "rt_in_sync (srv_tracker st) \<noteq> {} \<Longrightarrow>
   rt_in_sync (srv_tracker (fail_node_copies aids modify_step outcome st)) \<noteq> {}"
  "srv_serving st \<subseteq> rt_in_sync (srv_tracker st) \<Longrightarrow>
   srv_serving (fail_node_copies aids modify_step outcome st)
     \<subseteq> rt_in_sync (srv_tracker (fail_node_copies aids modify_step outcome st))"
proof -
  have "(rt_in_sync (srv_tracker st) \<noteq> {} \<longrightarrow>
           rt_in_sync (srv_tracker (fold (\<lambda>aid s. fail_shard_copy aid modify_step outcome s)
                                      aids st)) \<noteq> {})
        \<and> (srv_serving st \<subseteq> rt_in_sync (srv_tracker st) \<longrightarrow>
           srv_serving (fold (\<lambda>aid s. fail_shard_copy aid modify_step outcome s) aids st)
             \<subseteq> rt_in_sync (srv_tracker
                  (fold (\<lambda>aid s. fail_shard_copy aid modify_step outcome s) aids st)))"
  proof (induction aids arbitrary: st)
    case Nil
    then show ?case by simp
  next
    case (Cons a aids)
    from Cons.IH[of "fail_shard_copy a modify_step outcome st"]
      fail_shard_copy_in_sync_nonempty[of st a modify_step outcome]
      fail_shard_copy_serving_in_sync[of st a modify_step outcome]
    show ?case by simp
  qed
  then show "rt_in_sync (srv_tracker st) \<noteq> {} \<Longrightarrow>
             rt_in_sync (srv_tracker (fail_node_copies aids modify_step outcome st)) \<noteq> {}"
    and "srv_serving st \<subseteq> rt_in_sync (srv_tracker st) \<Longrightarrow>
         srv_serving (fail_node_copies aids modify_step outcome st)
           \<subseteq> rt_in_sync (srv_tracker (fail_node_copies aids modify_step outcome st))"
    by (simp_all add: fail_node_copies_def)
qed

subsection \<open>Unassign shard (M35)\<close>

text \<open>
  Remove an assignment from routing without necessarily marking failed:
  copy leaves assigned / serving sets, and the in-sync set as for a failure
  (cluster RMW).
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

subsection \<open>Promote a replica (M94)\<close>

text \<open>
  Java \<^verbatim>\<open>RoutingNodes.failShard\<close> promotes an active replica when the
  primary fails (\<^verbatim>\<open>promoteActiveReplicaShardToPrimary\<close>), and
  \<^verbatim>\<open>IndexMetadataUpdater\<close> bumps the primary term in the same cluster-state
  update. Which copy may be promoted is the caller's guard.
\<close>

definition promote_replica_to_primary ::
  "allocation_id \<Rightarrow> shard_routing_view \<Rightarrow> shard_routing_view"
  where
  "promote_replica_to_primary aid st =
     st\<lparr>srv_primary := Some aid, srv_primary_term := Suc (srv_primary_term st)\<rparr>"

lemma promote_replica_sets_primary:
  "srv_primary (promote_replica_to_primary aid st) = Some aid"
  "srv_primary_term (promote_replica_to_primary aid st) = Suc (srv_primary_term st)"
  by (simp_all add: promote_replica_to_primary_def)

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

lemma fail_node_copies_term [simp]:
  "srv_primary_term (fail_node_copies aids modify_step outcome st) = srv_primary_term st"
proof -
  have "srv_primary_term (fold (\<lambda>aid s. fail_shard_copy aid modify_step outcome s) aids st)
          = srv_primary_term st"
    by (induction aids arbitrary: st) simp_all
  then show ?thesis by (simp add: fail_node_copies_def)
qed

lemma removal_keeps_primary:
  "srv_primary (fail_shard_copy aid modify_step outcome st) = Some a \<Longrightarrow> srv_primary st = Some a"
  "srv_primary (unassign_shard_copy aid modify_step outcome st) = Some a \<Longrightarrow>
   srv_primary st = Some a"
  by (auto simp: fail_shard_copy_def unassign_shard_copy_def split: if_splits)

lemma fail_node_copies_primary:
  "srv_primary (fail_node_copies aids modify_step outcome st) = Some a \<Longrightarrow> srv_primary st = Some a"
proof -
  have "srv_primary (fold (\<lambda>aid s. fail_shard_copy aid modify_step outcome s) aids st) = Some a
        \<longrightarrow> srv_primary st = Some a"
    by (induction aids arbitrary: st) (auto dest: removal_keeps_primary(1))
  then show "srv_primary (fail_node_copies aids modify_step outcome st) = Some a \<Longrightarrow>
             srv_primary st = Some a"
    by (simp add: fail_node_copies_def)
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

lemma fail_node_copies_ids:
  "routing_ids (fail_node_copies aids modify_step outcome st) \<subseteq> routing_ids st"
  "routing_in_sync_ids (fail_node_copies aids modify_step outcome st) \<subseteq>
     routing_in_sync_ids st"
proof -
  have "routing_ids (fold (\<lambda>aid s. fail_shard_copy aid modify_step outcome s) aids st)
          \<subseteq> routing_ids st
        \<and> routing_in_sync_ids (fold (\<lambda>aid s. fail_shard_copy aid modify_step outcome s) aids st)
          \<subseteq> routing_in_sync_ids st"
  proof (induction aids arbitrary: st)
    case Nil
    then show ?case by simp
  next
    case (Cons a aids)
    from Cons.IH[of "fail_shard_copy a modify_step outcome st"]
      fail_shard_copy_ids[of a modify_step outcome st]
    show ?case by auto
  qed
  then show "routing_ids (fail_node_copies aids modify_step outcome st) \<subseteq> routing_ids st"
    and "routing_in_sync_ids (fail_node_copies aids modify_step outcome st) \<subseteq>
           routing_in_sync_ids st"
    by (simp_all add: fail_node_copies_def)
qed

lemma initialize_replica_ids [simp]:
  "routing_ids (initialize_replica aid st) = insert aid (routing_ids st)"
  "routing_in_sync_ids (initialize_replica aid st) = routing_in_sync_ids st"
  by (auto simp: routing_ids_def routing_in_sync_ids_def)

lemma initialize_primary_ids:
  "routing_ids (initialize_primary aid st) \<subseteq> insert aid (routing_ids st)"
  "routing_in_sync_ids (initialize_primary aid st) \<subseteq> insert aid (routing_in_sync_ids st)"
  by (auto simp: routing_ids_def routing_in_sync_ids_def)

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

lemma promote_replica_ids:
  "routing_ids (promote_replica_to_primary aid st) \<subseteq> insert aid (routing_ids st)"
  "routing_in_sync_ids (promote_replica_to_primary aid st) \<subseteq>
     insert aid (routing_in_sync_ids st)"
  by (auto simp: promote_replica_to_primary_def routing_ids_def routing_in_sync_ids_def)

end
