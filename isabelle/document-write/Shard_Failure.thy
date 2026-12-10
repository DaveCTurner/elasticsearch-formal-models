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
  (\<^verbatim>\<open>RoutingNodes.java:665-710\<close>) also removes the target of a relocating
  primary, and cancels the relocation whose target it is.
\<close>

definition relocation_peers :: "allocation_id \<Rightarrow> shard_routing_view \<Rightarrow> allocation_id set" where
  "relocation_peers aid st =
     (if srv_primary st = Some aid then set_option (srv_relocation_target st) else {})"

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
          srv_serving := srv_serving st - insert aid (relocation_peers aid st),
          srv_failed  := insert aid (srv_failed st) \<union> relocation_peers aid st,
          srv_primary :=
            (if srv_primary st = Some aid then None else srv_primary st),
          srv_relocation_target := relocation_after_removal aid st,
          srv_tracker := remove_from_in_sync aid (srv_tracker st),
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
  shows "aid \<notin> rt_in_sync
           (srv_tracker
              (fail_shard_copy aid modify_step
                 (Cluster_state_success new_state) st))"
  using assms by (simp add: fail_shard_copy_def remove_from_in_sync_def)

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

subsection \<open>Unassign shard (M35)\<close>

text \<open>
  Remove an assignment from routing without necessarily marking failed:
  copy leaves assigned / serving / in-sync sets (cluster RMW).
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
          srv_assigned := srv_assigned st - insert aid (relocation_peers aid st),
          srv_serving  := srv_serving st - insert aid (relocation_peers aid st),
          srv_primary :=
            (if srv_primary st = Some aid then None else srv_primary st),
          srv_relocation_target := relocation_after_removal aid st,
          srv_tracker := remove_from_in_sync aid (srv_tracker st),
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

subsection \<open>Reassign shard (M36)\<close>

text \<open>
  Allocate a new copy (assign + serve) after a successful cluster-state RMW.
  Starting peer-recovery is wired at System (sets \<^verbatim>\<open>sys_recovery\<close> to an
  initial recovery state).
\<close>

definition reassign_shard_copy ::
  "allocation_id \<Rightarrow> seq_no \<Rightarrow> cluster_state_modify \<Rightarrow> cluster_state_outcome \<Rightarrow>
     shard_routing_view \<Rightarrow> shard_routing_view"
  where
  "reassign_shard_copy aid cp modify_step outcome st =
     (if aid \<in> srv_assigned st \<or> aid \<in> srv_failed st then st
      else if \<not> cluster_state_rmw_allowed
                  (cluster_state_value (srv_cluster st)) modify_step outcome
           then st
      else if outcome = Cluster_state_failed \<or> outcome = Cluster_state_thrown
           then st
      else
        st\<lparr>
          srv_assigned := insert aid (srv_assigned st),
          srv_serving  := insert aid (srv_serving st),
          srv_tracker  :=
            add_in_sync aid
              (update_local_checkpoint aid cp (srv_tracker st)),
          srv_cluster :=
            srv_cluster st\<lparr>cluster_state_value :=
              apply_cluster_state_rmw
                (cluster_state_value (srv_cluster st)) modify_step outcome\<rparr>
        \<rparr>)"

lemma reassign_adds_serving:
  assumes "aid \<notin> srv_assigned st"
    and "aid \<notin> srv_failed st"
    and "cluster_state_rmw_allowed
           (cluster_state_value (srv_cluster st))
           modify_step
           (Cluster_state_success new_state)"
  shows "aid \<in> srv_assigned
           (reassign_shard_copy aid cp modify_step
              (Cluster_state_success new_state) st)"
    and "aid \<in> srv_serving
           (reassign_shard_copy aid cp modify_step
              (Cluster_state_success new_state) st)"
    and "shard_copy_may_serve
           (reassign_shard_copy aid cp modify_step
              (Cluster_state_success new_state) st)
           aid"
  using assms
  by (simp_all add: reassign_shard_copy_def shard_copy_may_serve_def)

lemma reassign_failed_or_thrown_noop:
  assumes "outcome = Cluster_state_failed \<or> outcome = Cluster_state_thrown"
  shows "reassign_shard_copy aid cp modify_step outcome st = st"
  using assms by (auto simp: reassign_shard_copy_def)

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

end
