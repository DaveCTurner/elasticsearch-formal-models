theory System_Container_Links
  imports System_Live_Set
begin

section \<open>The links from the components' index ids to the entries and the data\<close>

text \<open>
  The clause for the containers a removal still has to drop (@{text live_containers}) says that no
  component names such an index. What a component names is read from its local state, so the proof
  that no step brings the index back needs the places where a component first gets an index id:
  the shard snapshotter from a marker, the finalize from the results of an entry, a delete from the
  data it reads. The links below say where those ids come from.
\<close>

subsection \<open>The markers name entries whose shards are active\<close>

definition link_markers_init :: "system \<Rightarrow> bool"
  where "link_markers_init sys =
    (\<forall>snapshot_id index shard previous.
       Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys)
       \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                   \<and> has_active entry (index, shard)))"

lemma link_markers_init_initial:
  assumes "system_initial sys"
  shows "link_markers_init sys"
proof -
  from assms have "system_markers (system_common sys) = {}"
    by (simp add: system_initial_def shard_initial_def shard_view_def)
  then show ?thesis by (simp add: link_markers_init_def)
qed

lemma system_step_sip_result:
  assumes "system_step participants sys sys'"
  shows "(system_sip sys' = system_sip sys)
         \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> (\<forall>result. event = Some (Receive_shard_result result)
                         \<longrightarrow> (\<exists>shard_after shared_after.
                                shard_snapshotter_step
                                    (system_shard sys)
                                    (shard_view (system_common sys))
                                    (Some result)
                                    shard_after
                                    shared_after
                                \<and> system_markers (system_common sys') = shard_markers shared_after)))"
  using assms
  by (cases rule: system_step.cases) (auto simp: sip_local_event_def shard_inject_def)

lemma link_markers_init_step:
  assumes "link_markers_init sys" and "system_step participants sys sys'"
  shows "link_markers_init sys'"
  unfolding link_markers_init_def
proof (intro allI impI)
  fix snapshot_id index shard previous
  assume marker: "Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys')"
  show "\<exists>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id
                                                  \<and> has_active entry (index, shard)"
  proof (cases "Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys)")
    case True
    with assms(1) obtain entry where member: "entry \<in> set (entries (system_sip sys))"
      and named: "snapshot entry = snapshot_id" and active: "has_active entry (index, shard)"
      using assms(1)[unfolded link_markers_init_def, rule_format, OF True] by blast
    show ?thesis
    proof (cases "Sip_component \<in> participants")
      case False
      from system_step_frame_locals[OF assms(2)] False
      have "system_sip sys' = system_sip sys" by simp
      with member named active show ?thesis by auto
    next
      case True
      from system_step_sip_result[OF assms(2)] show ?thesis
      proof
        assume "system_sip sys' = system_sip sys"
        with member named active show ?thesis by auto
      next
        assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                        \<and> (\<forall>result. event = Some (Receive_shard_result result)
                             \<longrightarrow> (\<exists>shard_after shared_after.
                                    shard_snapshotter_step
                                        (system_shard sys)
                                        (shard_view (system_common sys))
                                        (Some result)
                                        shard_after
                                        shared_after
                                    \<and> system_markers (system_common sys') = shard_markers shared_after))"
        then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
          and received: "\<forall>result. event = Some (Receive_shard_result result)
                       \<longrightarrow> (\<exists>shard_after shared_after.
                              shard_snapshotter_step
                                  (system_shard sys)
                                  (shard_view (system_common sys))
                                  (Some result)
                                  shard_after
                                  shared_after
                              \<and> system_markers (system_common sys') = shard_markers shared_after)"
          by blast
        from sip_step_active_stays[OF step member active]
        show ?thesis
        proof (elim disjE)
          assume "\<exists>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot entry
                                                             \<and> has_active entry' (index, shard)"
          with named show ?thesis by auto
        next
          assume "\<exists>generation. event = Some (Receive_shard_result
                              (Shard_snapshot_result
                                   (snapshot entry)
                                   (fst (index, shard))
                                   (snd (index, shard))
                                   (Shard_snapshot_success generation)))"
          then obtain generation where "event = Some (Receive_shard_result
                              (Shard_snapshot_result
                                   (snapshot entry)
                                   index
                                   shard
                                   (Shard_snapshot_success generation)))" by auto
          from received[rule_format, OF this] obtain shard_after shared_after where
            "shard_snapshotter_step
                 (system_shard sys)
                 (shard_view (system_common sys))
                 (Some (Shard_snapshot_result
                            (snapshot entry)
                            index
                            shard
                            (Shard_snapshot_success generation)))
                 shard_after
                 shared_after"
            and "system_markers (system_common sys') = shard_markers shared_after" by blast
          from shard_result_removes_markers[OF this(1)] this(2) marker named
          show ?thesis by auto
        qed
      qed
    qed
  next
    case False
    from system_markers_new[OF assms(2) marker False]
    show ?thesis
      by (auto simp: has_active_def)
  qed
qed

end
