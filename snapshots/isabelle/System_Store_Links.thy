theory System_Store_Links
  imports System_Snapshot_Status_Links
begin

section \<open>The blobs named after a snapshot belong to a minted snapshot\<close>

text \<open>
  The blobs of the store named after a snapshot belong to a minted snapshot (link_store), the entries name minted index ids (link_entries_minted), and the links together (snapshot_links) with their step lemma.
\<close>

text \<open>
  A shard-level snapshot blob belongs to a snapshot whose entry has the shard started, and the
  metadata blobs to a snapshot whose entry the finalize holds for as long as an entry has it.
\<close>

definition link_store :: "system \<Rightarrow> bool"
  where "link_store sys =
    ((\<forall>snapshot_id.
        (system_store (system_common sys) (Snapshot_info_blob snapshot_id) \<noteq> None
         \<or> system_store (system_common sys) (Global_metadata_blob snapshot_id) \<noteq> None)
        \<longrightarrow> snapshot_id \<in> system_created sys
          \<and> (snapshot_id \<in> entry_snapshots (system_sip sys)
              \<longrightarrow> (\<exists>position. system_finalize sys = Some position
                            \<and> finalize_position_snapshot position = snapshot_id)))
     \<and> (\<forall>index shard snapshot_id.
          system_store (system_common sys) (Shard_snapshot_blob index shard snapshot_id) \<noteq> None
          \<longrightarrow> snapshot_id \<in> system_created sys
            \<and> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                 \<longrightarrow> nonqueued entry (index, shard))))"

lemma link_store_initial:
  assumes "system_initial sys"
  shows "link_store sys"
proof -
  from assms have "system_store (system_common sys) = Map.empty"
    by (simp add: system_initial_def shard_initial_def shard_view_def)
  then show ?thesis by (simp add: link_store_def)
qed

lemma link_store_step:
  assumes "system_guarantee sys" and "live_entries_created sys" and "link_finalize_created sys"
    and "link_finalize_slot sys" and "link_snapshot_statuses sys" and "link_store sys"
    and "system_step participants sys sys'"
  shows "link_store sys'"
proof -
  from system_step_sip_events[OF assms(7)] have grows: "system_created sys \<subseteq> system_created sys'"
    by auto
  have metadata: "\<And>snapshot_id blob_name. blob_name = Snapshot_info_blob snapshot_id
                                          \<or> blob_name = Global_metadata_blob snapshot_id \<Longrightarrow>
      system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow>
      snapshot_id \<in> system_created sys'
      \<and> (snapshot_id \<in> entry_snapshots (system_sip sys')
          \<longrightarrow> (\<exists>position. system_finalize sys' = Some position
                        \<and> finalize_position_snapshot position = snapshot_id))"
  proof -
    fix snapshot_id blob_name
    assume named: "blob_name = Snapshot_info_blob snapshot_id
                   \<or> blob_name = Global_metadata_blob snapshot_id"
      and present: "system_store (system_common sys') blob_name \<noteq> None"
    have derived: "blob_derived_snapshot blob_name = Some snapshot_id" using named by auto
    show "snapshot_id \<in> system_created sys'
          \<and> (snapshot_id \<in> entry_snapshots (system_sip sys')
              \<longrightarrow> (\<exists>position. system_finalize sys' = Some position
                            \<and> finalize_position_snapshot position = snapshot_id))"
    proof (cases "system_store (system_common sys) blob_name = None")
      case True
      from store_new_blob[OF assms(1,7) True present derived] named
      obtain position where
        position: "system_finalize sys = Some position"
        and snap: "finalize_position_snapshot position = snapshot_id"
        by auto
      from assms(3) position snap have created: "snapshot_id \<in> system_created sys"
        by (auto simp: link_finalize_created_def)
      from finalize_holds_after[OF assms(1,4) position _ assms(7)] created snap grows
      show ?thesis
        by auto
    next
      case False
      from assms(6) False named have old: "snapshot_id \<in> system_created sys
                                           \<and> (snapshot_id \<in> entry_snapshots (system_sip sys)
                                               \<longrightarrow> (\<exists>position. system_finalize sys = Some position
                                                             \<and> finalize_position_snapshot position = snapshot_id))"
        unfolding link_store_def by auto
      then have created: "snapshot_id \<in> system_created sys" by simp
      show ?thesis
      proof (intro conjI impI)
        from created grows show "snapshot_id \<in> system_created sys'" by blast
      next
        assume "snapshot_id \<in> entry_snapshots (system_sip sys')"
        from step_entry_snapshots[OF created this assms(7)] old
        obtain position where
          position: "system_finalize sys = Some position"
          and snap: "finalize_position_snapshot position = snapshot_id" by blast
        from finalize_holds_after[OF assms(1,4) position _ assms(7)] created snap
          \<open>snapshot_id \<in> entry_snapshots (system_sip sys')\<close> show
          "\<exists>position. system_finalize sys' = Some position
                      \<and> finalize_position_snapshot position = snapshot_id"
          by auto
      qed
    qed
  qed
  show ?thesis
    unfolding link_store_def
  proof (rule conjI)
    show "\<forall>snapshot_id.
        (system_store (system_common sys') (Snapshot_info_blob snapshot_id) \<noteq> None
         \<or> system_store (system_common sys') (Global_metadata_blob snapshot_id) \<noteq> None)
        \<longrightarrow> snapshot_id \<in> system_created sys'
          \<and> (snapshot_id \<in> entry_snapshots (system_sip sys')
              \<longrightarrow> (\<exists>position. system_finalize sys' = Some position
                            \<and> finalize_position_snapshot position = snapshot_id))"
    proof (intro allI impI)
    fix snapshot_id
    assume "system_store (system_common sys') (Snapshot_info_blob snapshot_id) \<noteq> None
            \<or> system_store (system_common sys') (Global_metadata_blob snapshot_id) \<noteq> None"
    then show "snapshot_id \<in> system_created sys'
               \<and> (snapshot_id \<in> entry_snapshots (system_sip sys')
                   \<longrightarrow> (\<exists>position. system_finalize sys' = Some position
                                 \<and> finalize_position_snapshot position = snapshot_id))"
    proof (elim disjE)
      assume "system_store (system_common sys') (Snapshot_info_blob snapshot_id) \<noteq> None"
      from metadata[where snapshot_id=snapshot_id and blob_name="Snapshot_info_blob snapshot_id"] this show ?thesis by simp
    next
      assume "system_store (system_common sys') (Global_metadata_blob snapshot_id) \<noteq> None"
      from metadata[where snapshot_id=snapshot_id and blob_name="Global_metadata_blob snapshot_id"] this show ?thesis by simp
    qed
    qed
  next
    show "\<forall>index shard snapshot_id.
          system_store (system_common sys') (Shard_snapshot_blob index shard snapshot_id) \<noteq> None
          \<longrightarrow> snapshot_id \<in> system_created sys'
            \<and> (\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id
                 \<longrightarrow> nonqueued entry (index, shard))"
    proof (intro allI impI)
    fix index shard snapshot_id
    assume present: "system_store (system_common sys') (Shard_snapshot_blob index shard snapshot_id) \<noteq> None"
    have derived: "blob_derived_snapshot (Shard_snapshot_blob index shard snapshot_id) = Some snapshot_id"
      by simp
    have facts: "snapshot_id \<in> system_created sys
                 \<and> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                      \<longrightarrow> nonqueued entry (index, shard))"
    proof (cases "system_store (system_common sys) (Shard_snapshot_blob index shard snapshot_id) = None")
      case True
      from store_new_blob[OF assms(1,7) True present derived]
      obtain index' shard' operation where
        in_flight: "system_shard sys (index', shard') = Some operation"
        and target: "shard_position_target operation = (snapshot_id, index', shard')"
        and "Shard_snapshot_blob index shard snapshot_id
             = Shard_snapshot_blob index' shard' snapshot_id"
        by auto
      then have same_key: "index' = index" "shard' = shard" by simp_all
      from assms(1) have "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from shard_record_snapshot_status[OF this in_flight target] same_key
      obtain previous where
        "Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys)"
        by (auto simp: shard_view_def)
      with assms(5) show ?thesis by (auto simp: link_snapshot_statuses_def)
    next
      case False
      with assms(6) show ?thesis unfolding link_store_def by blast
    qed
    from facts have created: "snapshot_id \<in> system_created sys"
      and started: "\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                       \<longrightarrow> nonqueued entry (index, shard)" by blast+
    from step_entries_started[OF created started assms(7)]
    show
      "snapshot_id \<in> system_created sys'
       \<and> (\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id
            \<longrightarrow> nonqueued entry (index, shard))"
      by blast
  qed
  qed
qed

lemma sip_step_entry_indices:
  assumes "sip_step state event state'"
  shows "entry_indices state' \<subseteq> entry_indices state \<union> event_indices event"
proof
  fix index
  assume "index \<in> entry_indices state'"
  then obtain entry' shard where member: "entry' \<in> set (entries state')"
    and named: "shards entry' (index, shard) \<noteq> None" by (auto simp: entry_indices_def)
  from sip_step_entries_grow[OF assms member] show "index \<in> entry_indices state \<union> event_indices event"
  proof
    assume "\<exists>entry \<in> set (entries state). entry_grows entry entry'"
    then obtain entry where old_member: "entry \<in> set (entries state)" and grows: "entry_grows entry entry'"
      by blast
    from grows have dom: "\<forall>key. shards entry' key \<noteq> None \<longrightarrow> shards entry key \<noteq> None"
      by (simp add: entry_grows_def)
    from dom named have "shards entry (index, shard) \<noteq> None" by blast
    with old_member show ?thesis unfolding entry_indices_def by blast
  next
    assume "\<exists>snapshot_id source keys. event = Some (Create_snapshot snapshot_id source keys)
                                      \<and> snapshot entry' = snapshot_id
                                      \<and> (\<forall>key. shards entry' key \<noteq> None \<longrightarrow> key \<in> keys)"
    then obtain snapshot_id source keys where event: "event = Some (Create_snapshot
                                                                        snapshot_id
                                                                        source
                                                                        keys)"
      and keyed: "\<forall>key. shards entry' key \<noteq> None \<longrightarrow> key \<in> keys" by blast
    from keyed named have "(index, shard) \<in> keys" by blast
    then have "index \<in> fst ` keys" by (auto intro: image_eqI[of index fst "(index, shard)"])
    with event show ?thesis by (simp add: event_indices_def)
  qed
qed

subsection \<open>The entries name minted index ids\<close>

definition link_entries_minted :: "system \<Rightarrow> bool"
  where "link_entries_minted sys = (entry_indices (system_sip sys) \<subseteq> system_minted_indices sys)"

lemma link_entries_minted_initial:
  assumes "system_initial sys"
  shows "link_entries_minted sys"
  using assms
  by (simp add: link_entries_minted_def entry_indices_def system_initial_def sip_initial_def initial_sip_state_def)

lemma system_step_minted:
  assumes "system_step participants sys sys'"
  shows "(system_sip sys' = system_sip sys \<and> system_minted_indices sys' = system_minted_indices sys)
         \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> system_minted_indices sys' = system_minted_indices sys \<union> event_indices event)"
  using assms
  by (cases rule: system_step.cases) (auto simp: event_indices_def)

lemma link_entries_minted_step:
  assumes "link_entries_minted sys" and "system_step participants sys sys'"
  shows "link_entries_minted sys'"
  using system_step_minted[OF assms(2)]
proof
  assume "system_sip sys' = system_sip sys \<and> system_minted_indices sys' = system_minted_indices sys"
  with assms(1) show ?thesis by (simp add: link_entries_minted_def)
next
  assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                  \<and> system_minted_indices sys' = system_minted_indices sys \<union> event_indices event"
  then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
    and minted: "system_minted_indices sys' = system_minted_indices sys \<union> event_indices event" by blast
  from sip_step_entry_indices[OF step] assms(1) minted
  show ?thesis
    by (auto simp: link_entries_minted_def)
qed

subsection \<open>The links together\<close>

definition snapshot_links :: "system \<Rightarrow> bool"
  where "snapshot_links sys =
    (live_entries_created sys
     \<and> link_finalize_created sys
     \<and> link_finalize_slot sys
     \<and> link_delete_slot sys
     \<and> link_snapshot_statuses sys
     \<and> link_store sys
     \<and> link_entries_minted sys)"

lemma snapshot_links_initial:
  assumes "system_initial sys"
  shows "snapshot_links sys"
  using assms
  by (simp add: snapshot_links_def live_entries_created_initial link_finalize_created_initial
      link_slots_initial link_snapshot_statuses_initial link_store_initial link_entries_minted_initial)

lemma snapshot_links_step:
  assumes "system_guarantee sys" and "snapshot_links sys" and "system_step participants sys sys'"
  shows "snapshot_links sys'"
proof -
  from assms(2) have created: "live_entries_created sys" and finalize_created: "link_finalize_created sys"
    and finalize_slot: "link_finalize_slot sys" and delete_slot: "link_delete_slot sys"
    and statuses: "link_snapshot_statuses sys" and store: "link_store sys" and minted: "link_entries_minted sys"
    by (simp_all add: snapshot_links_def)
  from live_entries_created_step[OF created assms(3)] link_finalize_created_step[OF created finalize_created assms(3)]
    link_finalize_slot_step[OF assms(1) finalize_created finalize_slot assms(3)]
    link_delete_slot_step[OF delete_slot assms(3)] link_snapshot_statuses_step[OF assms(1) created statuses assms(3)]
    link_store_step[OF assms(1) created finalize_created finalize_slot statuses store assms(3)]
    link_entries_minted_step[OF minted assms(3)]
  show ?thesis by (simp add: snapshot_links_def)
qed

end
