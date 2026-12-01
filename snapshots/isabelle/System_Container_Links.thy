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

definition link_snapshot_statuses_init :: "system \<Rightarrow> bool"
  where "link_snapshot_statuses_init sys =
    (\<forall>snapshot_id index shard previous.
       Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys)
       \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                   \<and> has_active entry (index, shard)))"

lemma link_snapshot_statuses_init_initial:
  assumes "system_initial sys"
  shows "link_snapshot_statuses_init sys"
proof -
  from assms have "system_snapshot_statuses (system_common sys) = {}"
    by (simp add: system_initial_def shard_initial_def shard_view_def)
  then show ?thesis by (simp add: link_snapshot_statuses_init_def)
qed

lemma system_step_sip_result:
  assumes "system_step participants sys sys'"
  shows "(entries (system_sip sys') = entries (system_sip sys))
         \<or> system_restart sys sys'
         \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> (\<forall>result. event = Some (Receive_shard_result result)
                         \<longrightarrow> (\<exists>shard_after shared_after.
                                shard_snapshotter_step
                                    (system_shard sys)
                                    (shard_view (system_common sys))
                                    (Some result)
                                    shard_after
                                    shared_after
                                \<and> system_snapshot_statuses (system_common sys') = shard_snapshot_statuses shared_after)))"
  using assms
  by (cases rule: system_step.cases) (auto simp: sip_local_event_def shard_inject_def)

lemma link_snapshot_statuses_init_step:
  assumes "link_snapshot_statuses_init sys" and "system_step participants sys sys'"
  shows "link_snapshot_statuses_init sys'"
  unfolding link_snapshot_statuses_init_def
proof (intro allI impI)
  fix snapshot_id index shard previous
  assume marker: "Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys')"
  show "\<exists>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id
                                                  \<and> has_active entry (index, shard)"
  proof (cases "Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys)")
    case True
    with assms(1) obtain entry where member: "entry \<in> set (entries (system_sip sys))"
      and named: "snapshot entry = snapshot_id" and active: "has_active entry (index, shard)"
      using assms(1)[unfolded link_snapshot_statuses_init_def, rule_format, OF True] by blast
    show ?thesis
    proof (cases "Sip_component \<in> participants")
      case False
      from system_step_frame_locals[OF assms(2)] False
      have "system_sip sys' = system_sip sys" by simp
      with member named active show ?thesis by auto
    next
      case True
      from system_step_sip_result[OF assms(2)] show ?thesis
      proof (elim disjE)
        assume "entries (system_sip sys') = entries (system_sip sys)"
        with member named active show ?thesis by auto
      next
        assume "system_restart sys sys'"
        with marker show ?thesis by simp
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
                                    \<and> system_snapshot_statuses (system_common sys') = shard_snapshot_statuses shared_after))"
        then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
          and received: "\<forall>result. event = Some (Receive_shard_result result)
                       \<longrightarrow> (\<exists>shard_after shared_after.
                              shard_snapshotter_step
                                  (system_shard sys)
                                  (shard_view (system_common sys))
                                  (Some result)
                                  shard_after
                                  shared_after
                              \<and> system_snapshot_statuses (system_common sys') = shard_snapshot_statuses shared_after)"
          by blast
        from sip_step_active_stays[OF step member active]
        show ?thesis
        proof (elim disjE)
          assume "\<exists>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot entry
                                                             \<and> has_active entry' (index, shard)"
          with named show ?thesis by auto
        next
          assume "\<exists>outcome. event = Some (Receive_shard_result
                              (Shard_snapshot_result
                                   (snapshot entry)
                                   (fst (index, shard))
                                   (snd (index, shard))
                                   outcome))"
          then obtain outcome where "event = Some (Receive_shard_result
                              (Shard_snapshot_result (snapshot entry) index shard outcome))" by auto
          from received[rule_format, OF this] obtain shard_after shared_after where
            "shard_snapshotter_step
                 (system_shard sys)
                 (shard_view (system_common sys))
                 (Some (Shard_snapshot_result (snapshot entry) index shard outcome))
                 shard_after
                 shared_after"
            and "system_snapshot_statuses (system_common sys') = shard_snapshot_statuses shared_after" by blast
          from shard_result_removes_snapshot_statuses[OF this(1)] this(2) marker named
          show ?thesis by auto
        qed
      qed
    qed
  next
    case False
    from system_snapshot_statuses_new[OF assms(2) marker False init_status_not_clone]
    show ?thesis
      by (auto simp: has_active_def)
  qed
qed

subsection \<open>The set of live indices and its growth\<close>

definition restore_indices :: "restore_local \<Rightarrow> index_id set"
  where "restore_indices local =
    {index. \<exists>key run. restore_runs local key = Some run \<and> index \<in> restore_run_indices run}"

lemma restore_step_runs:
  assumes "restore_step local shared event local' shared'"
  shows "\<forall>key run. restore_runs local' key = Some run
           \<longrightarrow> (\<exists>run0. restore_runs local key = Some run0
                     \<and> restore_run_indices run0 = restore_run_indices run
                     \<and> restore_run_data run0 = restore_run_data run
                     \<and> restore_run_snapshot run0 = restore_run_snapshot run)
             \<or> (restore_runs local key = None
                \<and> event \<noteq> None
                \<and> restore_run_indices run \<subseteq> data_indices (restore_run_data run)
                \<and> restore_run_snapshot run \<in> snapshots (restore_run_data run)
                \<and> (\<exists>expected. repository_data_at (restore_store shared) expected = Some (restore_run_data run)))"
  using assms
  unfolding restore_step_def restore_start_def restore_read_snapshot_info_def
    restore_read_global_metadata_def restore_read_index_metadata_def restore_start_shards_def
    restore_read_shard_snapshot_def restore_read_data_blob_def restore_finish_def
proof (elim disjE exE conjE)
  fix snapshot indices include_global_state expected key repository_data
  assume "event = Some (Restore_marker_sent (Restore_in_use snapshot))"
  and "restore_runs local key = None"
  and data: "repository_data_at (restore_store shared) expected = Some repository_data"
  and "restorable_data (restore_store shared) repository_data snapshot"
  and "\<forall>index \<in> indices. index_meta_data_generations repository_data snapshot index \<noteq> None"
  and "local' = local\<lparr>restore_runs := (restore_runs local)
            (key \<mapsto> restore_new_run snapshot repository_data include_global_state indices)\<rparr>"
  then show ?thesis
    by (auto simp: restore_new_run_def restorable_data_def data_indices_def index_snapshots_def)
qed auto

subsection \<open>The set of live indices\<close>

definition register_indices :: "system \<Rightarrow> index_id set"
  where "register_indices sys =
    safe_data_indices (system_store (system_common sys)) (generation (system_metadata (system_common sys)))"

definition live_indices :: "system \<Rightarrow> index_id set"
  where "live_indices sys =
    entry_indices (system_sip sys) \<union> shard_record_indices (system_shard sys)
    \<union> finalize_indices (system_finalize sys) \<union> delete_indices (system_delete sys)
    \<union> restore_indices (system_restore sys) \<union> register_indices sys
    \<union> unresolved_data_indices (system_store (system_common sys)) (system_metadata (system_common sys))
    \<union> inflight_data_indices (system_root sys) (system_metadata (system_common sys))"

lemma shard_step_record_keys:
  assumes "shard_snapshotter_step records shared event records' shared'"
  shows "\<forall>key. records' key \<noteq> None
           \<longrightarrow> records key \<noteq> None
             \<or> (\<exists>snapshot previous. Init_shard_snapshot_status snapshot (fst key) (snd key) previous \<in> shard_snapshot_statuses shared)"
  using assms
  unfolding shard_snapshotter_step_def start_shard_snapshot_def read_shard_generation_blob_def
    write_generation_blob_def upload_data_blob_def write_shard_level_snapshot_blob_def
    report_shard_result_def fail_shard_snapshot_def fail_read_history_def fail_write_generation_def fail_upload_data_def fail_write_shard_level_snapshot_blob_def start_shard_clone_def write_clone_snapshot_blob_def write_clone_generation_blob_def fail_write_clone_snapshot_blob_def fail_write_clone_generation_blob_def abandon_shard_snapshot_def answer_shard_status_def
  by (elim disjE exE conjE) (auto split: if_splits)

lemma system_step_sip_indices:
  assumes "system_step participants sys sys'"
  shows "same_except_slot (system_sip sys) (system_sip sys')
         \<or> entries (system_sip sys') = []
         \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> event_indices event \<subseteq> system_minted_indices sys'
                    \<and> (event_indices event \<noteq> {} \<longrightarrow> create_indices_ok sys event))"
  using assms by (cases rule: system_step.cases) (auto simp: event_indices_def same_except_slot_def)

lemma live_indices_entries:
  assumes "system_step participants sys sys'" and "index \<in> entry_indices (system_sip sys')"
    and "generation (system_metadata (system_common sys)) = safe_generation (system_sip sys)"
  shows "index \<in> entry_indices (system_sip sys)
         \<or> index \<in> register_indices sys
         \<or> (index \<notin> system_minted_indices sys \<and> index \<in> system_minted_indices sys')"
  using system_step_sip_indices[OF assms(1)]
proof (elim disjE)
  assume "same_except_slot (system_sip sys) (system_sip sys')"
  with assms(2) show ?thesis by (simp add: same_except_slot_def entry_indices_def)
next
  assume "entries (system_sip sys') = []"
  with assms(2) show ?thesis by (simp add: entry_indices_def)
next
  assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                  \<and> event_indices event \<subseteq> system_minted_indices sys'
                  \<and> (event_indices event \<noteq> {} \<longrightarrow> create_indices_ok sys event)"
  then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
    and minted: "event_indices event \<subseteq> system_minted_indices sys'"
    and ok: "event_indices event \<noteq> {} \<longrightarrow> create_indices_ok sys event" by blast
  from sip_step_entry_indices[OF step] assms(2)
  have "index \<in> entry_indices (system_sip sys) \<or> index \<in> event_indices event" by auto
  then show ?thesis
  proof
    assume member: "index \<in> event_indices event"
    with ok have "create_indices_ok sys event" by auto
    with member show ?thesis
      using minted assms(3) by (auto simp: create_indices_ok_def register_indices_def safe_data_indices_def)
  qed simp
qed

lemma live_indices_records:
  assumes "link_snapshot_statuses_init sys" and "system_step participants sys sys'"
    and "index \<in> shard_record_indices (system_shard sys')"
  shows "index \<in> shard_record_indices (system_shard sys) \<or> index \<in> entry_indices (system_sip sys)"
proof (cases "Shard_component \<in> participants")
  case False
  with assms(2,3) show ?thesis using system_step_frame_locals by auto
next
  case True
  from assms(3) obtain shard where has_record: "system_shard sys' (index, shard) \<noteq> None"
    by (auto simp: shard_record_indices_def)
  from assms(2) True have "\<exists>shard_after shared_after event.
        shard_snapshotter_step
            (system_shard sys)
            (shard_view (system_common sys))
            event
            shard_after
            shared_after
        \<and> system_shard sys' = shard_after"
    by (cases rule: system_step.cases) auto
  then obtain shard_after shared_after event where
    step: "shard_snapshotter_step
               (system_shard sys)
               (shard_view (system_common sys))
               event
               shard_after
               shared_after"
    and after: "system_shard sys' = shard_after" by blast
  from has_record after have present: "shard_after (index, shard) \<noteq> None" by simp
  from shard_step_record_keys[OF step, rule_format, of "(index, shard)", OF present]
  show ?thesis
  proof (elim disjE exE)
    assume "system_shard sys (index, shard) \<noteq> None"
    then show ?thesis by (auto simp: shard_record_indices_def)
  next
    fix snapshot previous
    assume "Init_shard_snapshot_status snapshot (fst (index, shard)) (snd (index, shard)) previous
              \<in> shard_snapshot_statuses (shard_view (system_common sys))"
    then have "Init_shard_snapshot_status snapshot index shard previous \<in> system_snapshot_statuses (system_common sys)"
      by (simp add: shard_view_def)
    from assms(1)[unfolded link_snapshot_statuses_init_def, rule_format, OF this]
    obtain entry where "entry \<in> set (entries (system_sip sys))" "has_active entry (index, shard)" by blast
    then show ?thesis by (auto simp: has_active_def entry_indices_def)
  qed
qed

lemma live_indices_restores:
  assumes "system_step participants sys sys'" and "index \<in> restore_indices (system_restore sys')"
    and "generation (system_metadata (system_common sys)) = safe_generation (system_sip sys)"
  shows "index \<in> restore_indices (system_restore sys) \<or> index \<in> register_indices sys"
proof (cases "Restore_component \<in> participants")
  case False
  with assms show ?thesis using system_step_frame_locals by auto
next
  case True
  show ?thesis
  proof (cases "system_restart sys sys'")
    case True
    with assms(2) show ?thesis by (auto simp: restore_indices_def)
  next
    case False
    then have not_restart: "\<not> system_restart sys sys'" by simp
  from assms(2) obtain key run where run: "restore_runs (system_restore sys') key = Some run"
    and member: "index \<in> restore_run_indices run" by (auto simp: restore_indices_def)
  from assms(1) True have
    "\<exists>event restore_after shared_after.
       restore_step
           (system_restore sys)
           (restore_view (system_common sys))
           event
           restore_after
           shared_after
       \<and> system_restore sys' = restore_after
       \<and> (event \<noteq> None \<longrightarrow> restore_starts_safe sys restore_after)"
    by (cases rule: system_step.cases) (use not_restart in auto)
  then obtain event restore_after shared_after where
    step: "restore_step
               (system_restore sys)
               (restore_view (system_common sys))
               event
               restore_after
               shared_after"
    and after: "system_restore sys' = restore_after"
    and guard: "event \<noteq> None \<longrightarrow> restore_starts_safe sys restore_after" by blast
  from run after have run': "restore_runs restore_after key = Some run" by simp
  from restore_step_runs[OF step, rule_format, of key run, OF run']
  show ?thesis
  proof
    assume "\<exists>run0. restore_runs (system_restore sys) key = Some run0
                   \<and> restore_run_indices run0 = restore_run_indices run
                   \<and> restore_run_data run0 = restore_run_data run
                   \<and> restore_run_snapshot run0 = restore_run_snapshot run"
    with member show ?thesis by (auto simp: restore_indices_def)
  next
    assume new: "restore_runs (system_restore sys) key = None
                 \<and> event \<noteq> None
                 \<and> restore_run_indices run \<subseteq> data_indices (restore_run_data run)
                 \<and> restore_run_snapshot run \<in> snapshots (restore_run_data run)
                 \<and> (\<exists>expected. repository_data_at (restore_store (restore_view (system_common sys))) expected
                                   = Some (restore_run_data run))"
    with guard have "restore_starts_safe sys restore_after" by blast
    with run after new have safe: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                                    = Some (restore_run_data run)"
      unfolding restore_starts_safe_def by auto
    with new member assms(3) show ?thesis
      by (auto simp: register_indices_def safe_data_indices_def)
  qed
  qed
qed

subsection \<open>The shapes of the steps of the finalize and the delete\<close>

lemma finalizer_step_shape:
  assumes "finalizer_step local shared event local' shared'"
  shows "(local = None
          \<and> (\<exists>snapshot expected results.
event = Some (Finalize_requested (Finalize_start snapshot expected results))
\<and> local' = Some (Read_existing_data snapshot results expected)))
         \<or> (event = None
            \<and> (\<exists>snapshot results expected existing metas outstanding.
     local = Some (Read_existing_data snapshot results expected)
     \<and> local' = Some (Write_snapshot_metadata snapshot results expected existing metas outstanding)))
         \<or> (event = None
            \<and> (\<exists>snapshot results expected existing metas outstanding outstanding'.
     local = Some (Write_snapshot_metadata snapshot results expected existing metas outstanding)
     \<and> local' = Some (Write_snapshot_metadata snapshot results expected existing metas outstanding')))
         \<or> (\<exists>snapshot results expected existing metas new_data.
                  local = Some (Write_snapshot_metadata snapshot results expected existing metas {})
                  \<and> event = Some (Root_write_sent (Write_index_gen new_data expected))
                  \<and> new_data = finalize_add_snapshot snapshot results metas existing
                  \<and> local' = Some (Finalizer_Contract.Await_publication
                                       snapshot
                                       expected
                                       existing
                                       new_data))
         \<or> (\<exists>snapshot expected existing new_data published.
                  local = Some (Finalizer_Contract.Await_publication
                                    snapshot
                                    expected
                                    existing
                                    new_data)
                  \<and> event = Some (Root_published (Published published))
                  \<and> expected < published
                   \<and> empty_repo_gen < published
                  \<and> finalize_store shared (Index_generation_blob published) = Some (Repository_data_blob new_data)
                  \<and> local' = Some (Emit_cleanup_list
                                       snapshot
                                       expected
                                       existing
                                       new_data
                                       published
                                       (cleanup_old_metadata_blobs
                                            expected
                                            published
                                            existing
                                            new_data)))
         \<or> (\<exists>snapshot expected existing new_data published cleanup_list.
                  local = Some (Emit_cleanup_list
                                    snapshot
                                    expected
                                    existing
                                    new_data
                                    published
                                    cleanup_list)
                  \<and> event = Some (Cleanup_emitted (Cleanup_list cleanup_list))
                  \<and> local' = None)"
  using assms
  unfolding finalizer_step_def finalize_read_existing_data_def finalize_write_metadata_blob_def
    finalize_start_def finalize_send_write_index_gen_def finalize_receive_published_def
    finalize_emit_cleanup_list_def
  by (elim disjE exE conjE) auto

end
