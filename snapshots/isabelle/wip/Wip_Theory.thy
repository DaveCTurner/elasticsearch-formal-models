theory Wip_Theory
  imports "Snapshots.System_Closure" "Snapshots.Snapshots_In_Progress_Held"
begin

section \<open>The generations the master holds\<close>

definition held_generation :: "system \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> uuid \<Rightarrow> bool"
  where "held_generation sys index shard uuid =
    shard_held (system_sip sys) (index, shard) (Shard_generation uuid)"

definition generation_blobs :: "repository_blob_store \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> uuid \<Rightarrow> blob_name set"
  where "generation_blobs repository_store index shard uuid =
    insert (Shard_generation_blob index shard uuid)
      (blob_children repository_store (Shard_generation_blob index shard uuid))"

lemma system_step_store_removed:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
  shows "store_extends (system_store (system_common sys)) (system_store (system_common sys'))
         \<or> (\<exists>removed key entry.
               removal_records (system_removal sys) key = Some entry
               \<and> removed \<in> removal_blobs_left entry
               \<and> removed \<notin> system_protected (removal_shared_of sys)
               \<and> system_store (system_common sys')
                   = (system_store (system_common sys))(removed := None))"
proof -
  from assms(1) have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    and finalize_g: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
    and delete_g: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    and removal_g: "system_removal.removal_guarantee (system_removal sys) (removal_shared_of sys)"
    by (simp_all add: system_guarantee_def)
  from system_step_writer[OF assms(2)] show ?thesis
  proof (elim disjE)
    assume "system_common sys' = system_common sys"
    then show ?thesis by (simp add: store_extends_refl)
  next
    assume "marker_published sys sys'"
    then show ?thesis by (auto simp: marker_published_def store_extends_refl)
  next
    assume "shard_writes participants sys sys'"
    then obtain event shared_after results where
      step': "shard_snapshotter_step (system_shard sys) (shard_view (system_common sys)) event
         (system_shard sys') shared_after"
      and "system_common sys' = (shard_inject shared_after (system_common sys))\<lparr>system_results := results\<rparr>"
      by (auto simp: shard_writes_def)
    with shard_step_store(1)[OF shard_g step'] show ?thesis
      by (auto simp: shard_inject_def shard_view_def)
  next
    assume "root_writes participants sys sys'"
    then obtain event shared_after where
      step': "root_protocol_step (system_root sys) (root_view (system_common sys)) event
         (system_root sys') shared_after"
      and "system_common sys' = root_inject shared_after (system_common sys)"
      by (auto simp: root_writes_def)
    from root_step_store[OF step'] show ?thesis
    proof
      assume "root_store shared_after = root_store (root_view (system_common sys))"
      with \<open>system_common sys' = _\<close> show ?thesis
        by (simp add: root_inject_def root_view_def store_extends_refl)
    next
      assume "\<exists>root_generation content.
        root_store (root_view (system_common sys)) (Index_generation_blob root_generation) = None
        \<and> root_store shared_after = (root_store (root_view (system_common sys)))
              (Index_generation_blob root_generation \<mapsto> content)"
      with \<open>system_common sys' = _\<close> show ?thesis
        by (auto simp: root_inject_def root_view_def intro: store_extends_write)
    qed
  next
    assume "finalize_writes participants sys sys'"
    then obtain event shared_after where
      step': "finalizer_step (system_finalize sys) (finalize_view (system_common sys)) event
         (system_finalize sys') shared_after"
      and "system_common sys' = finalize_inject shared_after (system_common sys)"
      by (auto simp: finalize_writes_def)
    with finalizer_step_store(1)[OF finalize_g step'] show ?thesis
      by (auto simp: finalize_inject_def finalize_view_def)
  next
    assume "delete_writes participants sys sys'"
    then obtain event shared_after where
      step': "delete_step (system_delete sys) (delete_view (system_common sys)) event
         (system_delete sys') shared_after"
      and "system_common sys' = delete_inject shared_after (system_common sys)"
      by (auto simp: delete_writes_def)
    with delete_step_store(1)[OF delete_g step'] show ?thesis
      by (auto simp: delete_inject_def delete_view_def)
  next
    assume "removal_writes participants sys sys'"
    then obtain event shared_after where
      step': "system_removal.removal_step (system_removal sys) (removal_shared_of sys) event
         (system_removal sys') shared_after"
      and "system_common sys' = removal_inject shared_after (system_common sys)"
      by (auto simp: removal_writes_def)
    from step' show ?thesis
    proof (cases rule: system_removal.removal_step_cases)
      case (create blobs containers)
      then show ?thesis using \<open>system_common sys' = _\<close>
        by (auto simp: system_removal.removal_create_record_def removal_inject_def
            removal_shared_of_def store_extends_refl)
    next
      case (remove key removed)
      from remove(2) obtain entry where
        "removal_records (system_removal sys) key = Some entry"
        and "removed \<in> removal_blobs_left entry"
        and "shared_after = (removal_shared_of sys)
               \<lparr>removal_store := (removal_store (removal_shared_of sys))(removed := None)\<rparr>"
        by (rule system_removal.removal_remove_blob_effect)
      with removal_g have "removed \<notin> system_protected (removal_shared_of sys)"
        by (auto simp: system_removal.removal_guarantee_def system_removal.removal_unprotected_def)
      with \<open>system_common sys' = _\<close> show ?thesis
        using \<open>removal_records _ key = _\<close> \<open>removed \<in> _\<close> \<open>shared_after = _\<close>
        by (auto simp: removal_inject_def removal_shared_of_def)
    next
      case (list_container key container)
      then show ?thesis using \<open>system_common sys' = _\<close>
        by (auto simp: system_removal.removal_list_container_def removal_inject_def
            removal_shared_of_def store_extends_refl dest: list_blobs_by_prefix_store)
    next
      case (finish key)
      then show ?thesis using \<open>system_common sys' = _\<close>
        by (auto simp: system_removal.removal_finish_record_def removal_inject_def
            removal_shared_of_def store_extends_refl)
    qed
  next
    assume "restore_writes participants sys sys'"
    then obtain event shared_after where
      step': "restore_step (system_restore sys) (restore_view (system_common sys)) event
         (system_restore sys') shared_after"
      and "system_common sys' = restore_inject shared_after (system_common sys)"
      by (auto simp: restore_writes_def)
    from restore_step_shared[OF step'] have "shared_after = restore_view (system_common sys)" by simp
    with \<open>system_common sys' = _\<close> show ?thesis
      by (auto simp: restore_inject_def restore_view_def store_extends_refl)
  qed
qed


lemma generation_blobs_extends:
  assumes "store_extends repository_store repository_store'"
    and "repository_store (Shard_generation_blob index shard uuid) \<noteq> None"
  shows "generation_blobs repository_store' index shard uuid
           = generation_blobs repository_store index shard uuid"
  using assms by (simp add: generation_blobs_def blob_children_def store_extends_def)

lemma generation_ok_removed:
  assumes "shard_generation_blob_ok repository_store index shard uuid"
    and "removed \<notin> generation_blobs repository_store index shard uuid"
  shows "shard_generation_blob_ok (repository_store(removed := None)) index shard uuid"
    and "generation_blobs (repository_store(removed := None)) index shard uuid
           = generation_blobs repository_store index shard uuid"
proof -
  from assms(1) obtain entries where
    content: "repository_store (Shard_generation_blob index shard uuid) = Some (Shard_generation_content entries)"
    and present: "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs repository_store"
    by (auto simp: shard_generation_blob_ok_def)
  from assms(2) have other: "removed \<noteq> Shard_generation_blob index shard uuid"
    by (simp add: generation_blobs_def)
  have children: "stored_data_blobs index shard (listed_files entries)
        \<subseteq> generation_blobs repository_store index shard uuid"
    using content by (auto simp: generation_blobs_def blob_children_def)
  show "shard_generation_blob_ok (repository_store(removed := None)) index shard uuid"
    using content present children assms(2) other
    by (auto simp: shard_generation_blob_ok_def present_blobs_def)
  show "generation_blobs (repository_store(removed := None)) index shard uuid
           = generation_blobs repository_store index shard uuid"
    using content other by (simp add: generation_blobs_def blob_children_def)
qed


text \<open>The closure of a generation that a shard record is about to report is protected.\<close>

lemma report_generation_protected:
  assumes "system_shard sys (index, shard) = Some (Report_result snapshot_id index shard uuid)"
  shows "generation_blobs (system_store (system_common sys)) index shard uuid
           \<subseteq> system_protected (removal_shared_of sys)"
proof -
  have "record_relied_blobs (shard_store (shard_view (system_common sys)))
          (Report_result snapshot_id index shard uuid)
        \<subseteq> shard_protects (system_shard sys) (shard_view (system_common sys))"
    using shard_protects_record[of "system_shard sys" "(index, shard)" _ "shard_view (system_common sys)", OF assms] by simp
  then show ?thesis
    by (auto simp: system_protected_views generation_blobs_def shard_view_def)
qed

lemma delete_generation_protected:
  assumes "system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)"
    and "shard_generations new_data index shard = Some (Shard_generation uuid)"
  shows "generation_blobs (system_store (system_common sys)) index shard uuid
           \<subseteq> system_protected (removal_shared_of sys)"
proof -
  have root: "Shard_generation_blob index shard uuid \<in> referenced_blobs new_data"
    using assms(2) by (auto simp: referenced_blobs_def shard_generation_blobs_def)
  have "generation_blobs (system_store (system_common sys)) index shard uuid
          \<subseteq> reachable_blobs (system_store (system_common sys)) new_data"
    using root by (auto simp: generation_blobs_def reachable_blobs_def blob_closure_def)
  also have "\<dots> \<subseteq> delete_protects (system_delete sys) (delete_view (system_common sys))"
    using assms(1)
    by (auto simp: delete_protects_def delete_position_footprint_def delete_view_def)
  finally show ?thesis by (auto simp: system_protected_views)
qed

lemma held_step:
  assumes "system_step participants sys sys'" and "held_generation sys' index shard uuid"
  shows "held_generation sys index shard uuid
         \<or> (\<exists>snapshot_id. system_shard sys (index, shard)
                          = Some (Report_result snapshot_id index shard uuid))
         \<or> (\<exists>run rewrite_map new_data published removals.
               system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)
               \<and> shard_generations new_data index shard = Some (Shard_generation uuid))"
proof (cases "system_sip sys' = system_sip sys")
  case True
  with assms(2) show ?thesis by (simp add: held_generation_def)
next
  case False
  from system_step_sip_generations[OF assms(1) False] obtain event where
    step: "sip_step (system_sip sys) event (system_sip sys')"
    and report: "\<forall>snapshot_id index shard generation.
        event = Some (Receive_shard_result
                        (Shard_snapshot_result snapshot_id index shard (Shard_snapshot_success generation)))
        \<longrightarrow> (\<exists>uuid. generation = Shard_generation uuid
                  \<and> system_shard sys (index, shard) = Some (Report_result snapshot_id index shard uuid)
                  \<and> system_shard sys' = (system_shard sys)((index, shard) := None)
                  \<and> chosen_uuids (system_common sys') = chosen_uuids (system_common sys))"
    and deleted: "\<forall>generation new_shard_generations.
        event = Some (Receive_delete_done generation new_shard_generations)
        \<longrightarrow> (\<exists>run rewrite_map new_data removals.
               system_delete sys = Some (Report_deleted run rewrite_map new_data generation removals)
               \<and> new_shard_generations = delete_done_shard_generations new_data)"
    by blast
  have "shard_held (system_sip sys') (index, shard) (Shard_generation uuid)"
    using assms(2) by (simp add: held_generation_def)
  from sip_step_held[OF step this] have
    "shard_held (system_sip sys) (index, shard) (Shard_generation uuid)
     \<or> (\<exists>snapshot_id index' shard'. event = Some (Receive_shard_result
          (Shard_snapshot_result snapshot_id index' shard' (Shard_snapshot_success (Shard_generation uuid))))
          \<and> (index, shard) = (index', shard'))
     \<or> (\<exists>generation news. event = Some (Receive_delete_done generation news)
          \<and> news (index, shard) = Shard_generation uuid)"
    by blast
  then show ?thesis
  proof (elim disjE exE conjE)
    assume "shard_held (system_sip sys) (index, shard) (Shard_generation uuid)"
    then show ?thesis by (simp add: held_generation_def)
  next
    fix snapshot_id index' shard'
    assume "event = Some (Receive_shard_result
          (Shard_snapshot_result snapshot_id index' shard' (Shard_snapshot_success (Shard_generation uuid))))"
      and "(index, shard) = (index', shard')"
    with report show ?thesis by auto
  next
    fix generation news
    assume ev: "event = Some (Receive_delete_done generation news)"
      and held: "news (index, shard) = Shard_generation uuid"
    from deleted ev obtain run rewrite_map new_data removals where
      "system_delete sys = Some (Report_deleted run rewrite_map new_data generation removals)"
      and "news = delete_done_shard_generations new_data" by blast
    with held show ?thesis
      by (auto simp: delete_done_shard_generations_def split: option.splits)
  qed
qed


text \<open>
  The master's generations are present and complete (K1), and no tail still has to remove a blob of
  one (K2).
\<close>

definition link_held_ok :: "system \<Rightarrow> bool"
  where "link_held_ok sys =
    (\<forall>index shard uuid. held_generation sys index shard uuid
       \<longrightarrow> shard_generation_blob_ok (system_store (system_common sys)) index shard uuid)"

definition link_held_unlisted :: "system \<Rightarrow> bool"
  where "link_held_unlisted sys =
    (\<forall>key entry index shard uuid.
       removal_records (system_removal sys) key = Some entry
       \<longrightarrow> held_generation sys index shard uuid
       \<longrightarrow> removal_blobs_left entry
           \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {})"

text \<open>A generation that is complete before a step is complete after it, if no tail removes a blob of it.\<close>

lemma generation_ok_step:
  assumes guarantee: "system_guarantee sys" and step: "system_step participants sys sys'"
    and ok: "shard_generation_blob_ok (system_store (system_common sys)) index shard uuid"
    and safe: "\<And>entry key. removal_records (system_removal sys) key = Some entry
                 \<Longrightarrow> removal_blobs_left entry
                     \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}
                     \<or> generation_blobs (system_store (system_common sys)) index shard uuid
                         \<subseteq> system_protected (removal_shared_of sys)"
  shows "shard_generation_blob_ok (system_store (system_common sys')) index shard uuid"
  using system_step_store_removed[OF guarantee step]
proof
  assume "store_extends (system_store (system_common sys)) (system_store (system_common sys'))"
  from shard_generation_blob_ok_extends[OF this ok] show ?thesis .
next
  assume "\<exists>removed key entry.
      removal_records (system_removal sys) key = Some entry
      \<and> removed \<in> removal_blobs_left entry
      \<and> removed \<notin> system_protected (removal_shared_of sys)
      \<and> system_store (system_common sys') = (system_store (system_common sys))(removed := None)"
  then obtain removed key entry where
    entry: "removal_records (system_removal sys) key = Some entry"
    and left: "removed \<in> removal_blobs_left entry"
    and unprotected: "removed \<notin> system_protected (removal_shared_of sys)"
    and store: "system_store (system_common sys') = (system_store (system_common sys))(removed := None)"
    by blast
  from safe[OF entry] left unprotected
  have "removed \<notin> generation_blobs (system_store (system_common sys)) index shard uuid" by blast
  from generation_ok_removed(1)[OF ok this] store show ?thesis by simp
qed

lemma link_held_ok_step:
  assumes guarantee: "system_guarantee sys" and typed: "link_store_typed sys"
    and held_ok: "link_held_ok sys" and unlisted: "link_held_unlisted sys"
    and step: "system_step participants sys sys'"
  shows "link_held_ok sys'"
  unfolding link_held_ok_def
proof (intro allI impI)
  fix index shard uuid
  assume held': "held_generation sys' index shard uuid"
  from held_step[OF step held'] show "shard_generation_blob_ok (system_store (system_common sys')) index shard uuid"
  proof (elim disjE exE conjE)
    assume held: "held_generation sys index shard uuid"
    from held_ok held have "shard_generation_blob_ok (system_store (system_common sys)) index shard uuid"
      by (simp add: link_held_ok_def)
    moreover from unlisted held have
      "\<And>entry key. removal_records (system_removal sys) key = Some entry
         \<Longrightarrow> removal_blobs_left entry
             \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}"
      by (auto simp: link_held_unlisted_def)
    ultimately show ?thesis by (blast intro: generation_ok_step[OF guarantee step])
  next
    fix snapshot_id
    assume report: "system_shard sys (index, shard) = Some (Report_result snapshot_id index shard uuid)"
    from guarantee have "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from shard_guarantee_sound[OF this report] have
      "shard_position_ok (shard_view (system_common sys)) (Report_result snapshot_id index shard uuid)"
      by (simp add: shard_record_sound_def)
    then have "shard_generation_blob_ok (system_store (system_common sys)) index shard uuid"
      by (simp add: shard_view_def)
    with report_generation_protected[OF report] show ?thesis
      by (blast intro: generation_ok_step[OF guarantee step])
  next
    fix run rewrite_map new_data published removals
    assume position: "system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)"
      and shard_gen: "shard_generations new_data index shard = Some (Shard_generation uuid)"
    from guarantee position have "references_present (system_store (system_common sys)) new_data"
      by (auto simp: system_guarantee_def delete_guarantee_def delete_view_def)
    from shard_generation_blob_ok_reachable[OF this[unfolded references_present_def] shard_gen]
      typed
    have "shard_generation_blob_ok (system_store (system_common sys)) index shard uuid"
      by (auto simp: link_store_typed_def store_typed_def)
    with delete_generation_protected[OF position shard_gen] show ?thesis
      by (blast intro: generation_ok_step[OF guarantee step])
  qed
qed


lemma generation_blobs_step:
  assumes guarantee: "system_guarantee sys" and step: "system_step participants sys sys'"
    and ok: "shard_generation_blob_ok (system_store (system_common sys)) index shard uuid"
    and safe: "\<And>entry key. removal_records (system_removal sys) key = Some entry
                 \<Longrightarrow> removal_blobs_left entry
                     \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}
                     \<or> generation_blobs (system_store (system_common sys)) index shard uuid
                         \<subseteq> system_protected (removal_shared_of sys)"
  shows "generation_blobs (system_store (system_common sys')) index shard uuid
           = generation_blobs (system_store (system_common sys)) index shard uuid"
  using system_step_store_removed[OF guarantee step]
proof
  assume ext: "store_extends (system_store (system_common sys)) (system_store (system_common sys'))"
  from ok have "system_store (system_common sys) (Shard_generation_blob index shard uuid) \<noteq> None"
    by (auto simp: shard_generation_blob_ok_def)
  from generation_blobs_extends[OF ext this] show ?thesis .
next
  assume "\<exists>removed key entry.
      removal_records (system_removal sys) key = Some entry
      \<and> removed \<in> removal_blobs_left entry
      \<and> removed \<notin> system_protected (removal_shared_of sys)
      \<and> system_store (system_common sys') = (system_store (system_common sys))(removed := None)"
  then obtain removed key entry where
    entry: "removal_records (system_removal sys) key = Some entry"
    and left: "removed \<in> removal_blobs_left entry"
    and unprotected: "removed \<notin> system_protected (removal_shared_of sys)"
    and store: "system_store (system_common sys') = (system_store (system_common sys))(removed := None)"
    by blast
  from safe[OF entry] left unprotected
  have "removed \<notin> generation_blobs (system_store (system_common sys)) index shard uuid" by blast
  from generation_ok_removed(2)[OF ok this] store show ?thesis by simp
qed

text \<open>
  The tails' lists, when no record gains a blob, keep the second clause: this is every step except
  the one that lists a container and the two that hand a list to the tails.
\<close>

lemma link_held_unlisted_general:
  assumes guarantee: "system_guarantee sys" and typed: "link_store_typed sys"
    and held_ok: "link_held_ok sys" and unlisted: "link_held_unlisted sys"
    and step: "system_step participants sys sys'"
    and records: "\<And>key entry blob_name. removal_records (system_removal sys') key = Some entry
                   \<Longrightarrow> blob_name \<in> removal_blobs_left entry
                   \<Longrightarrow> (\<exists>entry0. removal_records (system_removal sys) key = Some entry0
                              \<and> blob_name \<in> removal_blobs_left entry0)
                       \<or> blob_name \<in> added key"
    and added_ok: "\<And>key index shard uuid. held_generation sys' index shard uuid
                   \<Longrightarrow> added key \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}"
  shows "link_held_unlisted sys'"
  unfolding link_held_unlisted_def
proof (intro allI impI)
  fix key entry index shard uuid
  assume entry': "removal_records (system_removal sys') key = Some entry"
    and held': "held_generation sys' index shard uuid"
  have key_facts: "shard_generation_blob_ok (system_store (system_common sys)) index shard uuid
      \<and> (\<forall>entry1 key1. removal_records (system_removal sys) key1 = Some entry1
           \<longrightarrow> removal_blobs_left entry1
                 \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}
               \<or> generation_blobs (system_store (system_common sys)) index shard uuid
                   \<subseteq> system_protected (removal_shared_of sys))"
    using held_step[OF step held']
  proof (elim disjE exE conjE)
    assume held: "held_generation sys index shard uuid"
    from held_ok held have "shard_generation_blob_ok (system_store (system_common sys)) index shard uuid"
      by (simp add: link_held_ok_def)
    moreover from unlisted held have
      "\<forall>entry1 key1. removal_records (system_removal sys) key1 = Some entry1
         \<longrightarrow> removal_blobs_left entry1
               \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}"
      by (simp add: link_held_unlisted_def)
    ultimately show ?thesis by simp
  next
    fix snapshot_id
    assume report: "system_shard sys (index, shard) = Some (Report_result snapshot_id index shard uuid)"
    from guarantee have "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from shard_guarantee_sound[OF this report] have
      "shard_position_ok (shard_view (system_common sys)) (Report_result snapshot_id index shard uuid)"
      by (simp add: shard_record_sound_def)
    then show ?thesis using report_generation_protected[OF report] by (simp add: shard_view_def)
  next
    fix run rewrite_map new_data published removals
    assume position: "system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)"
      and shard_gen: "shard_generations new_data index shard = Some (Shard_generation uuid)"
    from guarantee position have "references_present (system_store (system_common sys)) new_data"
      by (auto simp: system_guarantee_def delete_guarantee_def delete_view_def)
    from shard_generation_blob_ok_reachable[OF this[unfolded references_present_def] shard_gen]
      typed
    show ?thesis using delete_generation_protected[OF position shard_gen]
      by (simp add: link_store_typed_def store_typed_def)
  qed
  then have ok: "shard_generation_blob_ok (system_store (system_common sys)) index shard uuid"
    and safe: "\<And>entry1 key1. removal_records (system_removal sys) key1 = Some entry1
        \<Longrightarrow> removal_blobs_left entry1
              \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}
            \<or> generation_blobs (system_store (system_common sys)) index shard uuid
                \<subseteq> system_protected (removal_shared_of sys)"
    using key_facts by blast+
  have same: "generation_blobs (system_store (system_common sys')) index shard uuid
          = generation_blobs (system_store (system_common sys)) index shard uuid"
    by (rule generation_blobs_step[OF guarantee step ok safe])
  show "removal_blobs_left entry
      \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}"
  proof (rule Int_emptyI)
    fix blob_name
    assume left: "blob_name \<in> removal_blobs_left entry"
      and member: "blob_name \<in> generation_blobs (system_store (system_common sys')) index shard uuid"
    from records[OF entry' left] show False
    proof
      assume "\<exists>entry0. removal_records (system_removal sys) key = Some entry0
                \<and> blob_name \<in> removal_blobs_left entry0"
      then obtain entry0 where entry0: "removal_records (system_removal sys) key = Some entry0"
        and in0: "blob_name \<in> removal_blobs_left entry0" by blast
      from guarantee entry0 have unprotected:
        "removal_blobs_left entry0 \<inter> system_protected (removal_shared_of sys) = {}"
        by (auto simp: system_guarantee_def system_removal.removal_guarantee_def
            system_removal.removal_unprotected_def)
      from member have "blob_name \<in> generation_blobs (system_store (system_common sys)) index shard uuid"
        by (simp add: same)
      with safe[OF entry0] unprotected in0 show False by blast
    next
      assume "blob_name \<in> added key"
      with added_ok[OF held'] member show False by blast
    qed
  qed
qed

lemma link_held_unlisted_shrink:
  assumes guarantee: "system_guarantee sys" and typed: "link_store_typed sys"
    and held_ok: "link_held_ok sys" and unlisted: "link_held_unlisted sys"
    and step: "system_step participants sys sys'"
    and shrink: "\<And>key entry. removal_records (system_removal sys') key = Some entry
                   \<Longrightarrow> \<exists>entry0. removal_records (system_removal sys) key = Some entry0
                              \<and> removal_blobs_left entry \<subseteq> removal_blobs_left entry0"
  shows "link_held_unlisted sys'"
  using link_held_unlisted_general[OF guarantee typed held_ok unlisted step, where added = "\<lambda>key. {}"]
    shrink by blast


section \<open>The shapes of the steps that move the tails\<close>

lemma removal_step_shape:
  assumes step: "system_step participants sys sys'"
  shows "system_removal sys' = system_removal sys
    \<or> (\<exists>rem_after shared_after.
         system_removal.removal_step (system_removal sys) (removal_shared_of sys) None rem_after shared_after
         \<and> system_removal sys' = rem_after
         \<and> system_sip sys' = system_sip sys
         \<and> system_common sys' = removal_inject shared_after (system_common sys))
    \<or> (\<exists>request finalize_after rem_after.
         finalizer_step (system_finalize sys) (finalize_view (system_common sys))
           (Some (Cleanup_emitted request)) finalize_after (finalize_view (system_common sys))
         \<and> system_removal.removal_step (system_removal sys) (removal_shared_of sys)
             (Some (Finalize_list_received request)) rem_after (removal_shared_of sys)
         \<and> system_removal sys' = rem_after \<and> system_finalize sys' = finalize_after
         \<and> system_common sys' = system_common sys \<and> system_sip sys' = system_sip sys
         \<and> system_delete sys' = system_delete sys)
    \<or> (\<exists>request delete_after rem_after.
         delete_step (system_delete sys) (delete_view (system_common sys))
           (Some (Removal_emitted request)) delete_after (delete_view (system_common sys))
         \<and> system_removal.removal_step (system_removal sys) (removal_shared_of sys)
             (Some (Delete_list_received request)) rem_after (removal_shared_of sys)
         \<and> system_removal sys' = rem_after \<and> system_delete sys' = delete_after
         \<and> system_common sys' = system_common sys \<and> system_sip sys' = system_sip sys
         \<and> system_finalize sys' = system_finalize sys)"
proof (cases "Removal_component \<in> participants")
  case False
  from system_step_frame_locals[OF step] False show ?thesis by simp
next
  case True
  from step True show ?thesis by (cases rule: system_step.cases) auto
qed


section \<open>What one step of a tail adds to its blobs\<close>

definition record_containers :: "removal_local \<Rightarrow> nat \<Rightarrow> index_id set"
  where "record_containers local key =
    (case removal_records local key of None \<Rightarrow> {} | Some entry \<Rightarrow> removal_containers_left entry)"

lemma removal_remove_blob_added:
  assumes "system_removal.removal_remove_blob key0 blob0 local shared local' shared'"
    and "removal_records local' key = Some entry" and "blob_name \<in> removal_blobs_left entry"
  shows "\<exists>entry0. removal_records local key = Some entry0 \<and> blob_name \<in> removal_blobs_left entry0"
  using assms unfolding system_removal.removal_remove_blob_def
  by (auto split: if_splits)

lemma removal_finish_added:
  assumes "system_removal.removal_finish_record key0 local shared local' shared'"
    and "removal_records local' key = Some entry" and "blob_name \<in> removal_blobs_left entry"
  shows "\<exists>entry0. removal_records local key = Some entry0 \<and> blob_name \<in> removal_blobs_left entry0"
  using assms unfolding system_removal.removal_finish_record_def
  by (auto split: if_splits)

lemma removal_list_container_added:
  assumes "system_removal.removal_list_container key0 container local shared local' shared'"
    and "removal_records local' key = Some entry" and "blob_name \<in> removal_blobs_left entry"
  shows "(\<exists>entry0. removal_records local key = Some entry0 \<and> blob_name \<in> removal_blobs_left entry0)
         \<or> blob_name \<in> blobs_in_containers (record_containers local key)"
  using assms
  unfolding system_removal.removal_list_container_def record_containers_def
proof (elim exE conjE)
  fix found repository_store' old_record
  assume rec0: "removal_records local key0 = Some old_record"
    and container: "container \<in> removal_containers_left old_record"
    and listed: "(found, repository_store') \<in> list_blobs_by_prefix
                   (\<lambda>blob_name index. blob_index blob_name = Some index) container (removal_store shared)"
    and local': "local' = local\<lparr>removal_records := (removal_records local)
                    (key0 \<mapsto> old_record\<lparr>removal_blobs_left := removal_blobs_left old_record \<union> found,
                                  removal_containers_left := removal_containers_left old_record - {container}\<rparr>)\<rparr>"
    and entry: "removal_records local' key = Some entry"
    and member: "blob_name \<in> removal_blobs_left entry"
  show "(\<exists>entry0. removal_records local key = Some entry0 \<and> blob_name \<in> removal_blobs_left entry0)
        \<or> blob_name \<in> blobs_in_containers
              (case removal_records local key of None \<Rightarrow> {} | Some entry \<Rightarrow> removal_containers_left entry)"
  proof (cases "key = key0")
    case False
    with entry local' member show ?thesis by auto
  next
    case True
    with entry local' have "entry = old_record\<lparr>removal_blobs_left := removal_blobs_left old_record \<union> found,
                                 removal_containers_left := removal_containers_left old_record - {container}\<rparr>"
      by simp
    with member have "blob_name \<in> removal_blobs_left old_record \<or> blob_name \<in> found" by simp
    then show ?thesis
    proof
      assume "blob_name \<in> removal_blobs_left old_record"
      with rec0 True show ?thesis by auto
    next
      assume "blob_name \<in> found"
      from list_blobs_by_prefix_response[OF listed] this have "blob_index blob_name = Some container" by simp
      with rec0 True container show ?thesis by (auto simp: blobs_in_containers_def)
    qed
  qed
qed

lemma removal_none_added:
  assumes "system_removal.removal_step local shared None local' shared'"
    and "removal_records local' key = Some entry" and "blob_name \<in> removal_blobs_left entry"
  shows "(\<exists>entry0. removal_records local key = Some entry0 \<and> blob_name \<in> removal_blobs_left entry0)
         \<or> blob_name \<in> blobs_in_containers (record_containers local key)"
  using assms(1)
  unfolding system_removal.removal_step_def
proof (elim disjE conjE exE)
  fix blobs assume "None = Some (Finalize_list_received (Cleanup_list blobs))" then show ?thesis by simp
next
  fix blobs containers assume "None = Some (Delete_list_received (Delete_cleanup_list blobs containers))"
  then show ?thesis by simp
next
  fix key1 blob1
  assume "system_removal.removal_remove_blob key1 blob1 local shared local' shared'"
  from removal_remove_blob_added[OF this assms(2,3)] show ?thesis by blast
next
  fix key1 container1
  assume "system_removal.removal_list_container key1 container1 local shared local' shared'"
  from removal_list_container_added[OF this assms(2,3)] show ?thesis by blast
next
  fix key1
  assume "system_removal.removal_finish_record key1 local shared local' shared'"
  from removal_finish_added[OF this assms(2,3)] show ?thesis by blast
qed


fun event_blobs :: "removal_event \<Rightarrow> blob_name set"
  where "event_blobs (Finalize_list_received (Cleanup_list blobs)) = blobs"
  | "event_blobs (Delete_list_received (Delete_cleanup_list blobs containers)) = blobs"

lemma removal_create_added:
  assumes "system_removal.removal_step local shared (Some event) local' shared'"
    and "removal_records local' key = Some entry" and "blob_name \<in> removal_blobs_left entry"
  shows "(\<exists>entry0. removal_records local key = Some entry0 \<and> blob_name \<in> removal_blobs_left entry0)
         \<or> blob_name \<in> event_blobs event"
  using assms(1)
  unfolding system_removal.removal_step_def system_removal.removal_create_record_def
proof (elim disjE conjE exE)
  fix blobs key1
  assume "Some event = Some (Finalize_list_received (Cleanup_list blobs))"
    and "local' = local\<lparr>removal_records := (removal_records local)(key1 \<mapsto> \<lparr>
              removal_list_blobs = blobs, removal_list_containers = {}, removal_blobs_left = blobs,
              removal_containers_left = {}\<rparr>), removal_received := insert (blobs, {}) (removal_received local)\<rparr>"
  with assms(2,3) show ?thesis by (cases "key = key1") auto
next
  fix blobs containers key1
  assume "Some event = Some (Delete_list_received (Delete_cleanup_list blobs containers))"
    and "local' = local\<lparr>removal_records := (removal_records local)(key1 \<mapsto> \<lparr>
              removal_list_blobs = blobs, removal_list_containers = containers, removal_blobs_left = blobs,
              removal_containers_left = containers\<rparr>), removal_received := insert (blobs, containers) (removal_received local)\<rparr>"
  with assms(2,3) show ?thesis by (cases "key = key1") auto
next
  fix key1 blob1 assume "Some event = None" then show ?thesis by simp
next
  fix key1 container1 assume "Some event = None" then show ?thesis by simp
next
  fix key1 assume "Some event = None" then show ?thesis by simp
qed

lemma generation_blobs_index:
  assumes "blob_name \<in> generation_blobs store index shard uuid"
  shows "blob_index blob_name = Some index"
  using assms
  by (auto simp: generation_blobs_def blob_children_def stored_data_blobs_def
      split: option.splits blob_content.splits)

section \<open>The containers and the pending lists\<close>

definition link_held_containers :: "system \<Rightarrow> bool"
  where "link_held_containers sys =
    (\<forall>key entry index shard uuid. removal_records (system_removal sys) key = Some entry
       \<longrightarrow> held_generation sys index shard uuid
       \<longrightarrow> index \<notin> removal_containers_left entry)"

definition pending_blobs :: "system \<Rightarrow> blob_name set"
  where "pending_blobs sys =
    (case system_finalize sys of
       Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list) \<Rightarrow> cleanup_list
     | _ \<Rightarrow> {})
    \<union> (case system_delete sys of
         Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> fst removals
       | _ \<Rightarrow> {})"

definition pending_containers :: "system \<Rightarrow> index_id set"
  where "pending_containers sys =
    (case system_delete sys of
       Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> snd removals
     | _ \<Rightarrow> {})"

definition link_held_pending :: "system \<Rightarrow> bool"
  where "link_held_pending sys =
    (\<forall>index shard uuid. held_generation sys index shard uuid
       \<longrightarrow> pending_blobs sys \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}
         \<and> index \<notin> pending_containers sys)"

lemma link_held_unlisted_step:
  assumes guarantee: "system_guarantee sys" and typed: "link_store_typed sys"
    and held_ok: "link_held_ok sys" and unlisted: "link_held_unlisted sys"
    and containers: "link_held_containers sys" and pending: "link_held_pending sys"
    and step: "system_step participants sys sys'"
  shows "link_held_unlisted sys'"
  using removal_step_shape[OF step]
proof (elim disjE exE conjE)
  assume same: "system_removal sys' = system_removal sys"
  show ?thesis
    by (rule link_held_unlisted_general[OF guarantee typed held_ok unlisted step, where added = "\<lambda>key. {}"])
       (use same in auto)
next
  fix rem_after shared_after
  assume rstep: "system_removal.removal_step (system_removal sys) (removal_shared_of sys) None rem_after shared_after"
    and rem': "system_removal sys' = rem_after" and sip: "system_sip sys' = system_sip sys"
  show ?thesis
  proof (rule link_held_unlisted_general[OF guarantee typed held_ok unlisted step,
        where added = "\<lambda>key. blobs_in_containers (record_containers (system_removal sys) key)"])
    fix key entry blob_name
    assume "removal_records (system_removal sys') key = Some entry" "blob_name \<in> removal_blobs_left entry"
    from removal_none_added[OF rstep] this[unfolded rem']
    show "(\<exists>entry0. removal_records (system_removal sys) key = Some entry0
               \<and> blob_name \<in> removal_blobs_left entry0)
          \<or> blob_name \<in> blobs_in_containers (record_containers (system_removal sys) key)" by blast
  next
    fix key index shard uuid
    assume held': "held_generation sys' index shard uuid"
    then have held: "held_generation sys index shard uuid" using sip by (simp add: held_generation_def)
    show "blobs_in_containers (record_containers (system_removal sys) key)
          \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}"
    proof (rule Int_emptyI)
      fix blob_name
      assume in_containers: "blob_name \<in> blobs_in_containers (record_containers (system_removal sys) key)"
        and member: "blob_name \<in> generation_blobs (system_store (system_common sys')) index shard uuid"
      from generation_blobs_index[OF member] in_containers
      have "index \<in> record_containers (system_removal sys) key" by (auto simp: blobs_in_containers_def)
      then obtain entry where entry: "removal_records (system_removal sys) key = Some entry"
        and "index \<in> removal_containers_left entry"
        by (auto simp: record_containers_def split: option.splits)
      with containers[unfolded link_held_containers_def, rule_format, OF entry held] show False by blast
    qed
  qed
next
  fix request finalize_after rem_after
  assume fstep: "finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                   (Some (Cleanup_emitted request)) finalize_after (finalize_view (system_common sys))"
    and rstep: "system_removal.removal_step (system_removal sys) (removal_shared_of sys)
                   (Some (Finalize_list_received request)) rem_after (removal_shared_of sys)"
    and rem': "system_removal sys' = rem_after" and common: "system_common sys' = system_common sys"
    and sip: "system_sip sys' = system_sip sys"
  obtain blobs where request: "request = Cleanup_list blobs" by (cases request)
  from finalizer_step_cleanup_emitted[OF fstep[unfolded request]] obtain snapshot_id expected existing new_data published
    where position: "system_finalize sys = Some (Emit_cleanup_list snapshot_id expected existing new_data published blobs)"
    by blast
  show ?thesis
  proof (rule link_held_unlisted_general[OF guarantee typed held_ok unlisted step, where added = "\<lambda>key. blobs"])
    fix key entry blob_name
    assume "removal_records (system_removal sys') key = Some entry" "blob_name \<in> removal_blobs_left entry"
    from removal_create_added[OF rstep[unfolded request]] this[unfolded rem'] show
      "(\<exists>entry0. removal_records (system_removal sys) key = Some entry0
               \<and> blob_name \<in> removal_blobs_left entry0) \<or> blob_name \<in> blobs" by auto
  next
    fix key index shard uuid
    assume held': "held_generation sys' index shard uuid"
    then have held: "held_generation sys index shard uuid" using sip by (simp add: held_generation_def)
    from pending held have "pending_blobs sys \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}"
      by (simp add: link_held_pending_def)
    with position show "blobs \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}"
      by (auto simp: pending_blobs_def common)
  qed
next
  fix request delete_after rem_after
  assume dstep: "delete_step (system_delete sys) (delete_view (system_common sys))
                   (Some (Removal_emitted request)) delete_after (delete_view (system_common sys))"
    and rstep: "system_removal.removal_step (system_removal sys) (removal_shared_of sys)
                   (Some (Delete_list_received request)) rem_after (removal_shared_of sys)"
    and rem': "system_removal sys' = rem_after" and common: "system_common sys' = system_common sys"
    and sip: "system_sip sys' = system_sip sys"
  obtain blobs containers where request: "request = Delete_cleanup_list blobs containers" by (cases request)
  from delete_step_removal_emitted[OF dstep[unfolded request]] obtain run rewrite_map new_data published
    where position: "system_delete sys = Some (Emit_removal_list run rewrite_map new_data published (blobs, containers))"
    by blast
  show ?thesis
  proof (rule link_held_unlisted_general[OF guarantee typed held_ok unlisted step, where added = "\<lambda>key. blobs"])
    fix key entry blob_name
    assume "removal_records (system_removal sys') key = Some entry" "blob_name \<in> removal_blobs_left entry"
    from removal_create_added[OF rstep[unfolded request]] this[unfolded rem'] show
      "(\<exists>entry0. removal_records (system_removal sys) key = Some entry0
               \<and> blob_name \<in> removal_blobs_left entry0) \<or> blob_name \<in> blobs" by auto
  next
    fix key index shard uuid
    assume held': "held_generation sys' index shard uuid"
    then have held: "held_generation sys index shard uuid" using sip by (simp add: held_generation_def)
    from pending held have "pending_blobs sys \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}"
      by (simp add: link_held_pending_def)
    with position show "blobs \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}"
      by (auto simp: pending_blobs_def common)
  qed
qed


section \<open>The containers of the tails are not those of a held generation\<close>

fun event_containers :: "removal_event option \<Rightarrow> index_id set"
  where "event_containers (Some (Delete_list_received (Delete_cleanup_list blobs containers))) = containers"
  | "event_containers event = {}"

lemma removal_step_containers:
  assumes "system_removal.removal_step local shared event local' shared'"
    and "removal_records local' key = Some entry" and "index \<in> removal_containers_left entry"
  shows "(\<exists>entry0. removal_records local key = Some entry0 \<and> index \<in> removal_containers_left entry0)
         \<or> index \<in> event_containers event"
  using assms(1)
  unfolding system_removal.removal_step_def system_removal.removal_create_record_def
    system_removal.removal_remove_blob_def system_removal.removal_list_container_def
    system_removal.removal_finish_record_def
proof (elim disjE conjE exE)
  fix blobs key1
  assume "event = Some (Finalize_list_received (Cleanup_list blobs))"
    and "local' = local\<lparr>removal_records := (removal_records local)(key1 \<mapsto> \<lparr>
              removal_list_blobs = blobs, removal_list_containers = {}, removal_blobs_left = blobs,
              removal_containers_left = {}\<rparr>), removal_received := insert (blobs, {}) (removal_received local)\<rparr>"
  with assms(2,3) show ?thesis by (cases "key = key1") auto
next
  fix blobs containers key1
  assume "event = Some (Delete_list_received (Delete_cleanup_list blobs containers))"
    and "local' = local\<lparr>removal_records := (removal_records local)(key1 \<mapsto> \<lparr>
              removal_list_blobs = blobs, removal_list_containers = containers, removal_blobs_left = blobs,
              removal_containers_left = containers\<rparr>), removal_received := insert (blobs, containers) (removal_received local)\<rparr>"
  with assms(2,3) show ?thesis by (cases "key = key1") auto
next
  fix key1 blob1 old_record response store1
  assume "removal_records local key1 = Some old_record"
    and "local' = local\<lparr>removal_records := (removal_records local)
           (key1 \<mapsto> old_record\<lparr>removal_blobs_left := removal_blobs_left old_record - {blob1}\<rparr>)\<rparr>"
  with assms(2,3) show ?thesis by (cases "key = key1") auto
next
  fix key1 container1 old_record found store1
  assume "removal_records local key1 = Some old_record"
    and "local' = local\<lparr>removal_records := (removal_records local)
           (key1 \<mapsto> old_record\<lparr>removal_blobs_left := removal_blobs_left old_record \<union> found,
                         removal_containers_left := removal_containers_left old_record - {container1}\<rparr>)\<rparr>"
  with assms(2,3) show ?thesis by (cases "key = key1") auto
next
  fix key1 old_record
  assume "removal_records local key1 = Some old_record"
    and "local' = local\<lparr>removal_records := (removal_records local)(key1 := None)\<rparr>"
  with assms(2,3) show ?thesis by (cases "key = key1") auto
qed

lemma link_held_containersD:
  assumes "link_held_containers sys" and "removal_records (system_removal sys) key = Some entry"
    and "held_generation sys index shard uuid"
  shows "index \<notin> removal_containers_left entry"
  using assms unfolding link_held_containers_def by blast

lemma link_held_containers_step:
  assumes guarantee: "system_guarantee sys" and containers: "link_held_containers sys"
    and pending: "link_held_pending sys" and dropping: "dropping_containers sys"
    and wellformed: "link_data_wellformed sys"
    and step: "system_step participants sys sys'"
  shows "link_held_containers sys'"
  unfolding link_held_containers_def
proof (intro allI impI)
  fix key entry index shard uuid
  assume entry': "removal_records (system_removal sys') key = Some entry"
    and held': "held_generation sys' index shard uuid"
  show "index \<notin> removal_containers_left entry"
  proof
    assume in': "index \<in> removal_containers_left entry"
    from removal_step_shape[OF step] show False
    proof (elim disjE exE conjE)
      assume same: "system_removal sys' = system_removal sys"
      from entry' same in' have entry: "removal_records (system_removal sys) key = Some entry" by simp
      have dropped: "index \<in> dropping sys"
        using entry in' by (auto simp: dropping_def removal_left_def ran_def)
      with dropping have not_live: "index \<notin> live_indices sys" by (simp add: dropping_containers_def)
      from held_step[OF step held'] show False
      proof (elim disjE exE conjE)
        assume "held_generation sys index shard uuid"
        with link_held_containersD[OF containers entry] in' show False by blast
      next
        fix snapshot_id
        assume "system_shard sys (index, shard) = Some (Report_result snapshot_id index shard uuid)"
        then have "index \<in> shard_record_indices (system_shard sys)" by (auto simp: shard_record_indices_def)
        with not_live show False by (simp add: live_indices_def)
      next
        fix run rewrite_map new_data published removals
        assume position: "system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)"
          and gen: "shard_generations new_data index shard = Some (Shard_generation uuid)"
        from wellformed position have "data_wellformed new_data"
          by (simp add: link_data_wellformed_def delete_data_wellformed_def)
        from data_wellformedD[OF this, of index shard] gen have "index \<in> data_indices new_data" by simp
        then have "index \<in> delete_indices (system_delete sys)" using position by (simp add: delete_indices_def)
        with not_live show False by (simp add: live_indices_def)
      qed
    next
      fix rem_after shared_after
      assume rstep: "system_removal.removal_step (system_removal sys) (removal_shared_of sys) None rem_after shared_after"
        and rem': "system_removal sys' = rem_after" and sip: "system_sip sys' = system_sip sys"
      from entry' rem' have entry'': "removal_records rem_after key = Some entry" by simp
      from removal_step_containers[OF rstep entry'' in'] obtain entry0 where
        "removal_records (system_removal sys) key = Some entry0" "index \<in> removal_containers_left entry0"
        by auto
      with held' sip have "held_generation sys index shard uuid" by (simp add: held_generation_def)
      with link_held_containersD[OF containers \<open>removal_records (system_removal sys) key = Some entry0\<close>]
        \<open>index \<in> removal_containers_left entry0\<close> show False by blast
    next
      fix request finalize_after rem_after
      assume rstep: "system_removal.removal_step (system_removal sys) (removal_shared_of sys)
                       (Some (Finalize_list_received request)) rem_after (removal_shared_of sys)"
        and rem': "system_removal sys' = rem_after" and sip: "system_sip sys' = system_sip sys"
      from entry' rem' have entry'': "removal_records rem_after key = Some entry" by simp
      from removal_step_containers[OF rstep entry'' in'] obtain entry0 where
        "removal_records (system_removal sys) key = Some entry0" "index \<in> removal_containers_left entry0"
        by (cases request) auto
      with held' sip have "held_generation sys index shard uuid" by (simp add: held_generation_def)
      with link_held_containersD[OF containers \<open>removal_records (system_removal sys) key = Some entry0\<close>]
        \<open>index \<in> removal_containers_left entry0\<close> show False by blast
    next
      fix request delete_after rem_after
      assume dstep: "delete_step (system_delete sys) (delete_view (system_common sys))
                       (Some (Removal_emitted request)) delete_after (delete_view (system_common sys))"
        and rstep: "system_removal.removal_step (system_removal sys) (removal_shared_of sys)
                       (Some (Delete_list_received request)) rem_after (removal_shared_of sys)"
        and rem': "system_removal sys' = rem_after" and sip: "system_sip sys' = system_sip sys"
      obtain blobs containers_list where request: "request = Delete_cleanup_list blobs containers_list"
        by (cases request)
      from delete_step_removal_emitted[OF dstep[unfolded request]] obtain run rewrite_map new_data published where
        position: "system_delete sys = Some (Emit_removal_list run rewrite_map new_data published (blobs, containers_list))"
        by blast
      from held' sip have held: "held_generation sys index shard uuid" by (simp add: held_generation_def)
      from entry' rem' have entry'': "removal_records rem_after key = Some entry" by simp
      from removal_step_containers[OF rstep entry'' in']
      have "(\<exists>entry0. removal_records (system_removal sys) key = Some entry0
                  \<and> index \<in> removal_containers_left entry0) \<or> index \<in> containers_list"
        by (simp add: request)
      then show False
      proof
        assume "\<exists>entry0. removal_records (system_removal sys) key = Some entry0
                  \<and> index \<in> removal_containers_left entry0"
        then obtain entry0 where "removal_records (system_removal sys) key = Some entry0"
          "index \<in> removal_containers_left entry0" by blast
        with link_held_containersD[OF containers _ held] show False by blast
      next
        assume "index \<in> containers_list"
        with pending held position show False by (auto simp: link_held_pending_def pending_containers_def)
      qed
    qed
  qed
qed


section \<open>After a delete is done, the master holds the generations of its new data only\<close>

lemma latest_generation_queued:
  assumes "\<forall>entry \<in> set entry_list. shards entry key = None \<or> shards entry key = Some Shard_queued"
  shows "latest_generation base (chain key entry_list) = base"
  using assms by (induction entry_list) (auto split: option.splits)

lemma sip_delete_done_held:
  assumes step: "sip_step state (Some (Receive_delete_done new_root news)) state'"
    and queued: "executing_queued state" and held: "shard_held state' key g"
  shows "news key = g"
  using step
proof (cases rule: sip_step.cases)
  case (finish_delete_snapshots before deletion after)
  have executing: "executing_deletion (deletions state)"
    using finish_delete_snapshots by (auto simp: executing_deletion_def)
  with queued have all_queued: "\<forall>entry \<in> set (entries state). \<forall>key status.
      shards entry key = Some status \<longrightarrow> status = Shard_queued"
    unfolding executing_queued_def by blast
  then have chain_queued: "\<forall>entry \<in> set (entries state).
      shards entry key = None \<or> shards entry key = Some Shard_queued"
    by (metis option.exhaust)
  have copy: "repository_shard_generations state' = news"
    using finish_delete_snapshots by (auto simp: finish_delete_state_def Let_def)
  have entries': "entries state' = rebase_entries (safe_generation state) new_root
         (start_queued_shards (inflight_generation news (entries state)) {} (entries state))"
    using finish_delete_snapshots by (auto simp: finish_delete_state_def Let_def)
  from held consider (repository) "repository_shard_generations state' key = g"
    | (held_entry) other where "other \<in> set (entries state')"
        "shards other key = Some (Snapshots_In_Progress.Shard_init g)
         \<or> shards other key = Some (Snapshots_In_Progress.Shard_success g)"
    by (auto simp: shard_held_def)
  then show ?thesis
  proof cases
    case repository
    with copy show ?thesis by simp
  next
    case (held_entry other)
    from held_entry(1) entries' obtain mid where mid: "mid \<in> set (start_queued_shards
                                          (inflight_generation news (entries state)) {} (entries state))"
      and same: "shards mid = shards other"
      by (auto simp: rebase_entries_def)
    from start_queued_held[OF mid] held_entry(2) same
    consider (existing) "\<exists>e \<in> set (entries state). shards e key = Some (Snapshots_In_Progress.Shard_init g)
                                                   \<or> shards e key = Some (Snapshots_In_Progress.Shard_success g)"
      | (started) "g = inflight_generation news (entries state) key" by metis
    then show ?thesis
    proof cases
      case existing
      then obtain e where "e \<in> set (entries state)" and
        "shards e key = Some (Snapshots_In_Progress.Shard_init g)
         \<or> shards e key = Some (Snapshots_In_Progress.Shard_success g)" by blast
      with all_queued have False by blast
      then show ?thesis by simp
    next
      case started
      from latest_generation_queued[OF chain_queued, of "news key"] started
      show ?thesis by (simp add: inflight_generation_def)
    qed
  qed
qed


lemma system_step_delete_report:
  assumes step: "system_step participants sys sys'"
    and before: "system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)"
    and after: "system_delete sys' = Some (Emit_removal_list run rewrite_map new_data published removals)"
  shows "sip_step (system_sip sys)
           (Some (Receive_delete_done published (delete_done_shard_generations new_data))) (system_sip sys')
         \<and> system_common sys' = system_common sys"
  using step
proof (cases rule: system_step.cases)
  case (delete_report reported_generation reported_shards delete_after sip_after)
  have emit: "delete_after = Some (Emit_removal_list run rewrite_map new_data published removals)"
    using after delete_report(4) by simp
  from delete_step_emit[OF delete_report(2) emit] have gen: "reported_generation = published" by simp
  from delete_step_report_data[of "system_delete sys" _ reported_generation reported_shards delete_after]
    delete_report(2) obtain run' rewrite_map' new_data' removals' where
    "system_delete sys = Some (Report_deleted run' rewrite_map' new_data' reported_generation removals')"
    "reported_shards = delete_done_shard_generations new_data'" by blast
  with before gen have "reported_shards = delete_done_shard_generations new_data" by simp
  with gen show ?thesis using delete_report(3,4) by simp
qed (use before after in \<open>simp_all, (auto dest: delete_step_emit)+\<close>)


section \<open>The containers a delete is going to hand over are not those of a held generation\<close>

definition link_held_pending_containers :: "system \<Rightarrow> bool"
  where "link_held_pending_containers sys =
    (\<forall>index shard uuid. held_generation sys index shard uuid \<longrightarrow> index \<notin> pending_containers sys)"

lemma link_held_pending_containersD:
  "\<lbrakk> link_held_pending_containers sys; held_generation sys index shard uuid \<rbrakk>
   \<Longrightarrow> index \<notin> pending_containers sys"
  unfolding link_held_pending_containers_def by blast

lemma pending_containers_dropping: "pending_containers sys \<subseteq> dropping sys"
  by (auto simp: pending_containers_def dropping_def delete_dropped_def split: option.splits delete_position.splits)

lemma link_held_pending_containers_step:
  assumes guarantee: "system_guarantee sys" and pending: "link_held_pending_containers sys"
    and dropping: "dropping_containers sys" and wellformed: "link_data_wellformed sys"
    and step: "system_step participants sys sys'"
  shows "link_held_pending_containers sys'"
  unfolding link_held_pending_containers_def
proof (intro allI impI)
  fix index shard uuid
  assume held': "held_generation sys' index shard uuid"
  show "index \<notin> pending_containers sys'"
  proof (cases "\<exists>run rewrite_map new_data published removals.
      system_delete sys' = Some (Emit_removal_list run rewrite_map new_data published removals)")
  case False
    then have "pending_containers sys' = {}"
      by (auto simp: pending_containers_def split: option.splits delete_position.splits)
    then show ?thesis by simp
  next
    case True
    then obtain run rewrite_map new_data published removals where
      after: "system_delete sys' = Some (Emit_removal_list run rewrite_map new_data published removals)"
      by blast
    show ?thesis
    proof (cases "system_delete sys' = system_delete sys")
      case True
      with after have emit: "system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)"
        by simp
      from held_step[OF step held'] show ?thesis
      proof (elim disjE exE conjE)
        assume "held_generation sys index shard uuid"
        with link_held_pending_containersD[OF pending] show ?thesis
          using True by (simp add: pending_containers_def)
      next
        fix snapshot_id
        assume "system_shard sys (index, shard) = Some (Report_result snapshot_id index shard uuid)"
        then have live: "index \<in> live_indices sys" by (auto simp: live_indices_def shard_record_indices_def)
        show ?thesis
        proof
          assume "index \<in> pending_containers sys'"
          then have "index \<in> pending_containers sys" using True by (simp add: pending_containers_def)
          with pending_containers_dropping dropping live show False
            by (auto simp: dropping_containers_def)
        qed
      next
        fix run1 rewrite_map1 new_data1 published1 removals1
        assume "system_delete sys = Some (Report_deleted run1 rewrite_map1 new_data1 published1 removals1)"
        with emit show ?thesis by simp
      qed
    next
      case False
      from system_step_delete_move[OF step] False obtain event shared' where
        dstep: "delete_step (system_delete sys) (delete_view (system_common sys)) event (system_delete sys') shared'"
        by blast
      from delete_step_emit[OF dstep after] have before:
        "system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)" by simp
      from system_step_delete_report[OF step before after]
      have sip: "sip_step (system_sip sys) (Some (Receive_delete_done published
                   (delete_done_shard_generations new_data))) (system_sip sys')" by simp
      from guarantee have queued: "executing_queued (system_sip sys)"
        by (simp add: system_guarantee_def sip_guarantee_def)
      from held' have "shard_held (system_sip sys') (index, shard) (Shard_generation uuid)"
        by (simp add: held_generation_def)
      from sip_delete_done_held[OF sip queued this]
      have "shard_generations new_data index shard = Some (Shard_generation uuid)"
        by (auto simp: delete_done_shard_generations_def split: option.splits)
      with wellformed before have in_data: "index \<in> data_indices new_data"
        using data_wellformedD[of new_data index shard]
        by (auto simp: link_data_wellformed_def delete_data_wellformed_def)
      from guarantee have dg: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from dg before have ok: "delete_position_ok (delete_view (system_common sys))
          (Report_deleted run rewrite_map new_data published removals)"
        unfolding delete_guarantee_def by blast
      then obtain preserved where "removals = delete_removals run rewrite_map new_data published preserved"
        by simp blast
      with in_data have "index \<notin> snd removals"
        by (auto simp: delete_removals_def removed_containers_def)
      with after show ?thesis by (simp add: pending_containers_def)
    qed
  qed
qed


section \<open>K3a: the cleanup list of a finalize\<close>

text \<open>
  What a step does to the finalize and to the master's copy: either the finalize stays and the copy
  stays or a delete reports (which needs the delete's write slot), or the finalize moves and the
  copy stays unless this is its own report.
\<close>

lemma system_step_finalize_copy:
  assumes "system_step participants sys sys'"
  shows "(system_finalize sys' = system_finalize sys
          \<and> (repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
             \<or> (\<exists>reported reported_shards.
                   sip_step (system_sip sys) (Some (Receive_delete_done reported reported_shards)) (system_sip sys'))))
         \<or> (\<exists>event shared_after.
               finalizer_step (system_finalize sys) (finalize_view (system_common sys)) event
                 (system_finalize sys') shared_after
               \<and> ((\<forall>response. event \<noteq> Some (Finalize_reported response))
                    \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)))"
  using assms
proof (cases rule: system_step.cases)
  case (sip_alone event sip_after)
  from sip_local_event_cases[OF sip_alone(3)] have nf: "\<forall>snapshot_id reported.
              event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
    and nd: "\<forall>reported shards. event \<noteq> Some (Receive_delete_done reported shards)" by simp_all
  from sip_step_copy_stays[OF sip_alone(2) nf nd] sip_alone(6) show ?thesis by simp
next
  case (shard_result result shard_after shared_after sip_after)
  from sip_step_copy_stays[OF shard_result(3)] shard_result(4) show ?thesis by simp
next
  case (finalize_alone finalize_after shared_after)
  with finalize_alone show ?thesis by auto
next
  case (finalize_request request finalize_after sip_after)
  from sip_step_copy_stays[OF finalize_request(2)] finalize_request(3,4) show ?thesis by auto
next
  case (root_request_finalize request finalize_after root_after)
  then show ?thesis by auto
next
  case (root_publish_finalize result root_after shared_after finalize_after)
  then show ?thesis by auto
next
  case (finalize_report response finalize_after sip_after)
  then show ?thesis
    by (intro disjI2 exI[of _ "Some (Finalize_reported response)"]
        exI[of _ "finalize_view (system_common sys)"]) auto
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  then show ?thesis by auto
next
  case (finalize_list request finalize_after removal_after)
  then show ?thesis by auto
next
  case (delete_request request sip_after delete_after)
  from sip_step_copy_stays[OF delete_request(2)] delete_request(3,4) show ?thesis by auto
next
  case (restore_marker marker restore_after sip_after)
  from sip_step_copy_stays[OF restore_marker(3)] restore_marker(4,5) show ?thesis by auto
qed (auto)


lemma sip_step_delete_done_task:
  assumes "sip_step state (Some (Receive_delete_done reported reported_shards)) state'"
  shows "\<exists>expected. write_task state = Write_deleting expected"
  using assms by (cases rule: sip_step.cases) auto

primrec finalize_position_existing :: "finalize_position \<Rightarrow> repository_data option"
  where "finalize_position_existing (Read_existing_data snapshot_id results expected) = None"
  | "finalize_position_existing (Write_snapshot_metadata snapshot_id results expected existing metas outstanding)
       = Some existing"
  | "finalize_position_existing (Finalizer_Contract.Await_publication snapshot_id expected existing new_data)
       = Some existing"
  | "finalize_position_existing (Report_finalized snapshot_id expected existing new_data published cleanup_list)
       = Some existing"
  | "finalize_position_existing (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)
       = None"

text \<open>
  The data a finalize built on (its existing data, from the safe generation it reads) has the shard
  generations of the master's copy, while it holds the write slot.
\<close>

definition link_finalize_copy :: "system \<Rightarrow> bool"
  where "link_finalize_copy sys =
    (\<forall>position existing. system_finalize sys = Some position
       \<longrightarrow> finalize_position_existing position = Some existing
       \<longrightarrow> (\<forall>key. delete_done_shard_generations existing key
                  = repository_shard_generations (system_sip sys) key))"

lemma link_finalize_copy_initial:
  assumes "system_initial sys"
  shows "link_finalize_copy sys"
  using assms by (simp add: link_finalize_copy_def system_initial_def finalizer_initial_def)

lemma link_finalize_copy_step:
  assumes slot: "link_finalize_slot sys" and safe: "link_expected_safe sys" and copy: "link_shard_copy sys"
    and fc: "link_finalize_copy sys" and step: "system_step participants sys sys'"
  shows "link_finalize_copy sys'"
  unfolding link_finalize_copy_def
proof (intro allI impI)
  fix position' existing' key
  assume new: "system_finalize sys' = Some position'"
    and ex: "finalize_position_existing position' = Some existing'"
  have not_emitting: "\<not> finalize_position_emitting position'"
    using ex by (cases position') auto
  from system_step_finalize_copy[OF step] show
    "delete_done_shard_generations existing' key = repository_shard_generations (system_sip sys') key"
  proof (rule disjE)
    assume first: "system_finalize sys' = system_finalize sys
      \<and> (repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
          \<or> (\<exists>reported reported_shards.
                 sip_step (system_sip sys) (Some (Receive_delete_done reported reported_shards)) (system_sip sys')))"
    then have same: "system_finalize sys' = system_finalize sys"
      and rest: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
          \<or> (\<exists>reported reported_shards.
                 sip_step (system_sip sys) (Some (Receive_delete_done reported reported_shards)) (system_sip sys'))"
      by blast+
    from same new have old: "system_finalize sys = Some position'" by simp
    from fc old ex have eq: "delete_done_shard_generations existing' key
        = repository_shard_generations (system_sip sys) key"
      using fc[unfolded link_finalize_copy_def] old ex by blast
    show ?thesis
    proof (cases "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)")
      case True
      with eq show ?thesis by simp
    next
      case False
      with rest obtain reported reported_shards where
        sipstep: "sip_step (system_sip sys) (Some (Receive_delete_done reported reported_shards)) (system_sip sys')"
        by blast
      from sip_step_delete_done_task[OF sipstep] obtain expected where
        deleting: "write_task (system_sip sys) = Write_deleting expected" by blast
      from slot old not_emitting obtain expected' where
        "write_task (system_sip sys) = Write_finalizing (finalize_position_snapshot position') expected'"
        by (auto simp: link_finalize_slot_def)
      with deleting show ?thesis by simp
    qed
  next
    assume "\<exists>event shared_after.
               finalizer_step (system_finalize sys) (finalize_view (system_common sys)) event
                 (system_finalize sys') shared_after
               \<and> ((\<forall>response. event \<noteq> Some (Finalize_reported response))
                    \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys))"
    then obtain event shared_after where
      fstep: "finalizer_step (system_finalize sys) (finalize_view (system_common sys)) event
                     (system_finalize sys') shared_after"
      and keep: "(\<forall>response. event \<noteq> Some (Finalize_reported response))
                 \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
      by blast
    note shape = finalizer_step_shape[OF fstep]
    from shape new have shape': "(\<exists>snapshot_id results expected existing metas outstanding.
          system_finalize sys = Some (Read_existing_data snapshot_id results expected)
          \<and> position' = Write_snapshot_metadata snapshot_id results expected existing metas outstanding)
       \<or> (\<exists>snapshot_id results expected metas outstanding outstanding'.
          system_finalize sys = Some (Write_snapshot_metadata snapshot_id results expected existing' metas outstanding)
          \<and> position' = Write_snapshot_metadata snapshot_id results expected existing' metas outstanding')
       \<or> (\<exists>snapshot_id results expected metas new_data.
          system_finalize sys = Some (Write_snapshot_metadata snapshot_id results expected existing' metas {})
          \<and> position' = Finalizer_Contract.Await_publication snapshot_id expected existing' new_data)
       \<or> (\<exists>snapshot_id expected new_data published.
          system_finalize sys = Some (Finalizer_Contract.Await_publication snapshot_id expected existing' new_data)
          \<and> position' = Report_finalized snapshot_id expected existing' new_data published
                (cleanup_old_metadata_blobs expected published existing' new_data))
       \<or> (\<exists>snapshot_id expected new_data published cleanup_list.
          system_finalize sys = Some (Report_finalized snapshot_id expected existing' new_data published cleanup_list)
          \<and> position' = Report_finalized snapshot_id expected existing' new_data published cleanup_list)"
      using ex by (elim disjE exE conjE) auto
    have no_report: "\<forall>response. event \<noteq> Some (Finalize_reported response)"
      using shape new ex by (elim disjE exE conjE) auto
    with keep have copy_same:
      "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)" by blast
    have old_eq: "\<And>position. system_finalize sys = Some position
         \<Longrightarrow> finalize_position_existing position = Some existing'
         \<Longrightarrow> delete_done_shard_generations existing' key
             = repository_shard_generations (system_sip sys') key"
  proof -
    fix position
    assume "system_finalize sys = Some position" "finalize_position_existing position = Some existing'"
    then have "delete_done_shard_generations existing' key = repository_shard_generations (system_sip sys) key"
      using fc[unfolded link_finalize_copy_def] by blast
    with copy_same show "delete_done_shard_generations existing' key
             = repository_shard_generations (system_sip sys') key" by simp
  qed
    from shape' show ?thesis
    proof (elim disjE exE conjE)
      fix snapshot_id results expected existing metas outstanding
      assume local: "system_finalize sys = Some (Read_existing_data snapshot_id results expected)"
        and pos': "position' = Write_snapshot_metadata snapshot_id results expected existing metas outstanding"
      from pos' ex have existing_eq: "existing = existing'" by simp
      from finalizer_step_read_existing[OF fstep local] new pos' obtain metas' outstanding' where
        read: "if expected = empty_repo_gen then existing = empty_repository_data
               else finalize_store (finalize_view (system_common sys)) (Index_generation_blob expected)
                      = Some (Repository_data_blob existing)"
        by (auto split: if_splits)
      have at: "repository_data_at (system_store (system_common sys)) expected = Some existing'"
        using read existing_eq by (cases "expected = empty_repo_gen")
          (auto simp: repository_data_at_def finalize_view_def)
      from safe local have "expected = safe_generation (system_sip sys)"
        by (auto simp: link_expected_safe_def)
      with copy obtain repository_data where
        data: "repository_data_at (system_store (system_common sys)) expected = Some repository_data"
        and gens: "\<And>index shard. repository_shard_generations (system_sip sys) (index, shard)
                     = delete_done_shard_generations repository_data (index, shard)"
        by (auto simp: link_shard_copy_def)
      from data at have "repository_data = existing'" by simp
      with gens copy_same obtain index shard where "key = (index, shard)" by (cases key) auto
      with \<open>repository_data = existing'\<close> gens copy_same show ?thesis by simp
    next
      fix snapshot_id results expected metas outstanding outstanding'
      assume "system_finalize sys = Some (Write_snapshot_metadata snapshot_id results expected existing' metas outstanding)"
      then show ?thesis by (rule old_eq) simp
    next
      fix snapshot_id results expected metas new_data
      assume "system_finalize sys = Some (Write_snapshot_metadata snapshot_id results expected existing' metas {})"
      then show ?thesis by (rule old_eq) simp
    next
      fix snapshot_id expected new_data published
      assume "system_finalize sys = Some (Finalizer_Contract.Await_publication snapshot_id expected existing' new_data)"
      then show ?thesis by (rule old_eq) simp
    next
      fix snapshot_id expected new_data published cleanup_list
      assume "system_finalize sys = Some (Report_finalized snapshot_id expected existing' new_data published cleanup_list)"
      then show ?thesis by (rule old_eq) simp
    qed
  qed
qed


text \<open>
  A commit of a snapshot that reports a different generation for a shard leaves nothing in the
  master's state that holds the old copy of that shard.
\<close>

lemma sip_commit_no_old_generation:
  assumes queueing: "queueing state" and ordered: "success_chain_ordered state"
    and distinct: "distinct_snapshots state"
    and step: "sip_step state (Some (Receive_finalize_response (Finalize_done snapshot_id published))) state'"
    and member: "entry0 \<in> set (entries state)" and snap: "snapshot entry0 = snapshot_id"
    and success: "shards entry0 key = Some (Snapshots_In_Progress.Shard_success success)"
    and differs: "success \<noteq> repository_shard_generations state key"
  shows "\<not> shard_held state' key (repository_shard_generations state key)"
  using step
proof (cases rule: sip_step.cases)
  case (finalize_snapshot_done before entry after)
  have split: "entries state = before @ entry # after" and entry_snap: "snapshot entry = snapshot_id"
    and state'_eq: "state' = finalize_snapshot_state state before entry after published"
    using finalize_snapshot_done by blast+
  from distinct split have dist: "distinct (map snapshot before @ snapshot entry # map snapshot after)"
    by (simp add: distinct_snapshots_def)
  from member split snap entry_snap dist have same: "entry0 = entry"
    by (auto simp: distinct_append)
  with success have success': "shards entry key = Some (Snapshots_In_Progress.Shard_success success)" by simp
  show ?thesis
  proof
    assume "shard_held state' key (repository_shard_generations state key)"
    then consider (repository) "repository_shard_generations state' key = repository_shard_generations state key"
      | (held_entry) other where "other \<in> set (entries state')"
          "shards other key = Some (Snapshots_In_Progress.Shard_init (repository_shard_generations state key))
           \<or> shards other key = Some (Snapshots_In_Progress.Shard_success (repository_shard_generations state key))"
      by (auto simp: shard_held_def)
    then show False
    proof cases
      case repository
      with state'_eq success' differs show False by (simp add: finalize_snapshot_state_def Let_def)
    next
      case held_entry
      from held_entry(1) state'_eq have "other \<in> set (rebase_entries (safe_generation state) published
            (map (rewrite_generations entry) before @ after))"
        by (simp add: finalize_snapshot_state_def Let_def)
      from rebase_entries_held[OF this] obtain mid where
        mid: "mid \<in> set (map (rewrite_generations entry) before @ after)" and eq: "shards mid = shards other" by blast
      from held_entry(2) eq have "shards mid key = Some (Snapshots_In_Progress.Shard_init (repository_shard_generations state key))
           \<or> shards mid key = Some (Snapshots_In_Progress.Shard_success (repository_shard_generations state key))"
        by metis
      from commit_leaves_no_old_generation[OF queueing ordered split success' differs mid this] show False by simp
    qed
  qed
qed


lemma finalizer_step_report_event:
  assumes "finalizer_step local shared event local' shared'"
    and "local = Some (Report_finalized snapshot_id expected existing new_data published cleanup_list)"
  shows "event = Some (Finalize_reported (Finalize_done snapshot_id published))
         \<and> local' = Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)"
  using finalizer_step_shape[OF assms(1)] assms(2) by (elim disjE exE conjE) auto

lemma system_step_finalize_report:
  assumes step: "system_step participants sys sys'"
    and before: "system_finalize sys = Some (Report_finalized snapshot_id expected existing new_data published cleanup_list)"
    and after: "system_finalize sys' = Some (Emit_cleanup_list snapshot_id' expected' existing' new_data' published' cleanup_list')"
  shows "sip_step (system_sip sys)
           (Some (Receive_finalize_response (Finalize_done snapshot_id published))) (system_sip sys')
         \<and> snapshot_id' = snapshot_id \<and> existing' = existing \<and> new_data' = new_data
         \<and> published' = published \<and> cleanup_list' = cleanup_list"
  using step
proof (cases rule: system_step.cases)
  case (finalize_report response finalize_after sip_after)
  from finalizer_step_report_event[OF finalize_report(2) before] finalize_report(3,4) after
  show ?thesis by simp
next
  case (finalize_alone finalize_after shared_after)
  from finalizer_step_report_event[OF finalize_alone(2) before] show ?thesis by simp
next
  case (finalize_request request finalize_after sip_after)
  from finalizer_step_report_event[OF finalize_request(3) before] show ?thesis by simp
next
  case (root_request_finalize request finalize_after root_after)
  from finalizer_step_report_event[OF root_request_finalize(2) before] show ?thesis by simp
next
  case (root_publish_finalize result root_after shared_after finalize_after)
  from finalizer_step_report_event[OF root_publish_finalize(3) before] show ?thesis by simp
next
  case (finalize_list request finalize_after removal_after)
  from finalizer_step_report_event[OF finalize_list(2) before] show ?thesis by simp
qed (use before after in simp_all)

definition link_held_cleanup :: "system \<Rightarrow> bool"
  where "link_held_cleanup sys =
    (\<forall>snapshot_id expected existing new_data published cleanup_list index shard uuid.
       system_finalize sys = Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)
       \<longrightarrow> Shard_generation_blob index shard uuid \<in> cleanup_list
       \<longrightarrow> \<not> held_generation sys index shard uuid)"

text \<open>
  The cleanup list of a finalize names a shard generation blob only when the old data held the
  generation and the new data replaces it, and then the commit that the finalize reports leaves no
  copy of the generation in the master's state.
\<close>

lemma cleanup_list_shard_generation:
  assumes "Shard_generation_blob index shard uuid \<in> cleanup_old_metadata_blobs expected published existing new_data"
  shows "shard_generations existing index shard = Some (Shard_generation uuid)
         \<and> (\<exists>updated. shard_generations new_data index shard = Some updated
                       \<and> updated \<noteq> Shard_generation uuid)"
  using assms
  by (auto simp: cleanup_old_metadata_blobs_def obsolete_root_blobs_def obsolete_shard_generation_blobs_def)

lemma link_held_cleanup_report:
  assumes guarantee: "system_guarantee sys" and fc: "link_finalize_copy sys" and data: "link_finalize_data sys"
    and fresh: "link_generations_chosen sys"
    and step: "system_step participants sys sys'"
    and before: "system_finalize sys = Some (Report_finalized snapshot_id expected existing new_data published cleanup_list)"
    and after: "system_finalize sys' = Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)"
    and member: "Shard_generation_blob index shard uuid \<in> cleanup_list"
    and ok: "cleanup_list = cleanup_old_metadata_blobs expected published existing new_data"
  shows "\<not> held_generation sys' index shard uuid"
proof -
  from guarantee have sip: "queueing (system_sip sys)" "distinct_snapshots (system_sip sys)"
    by (simp_all add: system_guarantee_def sip_guarantee_def)
  from fresh have ordered: "success_chain_ordered (system_sip sys)"
    by (simp add: link_generations_chosen_def generations_fresh_def)
  from system_step_finalize_report[OF step before after]
  have sstep: "sip_step (system_sip sys)
          (Some (Receive_finalize_response (Finalize_done snapshot_id published))) (system_sip sys')" by simp
  from cleanup_list_shard_generation[of index shard uuid expected published existing new_data] member ok
  obtain updated where old_gen: "shard_generations existing index shard = Some (Shard_generation uuid)"
    and new_gen: "shard_generations new_data index shard = Some updated"
    and differs: "updated \<noteq> Shard_generation uuid" by auto
  from fc before have copy: "delete_done_shard_generations existing (index, shard)
        = repository_shard_generations (system_sip sys) (index, shard)"
    by (auto simp: link_finalize_copy_def)
  with old_gen have old: "repository_shard_generations (system_sip sys) (index, shard) = Shard_generation uuid"
    by (simp add: delete_done_shard_generations_def)
  from data before have "finalize_data_from_entry (system_sip sys) snapshot_id new_data"
    by (auto simp: link_finalize_data_def)
  then obtain entry0 where member0: "entry0 \<in> set (entries (system_sip sys))" and snap: "snapshot entry0 = snapshot_id"
    and gens: "\<And>key. delete_done_shard_generations new_data key
         = (case shards entry0 key of Some (Snapshots_In_Progress.Shard_success success) \<Rightarrow> success
            | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)"
    by (auto simp: finalize_data_from_entry_def)
  from gens[of "(index, shard)"] new_gen have updated_eq: "updated = (case shards entry0 (index, shard) of
        Some (Snapshots_In_Progress.Shard_success success) \<Rightarrow> success
        | _ \<Rightarrow> repository_shard_generations (system_sip sys) (index, shard))"
    by (simp add: delete_done_shard_generations_def)
  then obtain success where success: "shards entry0 (index, shard) = Some (Snapshots_In_Progress.Shard_success success)"
    and "updated = success"
    using differs old by (auto split: option.splits shard_status.splits)
  with differs old have "success \<noteq> repository_shard_generations (system_sip sys) (index, shard)" by simp
  from sip_commit_no_old_generation[OF sip(1) ordered sip(2) sstep member0 snap success this]
  show ?thesis using old by (simp add: held_generation_def)
qed


section \<open>K3a: the copy and the delete in flight\<close>

lemma sip_step_finalize_done_task:
  assumes "sip_step state (Some (Receive_finalize_response (Finalize_done snapshot_id published))) state'"
  shows "\<exists>expected. write_task state = Write_finalizing snapshot_id expected"
  using assms by (cases rule: sip_step.cases) auto

lemma system_step_delete_copy:
  assumes "system_step participants sys sys'"
  shows "(system_delete sys' = system_delete sys
          \<and> (repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
             \<or> (\<exists>snapshot_id published.
                   sip_step (system_sip sys) (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
                     (system_sip sys'))))
         \<or> (\<exists>event shared_after.
               delete_step (system_delete sys) (delete_view (system_common sys)) event
                 (system_delete sys') shared_after
               \<and> ((\<forall>reported reported_shards. event \<noteq> Some (Delete_reported (Delete_done reported reported_shards)))
                    \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)))"
  using assms
proof (cases rule: system_step.cases)
  case (sip_alone event sip_after)
  from sip_local_event_cases[OF sip_alone(3)] have nf: "\<forall>snapshot_id reported.
              event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
    and nd: "\<forall>reported shards. event \<noteq> Some (Receive_delete_done reported shards)" by simp_all
  from sip_step_copy_stays[OF sip_alone(2) nf nd] sip_alone(6) show ?thesis by simp
next
  case (shard_result result shard_after shared_after sip_after)
  from sip_step_copy_stays[OF shard_result(3)] shard_result(4) show ?thesis by simp
next
  case (delete_alone delete_after shared_after)
  with delete_alone show ?thesis by auto
next
  case (delete_request request sip_after delete_after)
  from sip_step_copy_stays[OF delete_request(2)] delete_request(3,4) show ?thesis by auto
next
  case (root_request_delete request delete_after root_after)
  then show ?thesis by auto
next
  case (root_publish_delete result root_after shared_after delete_after)
  then show ?thesis by auto
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  then show ?thesis
    by (intro disjI2 exI[of _ "Some (Delete_reported (Delete_done reported_generation reported_shards))"]
        exI[of _ "delete_view (system_common sys)"]) auto
next
  case (finalize_report response finalize_after sip_after)
  show ?thesis
  proof (cases response)
    case (Finalize_done snapshot_id published)
    with finalize_report show ?thesis by (intro disjI1 conjI disjI2 exI) auto
  next
    case (Finalize_failed reason)
    from sip_step_copy_stays[OF finalize_report(3)] Finalize_failed finalize_report(4)
    show ?thesis by (intro disjI1 conjI disjI1) auto
  qed
next
  case (finalize_request request finalize_after sip_after)
  from sip_step_copy_stays[OF finalize_request(2)] finalize_request(3,4) show ?thesis by auto
next
  case (delete_list request delete_after removal_after)
  then show ?thesis by auto
next
  case (restore_marker marker restore_after sip_after)
  from sip_step_copy_stays[OF restore_marker(3)] restore_marker(4,5) show ?thesis by auto
qed (auto)

primrec delete_position_old :: "delete_position \<Rightarrow> repository_data option"
  where "delete_position_old (List_root_blobs targets expected) = None"
  | "delete_position_old (Read_old_data targets expected root_blobs) = None"
  | "delete_position_old (List_index_containers targets expected root_blobs old) = None"
  | "delete_position_old (Rewrite_shards run rewrite_map) = Some (run_old run)"
  | "delete_position_old (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data) = Some (run_old run)"
  | "delete_position_old (Report_deleted run rewrite_map new_data published removals) = Some (run_old run)"
  | "delete_position_old (Emit_removal_list run rewrite_map new_data published removals) = None"

lemma delete_step_run:
  assumes "delete_step local shared event local' shared'"
  shows "(\<forall>run' rewrite_map'. local' = Some (Rewrite_shards run' rewrite_map')
           \<longrightarrow> (\<exists>rewrite_map. local = Some (Rewrite_shards run' rewrite_map))
             \<or> (\<exists>targets expected root_blobs. local = Some (List_index_containers targets expected root_blobs (run_old run'))
                   \<and> expected = run_expected run'))
         \<and> (\<forall>run' rewrite_map' new_data'. local' = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map' new_data')
           \<longrightarrow> (\<exists>rewrite_map. local = Some (Rewrite_shards run' rewrite_map))
             \<or> (\<exists>rewrite_map. local = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map new_data')))
         \<and> (\<forall>run' rewrite_map' new_data' published' removals'. local' = Some (Report_deleted run' rewrite_map' new_data' published' removals')
           \<longrightarrow> (\<exists>rewrite_map. local = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map new_data'))
             \<or> local = Some (Report_deleted run' rewrite_map' new_data' published' removals'))"
  using assms unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
    delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
    delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
    delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
  by (elim disjE exE conjE) auto


text \<open>
  The data a delete rewrites (its old data, read at the safe generation) has the shard generations
  of the master's copy until the delete reports.
\<close>

definition link_delete_copy :: "system \<Rightarrow> bool"
  where "link_delete_copy sys =
    (\<forall>position old. system_delete sys = Some position
       \<longrightarrow> delete_position_old position = Some old
       \<longrightarrow> (\<forall>key. delete_done_shard_generations old key
                  = repository_shard_generations (system_sip sys) key))"

lemma link_delete_copy_initial:
  assumes "system_initial sys"
  shows "link_delete_copy sys"
  using assms by (simp add: link_delete_copy_def system_initial_def delete_initial_def)

lemma link_delete_copy_step:
  assumes guarantee: "system_guarantee sys" and slot: "link_delete_slot sys" and safe: "link_expected_safe sys"
    and copy: "link_shard_copy sys" and dc: "link_delete_copy sys" and step: "system_step participants sys sys'"
  shows "link_delete_copy sys'"
  unfolding link_delete_copy_def
proof (intro allI impI)
  fix position' old' key
  assume new: "system_delete sys' = Some position'"
    and ex: "delete_position_old position' = Some old'"
  have not_emitting: "\<not> delete_position_emitting position'"
    using ex by (cases position') auto
  from guarantee have dg: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from system_step_delete_copy[OF step] show
    "delete_done_shard_generations old' key = repository_shard_generations (system_sip sys') key"
  proof (rule disjE)
    assume first: "system_delete sys' = system_delete sys
      \<and> (repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
          \<or> (\<exists>snapshot_id published.
                 sip_step (system_sip sys) (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
                   (system_sip sys')))"
    then have same: "system_delete sys' = system_delete sys"
      and rest: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
          \<or> (\<exists>snapshot_id published.
                 sip_step (system_sip sys) (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
                   (system_sip sys'))"
      by blast+
    from same new have old: "system_delete sys = Some position'" by simp
    from dc old ex have eq: "delete_done_shard_generations old' key
        = repository_shard_generations (system_sip sys) key"
      using dc[unfolded link_delete_copy_def] old ex by blast
    show ?thesis
    proof (cases "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)")
      case True
      with eq show ?thesis by simp
    next
      case False
      with rest obtain snapshot_id published where
        sipstep: "sip_step (system_sip sys) (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
                     (system_sip sys')"
        by blast
      from sip_step_finalize_done_task[OF sipstep] obtain expected where
        finalizing: "write_task (system_sip sys) = Write_finalizing snapshot_id expected" by blast
      from slot old not_emitting obtain expected' where
        "write_task (system_sip sys) = Write_deleting expected'"
        by (auto simp: link_delete_slot_def)
      with finalizing show ?thesis by simp
    qed
  next
    assume "\<exists>event shared_after.
               delete_step (system_delete sys) (delete_view (system_common sys)) event
                 (system_delete sys') shared_after
               \<and> ((\<forall>reported reported_shards. event \<noteq> Some (Delete_reported (Delete_done reported reported_shards)))
                    \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys))"
    then obtain event shared_after where
      fstep: "delete_step (system_delete sys) (delete_view (system_common sys)) event
                     (system_delete sys') shared_after"
      and keep: "(\<forall>reported reported_shards. event \<noteq> Some (Delete_reported (Delete_done reported reported_shards)))
                 \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
      by blast
    have no_report: "\<forall>reported reported_shards. event \<noteq> Some (Delete_reported (Delete_done reported reported_shards))"
      using delete_step_shape[OF fstep] new ex by (elim disjE exE conjE) auto
    with keep have copy_same:
      "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)" by blast
    note run = delete_step_run[OF fstep]
    have old_eq: "\<And>position. system_delete sys = Some position
         \<Longrightarrow> delete_position_old position = Some old'
         \<Longrightarrow> delete_done_shard_generations old' key
             = repository_shard_generations (system_sip sys') key"
    proof -
      fix position
      assume "system_delete sys = Some position" "delete_position_old position = Some old'"
      then have "delete_done_shard_generations old' key = repository_shard_generations (system_sip sys) key"
        using dc[unfolded link_delete_copy_def] by blast
      with copy_same show "delete_done_shard_generations old' key
             = repository_shard_generations (system_sip sys') key" by simp
    qed
    show ?thesis
    proof (cases position')
      case (Rewrite_shards run' rewrite_map')
      with run new have "(\<exists>rewrite_map. system_delete sys = Some (Rewrite_shards run' rewrite_map))
          \<or> (\<exists>targets expected root_blobs.
                system_delete sys = Some (List_index_containers targets expected root_blobs (run_old run'))
                \<and> expected = run_expected run')" by blast
      then show ?thesis
      proof (elim disjE exE conjE)
        fix rewrite_map
        assume pos: "system_delete sys = Some (Rewrite_shards run' rewrite_map)"
        from ex Rewrite_shards have "delete_position_old (Rewrite_shards run' rewrite_map) = Some old'" by simp
        from old_eq[OF pos this] show ?thesis .
      next
        fix targets expected root_blobs
        assume pos: "system_delete sys = Some (List_index_containers targets expected root_blobs (run_old run'))"
          and expected: "expected = run_expected run'"
        from dg pos have ok: "repository_data_at (system_store (system_common sys)) expected = Some (run_old run')"
          by (auto simp: delete_guarantee_def delete_view_def)
        from safe pos have "expected = safe_generation (system_sip sys)"
          by (auto simp: link_expected_safe_def)
        with copy obtain repository_data where
          data: "repository_data_at (system_store (system_common sys)) expected = Some repository_data"
          and gens: "\<And>index shard. repository_shard_generations (system_sip sys) (index, shard)
                       = delete_done_shard_generations repository_data (index, shard)"
          by (auto simp: link_shard_copy_def)
        from data ok have "repository_data = run_old run'" by simp
        with ex Rewrite_shards have old'_eq: "repository_data = old'" by simp
        from gens copy_same obtain index shard where "key = (index, shard)" by (cases key) auto
        with old'_eq gens copy_same show ?thesis by simp
      qed
    next
      case (Await_publication run' rewrite_map' new_data')
      with run new have "(\<exists>rewrite_map. system_delete sys = Some (Rewrite_shards run' rewrite_map))
          \<or> (\<exists>rewrite_map. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map new_data'))"
        by blast
      then show ?thesis
      proof (elim disjE exE)
        fix rewrite_map
        assume pos: "system_delete sys = Some (Rewrite_shards run' rewrite_map)"
        from ex Await_publication have "delete_position_old (Rewrite_shards run' rewrite_map) = Some old'" by simp
        from old_eq[OF pos this] show ?thesis .
      next
        fix rewrite_map
        assume pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map new_data')"
        from ex Await_publication have "delete_position_old (Delete_Snapshots_Contract.Await_publication run' rewrite_map new_data') = Some old'" by simp
        from old_eq[OF pos this] show ?thesis .
      qed
    next
      case (Report_deleted run' rewrite_map' new_data' published' removals')
      with run new have "(\<exists>rewrite_map. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map new_data'))
          \<or> system_delete sys = Some (Report_deleted run' rewrite_map' new_data' published' removals')"
        by blast
      then show ?thesis
      proof (elim disjE exE)
        fix rewrite_map
        assume pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map new_data')"
        from ex Report_deleted have "delete_position_old (Delete_Snapshots_Contract.Await_publication run' rewrite_map new_data') = Some old'" by simp
        from old_eq[OF pos this] show ?thesis .
      next
        assume pos: "system_delete sys = Some (Report_deleted run' rewrite_map' new_data' published' removals')"
        from ex Report_deleted have "delete_position_old (Report_deleted run' rewrite_map' new_data' published' removals') = Some old'" by simp
        from old_eq[OF pos this] show ?thesis .
      qed
    qed (use ex in simp_all)
  qed
qed


section \<open>K3a: the new uuids of a delete are not in the data of a finalize\<close>

lemma delete_step_rewrites:
  assumes "delete_step local shared event local' shared'"
  shows "(\<forall>run' rewrite_map'. local' = Some (Rewrite_shards run' rewrite_map')
           \<longrightarrow> (\<forall>key retained blobs uuid.
                 rewrite_map' key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)
                 \<longrightarrow> (\<exists>rewrite_map. local = Some (Rewrite_shards run' rewrite_map)
                           \<and> rewrite_map key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs))
                   \<or> uuid \<notin> chosen_uuids shared))
         \<and> (\<forall>run' rewrite_map' new_data'. local' = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map' new_data')
           \<longrightarrow> local = Some (Rewrite_shards run' rewrite_map')
             \<or> (\<exists>new_data. local = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map' new_data)))
         \<and> (\<forall>run' rewrite_map' new_data' published' removals'. local' = Some (Report_deleted run' rewrite_map' new_data' published' removals')
           \<longrightarrow> (\<exists>published removals. local = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map' new_data')
                   \<or> local = Some (Report_deleted run' rewrite_map' new_data' published removals)))"
  using assms unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
    delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
    delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
    delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
  by (elim disjE exE conjE) (auto simp: initial_rewrites_def Let_def split: if_splits)


lemma system_step_not_both:
  assumes "system_step participants sys sys'"
  shows "system_finalize sys' = system_finalize sys \<or> system_delete sys' = system_delete sys"
  using assms by (cases rule: system_step.cases) auto

primrec finalize_position_existing_all :: "finalize_position \<Rightarrow> repository_data option"
  where "finalize_position_existing_all (Read_existing_data snapshot_id results expected) = None"
  | "finalize_position_existing_all (Write_snapshot_metadata snapshot_id results expected existing metas outstanding)
       = Some existing"
  | "finalize_position_existing_all (Finalizer_Contract.Await_publication snapshot_id expected existing new_data)
       = Some existing"
  | "finalize_position_existing_all (Report_finalized snapshot_id expected existing new_data published cleanup_list)
       = Some existing"
  | "finalize_position_existing_all (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)
       = Some existing"

primrec delete_position_rewrites :: "delete_position \<Rightarrow> shard_rewrites option"
  where "delete_position_rewrites (List_root_blobs targets expected) = None"
  | "delete_position_rewrites (Read_old_data targets expected root_blobs) = None"
  | "delete_position_rewrites (List_index_containers targets expected root_blobs old) = None"
  | "delete_position_rewrites (Rewrite_shards run rewrite_map) = Some rewrite_map"
  | "delete_position_rewrites (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data) = Some rewrite_map"
  | "delete_position_rewrites (Report_deleted run rewrite_map new_data published removals) = Some rewrite_map"
  | "delete_position_rewrites (Emit_removal_list run rewrite_map new_data published removals) = None"

lemma finalizer_step_existing:
  assumes "finalizer_step local shared event local' shared'" and "local' = Some position'"
    and "finalize_position_existing_all position' = Some existing'"
  shows "(\<exists>position. local = Some position \<and> finalize_position_existing_all position = Some existing')
         \<or> (\<exists>snapshot_id results expected. local = Some (Read_existing_data snapshot_id results expected))"
  using finalizer_step_shape[OF assms(1)] assms(2,3) by (elim disjE exE conjE) auto

lemma finalize_existing_used:
  assumes "link_generations_chosen sys" and "system_finalize sys = Some position"
    and "finalize_position_existing_all position = Some existing"
    and "shard_generations existing index shard = Some (Shard_generation uuid)"
  shows "uuid \<in> chosen_uuids (system_common sys)"
proof -
  have "data_generations_used (used_generations sys) existing"
    using assms(1-3) by (cases position) (auto simp: link_generations_chosen_def finalize_generations_used_def)
  from this[unfolded data_generations_used_def] assms(4) have "Shard_generation uuid \<in> used_generations sys"
    by blast
  then show ?thesis by (simp add: used_generations_def)
qed

definition link_rewrites_fresh :: "system \<Rightarrow> bool"
  where "link_rewrites_fresh sys =
    (\<forall>fposition existing dposition rewrite_map. system_finalize sys = Some fposition
       \<longrightarrow> finalize_position_existing_all fposition = Some existing
       \<longrightarrow> system_delete sys = Some dposition
       \<longrightarrow> delete_position_rewrites dposition = Some rewrite_map
       \<longrightarrow> (\<forall>key retained blobs uuid index shard.
              rewrite_map key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)
              \<longrightarrow> shard_generations existing index shard \<noteq> Some (Shard_generation uuid)))"

lemma link_rewrites_fresh_initial:
  assumes "system_initial sys"
  shows "link_rewrites_fresh sys"
  using assms by (simp add: link_rewrites_fresh_def system_initial_def delete_initial_def)

lemma link_rewrites_fresh_step:
  assumes chosen0: "link_generations_chosen sys" and chosen: "link_generations_chosen sys'" and fslot: "link_finalize_slot sys" and dslot: "link_delete_slot sys"
    and fresh: "link_rewrites_fresh sys" and step: "system_step participants sys sys'"
  shows "link_rewrites_fresh sys'"
  unfolding link_rewrites_fresh_def
proof (intro allI impI)
  fix fposition' existing' dposition' rewrite_map' key retained blobs uuid index shard
  assume newf: "system_finalize sys' = Some fposition'"
    and exf: "finalize_position_existing_all fposition' = Some existing'"
    and newd: "system_delete sys' = Some dposition'"
    and exd: "delete_position_rewrites dposition' = Some rewrite_map'"
    and upd: "rewrite_map' key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)"
  show "shard_generations existing' index shard \<noteq> Some (Shard_generation uuid)"
  proof
    assume gen: "shard_generations existing' index shard = Some (Shard_generation uuid)"
    from finalize_existing_used[OF chosen newf exf gen]
    have in_chosen': "uuid \<in> chosen_uuids (system_common sys')" .
    have old: "\<And>fposition dposition rewrite_map. system_finalize sys = Some fposition
        \<Longrightarrow> finalize_position_existing_all fposition = Some existing'
        \<Longrightarrow> system_delete sys = Some dposition
        \<Longrightarrow> delete_position_rewrites dposition = Some rewrite_map
        \<Longrightarrow> rewrite_map key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)
        \<Longrightarrow> False"
      using fresh[unfolded link_rewrites_fresh_def] gen by blast
    from system_step_not_both[OF step] show False
    proof
      assume fsame: "system_finalize sys' = system_finalize sys"
      from fsame newf have fold: "system_finalize sys = Some fposition'" by simp
      from system_step_delete_copy[OF step] show False
      proof (rule disjE)
        assume "system_delete sys' = system_delete sys
          \<and> (repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
              \<or> (\<exists>snapshot_id published.
                     sip_step (system_sip sys) (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
                       (system_sip sys')))"
        then have "system_delete sys = Some dposition'" using newd by simp
        from old[OF fold exf this exd upd] show False .
      next
        assume "\<exists>event shared_after.
               delete_step (system_delete sys) (delete_view (system_common sys)) event
                 (system_delete sys') shared_after
               \<and> ((\<forall>reported reported_shards. event \<noteq> Some (Delete_reported (Delete_done reported reported_shards)))
                    \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys))"
        then obtain event shared_after where
          fstep: "delete_step (system_delete sys) (delete_view (system_common sys)) event
                     (system_delete sys') shared_after" by blast
        note rw = delete_step_rewrites[OF fstep]
        show False
        proof (cases dposition')
          case (Rewrite_shards run' rewrite_map'')
          with exd have rm: "rewrite_map'' = rewrite_map'" by simp
          from rw newd Rewrite_shards upd rm have
            "(\<exists>rewrite_map. system_delete sys = Some (Rewrite_shards run' rewrite_map)
                 \<and> rewrite_map key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs))
             \<or> uuid \<notin> chosen_uuids (delete_view (system_common sys))" by blast
          then show False
          proof
            assume "\<exists>rewrite_map. system_delete sys = Some (Rewrite_shards run' rewrite_map)
                 \<and> rewrite_map key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)"
            then obtain rewrite_map where pos: "system_delete sys = Some (Rewrite_shards run' rewrite_map)"
              and "rewrite_map key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)" by blast
            from pos have pr: "delete_position_rewrites (Rewrite_shards run' rewrite_map) = Some rewrite_map" by simp
            with old[OF fold exf pos pr] show False using \<open>rewrite_map key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)\<close> by simp
          next
            assume "uuid \<notin> chosen_uuids (delete_view (system_common sys))"
            then have "uuid \<notin> chosen_uuids (system_common sys)" by (simp add: delete_view_def)
            with finalize_existing_used[OF chosen0 fold exf gen] show False by simp
          qed
        next
          case (Await_publication run' rewrite_map'' new_data')
          with exd have rm: "rewrite_map'' = rewrite_map'" by simp
          from rw newd Await_publication have
            "system_delete sys = Some (Rewrite_shards run' rewrite_map'')
             \<or> (\<exists>new_data. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map'' new_data))"
            by blast
          then show False
          proof
            assume pos: "system_delete sys = Some (Rewrite_shards run' rewrite_map'')"
            have pr: "delete_position_rewrites (Rewrite_shards run' rewrite_map'') = Some rewrite_map''" by simp
            from rm upd have upd2: "rewrite_map'' key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)" by simp
            from old[OF fold exf pos pr upd2] show False .
          next
            assume "\<exists>new_data. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map'' new_data)"
            then obtain new_data where pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map'' new_data)" by blast
            have pr: "delete_position_rewrites (Delete_Snapshots_Contract.Await_publication run' rewrite_map'' new_data) = Some rewrite_map''" by simp
            from rm upd have upd2: "rewrite_map'' key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)" by simp
            from old[OF fold exf pos pr upd2] show False .
          qed
        next
          case (Report_deleted run' rewrite_map'' new_data' published' removals')
          with exd have rm: "rewrite_map'' = rewrite_map'" by simp
          from rw newd Report_deleted have
            "(\<exists>published removals. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map'' new_data')
                   \<or> system_delete sys = Some (Report_deleted run' rewrite_map'' new_data' published removals))"
            by blast
          then obtain published removals where
            pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map'' new_data')
                   \<or> system_delete sys = Some (Report_deleted run' rewrite_map'' new_data' published removals)" by blast
          then show False
          proof
            assume pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run' rewrite_map'' new_data')"
            have pr: "delete_position_rewrites (Delete_Snapshots_Contract.Await_publication run' rewrite_map'' new_data') = Some rewrite_map''" by simp
            from rm upd have upd2: "rewrite_map'' key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)" by simp
            from old[OF fold exf pos pr upd2] show False .
          next
            assume pos: "system_delete sys = Some (Report_deleted run' rewrite_map'' new_data' published removals)"
            have pr: "delete_position_rewrites (Report_deleted run' rewrite_map'' new_data' published removals) = Some rewrite_map''" by simp
            from rm upd have upd2: "rewrite_map'' key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)" by simp
            from old[OF fold exf pos pr upd2] show False .
          qed
        qed (use exd in simp_all)
      qed
    next
      assume dsame: "system_delete sys' = system_delete sys"
      from dsame newd have dold: "system_delete sys = Some dposition'" by simp
      have dne: "\<not> delete_position_emitting dposition'" using exd by (cases dposition') auto
      from system_step_finalize_copy[OF step] show False
      proof (rule disjE)
        assume "system_finalize sys' = system_finalize sys
          \<and> (repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
              \<or> (\<exists>reported reported_shards.
                     sip_step (system_sip sys) (Some (Receive_delete_done reported reported_shards)) (system_sip sys')))"
        then have "system_finalize sys = Some fposition'" using newf by simp
        from old[OF this exf dold exd upd] show False .
      next
        assume "\<exists>event shared_after.
               finalizer_step (system_finalize sys) (finalize_view (system_common sys)) event
                 (system_finalize sys') shared_after
               \<and> ((\<forall>response. event \<noteq> Some (Finalize_reported response))
                    \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys))"
        then obtain event shared_after where
          fstep: "finalizer_step (system_finalize sys) (finalize_view (system_common sys)) event
                     (system_finalize sys') shared_after" by blast
        from finalizer_step_existing[OF fstep newf exf] show False
        proof
          assume "\<exists>position. system_finalize sys = Some position
                    \<and> finalize_position_existing_all position = Some existing'"
          then obtain position where "system_finalize sys = Some position"
            "finalize_position_existing_all position = Some existing'" by blast
          from old[OF this dold exd upd] show False .
        next
          assume "\<exists>snapshot_id results expected.
                    system_finalize sys = Some (Read_existing_data snapshot_id results expected)"
          then obtain snapshot_id results expected where
            "system_finalize sys = Some (Read_existing_data snapshot_id results expected)" by blast
          with fslot obtain expected' where
            "write_task (system_sip sys) = Write_finalizing snapshot_id expected'"
            by (auto simp: link_finalize_slot_def)
          moreover from dslot dold dne obtain expected'' where
            "write_task (system_sip sys) = Write_deleting expected''" by (auto simp: link_delete_slot_def)
          ultimately show False by simp
        qed
      qed
    qed
  qed
qed


section \<open>K3a: the step\<close>

lemma remove_snapshots_generation:
  assumes "shard_generations (remove_snapshots removed updates old) index shard = Some (Shard_generation uuid)"
  shows "updates (index, shard) = Some (Updated_shard_generation uuid)
         \<or> (updates (index, shard) = None \<and> shard_generations old index shard = Some (Shard_generation uuid))"
  using assms by (auto simp: remove_snapshots_def split: if_splits option.splits shard_update.splits)

lemma finalize_existing_in_used:
  assumes "link_generations_chosen sys" and "system_finalize sys = Some position"
    and "finalize_position_existing_all position = Some existing"
    and "shard_generations existing index shard = Some (Shard_generation uuid)"
  shows "Shard_generation uuid \<in> used_generations sys"
proof -
  have "data_generations_used (used_generations sys) existing"
    using assms(1-3) by (cases position) (auto simp: link_generations_chosen_def finalize_generations_used_def)
  from this[unfolded data_generations_used_def] assms(4) show ?thesis by blast
qed

lemma link_held_cleanup_step:
  assumes guarantee: "system_guarantee sys" and cleanup: "link_held_cleanup sys"
    and fc: "link_finalize_copy sys" and dc: "link_delete_copy sys" and data: "link_finalize_data sys"
    and chosen: "link_generations_chosen sys" and fresh: "link_rewrites_fresh sys"
    and step: "system_step participants sys sys'"
  shows "link_held_cleanup sys'"
  unfolding link_held_cleanup_def
proof (intro allI impI)
  fix snapshot_id expected existing new_data published cleanup_list index shard uuid
  assume new: "system_finalize sys' = Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)"
    and member: "Shard_generation_blob index shard uuid \<in> cleanup_list"
  from system_step_finalize_copy[OF step] show "\<not> held_generation sys' index shard uuid"
  proof (rule disjE)
    assume first: "system_finalize sys' = system_finalize sys
      \<and> (repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
          \<or> (\<exists>reported reported_shards.
                 sip_step (system_sip sys) (Some (Receive_delete_done reported reported_shards)) (system_sip sys')))"
    with new have old: "system_finalize sys = Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)"
      by simp
    from guarantee have fg: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from fg old have "finalize_position_ok (finalize_view (system_common sys))
         (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)"
      by (simp add: finalizer_guarantee_def)
    then have ok: "cleanup_list = cleanup_old_metadata_blobs expected published existing new_data" by simp
    from cleanup_list_shard_generation[of index shard uuid expected published existing new_data] member ok
    have gen: "shard_generations existing index shard = Some (Shard_generation uuid)" by blast
    from finalize_existing_in_used[OF chosen old _ gen] have used: "Shard_generation uuid \<in> used_generations sys"
      by simp
    from cleanup old member have not_held: "\<not> held_generation sys index shard uuid"
      by (simp add: link_held_cleanup_def)
    show ?thesis
    proof
      assume held': "held_generation sys' index shard uuid"
      from held_step[OF step held'] show False
      proof (elim disjE exE conjE)
        assume "held_generation sys index shard uuid"
        with not_held show False by simp
      next
        fix snapshot_id'
        assume rec: "system_shard sys (index, shard) = Some (Report_result snapshot_id' index shard uuid)"
        then have "uuid \<in> news_of (system_shard sys (index, shard))" by (simp add: news_of_def)
        then have "uuid \<in> record_news (system_shard sys)" unfolding record_news_def by blast
        with used show False by (simp add: used_generations_def)
      next
        fix run rewrite_map new_data' published' removals
        assume dpos: "system_delete sys = Some (Report_deleted run rewrite_map new_data' published' removals)"
          and gen': "shard_generations new_data' index shard = Some (Shard_generation uuid)"
        from guarantee have dg: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
          by (simp add: system_guarantee_def)
        from dg dpos have "delete_position_ok (delete_view (system_common sys))
            (Report_deleted run rewrite_map new_data' published' removals)"
          using dg dpos unfolding delete_guarantee_def by blast
        then have nd: "new_data' = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
          by (simp only: delete_position_ok.simps)
        from gen' nd have "shard_generations (remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run))
            index shard = Some (Shard_generation uuid)" by simp
        from remove_snapshots_generation[OF this] show False
        proof
          assume "rewrite_updates rewrite_map (index, shard) = Some (Updated_shard_generation uuid)"
          then obtain retained blobs where
            rm: "rewrite_map (index, shard) = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)"
            by (cases "rewrite_map (index, shard)") (auto simp: rewrite_updates_def split: shard_progress.splits)
          have pr: "delete_position_rewrites (Report_deleted run rewrite_map new_data' published' removals) = Some rewrite_map"
            by simp
          have ex: "finalize_position_existing_all (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)
                    = Some existing" by simp
          from fresh[unfolded link_rewrites_fresh_def] old ex dpos pr rm gen show False by blast
        next
          assume "rewrite_updates rewrite_map (index, shard) = None
                  \<and> shard_generations (run_old run) index shard = Some (Shard_generation uuid)"
          then have old_gen: "shard_generations (run_old run) index shard = Some (Shard_generation uuid)" by blast
          have pr: "delete_position_old (Report_deleted run rewrite_map new_data' published' removals) = Some (run_old run)"
            by simp
          from dc[unfolded link_delete_copy_def] dpos pr
          have "delete_done_shard_generations (run_old run) (index, shard)
                  = repository_shard_generations (system_sip sys) (index, shard)" by blast
          with old_gen have "repository_shard_generations (system_sip sys) (index, shard) = Shard_generation uuid"
            by (simp add: delete_done_shard_generations_def)
          then have "held_generation sys index shard uuid" by (simp add: held_generation_def shard_held_def)
          with not_held show False by simp
        qed
      qed
    qed
  next
    assume "\<exists>event shared_after.
               finalizer_step (system_finalize sys) (finalize_view (system_common sys)) event
                 (system_finalize sys') shared_after
               \<and> ((\<forall>response. event \<noteq> Some (Finalize_reported response))
                    \<longrightarrow> repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys))"
    then obtain event shared_after where
      fstep: "finalizer_step (system_finalize sys) (finalize_view (system_common sys)) event
                     (system_finalize sys') shared_after" by blast
    from finalizer_step_shape[OF fstep] new have
      "\<exists>snapshot_id' expected' existing' new_data' published' cleanup_list'.
         system_finalize sys = Some (Report_finalized snapshot_id' expected' existing' new_data' published' cleanup_list')"
      by (elim disjE exE conjE) auto
    then obtain snapshot_id' expected' existing' new_data' published' cleanup_list' where
      before: "system_finalize sys = Some (Report_finalized snapshot_id' expected' existing' new_data' published' cleanup_list')"
      by blast
    from finalizer_step_report_event[OF fstep before] new
    have same: "snapshot_id' = snapshot_id \<and> expected' = expected \<and> existing' = existing \<and> new_data' = new_data
                \<and> published' = published \<and> cleanup_list' = cleanup_list" by simp
    from guarantee have fg: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from fg before have "finalize_position_ok (finalize_view (system_common sys))
         (Report_finalized snapshot_id' expected' existing' new_data' published' cleanup_list')"
      by (simp add: finalizer_guarantee_def)
    then have ok: "cleanup_list' = cleanup_old_metadata_blobs expected' published' existing' new_data'" by simp
    from same before new have after: "system_finalize sys' = Some (Emit_cleanup_list snapshot_id' expected' existing' new_data'
                                       published' cleanup_list')" by simp
    from link_held_cleanup_report[OF guarantee fc data chosen step before after _ ok] member same
    show ?thesis by simp
  qed
qed


section \<open>K3b: the removal list of a delete when it is created\<close>

text \<open>
  At the report of the delete to the master, every generation the master holds for a shard is the
  one the new data names, so its blobs are reachable from the new data, which the removal list
  does not name.
\<close>

lemma link_held_pending_delete_report:
  assumes guarantee: "system_guarantee sys"
    and step: "system_step participants sys sys'"
    and before: "system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)"
    and after: "system_delete sys' = Some (Emit_removal_list run rewrite_map new_data published removals)"
    and held': "held_generation sys' index shard uuid"
  shows "fst removals \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}"
proof -
  from system_step_delete_report[OF step before after]
  have sstep: "sip_step (system_sip sys)
           (Some (Receive_delete_done published (delete_done_shard_generations new_data))) (system_sip sys')"
    and common: "system_common sys' = system_common sys" by simp_all
  from guarantee have queued: "executing_queued (system_sip sys)"
    by (simp add: system_guarantee_def sip_guarantee_def)
  from held' have "shard_held (system_sip sys') (index, shard) (Shard_generation uuid)"
    by (simp add: held_generation_def)
  from sip_delete_done_held[OF sstep queued this]
  have "delete_done_shard_generations new_data (index, shard) = Shard_generation uuid" by simp
  then have gen: "shard_generations new_data index shard = Some (Shard_generation uuid)"
    by (simp add: delete_done_shard_generations_def split: option.splits)
  from guarantee before have ok: "removals_unreferenced (system_store (system_common sys)) new_data removals"
    by (auto simp: system_guarantee_def delete_guarantee_def delete_view_def)
  have root: "Shard_generation_blob index shard uuid \<in> referenced_blobs new_data"
    using gen by (auto simp: referenced_blobs_def shard_generation_blobs_def)
  have "generation_blobs (system_store (system_common sys)) index shard uuid
          \<subseteq> reachable_blobs (system_store (system_common sys)) new_data"
    using root by (auto simp: generation_blobs_def reachable_blobs_def blob_closure_def)
  then show ?thesis using ok common by (auto simp: removals_unreferenced_def)
qed


section \<open>No shard snapshot runs while a delete executes\<close>

lemma delete_no_records:
  assumes guarantee: "system_guarantee sys" and active: "link_records_active sys"
    and slot: "link_delete_slot sys" and position: "system_delete sys = Some position"
    and not_emitting: "\<not> delete_position_emitting position"
  shows "system_shard sys key = None"
proof (rule ccontr)
  assume "system_shard sys key \<noteq> None"
  then obtain shard_record where present: "system_shard sys key = Some shard_record" by blast
  from active[unfolded link_records_active_def] present obtain entry where
    member: "entry \<in> set (entries (system_sip sys))" and has: "has_active entry key" by blast
  from slot[unfolded link_delete_slot_def] position not_emitting obtain expected where
    task: "write_task (system_sip sys) = Write_deleting expected" by blast
  from guarantee have queued: "executing_queued (system_sip sys)"
    and exclusion: "exclusion (system_sip sys)"
    by (simp_all add: system_guarantee_def sip_guarantee_def)
  from exclusion task have executing: "executing_deletion (deletions (system_sip sys))"
    by (simp add: exclusion_def write_slot_exclusion_def)
  from has obtain generation where "shards entry key = Some (Snapshots_In_Progress.Shard_init generation)"
    by (auto simp: has_active_def)
  with queued[unfolded executing_queued_def] executing member show False by (cases key) fastforce
qed

lemma system_step_shard_delete:
  assumes "system_step participants sys sys'"
  shows "system_shard sys' = system_shard sys \<or> system_delete sys' = system_delete sys"
  using assms by (cases rule: system_step.cases) auto

lemma generation_blobs_shrink:
  assumes "system_store (system_common sys') = (system_store (system_common sys))(removed := None)"
  shows "generation_blobs (system_store (system_common sys')) index shard uuid
         \<subseteq> generation_blobs (system_store (system_common sys)) index shard uuid"
  using assms
  by (auto simp: generation_blobs_def blob_children_def split: option.splits blob_content.splits if_splits)

lemma delete_removals_uuid_chosen:
  assumes "delete_position_ok (delete_view (system_common sys))
             (Emit_removal_list run rewrite_map new_data published removals)"
    and "blob_name \<in> fst removals" and "blob_uuid blob_name = Some uuid"
  shows "uuid \<in> chosen_uuids (system_common sys)"
proof -
  from assms(1) obtain preserved where
    used: "delete_list_uuids_used (delete_view (system_common sys)) run rewrite_map"
    and removals: "removals = delete_removals run rewrite_map new_data published preserved"
    by (auto simp: delete_position_ok.simps)
  from assms(2,3) removals have "blob_name \<in> unreferenced_index_metadata (run_old run) (run_targets run)
        \<union> rewrite_removal_blobs rewrite_map"
    by (auto simp: delete_removals_def stale_root_blobs_def split: blob_name.splits if_splits)
  from used[unfolded delete_list_uuids_used_def] this assms(3) show ?thesis
    by (auto simp: delete_view_def)
qed

lemma link_held_cleanup_initial:
  assumes "system_initial sys"
  shows "link_held_cleanup sys"
  using assms by (simp add: link_held_cleanup_def system_initial_def finalizer_initial_def)

section \<open>The initial generation of an active shard stays until the shard reports\<close>

lemma hand_over_shard_init:
  "entry \<in> set entries_list \<Longrightarrow> shards entry key = Some (Snapshots_In_Progress.Shard_init previous)
    \<Longrightarrow> \<exists>entry' \<in> set (hand_over_shard other shard_generation entries_list).
          snapshot entry' = snapshot entry \<and> shards entry' key = Some (Snapshots_In_Progress.Shard_init previous)"
proof (induct entries_list)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  show ?case
  proof (cases "shards first other = Some Snapshots_In_Progress.Shard_queued")
    case True
    show ?thesis
    proof (cases "entry = first")
      case True': True
      with Cons.prems show ?thesis by (auto simp: has_active_def split: if_splits intro!: bexI[of _ entry])
    next
      case False
      with Cons.prems have "entry \<in> set rest" by auto
      with True Cons.prems show ?thesis by (auto simp: has_active_def)
    qed
  next
    case False
    with Cons show ?thesis by (auto simp: has_active_def)
  qed
qed

lemma start_queued_shards_init:
  "entry \<in> set entries_list \<Longrightarrow> shards entry key = Some (Snapshots_In_Progress.Shard_init previous)
    \<Longrightarrow> \<exists>entry' \<in> set (start_queued_shards start_generation started entries_list).
          snapshot entry' = snapshot entry \<and> shards entry' key = Some (Snapshots_In_Progress.Shard_init previous)"
proof (induct entries_list arbitrary: started)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  show ?case
  proof (cases "entry = first")
    case True
    with Cons.prems show ?thesis
      by (auto simp: has_active_def Let_def intro!: bexI[of _ "first\<lparr>shards := \<lambda>key. if shards first key = Some Snapshots_In_Progress.Shard_queued
                                                                                        \<and> key \<notin> started then Some (Snapshots_In_Progress.Shard_init (start_generation key)) else shards first key\<rparr>"])
  next
    case False
    with Cons.prems have "entry \<in> set rest" by auto
    from Cons.hyps[OF this Cons.prems(2)] show ?thesis by (auto simp: Let_def)
  qed
qed

lemma rebase_entries_init:
  "entry \<in> set entries_list \<Longrightarrow> shards entry key = Some (Snapshots_In_Progress.Shard_init previous)
    \<Longrightarrow> \<exists>entry' \<in> set (rebase_entries old_gen new_gen entries_list).
          snapshot entry' = snapshot entry \<and> shards entry' key = Some (Snapshots_In_Progress.Shard_init previous)"
  by (auto simp: rebase_entries_def has_active_def split: if_splits intro!: bexI[of _ "if repository_state_id entry = old_gen then entry\<lparr>repository_state_id := new_gen\<rparr> else entry"])

lemma sip_step_init_stays:
  assumes "sip_step state event state'" and "entry \<in> set (entries state)" and "shards entry key = Some (Snapshots_In_Progress.Shard_init previous)"
  shows "(\<exists>entry' \<in> set (entries state'). snapshot entry' = snapshot entry \<and> shards entry' key = Some (Snapshots_In_Progress.Shard_init previous))
         \<or> (\<exists>generation. event = Some (Receive_shard_result (Shard_snapshot_result
                                                                 (snapshot entry)
                                                                 (fst key)
                                                                 (snd key)
                                                                 (Shard_snapshot_success generation))))"
  using assms(1)
proof (cases rule: sip_step.cases)
  case (update_shard_snapshot_status snapshot_id index shard generation before entry0 after previous)
  from assms(2) update_shard_snapshot_status have "entry \<in> set before
                                                   \<or> entry = entry0
                                                   \<or> entry \<in> set after"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry \<in> set before"
    with update_shard_snapshot_status show ?thesis
      using assms(3) by (auto intro!: bexI[of _ entry])
  next
    assume "entry = entry0"
    show ?thesis
    proof (cases "key = (index, shard)")
      case True
      with update_shard_snapshot_status \<open>entry = entry0\<close>
      show ?thesis by auto
    next
      case False
      with update_shard_snapshot_status \<open>entry = entry0\<close> assms(3)
      show ?thesis
        by (auto simp: has_active_def intro!: bexI[of _ "entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Snapshots_In_Progress.Shard_success generation)\<rparr>"])
    qed
  next
    assume "entry \<in> set after"
    from hand_over_shard_init[OF this assms(3), of "(index, shard)" generation] update_shard_snapshot_status
    show ?thesis by auto
  qed
next
  case (finalize_snapshot_done snapshot_id generation before entry0 after)
  from assms(2) finalize_snapshot_done have member: "entry \<in> set before
                                                     \<or> entry = entry0
                                                     \<or> entry \<in> set after"
    by auto
  have "entry \<noteq> entry0"
  proof
    assume "entry = entry0"
    from finalize_snapshot_done have comp: "completed entry0" by blast
    with \<open>entry = entry0\<close> assms(3) show False unfolding completed_def has_active_def by blast
  qed
  with member have "entry \<in> set before \<or> entry \<in> set after" by blast
  then have mid: "\<exists>mid \<in> set (map (rewrite_generations entry0) before @ after).
        snapshot mid = snapshot entry \<and> shards mid key = Some (Snapshots_In_Progress.Shard_init previous)"
  proof
    assume "entry \<in> set before"
    then have mem: "rewrite_generations entry0 entry \<in> set (map (rewrite_generations entry0) before @ after)"
      by auto
    have act: "shards (rewrite_generations entry0 entry) key = Some (Snapshots_In_Progress.Shard_init previous)"
      using assms(3) rewrite_generations_active(2)[of entry0 entry key] by (auto simp: has_active_def)
    show ?thesis by (rule bexI[OF _ mem]) (simp add: rewrite_generations_snapshot act)
  next
    assume "entry \<in> set after"
    with assms(3) show ?thesis by (auto intro!: bexI[of _ entry])
  qed
  then obtain mid where m: "mid \<in> set (map (rewrite_generations entry0) before @ after)"
    "snapshot mid = snapshot entry" "shards mid key = Some (Snapshots_In_Progress.Shard_init previous)" by blast
  from rebase_entries_init[OF m(1) m(3), of "safe_generation state" generation] obtain entry' where
    e': "entry' \<in> set (rebase_entries
                           (safe_generation state)
                           generation
                           (map (rewrite_generations entry0) before @ after))"
    "snapshot entry' = snapshot mid" "shards entry' key = Some (Snapshots_In_Progress.Shard_init previous)" by blast
  have ent: "entries state' = rebase_entries
                                  (safe_generation state)
                                  generation
                                  (map (rewrite_generations entry0) before @ after)"
    by (simp add: finalize_snapshot_done finalize_snapshot_state_def Let_def)
  show ?thesis
    using e' m(2) ent by (auto intro!: disjI1 bexI[of _ entry'])
next
  case (finish_delete_snapshots generation new_shard_generations before deletion after)
  from start_queued_shards_init[OF assms(2,3), of "inflight_generation new_shard_generations (entries state)" "{}"]
  obtain mid where "mid \<in> set (start_queued_shards
                                   (inflight_generation new_shard_generations (entries state))
                                   {}
                                   (entries state))" "snapshot mid = snapshot entry" "shards mid key = Some (Snapshots_In_Progress.Shard_init previous)" by blast
  from rebase_entries_init[OF this(1) this(3)] this(2) finish_delete_snapshots
  show ?thesis
    by (auto simp: finish_delete_state_def Let_def)
qed (use assms(2,3) in \<open>auto intro!: bexI[of _ entry]\<close>)


section \<open>The markers name the initial generation of an active shard\<close>

definition link_markers_exact :: "system \<Rightarrow> bool"
  where "link_markers_exact sys =
    (\<forall>snapshot_id index shard previous.
       Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys)
       \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                  \<and> shards entry (index, shard) = Some (Snapshots_In_Progress.Shard_init previous)))"

lemma link_markers_exact_initial:
  assumes "system_initial sys"
  shows "link_markers_exact sys"
  using assms by (simp add: link_markers_exact_def system_initial_def shard_initial_def shard_view_def)

lemma link_markers_exact_step:
  assumes "link_markers_exact sys" and "system_step participants sys sys'"
  shows "link_markers_exact sys'"
  unfolding link_markers_exact_def
proof (intro allI impI)
  fix snapshot_id index shard previous
  assume marker: "Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys')"
  show "\<exists>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id
                                                  \<and> shards entry (index, shard) = Some (Snapshots_In_Progress.Shard_init previous)"
  proof (cases "Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys)")
    case True
    with assms(1) obtain entry where member: "entry \<in> set (entries (system_sip sys))"
      and named: "snapshot entry = snapshot_id" and active: "shards entry (index, shard) = Some (Snapshots_In_Progress.Shard_init previous)"
      using assms(1)[unfolded link_markers_exact_def, rule_format, OF True] by blast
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
        from sip_step_init_stays[OF step member active]
        show ?thesis
        proof (elim disjE)
          assume "\<exists>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot entry
                                                             \<and> shards entry' (index, shard) = Some (Snapshots_In_Progress.Shard_init previous)"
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


section \<open>The shard snapshots in flight and the generation they started from\<close>

lemma held_blob_stays:
  assumes guarantee: "system_guarantee sys" and unlisted: "link_held_unlisted sys"
    and step: "system_step participants sys sys'"
    and held: "held_generation sys index shard uuid"
    and present: "system_store (system_common sys) (Shard_generation_blob index shard uuid) = Some content"
  shows "system_store (system_common sys') (Shard_generation_blob index shard uuid) = Some content"
  using system_step_store_removed[OF guarantee step]
proof
  assume "store_extends (system_store (system_common sys)) (system_store (system_common sys'))"
  with present show ?thesis by (auto simp: store_extends_def)
next
  assume "\<exists>removed key entry.
      removal_records (system_removal sys) key = Some entry
      \<and> removed \<in> removal_blobs_left entry
      \<and> removed \<notin> system_protected (removal_shared_of sys)
      \<and> system_store (system_common sys') = (system_store (system_common sys))(removed := None)"
  then obtain removed key entry where
    entry: "removal_records (system_removal sys) key = Some entry"
    and left: "removed \<in> removal_blobs_left entry"
    and store: "system_store (system_common sys') = (system_store (system_common sys))(removed := None)"
    by blast
  from unlisted[unfolded link_held_unlisted_def, rule_format, OF entry held] left
  have "removed \<noteq> Shard_generation_blob index shard uuid" by (auto simp: generation_blobs_def)
  with store present show ?thesis by simp
qed

primrec record_previous_ok ::
  "repository_blob_store \<Rightarrow> index_id \<times> shard_id \<Rightarrow> shard_snapshot \<Rightarrow> shard_generation \<Rightarrow> bool"
  where "record_previous_ok store key (Read_history snapshot_id index shard previous) generation_before =
           (generation_before = Shard_generation previous)"
  | "record_previous_ok store key (Write_generation snapshot_id index shard history) generation_before =
       ((generation_before = New_shard_generation \<and> history = Map.empty)
        \<or> (\<exists>previous. generation_before = Shard_generation previous
                  \<and> store (Shard_generation_blob (fst key) (snd key) previous)
                      = Some (Shard_generation_content history)))"
  | "record_previous_ok store key (Upload_data snapshot_id index shard new files outstanding) generation_before = True"
  | "record_previous_ok store key (Report_result snapshot_id index shard new) generation_before = True"

definition link_records_init :: "system \<Rightarrow> bool"
  where "link_records_init sys =
    (\<forall>key operation. system_shard sys key = Some operation
       \<longrightarrow> (\<exists>generation_before entry. entry \<in> set (entries (system_sip sys))
              \<and> snapshot entry = fst (shard_position_target operation)
              \<and> shards entry key = Some (Snapshots_In_Progress.Shard_init generation_before)
              \<and> record_previous_ok (system_store (system_common sys)) key operation generation_before))"

lemma link_records_init_initial:
  assumes "system_initial sys"
  shows "link_records_init sys"
  using assms by (simp add: link_records_init_def system_initial_def shard_initial_def)

lemma record_previous_ok_stays:
  assumes guarantee: "system_guarantee sys" and unlisted: "link_held_unlisted sys"
    and step: "system_step participants sys sys'"
    and entry: "entry \<in> set (entries (system_sip sys))"
    and init: "shards entry key = Some (Snapshots_In_Progress.Shard_init generation_before)"
    and ok: "record_previous_ok (system_store (system_common sys)) key operation generation_before"
  shows "record_previous_ok (system_store (system_common sys')) key operation generation_before"
proof (cases operation)
  case (Write_generation snapshot_id index shard history)
  with ok show ?thesis
  proof (simp, elim disjE exE conjE)
    fix previous
    assume gen: "generation_before = Shard_generation previous"
      and present: "system_store (system_common sys) (Shard_generation_blob (fst key) (snd key) previous)
                    = Some (Shard_generation_content history)"
    from entry init gen have "held_generation sys (fst key) (snd key) previous"
      by (auto simp: held_generation_def shard_held_def)
    from held_blob_stays[OF guarantee unlisted step this present] gen
    show "generation_before = New_shard_generation \<and> history = Map.empty
          \<or> (\<exists>previous. generation_before = Shard_generation previous
                    \<and> system_store (system_common sys')
                        (Shard_generation_blob (fst key) (snd key) previous)
                        = Some (Shard_generation_content history))" by blast
  qed blast
qed (use ok in simp_all)

lemma shard_step_records_init:
  assumes step: "shard_snapshotter_step records shared event records' shared'"
    and present: "records' key = Some operation'"
  shows "records key = Some operation'
         \<or> (\<exists>snapshot_id previous history. records key = Some (Read_history snapshot_id (fst key) (snd key) previous)
               \<and> operation' = Write_generation snapshot_id (fst key) (snd key) history
               \<and> shard_store shared (Shard_generation_blob (fst key) (snd key) previous)
                   = Some (Shard_generation_content history))
         \<or> (\<exists>operation. records key = Some operation
               \<and> fst (shard_position_target operation) = fst (shard_position_target operation')
               \<and> (\<forall>snapshot_id index shard previous. operation' \<noteq> Read_history snapshot_id index shard previous)
               \<and> (\<forall>snapshot_id index shard history. operation' \<noteq> Write_generation snapshot_id index shard history))
         \<or> (records key = None
               \<and> (\<exists>snapshot_id previous. Init_marker snapshot_id (fst key) (snd key) previous \<in> shard_markers shared
                     \<and> operation' = shard_start_position snapshot_id (fst key) (snd key) previous))"
  using assms
  unfolding shard_snapshotter_step_def start_shard_snapshot_def read_shard_generation_blob_def
    write_generation_blob_def upload_data_blob_def write_shard_level_snapshot_blob_def
    report_shard_result_def read_blob_def
  by (elim disjE exE conjE) (auto split: if_splits option.splits)

lemma init_survives:
  assumes "entry \<in> set (entries (system_sip sys))"
    and "shards entry key = Some (Snapshots_In_Progress.Shard_init generation_before)"
    and "system_sip sys' = system_sip sys
         \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result)))"
  shows "\<exists>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot entry
           \<and> shards entry' key = Some (Snapshots_In_Progress.Shard_init generation_before)"
  using assms(3)
proof
  assume "system_sip sys' = system_sip sys"
  with assms(1,2) show ?thesis by auto
next
  assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result))"
  then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
    and not_result: "\<forall>result. event \<noteq> Some (Receive_shard_result result)" by blast
  from sip_step_init_stays[OF step assms(1,2)] not_result show ?thesis by auto
qed

lemma init_survives_result:
  assumes "entry \<in> set (entries (system_sip sys))"
    and "shards entry key = Some (Snapshots_In_Progress.Shard_init generation_before)"
    and "sip_step (system_sip sys) (Some (Receive_shard_result result)) (system_sip sys')"
    and "shard_snapshotter_step (system_shard sys) shared (Some result) shard_after shared_after"
    and "shard_after key = Some operation'"
  shows "\<exists>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot entry
           \<and> shards entry' key = Some (Snapshots_In_Progress.Shard_init generation_before)"
proof -
  from sip_step_init_stays[OF assms(3,1,2)] show ?thesis
  proof
    assume "\<exists>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot entry
              \<and> shards entry' key = Some (Snapshots_In_Progress.Shard_init generation_before)"
    then show ?thesis .
  next
    assume "\<exists>generation. Some (Receive_shard_result result) = Some (Receive_shard_result
         (Shard_snapshot_result (snapshot entry) (fst key) (snd key) (Shard_snapshot_success generation)))"
    then have result: "\<exists>generation. result = Shard_snapshot_result (snapshot entry) (fst key) (snd key)
                                          (Shard_snapshot_success generation)" by simp
    from shard_step_report[OF assms(4)[unfolded]] result obtain snapshot_id index shard generation where
      "result = Shard_snapshot_result snapshot_id index shard (Shard_snapshot_success generation)"
      and cleared: "shard_after (index, shard) = None" by blast
    with result assms(5) show ?thesis by (cases key) auto
  qed
qed

lemma link_records_init_step:
  assumes guarantee: "system_guarantee sys" and unlisted: "link_held_unlisted sys"
    and markers: "link_markers_exact sys" and records: "link_records_init sys"
    and step: "system_step participants sys sys'"
  shows "link_records_init sys'"
  unfolding link_records_init_def
proof (intro allI impI)
  fix key operation'
  assume present': "system_shard sys' key = Some operation'"
  have stays: "\<And>entry generation_before operation.
      entry \<in> set (entries (system_sip sys))
      \<Longrightarrow> shards entry key = Some (Snapshots_In_Progress.Shard_init generation_before)
      \<Longrightarrow> record_previous_ok (system_store (system_common sys)) key operation generation_before
      \<Longrightarrow> record_previous_ok (system_store (system_common sys')) key operation generation_before"
    using record_previous_ok_stays[OF guarantee unlisted step] by blast
  from system_step_shard_sip[OF step] show "\<exists>generation_before entry. entry \<in> set (entries (system_sip sys'))
              \<and> snapshot entry = fst (shard_position_target operation')
              \<and> shards entry key = Some (Snapshots_In_Progress.Shard_init generation_before)
              \<and> record_previous_ok (system_store (system_common sys')) key operation' generation_before"
  proof (elim disjE)
    assume branch: "system_shard sys' = system_shard sys
                    \<and> (system_sip sys' = system_sip sys
                       \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                                  \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result))))"
    from branch present' have old: "system_shard sys key = Some operation'" by simp
    from records[unfolded link_records_init_def, rule_format, OF old] obtain generation_before entry where
      member: "entry \<in> set (entries (system_sip sys))" and named: "snapshot entry = fst (shard_position_target operation')"
      and init: "shards entry key = Some (Snapshots_In_Progress.Shard_init generation_before)"
      and ok: "record_previous_ok (system_store (system_common sys)) key operation' generation_before" by blast
    from init_survives[OF member init] branch obtain entry' where
      entry': "entry' \<in> set (entries (system_sip sys'))" "snapshot entry' = snapshot entry"
      "shards entry' key = Some (Snapshots_In_Progress.Shard_init generation_before)" by blast
    from stays[OF member init ok] entry' named show ?thesis
      by (intro exI[of _ generation_before] exI[of _ entry']) simp
  next
    assume "\<exists>event shard_after shared_after.
              shard_snapshotter_step (system_shard sys) (shard_view (system_common sys)) event shard_after shared_after
              \<and> system_shard sys' = shard_after
              \<and> ((event = None \<and> system_sip sys' = system_sip sys)
                 \<or> (\<exists>result. event = Some result
                             \<and> sip_step (system_sip sys) (Some (Receive_shard_result result)) (system_sip sys')))"
    then obtain event shard_after shared_after where
      sstep: "shard_snapshotter_step (system_shard sys) (shard_view (system_common sys)) event shard_after shared_after"
      and after: "system_shard sys' = shard_after"
      and rest: "(event = None \<and> system_sip sys' = system_sip sys)
                 \<or> (\<exists>result. event = Some result
                             \<and> sip_step (system_sip sys) (Some (Receive_shard_result result)) (system_sip sys'))"
      by blast
    from present' after have pa: "shard_after key = Some operation'" by simp
    have survive: "\<And>entry generation_before. entry \<in> set (entries (system_sip sys))
        \<Longrightarrow> shards entry key = Some (Snapshots_In_Progress.Shard_init generation_before)
        \<Longrightarrow> \<exists>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot entry
              \<and> shards entry' key = Some (Snapshots_In_Progress.Shard_init generation_before)"
    proof -
      fix entry generation_before
      assume member: "entry \<in> set (entries (system_sip sys))"
        and init: "shards entry key = Some (Snapshots_In_Progress.Shard_init generation_before)"
      from rest show "\<exists>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot entry
              \<and> shards entry' key = Some (Snapshots_In_Progress.Shard_init generation_before)"
      proof
        assume "event = None \<and> system_sip sys' = system_sip sys"
        with member init show ?thesis by auto
      next
        assume "\<exists>result. event = Some result
                  \<and> sip_step (system_sip sys) (Some (Receive_shard_result result)) (system_sip sys')"
        then obtain result where ev: "event = Some result"
          and sstep': "sip_step (system_sip sys) (Some (Receive_shard_result result)) (system_sip sys')" by blast
        from sstep ev have "shard_snapshotter_step (system_shard sys) (shard_view (system_common sys)) (Some result)
                              shard_after shared_after" by simp
        from init_survives_result[OF member init sstep' this pa] show ?thesis .
      qed
    qed
    note shapes = shard_step_records_init[OF sstep pa]
    consider (same) "system_shard sys key = Some operation'"
      | (read) snapshot_id previous history where
          "system_shard sys key = Some (Read_history snapshot_id (fst key) (snd key) previous)"
          "operation' = Write_generation snapshot_id (fst key) (snd key) history"
          "shard_store (shard_view (system_common sys)) (Shard_generation_blob (fst key) (snd key) previous)
             = Some (Shard_generation_content history)"
      | (other) operation where
          "system_shard sys key = Some operation"
          "fst (shard_position_target operation) = fst (shard_position_target operation')"
          "\<forall>snapshot_id index shard previous. operation' \<noteq> Read_history snapshot_id index shard previous"
          "\<forall>snapshot_id index shard history. operation' \<noteq> Write_generation snapshot_id index shard history"
      | (start) snapshot_id previous where
          "system_shard sys key = None"
          "Init_marker snapshot_id (fst key) (snd key) previous \<in> shard_markers (shard_view (system_common sys))"
          "operation' = shard_start_position snapshot_id (fst key) (snd key) previous"
      using shapes by blast
    then show ?thesis
    proof cases
      case same
      from records[unfolded link_records_init_def, rule_format, OF same] obtain generation_before entry where
        member: "entry \<in> set (entries (system_sip sys))" and named: "snapshot entry = fst (shard_position_target operation')"
        and init: "shards entry key = Some (Snapshots_In_Progress.Shard_init generation_before)"
        and ok: "record_previous_ok (system_store (system_common sys)) key operation' generation_before" by blast
      from survive[OF member init] obtain entry' where
        entry': "entry' \<in> set (entries (system_sip sys'))" "snapshot entry' = snapshot entry"
        "shards entry' key = Some (Snapshots_In_Progress.Shard_init generation_before)" by blast
      from stays[OF member init ok] entry' named show ?thesis
        by (intro exI[of _ generation_before] exI[of _ entry']) simp
    next
      case read
      then have read: "system_shard sys key = Some (Read_history snapshot_id (fst key) (snd key) previous)"
        and op: "operation' = Write_generation snapshot_id (fst key) (snd key) history"
        and content: "shard_store (shard_view (system_common sys)) (Shard_generation_blob (fst key) (snd key) previous)
                       = Some (Shard_generation_content history)" by simp_all
      from records[unfolded link_records_init_def, rule_format, OF read] obtain generation_before entry where
        member: "entry \<in> set (entries (system_sip sys))" and named: "snapshot entry = snapshot_id"
        and init: "shards entry key = Some (Snapshots_In_Progress.Shard_init generation_before)"
        and ok: "generation_before = Shard_generation previous" by auto
      from survive[OF member init] obtain entry' where
        entry': "entry' \<in> set (entries (system_sip sys'))" "snapshot entry' = snapshot entry"
        "shards entry' key = Some (Snapshots_In_Progress.Shard_init generation_before)" by blast
      have ok': "record_previous_ok (system_store (system_common sys)) key operation' generation_before"
        using op ok content by (auto simp: shard_view_def)
      from stays[OF member init ok'] entry' named op show ?thesis
        by (intro exI[of _ generation_before] exI[of _ entry']) simp
    next
      case other
      then have old: "system_shard sys key = Some operation"
        and target: "fst (shard_position_target operation) = fst (shard_position_target operation')"
        and no_read: "\<forall>snapshot_id index shard previous. operation' \<noteq> Read_history snapshot_id index shard previous"
        and no_write: "\<forall>snapshot_id index shard history. operation' \<noteq> Write_generation snapshot_id index shard history"
        by simp_all
      from records[unfolded link_records_init_def, rule_format, OF old] obtain generation_before entry where
        member: "entry \<in> set (entries (system_sip sys))" and named: "snapshot entry = fst (shard_position_target operation)"
        and init: "shards entry key = Some (Snapshots_In_Progress.Shard_init generation_before)" by blast
      from survive[OF member init] obtain entry' where
        entry': "entry' \<in> set (entries (system_sip sys'))" "snapshot entry' = snapshot entry"
        "shards entry' key = Some (Snapshots_In_Progress.Shard_init generation_before)" by blast
      have ok': "record_previous_ok (system_store (system_common sys')) key operation' generation_before"
        using no_read no_write by (cases operation') auto
      from entry' named target ok' show ?thesis
        by (intro exI[of _ generation_before] exI[of _ entry']) simp
    next
      case start
      then have marker: "Init_marker snapshot_id (fst key) (snd key) previous \<in> system_markers (system_common sys)"
        and op: "operation' = shard_start_position snapshot_id (fst key) (snd key) previous"
        by (simp_all add: shard_view_def)
      from markers[unfolded link_markers_exact_def, rule_format, OF marker] obtain entry where
        member: "entry \<in> set (entries (system_sip sys))" and named: "snapshot entry = snapshot_id"
        and init: "shards entry (fst key, snd key) = Some (Snapshots_In_Progress.Shard_init previous)" by blast
      from init have init': "shards entry key = Some (Snapshots_In_Progress.Shard_init previous)" by simp
      from survive[OF member init'] obtain entry' where
        entry': "entry' \<in> set (entries (system_sip sys'))" "snapshot entry' = snapshot entry"
        "shards entry' key = Some (Snapshots_In_Progress.Shard_init previous)" by blast
      have a: "record_previous_ok (system_store (system_common sys')) key operation' previous"
        using op by (cases previous) auto
      have b: "snapshot entry = fst (shard_position_target operation')"
        using op named by (cases previous) auto
      have c: "snapshot entry' = fst (shard_position_target operation')" using entry'(2) b by simp
      show ?thesis using entry'(1,3) c a by blast
    qed
  qed
qed

section \<open>K3b: the generation of a shard snapshot in flight is not in the removal list\<close>

primrec record_generation :: "shard_snapshot \<Rightarrow> (index_id \<times> shard_id \<times> uuid) option"
  where "record_generation (Read_history snapshot_id index shard previous) = None"
  | "record_generation (Write_generation snapshot_id index shard history) = None"
  | "record_generation (Upload_data snapshot_id index shard new files outstanding) = Some (index, shard, new)"
  | "record_generation (Report_result snapshot_id index shard new) = Some (index, shard, new)"

definition link_flight_removals :: "system \<Rightarrow> bool"
  where "link_flight_removals sys =
    (\<forall>run rewrite_map new_data published removals key operation index shard new.
       system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)
       \<longrightarrow> system_shard sys key = Some operation
       \<longrightarrow> record_generation operation = Some (index, shard, new)
       \<longrightarrow> fst removals \<inter> generation_blobs (system_store (system_common sys)) index shard new = {})"

lemma link_flight_removals_initial:
  assumes "system_initial sys"
  shows "link_flight_removals sys"
  using assms by (simp add: link_flight_removals_def system_initial_def shard_initial_def)

lemma record_generation_present:
  assumes "system_guarantee sys" and "system_shard sys key = Some operation"
    and "record_generation operation = Some (index, shard, new)"
  shows "system_store (system_common sys) (Shard_generation_blob index shard new) \<noteq> None"
proof -
  from assms(1) have "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    by (simp add: system_guarantee_def)
  then have "shard_record_sound key operation (shard_view (system_common sys))"
    using assms(2) by (cases key) (simp add: shard_guarantee_def)
  then have ok: "shard_position_ok (shard_view (system_common sys)) operation"
    by (simp add: shard_record_sound_def)
  from assms(3) ok show ?thesis
    by (cases operation)
       (auto simp: shard_generation_blob_ok_def shard_view_def)
qed

lemma system_step_shard_cases:
  assumes "system_step participants sys sys'"
  shows "system_shard sys' = system_shard sys
         \<or> (\<exists>event shard_after shared_after.
              shard_snapshotter_step (system_shard sys) (shard_view (system_common sys)) event shard_after shared_after
              \<and> system_shard sys' = shard_after
              \<and> system_store (system_common sys') = shard_store shared_after
              \<and> system_delete sys' = system_delete sys)"
  using assms by (cases rule: system_step.cases) (auto simp: shard_inject_def)

lemma system_step_delete_emit_origin:
  assumes "system_step participants sys sys'"
    and "system_delete sys' = Some (Emit_removal_list run rewrite_map new_data published removals)"
  shows "system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)
         \<or> system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)"
  using assms
  by (cases rule: system_step.cases) (auto dest: delete_step_emit)

lemma record_generation_start [simp]:
  "record_generation (shard_start_position snapshot_id index shard previous) = None"
  by (cases previous) simp_all

lemma shard_step_flight:
  assumes step: "shard_snapshotter_step records shared event records' shared'"
    and present: "records' key = Some operation'"
    and generation: "record_generation operation' = Some (index, shard, new)"
  shows "(\<exists>operation. records key = Some operation \<and> record_generation operation = Some (index, shard, new))
         \<or> (\<exists>snapshot_id history reused new_files.
               records key = Some (Write_generation snapshot_id index shard history)
               \<and> reused \<subseteq> listed_files history
               \<and> new \<notin> chosen_uuids shared
               \<and> data_file_uuid ` new_files \<inter> chosen_uuids shared = {}
               \<and> shard_store shared' (Shard_generation_blob index shard new)
                   = Some (Shard_generation_content
                             (with_added_snapshot history (snapshot_name_of snapshot_id) (reused \<union> new_files))))"
  using assms
  unfolding shard_snapshotter_step_def start_shard_snapshot_def read_shard_generation_blob_def
    write_generation_blob_def upload_data_blob_def write_shard_level_snapshot_blob_def
    report_shard_result_def write_blob_def write_blob_effect_def
  by (elim disjE exE conjE) (auto split: if_splits option.splits)

definition link_held_pending_blobs :: "system \<Rightarrow> bool"
  where "link_held_pending_blobs sys =
    (\<forall>index shard uuid. held_generation sys index shard uuid
       \<longrightarrow> pending_blobs sys \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {})"

lemma generation_blobs_step_shrink:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
    and "system_store (system_common sys) (Shard_generation_blob index shard uuid) \<noteq> None"
  shows "generation_blobs (system_store (system_common sys')) index shard uuid
         \<subseteq> generation_blobs (system_store (system_common sys)) index shard uuid"
  using system_step_store_removed[OF assms(1,2)]
proof
  assume "store_extends (system_store (system_common sys)) (system_store (system_common sys'))"
  from generation_blobs_extends[OF this assms(3)] show ?thesis by simp
next
  assume "\<exists>removed key entry. removal_records (system_removal sys) key = Some entry
      \<and> removed \<in> removal_blobs_left entry \<and> removed \<notin> system_protected (removal_shared_of sys)
      \<and> system_store (system_common sys') = (system_store (system_common sys))(removed := None)"
  then show ?thesis using generation_blobs_shrink by blast
qed

lemma delete_emit_position_ok:
  assumes "system_guarantee sys"
    and "system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)"
  shows "delete_position_ok (delete_view (system_common sys))
           (Emit_removal_list run rewrite_map new_data published removals)"
proof -
  from assms(1) have dg: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from dg assms(2) show ?thesis unfolding delete_guarantee_def by blast
qed

lemma link_flight_removals_step:
  assumes guarantee: "system_guarantee sys" and pending: "link_held_pending_blobs sys"
    and init: "link_records_init sys" and active: "link_records_active sys"
    and slot: "link_delete_slot sys" and flight: "link_flight_removals sys"
    and step: "system_step participants sys sys'"
  shows "link_flight_removals sys'"
  unfolding link_flight_removals_def
proof (intro allI impI)
  fix run rewrite_map new_data published removals key operation' index shard new
  assume dafter: "system_delete sys' = Some (Emit_removal_list run rewrite_map new_data published removals)"
    and present': "system_shard sys' key = Some operation'"
    and generation': "record_generation operation' = Some (index, shard, new)"
  have carry: "\<And>operation. system_shard sys key = Some operation
      \<Longrightarrow> record_generation operation = Some (index, shard, new)
      \<Longrightarrow> system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)
      \<Longrightarrow> fst removals \<inter> generation_blobs (system_store (system_common sys')) index shard new = {}"
  proof -
    fix operation
    assume old: "system_shard sys key = Some operation"
      and gen: "record_generation operation = Some (index, shard, new)"
      and dbefore: "system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)"
    from flight[unfolded link_flight_removals_def] dbefore old gen
    have "fst removals \<inter> generation_blobs (system_store (system_common sys)) index shard new = {}" by blast
    moreover from generation_blobs_step_shrink[OF guarantee step record_generation_present[OF guarantee old gen]]
    have "generation_blobs (system_store (system_common sys')) index shard new
          \<subseteq> generation_blobs (system_store (system_common sys)) index shard new" .
    ultimately show "fst removals \<inter> generation_blobs (system_store (system_common sys')) index shard new = {}"
      by blast
  qed
  from system_step_shard_cases[OF step] show "fst removals
      \<inter> generation_blobs (system_store (system_common sys')) index shard new = {}"
  proof
    assume same: "system_shard sys' = system_shard sys"
    with present' have old: "system_shard sys key = Some operation'" by simp
    from system_step_delete_emit_origin[OF step dafter] show ?thesis
    proof
      assume "system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)"
      from carry[OF old generation' this] show ?thesis .
    next
      assume "system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)"
      from delete_no_records[OF guarantee active slot this, of key] old show ?thesis by simp
    qed
  next
    assume "\<exists>event shard_after shared_after.
        shard_snapshotter_step (system_shard sys) (shard_view (system_common sys)) event shard_after shared_after
        \<and> system_shard sys' = shard_after
        \<and> system_store (system_common sys') = shard_store shared_after
        \<and> system_delete sys' = system_delete sys"
    then obtain event shard_after shared_after where
      sstep: "shard_snapshotter_step (system_shard sys) (shard_view (system_common sys)) event shard_after shared_after"
      and after: "system_shard sys' = shard_after"
      and store': "system_store (system_common sys') = shard_store shared_after"
      and delete_same: "system_delete sys' = system_delete sys" by blast
    from dafter delete_same have dbefore: "system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)"
      by simp
    from present' after have pa: "shard_after key = Some operation'" by simp
    from shard_step_flight[OF sstep pa generation'] show ?thesis
    proof
      assume "\<exists>operation. system_shard sys key = Some operation \<and> record_generation operation = Some (index, shard, new)"
      then obtain operation where "system_shard sys key = Some operation"
        "record_generation operation = Some (index, shard, new)" by blast
      from carry[OF this dbefore] show ?thesis .
    next
      assume "\<exists>snapshot_id history reused new_files.
          system_shard sys key = Some (Write_generation snapshot_id index shard history)
          \<and> reused \<subseteq> listed_files history
          \<and> new \<notin> chosen_uuids (shard_view (system_common sys))
          \<and> data_file_uuid ` new_files \<inter> chosen_uuids (shard_view (system_common sys)) = {}
          \<and> shard_store shared_after (Shard_generation_blob index shard new)
              = Some (Shard_generation_content
                        (with_added_snapshot history (snapshot_name_of snapshot_id) (reused \<union> new_files)))"
      then obtain snapshot_id history reused new_files where
        has_record: "system_shard sys key = Some (Write_generation snapshot_id index shard history)"
        and reused: "reused \<subseteq> listed_files history"
        and new_fresh: "new \<notin> chosen_uuids (system_common sys)"
        and files_fresh: "data_file_uuid ` new_files \<inter> chosen_uuids (system_common sys) = {}"
        and written: "shard_store shared_after (Shard_generation_blob index shard new)
              = Some (Shard_generation_content
                        (with_added_snapshot history (snapshot_name_of snapshot_id) (reused \<union> new_files)))"
        by (auto simp: shard_view_def)
      from guarantee have "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
        by (simp add: system_guarantee_def)
      then have "shard_record_sound key (Write_generation snapshot_id index shard history) (shard_view (system_common sys))"
        using has_record by (cases key) (simp add: shard_guarantee_def)
      then have "key = (index, shard)"
        using shard_record_matches_key_key[of key "Write_generation snapshot_id index shard history" snapshot_id index shard]
        by (simp add: shard_record_sound_def)
      then have key: "key = (index, shard)" .
      from init[unfolded link_records_init_def, rule_format, OF has_record] obtain generation_before entry where
        entry_member: "entry \<in> set (entries (system_sip sys))"
        and init_status: "shards entry key = Some (Snapshots_In_Progress.Shard_init generation_before)"
        and previous: "record_previous_ok (system_store (system_common sys)) key
                          (Write_generation snapshot_id index shard history) generation_before" by blast
      from delete_emit_position_ok[OF guarantee dbefore] have dok: "delete_position_ok (delete_view (system_common sys))
           (Emit_removal_list run rewrite_map new_data published removals)" .
      have in_removals: "\<And>blob_name uuid. blob_name \<in> fst removals \<Longrightarrow> blob_uuid blob_name = Some uuid
          \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys)"
        using delete_removals_uuid_chosen[OF dok] .
      have contents: "listed_files (with_added_snapshot history (snapshot_name_of snapshot_id) (reused \<union> new_files))
                      \<subseteq> listed_files history \<union> new_files"
        using listed_files_with_added_snapshot_subset[of history "snapshot_name_of snapshot_id" "reused \<union> new_files"]
          reused by blast
      have children: "generation_blobs (system_store (system_common sys')) index shard new
          \<subseteq> {Shard_generation_blob index shard new} \<union> stored_data_blobs index shard (listed_files history)
              \<union> stored_data_blobs index shard new_files"
        using written contents store'
        by (auto simp: generation_blobs_def blob_children_def stored_data_blobs_def)
      show ?thesis
      proof (rule Int_emptyI)
        fix blob_name
        assume listed: "blob_name \<in> fst removals"
          and member: "blob_name \<in> generation_blobs (system_store (system_common sys')) index shard new"
        from member children have "blob_name = Shard_generation_blob index shard new
            \<or> blob_name \<in> stored_data_blobs index shard (listed_files history)
            \<or> blob_name \<in> stored_data_blobs index shard new_files" by blast
        then show False
        proof (elim disjE)
          assume "blob_name = Shard_generation_blob index shard new"
          with in_removals[OF listed, of new] new_fresh show False by simp
        next
          assume "blob_name \<in> stored_data_blobs index shard new_files"
          then obtain file_uuid where "blob_name = Data_blob index shard file_uuid" "Stored_file file_uuid \<in> new_files"
            by (auto simp: stored_data_blobs_def)
          with in_removals[OF listed] files_fresh show False
            by (auto simp: image_iff)
        next
          assume old_file: "blob_name \<in> stored_data_blobs index shard (listed_files history)"
          from previous key show False
          proof (simp, elim disjE conjE exE)
            assume "history = Map.empty"
            with old_file show False by (simp add: stored_data_blobs_def)
          next
            fix previous
            assume gen_before: "generation_before = Shard_generation previous"
              and content: "system_store (system_common sys) (Shard_generation_blob index shard previous)
                            = Some (Shard_generation_content history)"
            from init_status gen_before key
            have init': "shards entry (index, shard) = Some (Snapshots_In_Progress.Shard_init (Shard_generation previous))"
              by simp
            have held: "held_generation sys index shard previous"
              unfolding held_generation_def shard_held_def
              apply (rule disjI2)
              apply (rule bexI[of _ entry])
              apply (rule disjI1)
              apply (rule init')
              apply (rule entry_member)
              done
            from old_file content have in_previous:
              "blob_name \<in> generation_blobs (system_store (system_common sys)) index shard previous"
              by (auto simp: generation_blobs_def blob_children_def)
            from listed dbefore have "blob_name \<in> pending_blobs sys" by (simp add: pending_blobs_def)
            with pending[unfolded link_held_pending_blobs_def, rule_format, OF held] in_previous
            show False by blast
          qed
        qed
      qed
    qed
  qed
qed

lemma generation_blobs_kind:
  assumes "blob_name \<in> generation_blobs repository_store index shard uuid"
  shows "blob_name = Shard_generation_blob index shard uuid
         \<or> (\<exists>file_uuid. blob_name = Data_blob index shard file_uuid)"
  using assms
  by (auto simp: generation_blobs_def blob_children_def stored_data_blobs_def
      split: option.splits blob_content.splits)

lemma cleanup_pending_disjoint:
  assumes guarantee: "system_guarantee sys" and cleanup: "link_held_cleanup sys"
    and position: "system_finalize sys = Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)"
    and held: "held_generation sys index shard uuid"
  shows "cleanup_list \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}"
proof (rule Int_emptyI)
  fix blob_name
  assume listed: "blob_name \<in> cleanup_list"
    and member: "blob_name \<in> generation_blobs (system_store (system_common sys)) index shard uuid"
  from guarantee have fg: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from fg position have "finalize_position_ok (finalize_view (system_common sys))
         (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)"
    by (simp add: finalizer_guarantee_def)
  then have "cleanup_list = cleanup_old_metadata_blobs expected published existing new_data" by simp
  with listed have kind: "cleanup_blob blob_name" by (simp add: cleanup_old_metadata_blobs_kind)
  from generation_blobs_kind[OF member] show False
  proof
    assume "blob_name = Shard_generation_blob index shard uuid"
    with listed cleanup[unfolded link_held_cleanup_def, rule_format, OF position] held show False by simp
  next
    assume "\<exists>file_uuid. blob_name = Data_blob index shard file_uuid"
    with kind show False by (auto simp: cleanup_blob_def)
  qed
qed

lemma link_held_pending_blobs_step:
  assumes guarantee: "system_guarantee sys" and guarantee': "system_guarantee sys'"
    and held_ok: "link_held_ok sys" and pending: "link_held_pending_blobs sys"
    and flight: "link_flight_removals sys" and cleanup': "link_held_cleanup sys'"
    and step: "system_step participants sys sys'"
  shows "link_held_pending_blobs sys'"
  unfolding link_held_pending_blobs_def
proof (intro allI impI)
  fix index shard uuid
  assume held': "held_generation sys' index shard uuid"
  have cleanup_part: "(case system_finalize sys' of
        Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list) \<Rightarrow> cleanup_list
      | _ \<Rightarrow> {}) \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}"
  proof (cases "system_finalize sys'")
    case None
    then show ?thesis by simp
  next
    case (Some position)
    show ?thesis
    proof (cases position)
      case (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)
      with Some have "system_finalize sys' = Some (Emit_cleanup_list snapshot_id expected existing new_data published
                                                    cleanup_list)" by simp
      from cleanup_pending_disjoint[OF guarantee' cleanup' this held'] show ?thesis using Some Emit_cleanup_list by simp
    qed (use Some in simp_all)
  qed
  have delete_part: "(case system_delete sys' of
        Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> fst removals
      | _ \<Rightarrow> {}) \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}"
  proof (cases "system_delete sys'")
    case None
    then show ?thesis by simp
  next
    case (Some position)
    show ?thesis
    proof (cases position)
      case (Emit_removal_list run rewrite_map new_data published removals)
      with Some have dafter: "system_delete sys' = Some (Emit_removal_list run rewrite_map new_data published removals)"
        by simp
      have case_eq: "(case system_delete sys' of
            Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> fst removals
          | _ \<Rightarrow> {}) = fst removals" by (simp add: dafter)
      from system_step_delete_emit_origin[OF step dafter] show ?thesis
      proof
        assume dbefore: "system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)"
        have sub: "fst removals \<subseteq> pending_blobs sys" by (simp add: pending_blobs_def dbefore)
        from held_step[OF step held'] show ?thesis
        proof (elim disjE exE conjE)
          assume held: "held_generation sys index shard uuid"
          from held_ok[unfolded link_held_ok_def, rule_format, OF held]
          have present: "system_store (system_common sys) (Shard_generation_blob index shard uuid) \<noteq> None"
            by (auto simp: shard_generation_blob_ok_def)
          from generation_blobs_step_shrink[OF guarantee step present]
            pending[unfolded link_held_pending_blobs_def, rule_format, OF held] sub
          show ?thesis unfolding case_eq by blast
        next
          fix snapshot_id
          assume rec: "system_shard sys (index, shard) = Some (Report_result snapshot_id index shard uuid)"
          have gen: "record_generation (Report_result snapshot_id index shard uuid) = Some (index, shard, uuid)" by simp
          from flight[unfolded link_flight_removals_def] dbefore rec gen
          have "fst removals \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}" by blast
          with generation_blobs_step_shrink[OF guarantee step record_generation_present[OF guarantee rec gen]]
          show ?thesis unfolding case_eq by blast
        next
          fix run' rewrite_map' new_data' published' removals'
          assume "system_delete sys = Some (Report_deleted run' rewrite_map' new_data' published' removals')"
          with dbefore show ?thesis by simp
        qed
      next
        assume before: "system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)"
        from link_held_pending_delete_report[OF guarantee step before dafter held']
        show ?thesis unfolding case_eq by simp
      qed
    qed (use Some in simp_all)
  qed
  show "pending_blobs sys' \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}"
    using cleanup_part delete_part unfolding pending_blobs_def by blast
qed

lemma link_held_pending_blobs_initial:
  assumes "system_initial sys"
  shows "link_held_pending_blobs sys"
  using assms
  by (simp add: link_held_pending_blobs_def pending_blobs_def system_initial_def finalizer_initial_def
      delete_initial_def)

lemma link_held_pending_split:
  "link_held_pending sys \<longleftrightarrow> link_held_pending_blobs sys \<and> link_held_pending_containers sys"
  unfolding link_held_pending_def link_held_pending_blobs_def link_held_pending_containers_def by blast

end
