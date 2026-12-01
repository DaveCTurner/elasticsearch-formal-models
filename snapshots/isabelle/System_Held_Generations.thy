theory System_Held_Generations
  imports System_Chosen_Generations Snapshots_In_Progress_Held
begin

text \<open>
  The generations the master holds (a shard generation named by an entry of the snapshots in progress) and the blobs of their closure, and the first two held-generation invariants: K1, every held generation is complete in the store, and K2, no blob of a held generation is listed for removal. Each is proved by induction over the system steps, with the shape of the steps that remove a blob.
\<close>

section \<open>The generations the master holds\<close>

definition held_generation :: "system \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> uuid \<Rightarrow> bool"
  where "held_generation sys index shard uuid
         = shard_held (system_sip sys) (index, shard) (Shard_generation uuid)"

definition generation_blobs :: "repository_blob_store \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> uuid \<Rightarrow> blob_name set"
  where "generation_blobs repository_store index shard uuid =
    insert (Shard_generation_blob index shard uuid)
      (blob_children repository_store (Shard_generation_blob index shard uuid))"

lemma system_step_store_removed:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
  shows "store_extends (system_store (system_common sys)) (system_store (system_common sys'))
         \<or> (\<exists>removed key entry.
               removal_records (system_removal sys) key = Some entry
               \<and> removed \<subseteq> removal_blobs_left entry
               \<and> removed \<inter> system_protected (removal_shared_of sys) = {}
               \<and> system_store (system_common sys')
                   = delete_blobs_effect removed (system_store (system_common sys)))"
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
    assume "snapshot_status_published sys sys'"
    then show ?thesis by (auto simp: snapshot_status_published_def store_extends_refl)
  next
    assume "shard_writes participants sys sys'"
    then obtain event shared_after results where
      step': "shard_snapshotter_step
                  (system_shard sys)
                  (shard_view (system_common sys))
                  event
                  (system_shard sys')
                  shared_after"
      and "system_common sys' = shard_inject shared_after (system_common sys)"
      by (auto simp: shard_writes_def)
    with shard_step_store(1)[OF shard_g step'] show ?thesis
      by (auto simp: shard_inject_def shard_view_def)
  next
    assume "root_writes participants sys sys'"
    then obtain event shared_after where
      step': "root_protocol_step
                  (system_root sys)
                  (root_view (system_common sys))
                  event
                  (system_root sys')
                  shared_after
              \<or> root_fault_alone_step
                    (system_root sys)
                    (root_view (system_common sys))
                    (system_root sys')
                    shared_after
              \<or> root_adopt_step
                    (system_root sys)
                    (root_view (system_common sys))
                    (system_root sys')
                    shared_after"
      and "system_common sys' = root_inject shared_after (system_common sys)"
      by (auto simp: root_writes_def)
    from root_step_store_all[OF step'] show ?thesis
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
      step': "finalizer_fault_step
                  (system_finalize sys)
                  (finalize_view (system_common sys))
                  event
                  (system_finalize sys')
                  shared_after"
      and "system_common sys' = finalize_inject shared_after (system_common sys)"
      by (auto simp: finalize_writes_def)
    with finalizer_fault_step_store(1)[OF finalize_g step']
    show ?thesis
      by (auto simp: finalize_inject_def finalize_view_def)
  next
    assume "delete_writes participants sys sys'"
    then obtain event shared_after where
      step': "delete_fault_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  event
                  (system_delete sys')
                  shared_after"
      and "system_common sys' = delete_inject shared_after (system_common sys)"
      by (auto simp: delete_writes_def)
    with delete_fault_step_store(1)[OF delete_g step']
    show ?thesis
      by (auto simp: delete_inject_def delete_view_def)
  next
    assume "removal_writes participants sys sys'"
    then obtain event shared_after where
      step': "system_removal.removal_step
                  (system_removal sys)
                  (removal_shared_of sys)
                  event
                  (system_removal sys')
                  shared_after"
      and "system_common sys' = removal_inject shared_after (system_common sys)"
      by (auto simp: removal_writes_def)
    from system_removal.removal_step_shared_cases[OF removal_g step']
    show ?thesis
    proof
      assume "shared_after = removal_shared_of sys"
      with \<open>system_common sys' = _\<close> show ?thesis
        by (auto simp: removal_inject_def removal_shared_of_def store_extends_refl)
    next
      assume "\<exists>removed key entry. removal_records (system_removal sys) key = Some entry
                                  \<and> removed \<subseteq> removal_blobs_left entry
                                  \<and> removed \<inter> system_protected (removal_shared_of sys) = {}
                                  \<and> shared_after = (removal_shared_of sys)
                                      \<lparr>removal_store := delete_blobs_effect removed (removal_store (removal_shared_of sys))\<rparr>"
      then obtain removed key entry where "removal_records (system_removal sys) key = Some entry"
        and "removed \<subseteq> removal_blobs_left entry"
        and "removed \<inter> system_protected (removal_shared_of sys) = {}"
        and "shared_after = (removal_shared_of sys)
               \<lparr>removal_store := delete_blobs_effect removed (removal_store (removal_shared_of sys))\<rparr>"
        by blast
      with \<open>system_common sys' = _\<close> show ?thesis
        by (intro disjI2 exI[of _ removed] exI[of _ key] exI[of _ entry])
          (auto simp: removal_inject_def removal_shared_of_def)
    qed
  next
    assume "restore_writes participants sys sys'"
    then obtain event shared_after where
      step': "restore_step
                  (system_restore sys)
                  (restore_view (system_common sys))
                  event
                  (system_restore sys')
                  shared_after"
      and "system_common sys' = restore_inject shared_after (system_common sys)"
      by (auto simp: restore_writes_def)
    from restore_step_shared[OF step'] have "shared_after = restore_view (system_common sys)" by simp
    with \<open>system_common sys' = _\<close> show ?thesis
      by (auto simp: restore_inject_def restore_view_def store_extends_refl)
  next
    assume "system_restart sys sys'"
    then show ?thesis by (simp add: store_extends_refl)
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
    and "removed \<inter> generation_blobs repository_store index shard uuid = {}"
  shows "shard_generation_blob_ok (delete_blobs_effect removed repository_store) index shard uuid"
    and "generation_blobs (delete_blobs_effect removed repository_store) index shard uuid
         = generation_blobs repository_store index shard uuid"
proof -
  from assms(1) obtain entries where
    content: "repository_store (Shard_generation_blob index shard uuid) = Some (Shard_generation_content entries)"
    and present: "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs repository_store"
    by (auto simp: shard_generation_blob_ok_def)
  from assms(2) have other: "Shard_generation_blob index shard uuid \<notin> removed"
    by (auto simp: generation_blobs_def)
  have children: "stored_data_blobs index shard (listed_files entries)
        \<subseteq> generation_blobs repository_store index shard uuid"
    using content by (auto simp: generation_blobs_def blob_children_def)
  show "shard_generation_blob_ok (delete_blobs_effect removed repository_store) index shard uuid"
    using content present children assms(2) other
    by (auto simp: shard_generation_blob_ok_def present_blobs_def delete_blobs_effect_def)
  show "generation_blobs (delete_blobs_effect removed repository_store) index shard uuid
        = generation_blobs repository_store index shard uuid"
    using content other by (simp add: generation_blobs_def blob_children_def delete_blobs_effect_def)
qed


text \<open>The closure of a generation that a shard record is about to report is protected.\<close>

lemma report_generation_protected:
  assumes "system_shard sys (index, shard) = Some (Report_result
                                                       snapshot_id
                                                       index
                                                       shard
                                                       uuid
                                                       history)"
  shows "generation_blobs (system_store (system_common sys)) index shard uuid
           \<subseteq> system_protected (removal_shared_of sys)"
proof -
  have "record_relied_blobs (shard_store (shard_view (system_common sys)))
          (Report_result snapshot_id index shard uuid history)
        \<subseteq> shard_protects (system_shard sys) (shard_view (system_common sys))"
    using shard_protects_record[of "system_shard sys" "(index, shard)" _ "shard_view (system_common sys)", OF assms] by simp
  then show ?thesis
    by (auto simp: system_protected_views generation_blobs_def shard_view_def)
qed

lemma delete_generation_protected:
  assumes "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                         run
                                         rewrite_map
                                         new_data)"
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
         \<or> (\<exists>snapshot_id history. system_shard sys (index, shard)
                          = Some (Report_result snapshot_id index shard uuid history))
         \<or> (\<exists>run rewrite_map new_data.
               system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                             run
                                             rewrite_map
                                             new_data)
               \<and> shard_generations new_data index shard = Some (Shard_generation uuid)
               \<and> \<not> root_failing_operation (root_operation (system_root sys)))"
proof (cases "restarted sys sys'")
  case True
  note eff = restarted_effects[OF True]
  from assms(2) eff(4,5) have copy': "restart_copy (system_sip sys) (index, shard) = Shard_generation uuid"
    by (simp add: held_generation_def shard_held_def)
  have "restart_copy (system_sip sys) (index, shard) = repository_shard_generations (system_sip sys) (index, shard)
        \<or> (\<exists>generation. Shard_Snapshot_Status.Shard_success generation \<in> set (chain (index, shard) (entries (system_sip sys)))
                        \<and> restart_copy (system_sip sys) (index, shard) = generation)"
    using latest_generation_cases[of "repository_shard_generations (system_sip sys) (index, shard)"
        "chain (index, shard) (entries (system_sip sys))"]
    by (simp add: restart_copy_def inflight_generation_def)
  then have "shard_held (system_sip sys) (index, shard) (Shard_generation uuid)"
  proof (elim disjE exE conjE)
    assume "restart_copy (system_sip sys) (index, shard) = repository_shard_generations (system_sip sys) (index, shard)"
    with copy' show ?thesis by (simp add: shard_held_def)
  next
    fix generation
    assume "Shard_Snapshot_Status.Shard_success generation \<in> set (chain (index, shard) (entries (system_sip sys)))"
      and "restart_copy (system_sip sys) (index, shard) = generation"
    with copy' have "Shard_Snapshot_Status.Shard_success (Shard_generation uuid)
                     \<in> set (chain (index, shard) (entries (system_sip sys)))" by simp
    from chain_success_member[OF this] show ?thesis by (auto simp: shard_held_def)
  qed
  then show ?thesis by (simp add: held_generation_def)
next
  case False
  then have not_restart: "\<not> restarted sys sys'" by simp
  show ?thesis
  proof (cases "same_except_slot (system_sip sys) (system_sip sys')")
  case True
  with assms(2) show ?thesis by (simp add: held_generation_def shard_held_def same_except_slot_def)
next
  case False
  from system_step_sip_generations[OF assms(1) False not_restart]
  obtain event where
    step: "sip_step (system_sip sys) event (system_sip sys')"
    and report: "\<forall>snapshot_id index shard generation.
        event = Some (Receive_shard_result
                        (Shard_snapshot_result
                             snapshot_id
                             index
                             shard
                             (Shard_snapshot_success generation)))
        \<longrightarrow> (\<exists>uuid history. generation = Shard_generation uuid
                          \<and> system_shard sys (index, shard) = Some (Report_result
                                                                        snapshot_id
                                                                        index
                                                                        shard
                                                                        uuid
                                                                        history)
                          \<and> system_shard sys' = (system_shard sys)((index, shard) := None)
                          \<and> chosen_uuids (system_common sys') = chosen_uuids (system_common sys))"
    and deleted: "\<forall>generation new_shard_generations.
        event = Some (Receive_delete_published generation new_shard_generations)
        \<longrightarrow> (\<exists>run rewrite_map new_data.
               system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                             run
                                             rewrite_map
                                             new_data)
               \<and> new_shard_generations = delete_done_shard_generations new_data
               \<and> \<not> root_failing_operation (root_operation (system_root sys)))"
    by blast
  have "shard_held (system_sip sys') (index, shard) (Shard_generation uuid)"
    using assms(2) by (simp add: held_generation_def)
  from sip_step_held[OF step this] have
    "shard_held (system_sip sys) (index, shard) (Shard_generation uuid)
     \<or> (\<exists>snapshot_id index' shard'. event = Some (Receive_shard_result
          (Shard_snapshot_result
               snapshot_id
               index'
               shard'
               (Shard_snapshot_success (Shard_generation uuid))))
                                    \<and> (index, shard) = (index', shard'))
     \<or> (\<exists>generation news. event = Some (Receive_delete_published generation news)
                          \<and> news (index, shard) = Shard_generation uuid)"
    by blast
  then show ?thesis
  proof (elim disjE exE conjE)
    assume "shard_held (system_sip sys) (index, shard) (Shard_generation uuid)"
    then show ?thesis by (simp add: held_generation_def)
  next
    fix snapshot_id index' shard'
    assume "event = Some (Receive_shard_result
          (Shard_snapshot_result
               snapshot_id
               index'
               shard'
               (Shard_snapshot_success (Shard_generation uuid))))"
      and "(index, shard) = (index', shard')"
    with report show ?thesis by auto
  next
    fix generation news
    assume ev: "event = Some (Receive_delete_published generation news)"
      and held: "news (index, shard) = Shard_generation uuid"
    from deleted ev obtain run rewrite_map new_data where
      "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                     run
                                     rewrite_map
                                     new_data)"
      and "news = delete_done_shard_generations new_data"
      and "\<not> root_failing_operation (root_operation (system_root sys))" by blast
    with held show ?thesis
      by (auto simp: delete_done_shard_generations_def split: option.splits)
  qed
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
  from shard_generation_blob_ok_extends[OF this ok]
  show ?thesis .
next
  assume "\<exists>removed key entry.
      removal_records (system_removal sys) key = Some entry
      \<and> removed \<subseteq> removal_blobs_left entry
      \<and> removed \<inter> system_protected (removal_shared_of sys) = {}
      \<and> system_store (system_common sys') = delete_blobs_effect removed (system_store (system_common sys))"
  then obtain removed key entry where
    entry: "removal_records (system_removal sys) key = Some entry"
    and left: "removed \<subseteq> removal_blobs_left entry"
    and unprotected: "removed \<inter> system_protected (removal_shared_of sys) = {}"
    and store: "system_store (system_common sys') = delete_blobs_effect removed (system_store (system_common sys))"
    by blast
  from safe[OF entry] left unprotected
  have "removed \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}" by blast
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
  from held_step[OF step held'] show "shard_generation_blob_ok
                                          (system_store (system_common sys'))
                                          index
                                          shard
                                          uuid"
  proof (elim disjE exE conjE)
    assume held: "held_generation sys index shard uuid"
    from held_ok held have "shard_generation_blob_ok
                                (system_store (system_common sys))
                                index
                                shard
                                uuid"
      by (simp add: link_held_ok_def)
    moreover from unlisted held have
      "\<And>entry key. removal_records (system_removal sys) key = Some entry
         \<Longrightarrow> removal_blobs_left entry
             \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}"
      by (auto simp: link_held_unlisted_def)
    ultimately show ?thesis by (blast intro: generation_ok_step[OF guarantee step])
  next
    fix snapshot_id history
    assume report: "system_shard sys (index, shard) = Some (Report_result
                                                                snapshot_id
                                                                index
                                                                shard
                                                                uuid
                                                                history)"
    from guarantee have "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from shard_guarantee_sound[OF this report] have
      "shard_position_ok (shard_view (system_common sys)) (Report_result
                                                               snapshot_id
                                                               index
                                                               shard
                                                               uuid
                                                               history)"
      by (simp add: shard_record_sound_def)
    then have "shard_generation_blob_ok (system_store (system_common sys)) index shard uuid"
      by (simp add: shard_view_def)
    with report_generation_protected[OF report] show ?thesis
      by (blast intro: generation_ok_step[OF guarantee step])
  next
    fix run rewrite_map new_data
    assume position: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                    run
                                                    rewrite_map
                                                    new_data)"
      and shard_gen: "shard_generations new_data index shard = Some (Shard_generation uuid)"
      and "\<not> root_failing_operation (root_operation (system_root sys))"
    from guarantee position have "references_present (system_store (system_common sys)) new_data"
      by (auto simp: system_guarantee_def delete_guarantee_def delete_view_def)
    from shard_generation_blob_ok_reachable[OF this[unfolded references_present_def] shard_gen]
      typed
    have "shard_generation_blob_ok (system_store (system_common sys)) index shard uuid"
      by (auto simp: link_store_typed_def store_typed_def)
    with delete_generation_protected[OF position shard_gen]
    show ?thesis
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
      \<and> removed \<subseteq> removal_blobs_left entry
      \<and> removed \<inter> system_protected (removal_shared_of sys) = {}
      \<and> system_store (system_common sys') = delete_blobs_effect removed (system_store (system_common sys))"
  then obtain removed key entry where
    entry: "removal_records (system_removal sys) key = Some entry"
    and left: "removed \<subseteq> removal_blobs_left entry"
    and unprotected: "removed \<inter> system_protected (removal_shared_of sys) = {}"
    and store: "system_store (system_common sys') = delete_blobs_effect removed (system_store (system_common sys))"
    by blast
  from safe[OF entry] left unprotected
  have "removed \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}" by blast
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
                   \<Longrightarrow> added key \<inter> generation_blobs
                                     (system_store (system_common sys'))
                                     index
                                     shard
                                     uuid
                     =
                      {}"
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
    from held_ok held have "shard_generation_blob_ok
                                (system_store (system_common sys))
                                index
                                shard
                                uuid"
      by (simp add: link_held_ok_def)
    moreover from unlisted held have
      "\<forall>entry1 key1. removal_records (system_removal sys) key1 = Some entry1
         \<longrightarrow> removal_blobs_left entry1
               \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}"
      by (simp add: link_held_unlisted_def)
    ultimately show ?thesis by simp
  next
    fix snapshot_id history
    assume report: "system_shard sys (index, shard) = Some (Report_result
                                                                snapshot_id
                                                                index
                                                                shard
                                                                uuid
                                                                history)"
    from guarantee have "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from shard_guarantee_sound[OF this report] have
      "shard_position_ok (shard_view (system_common sys)) (Report_result
                                                               snapshot_id
                                                               index
                                                               shard
                                                               uuid
                                                               history)"
      by (simp add: shard_record_sound_def)
    then show ?thesis using report_generation_protected[OF report] by (simp add: shard_view_def)
  next
    fix run rewrite_map new_data
    assume position: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                    run
                                                    rewrite_map
                                                    new_data)"
      and shard_gen: "shard_generations new_data index shard = Some (Shard_generation uuid)"
      and "\<not> root_failing_operation (root_operation (system_root sys))"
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
      from member have "blob_name \<in> generation_blobs
                                        (system_store (system_common sys))
                                        index
                                        shard
                                        uuid"
        by (simp add: same)
      with safe[OF entry0] unprotected in0 show False by blast
    next
      assume "blob_name \<in> added key"
      with added_ok[OF held'] member show False by blast
    qed
  qed
qed

section \<open>The initial state holds no generation\<close>

lemma held_generation_initial:
  assumes "system_initial sys"
  shows "\<not> held_generation sys index shard uuid"
  using assms
  by (simp add: held_generation_def shard_held_def system_initial_def sip_initial_def
      initial_sip_state_def)

lemma link_held_ok_initial:
  assumes "system_initial sys"
  shows "link_held_ok sys"
  using held_generation_initial[OF assms] by (simp add: link_held_ok_def)

lemma link_held_unlisted_initial:
  assumes "system_initial sys"
  shows "link_held_unlisted sys"
  using held_generation_initial[OF assms] by (auto simp: link_held_unlisted_def)

end
