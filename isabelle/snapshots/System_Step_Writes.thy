theory System_Step_Writes
  imports System_Writers
begin

section \<open>The store, the used UUIDs and the overwrite flag in a system step\<close>

text \<open>
  The store, the used UUIDs and the overwrite flag in a system step: which blobs a step may write and which components the step belongs to (new_blob_written and its consequences).
\<close>

text \<open>
  The facts about the shared part that the obligations are built from, for any step from a state in
  which every guarantee holds.

  \<^item> A blob present before is present with the same content after, or it was removed by the tails,
    and then it was not protected.
  \<^item> A blob that is new after the step was written by a writer that may write it: the shard
    snapshotter in a shard container, the finalizer a metadata blob, the root protocol a root blob,
    the delete a shard generation blob whose UUID it had not used.
  \<^item> The used UUIDs only grow, no step sets the overwrite flag, and a blob named by a UUID has a used
    UUID.
\<close>

definition new_blob_written :: "component set \<Rightarrow> system_shared \<Rightarrow> system_shared \<Rightarrow> blob_name \<Rightarrow> bool"
  where "new_blob_written participants shared shared' blob_name \<longleftrightarrow>
    (Shard_component \<in> participants
     \<and> blob_shard blob_name \<noteq> None
     \<and> (\<forall>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                              \<longrightarrow> uuid \<notin> chosen_uuids shared))
    \<or> (Finalize_component \<in> participants \<and> is_metadata_blob blob_name)
    \<or> (Root_component \<in> participants
       \<and> (\<exists>root_generation. blob_name = Index_generation_blob root_generation))
    \<or> (Delete_component \<in> participants
       \<and> (\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                             \<and> uuid \<notin> chosen_uuids shared
                             \<and> uuid \<in> chosen_uuids shared'))"

lemma uuids_used_after:
  assumes "\<And>blob_name uuid. store blob_name \<noteq> None \<Longrightarrow> blob_uuid blob_name = Some uuid
             \<Longrightarrow> uuid \<in> chosen"
    and "chosen \<subseteq> chosen'"
    and "\<And>blob_name. store blob_name \<noteq> None \<Longrightarrow> store' blob_name \<noteq> None
             \<Longrightarrow> store' blob_name = store blob_name"
    and "\<And>blob_name uuid. store blob_name = None \<Longrightarrow> store' blob_name \<noteq> None
             \<Longrightarrow> blob_uuid blob_name = Some uuid \<Longrightarrow> uuid \<in> chosen'"
  shows "\<And>blob_name uuid. store' blob_name \<noteq> None \<Longrightarrow> blob_uuid blob_name = Some uuid
           \<Longrightarrow> uuid \<in> chosen'"
proof -
  fix blob_name uuid
  assume present: "store' blob_name \<noteq> None" and named: "blob_uuid blob_name = Some uuid"
  show "uuid \<in> chosen'"
  proof (cases "store blob_name = None")
    case True
    from assms(4)[OF True present named] show ?thesis .
  next
    case False
    from assms(3)[OF False present] present have "store blob_name \<noteq> None" by simp
    from assms(1)[OF False named] assms(2) show ?thesis by blast
  qed
qed

lemma system_guarantee_uuids_used:
  assumes "system_guarantee sys"
  shows "\<And>blob_name uuid. system_store (system_common sys) blob_name \<noteq> None
           \<Longrightarrow> blob_uuid blob_name = Some uuid \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys)"
  using assms
  by (auto simp: system_guarantee_def finalizer_guarantee_def finalize_uuid_blobs_used_def
      finalize_view_def)

lemma system_guarantee_no_overwrite: "system_guarantee sys \<Longrightarrow> \<not> overwrote_blob (system_common sys)"
  by (auto simp: system_guarantee_def delete_guarantee_def shard_guarantee_def shard_view_def)

lemma system_step_store:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
  shows "\<forall>blob_name. system_store (system_common sys) blob_name \<noteq> None
           \<longrightarrow> system_store (system_common sys') blob_name = system_store (system_common sys) blob_name
             \<or> (system_store (system_common sys') blob_name = None
                \<and> Removal_component \<in> participants
                \<and> blob_name \<notin> system_protected (removal_shared_of sys))"
    and "\<forall>blob_name. system_store (system_common sys) blob_name = None
           \<longrightarrow> system_store (system_common sys') blob_name \<noteq> None
           \<longrightarrow> new_blob_written participants (system_common sys) (system_common sys') blob_name"
    and "chosen_uuids (system_common sys) \<subseteq> chosen_uuids (system_common sys')"
    and "\<not> overwrote_blob (system_common sys')"
    and "\<And>blob_name uuid. system_store (system_common sys') blob_name \<noteq> None
           \<Longrightarrow> blob_uuid blob_name = Some uuid \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
proof -
  note used_before = system_guarantee_uuids_used[OF assms(1)]
  note no_overwrite = system_guarantee_no_overwrite[OF assms(1)]
  from assms(1) have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    and finalize_g: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
    and delete_g: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    and removal_g: "system_removal.removal_guarantee (system_removal sys) (removal_shared_of sys)"
    by (simp_all add: system_guarantee_def)
  have unchanged: "system_common sys' = system_common sys \<Longrightarrow>
    (\<forall>blob_name. system_store (system_common sys) blob_name \<noteq> None
           \<longrightarrow> system_store (system_common sys') blob_name = system_store (system_common sys) blob_name
             \<or> (system_store (system_common sys') blob_name = None
                \<and> Removal_component \<in> participants
                \<and> blob_name \<notin> system_protected (removal_shared_of sys)))
    \<and> (\<forall>blob_name. system_store (system_common sys) blob_name = None
           \<longrightarrow> system_store (system_common sys') blob_name \<noteq> None
           \<longrightarrow> new_blob_written participants (system_common sys) (system_common sys') blob_name)
    \<and> chosen_uuids (system_common sys) \<subseteq> chosen_uuids (system_common sys')
    \<and> \<not> overwrote_blob (system_common sys')
    \<and> (\<forall>blob_name uuid. system_store (system_common sys') blob_name \<noteq> None
           \<longrightarrow> blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids (system_common sys'))"
    using used_before no_overwrite by simp
  have result: "(\<forall>blob_name. system_store (system_common sys) blob_name \<noteq> None
           \<longrightarrow> system_store (system_common sys') blob_name = system_store (system_common sys) blob_name
             \<or> (system_store (system_common sys') blob_name = None
                \<and> Removal_component \<in> participants
                \<and> blob_name \<notin> system_protected (removal_shared_of sys)))
                \<and> (\<forall>blob_name. system_store (system_common sys) blob_name = None
                       \<longrightarrow> system_store (system_common sys') blob_name \<noteq> None
                       \<longrightarrow> new_blob_written
                             participants
                             (system_common sys)
                             (system_common sys')
                             blob_name)
                \<and> chosen_uuids (system_common sys) \<subseteq> chosen_uuids (system_common sys')
                \<and> \<not> overwrote_blob (system_common sys')
                \<and> (\<forall>blob_name uuid. system_store (system_common sys') blob_name \<noteq> None
                       \<longrightarrow> blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids (system_common sys'))"
    using system_step_writer[OF assms(2)]
  proof (elim disjE)
    assume "system_common sys' = system_common sys"
    then show ?thesis by (rule unchanged)
  next
    assume "snapshot_status_published sys sys'"
    then obtain statuses where common: "system_common sys' = (system_common sys)\<lparr>system_snapshot_statuses := statuses\<rparr>"
      by (auto simp: snapshot_status_published_def)
    have "system_store (system_common sys') = system_store (system_common sys)"
      "chosen_uuids (system_common sys') = chosen_uuids (system_common sys)"
      "overwrote_blob (system_common sys') = overwrote_blob (system_common sys)"
      using common by simp_all
    with used_before no_overwrite show ?thesis by simp
  next
    assume "shard_writes participants sys sys'"
    then obtain event shared_after results where in_participants: "Shard_component \<in> participants"
      and step: "shard_snapshotter_step
                     (system_shard sys)
                     (shard_view (system_common sys))
                     event
                     (system_shard sys')
                     shared_after"
      and common: "system_common sys' = shard_inject shared_after (system_common sys)"
      by (auto simp: shard_writes_def)
    have store': "system_store (system_common sys') = shard_store shared_after"
      and chosen': "chosen_uuids (system_common sys') = chosen_uuids shared_after"
      and over': "overwrote_blob (system_common sys') = overwrote_blob shared_after"
      using common by (simp_all add: shard_inject_def)
    have store: "system_store (system_common sys) = shard_store (shard_view (system_common sys))"
      and chosen: "chosen_uuids (system_common sys) = chosen_uuids (shard_view (system_common sys))"
      by (simp_all add: shard_view_def)
    note after = shard_step_guarantee[OF shard_g step]
    note extends = shard_step_store(1)[OF shard_g step]
    note kind = shard_step_store(2)[OF shard_g step]
    note mono = shard_step_chosen[OF step]
    have kept: "\<And>blob_name. system_store (system_common sys) blob_name \<noteq> None \<Longrightarrow>
        system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
      using extends by (auto simp: store_extends_def store store')
    have new: "\<And>blob_name. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow> blob_shard blob_name \<noteq> None"
      using kind by (auto simp: store store')
    from after have used_after: "shard_blobs_uuids_used shared_after"
      and over_after: "\<not> overwrote_blob shared_after" by (simp_all add: shard_guarantee_def)
    have uuids_new: "\<And>blob_name uuid. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow> blob_uuid blob_name = Some uuid
        \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
      using new used_after by (auto simp: shard_blobs_uuids_used_def store' chosen')
    have fresh: "\<And>blob_name index shard uuid. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow> blob_name = Shard_generation_blob
                                                                             index
                                                                             shard
                                                                             uuid
        \<Longrightarrow> uuid \<notin> chosen_uuids (system_common sys)"
    proof -
      fix blob_name index shard uuid
      assume absent: "system_store (system_common sys) blob_name = None"
        and present: "system_store (system_common sys') blob_name \<noteq> None"
        and named: "blob_name = Shard_generation_blob index shard uuid"
      from absent present named have "shard_store shared_after (Shard_generation_blob
                                                                    index
                                                                    shard
                                                                    uuid)
          \<noteq> shard_store (shard_view (system_common sys)) (Shard_generation_blob index shard uuid)"
        by (simp add: store store')
      from shard_step_generation_blob[OF step this] chosen
      show "uuid \<notin> chosen_uuids (system_common sys)" by simp
    qed
    from uuids_used_after[OF used_before _ kept uuids_new] mono chosen chosen'
    show ?thesis
      using kept new in_participants over_after over' fresh
      by (auto simp: new_blob_written_def)
  next
    assume "root_writes participants sys sys'"
    then obtain event shared_after where in_participants: "Root_component \<in> participants"
      and step: "root_protocol_step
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
      and common: "system_common sys' = root_inject shared_after (system_common sys)"
      by (auto simp: root_writes_def)
    have store': "system_store (system_common sys') = root_store shared_after"
      and chosen': "chosen_uuids (system_common sys') = chosen_uuids (system_common sys)"
      and over': "overwrote_blob (system_common sys') = overwrote_blob (system_common sys)"
      using common by (simp_all add: root_inject_def)
    have store: "system_store (system_common sys) = root_store (root_view (system_common sys))"
      by (simp add: root_view_def)
    from root_step_store_all[OF step] store store'
    have shape: "system_store (system_common sys') = system_store (system_common sys)
                 \<or> (\<exists>root_generation content.
                       system_store (system_common sys) (Index_generation_blob root_generation) = None
                       \<and> system_store (system_common sys')
                           = (system_store (system_common sys))(Index_generation_blob root_generation \<mapsto> content))"
      by simp
    have kept: "\<And>blob_name. system_store (system_common sys) blob_name \<noteq> None \<Longrightarrow>
        system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
      using shape by auto
    have new: "\<And>blob_name. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow>
        \<exists>root_generation. blob_name = Index_generation_blob root_generation"
      using shape by (auto split: if_splits)
    have "\<And>blob_name uuid. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow> blob_uuid blob_name = Some uuid
        \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
    proof -
      fix blob_name uuid
      assume absent: "system_store (system_common sys) blob_name = None"
        and present: "system_store (system_common sys') blob_name \<noteq> None"
        and named: "blob_uuid blob_name = Some uuid"
      from new[OF absent present] named show "uuid \<in> chosen_uuids (system_common sys')" by auto
    qed
    from uuids_used_after[OF used_before _ kept this] chosen' over' no_overwrite
    show ?thesis
      using kept new in_participants by (auto simp: new_blob_written_def)
  next
    assume "finalize_writes participants sys sys'"
    then obtain event shared_after where in_participants: "Finalize_component \<in> participants"
      and step: "finalizer_fault_step
                     (system_finalize sys)
                     (finalize_view (system_common sys))
                     event
                     (system_finalize sys')
                     shared_after"
      and common: "system_common sys' = finalize_inject shared_after (system_common sys)"
      by (auto simp: finalize_writes_def)
    have store': "system_store (system_common sys') = finalize_store shared_after"
      and chosen': "chosen_uuids (system_common sys') = chosen_uuids shared_after"
      and over': "overwrote_blob (system_common sys') = overwrote_blob shared_after"
      using common by (simp_all add: finalize_inject_def)
    have store: "system_store (system_common sys) = finalize_store (finalize_view (system_common sys))"
      and chosen: "chosen_uuids (system_common sys) = chosen_uuids (finalize_view (system_common sys))"
      by (simp_all add: finalize_view_def)
    note after = finalizer_fault_step_guarantee[OF finalize_g step]
    note extends = finalizer_fault_step_store(1)[OF finalize_g step]
    note kind = finalizer_fault_step_store(2)[OF finalize_g step]
    note mono = finalizer_fault_step_chosen[OF step]
    have kept: "\<And>blob_name. system_store (system_common sys) blob_name \<noteq> None \<Longrightarrow>
        system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
      using extends by (auto simp: store_extends_def store')
    have new: "\<And>blob_name. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow> is_metadata_blob blob_name"
    proof -
      fix blob_name
      assume absent: "system_store (system_common sys) blob_name = None"
        and present: "system_store (system_common sys') blob_name \<noteq> None"
      from absent present have "finalize_store shared_after blob_name
          \<noteq> finalize_store (finalize_view (system_common sys)) blob_name"
        by (simp add: store')
      then show "is_metadata_blob blob_name" by (rule kind)
    qed
    from after have used_after: "finalize_uuid_blobs_used shared_after"
      and over_after: "\<not> overwrote_blob shared_after" by (simp_all add: finalizer_guarantee_def)
    have "\<And>blob_name uuid. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow> blob_uuid blob_name = Some uuid
        \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
      using used_after by (auto simp: finalize_uuid_blobs_used_def store' chosen')
    from uuids_used_after[OF used_before _ kept this] mono chosen chosen'
    show ?thesis
      using kept new in_participants over_after over'
      by (auto simp: new_blob_written_def)
  next
    assume "delete_writes participants sys sys'"
    then obtain event shared_after where in_participants: "Delete_component \<in> participants"
      and step: "delete_fault_step
                     (system_delete sys)
                     (delete_view (system_common sys))
                     event
                     (system_delete sys')
                     shared_after"
      and common: "system_common sys' = delete_inject shared_after (system_common sys)"
      by (auto simp: delete_writes_def)
    have store': "system_store (system_common sys') = delete_store shared_after"
      and chosen': "chosen_uuids (system_common sys') = chosen_uuids shared_after"
      and over': "overwrote_blob (system_common sys') = overwrote_blob shared_after"
      using common by (simp_all add: delete_inject_def)
    have store: "system_store (system_common sys) = delete_store (delete_view (system_common sys))"
      and chosen: "chosen_uuids (system_common sys) = chosen_uuids (delete_view (system_common sys))"
      by (simp_all add: delete_view_def)
    note after = delete_fault_step_guarantee[OF delete_g step]
    note extends = delete_fault_step_store(1)[OF delete_g step]
    note mono = delete_fault_step_chosen[OF delete_g step]
    note fresh = delete_fault_step_fresh[OF delete_g step]
    have kept: "\<And>blob_name. system_store (system_common sys) blob_name \<noteq> None \<Longrightarrow>
        system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
      using extends by (auto simp: store_extends_def store')
    have new: "\<And>blob_name. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow>
        \<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                           \<and> uuid \<notin> chosen_uuids (system_common sys)
                           \<and> uuid \<in> chosen_uuids (system_common sys')"
    proof -
      fix blob_name
      assume absent: "system_store (system_common sys) blob_name = None"
        and present: "system_store (system_common sys') blob_name \<noteq> None"
      from fresh show "\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                                          \<and> uuid \<notin> chosen_uuids (system_common sys)
                                          \<and> uuid \<in> chosen_uuids (system_common sys')"
        using absent present store' chosen chosen' by (auto split: if_splits)
    qed
    from after have used_after: "delete_uuid_blobs_used shared_after"
      and over_after: "\<not> overwrote_blob shared_after" by (simp_all add: delete_guarantee_def)
    have "\<And>blob_name uuid. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow> blob_uuid blob_name = Some uuid
        \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
      using used_after by (auto simp: delete_uuid_blobs_used_def store' chosen')
    from uuids_used_after[OF used_before _ kept this] mono chosen chosen'
    show ?thesis
      using kept new in_participants over_after over'
      by (auto simp: new_blob_written_def)
  next
    assume "removal_writes participants sys sys'"
    then obtain event shared_after where in_participants: "Removal_component \<in> participants"
      and step: "system_removal.removal_step
                     (system_removal sys)
                     (removal_shared_of sys)
                     event
                     (system_removal sys')
                     shared_after"
      and common: "system_common sys' = removal_inject shared_after (system_common sys)"
      by (auto simp: removal_writes_def)
    have store': "system_store (system_common sys') = removal_store shared_after"
      and chosen': "chosen_uuids (system_common sys') = chosen_uuids (system_common sys)"
      and over': "overwrote_blob (system_common sys') = overwrote_blob (system_common sys)"
      using common by (simp_all add: removal_inject_def)
    have store: "system_store (system_common sys) = removal_store (removal_shared_of sys)"
      by (simp add: removal_shared_of_def)
    from removal_step_store[OF removal_g step] store store'
    have shape: "system_store (system_common sys') = system_store (system_common sys)
                 \<or> (\<exists>removed. system_store (system_common sys') = delete_blobs_effect removed (system_store (system_common sys))
                              \<and> removed \<inter> system_protected (removal_shared_of sys) = {})"
      by simp
    have "\<And>blob_name. system_store (system_common sys) blob_name \<noteq> None \<Longrightarrow>
        system_store (system_common sys') blob_name = system_store (system_common sys) blob_name
        \<or> (system_store (system_common sys') blob_name = None
           \<and> blob_name \<notin> system_protected (removal_shared_of sys))"
      using shape by (auto simp: delete_blobs_effect_def split: if_splits)
    moreover have "\<And>blob_name. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name = None"
      using shape by (auto simp: delete_blobs_effect_def split: if_splits)
    moreover have "\<And>blob_name uuid. system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow>
        blob_uuid blob_name = Some uuid \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
    proof -
      fix blob_name uuid
      assume present: "system_store (system_common sys') blob_name \<noteq> None"
        and named: "blob_uuid blob_name = Some uuid"
      from present shape have "system_store (system_common sys) blob_name \<noteq> None"
        by (auto simp: delete_blobs_effect_def split: if_splits)
      from used_before[OF this named] chosen' show "uuid \<in> chosen_uuids (system_common sys')"
        by simp
    qed
    ultimately show ?thesis using chosen' over' no_overwrite in_participants by auto
  next
    assume "restore_writes participants sys sys'"
    then obtain event shared_after where step: "restore_step
                                                    (system_restore sys)
                                                    (restore_view (system_common sys))
                                                    event
                                                    (system_restore sys')
                                                    shared_after"
      and common: "system_common sys' = restore_inject shared_after (system_common sys)"
      by (auto simp: restore_writes_def)
    from restore_step_shared[OF step] common
    have "system_common sys' = system_common sys"
      by (simp add: restore_inject_def restore_view_def)
    then show ?thesis by (rule unchanged)
  next
    assume "system_restart sys sys'"
    then have common: "system_common sys' = (system_common sys)\<lparr>system_snapshot_statuses := {}\<rparr>"
      by simp
    have "system_store (system_common sys') = system_store (system_common sys)"
      "chosen_uuids (system_common sys') = chosen_uuids (system_common sys)"
      "overwrote_blob (system_common sys') = overwrote_blob (system_common sys)"
      using common by simp_all
    with used_before no_overwrite show ?thesis by simp
  qed
  show "\<forall>blob_name. system_store (system_common sys) blob_name \<noteq> None
           \<longrightarrow> system_store (system_common sys') blob_name = system_store (system_common sys) blob_name
             \<or> (system_store (system_common sys') blob_name = None
                \<and> Removal_component \<in> participants
                \<and> blob_name \<notin> system_protected (removal_shared_of sys))"
    by (rule result[THEN conjunct1])
  show "\<forall>blob_name. system_store (system_common sys) blob_name = None
           \<longrightarrow> system_store (system_common sys') blob_name \<noteq> None
           \<longrightarrow> new_blob_written participants (system_common sys) (system_common sys') blob_name"
    by (rule result[THEN conjunct2, THEN conjunct1])
  show "chosen_uuids (system_common sys) \<subseteq> chosen_uuids (system_common sys')"
    by (rule result[THEN conjunct2, THEN conjunct2, THEN conjunct1])
  show "\<not> overwrote_blob (system_common sys')"
    by (rule result[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1])
  fix blob_name uuid
  assume "system_store (system_common sys') blob_name \<noteq> None" "blob_uuid blob_name = Some uuid"
  then show "uuid \<in> chosen_uuids (system_common sys')"
    using result[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
qed

end
