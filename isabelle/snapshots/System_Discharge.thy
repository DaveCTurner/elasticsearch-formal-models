theory System_Discharge
  imports System_Step_Writes
begin

section \<open>Discharging the obligations that follow from what the writers do to the store\<close>

text \<open>
  An obligation is a statement about a step of the others (@{const others_step}). Most of them say
  that the step keeps something of the store: a blob the component relies on stays, a blob does not
  change, a kind of blob is not created, the used UUIDs grow. They follow from
  @{text system_step_store}, which says what any step does to each blob, and from the removal
  guarantee DC-G2, which says that the tails remove only blobs outside the protected set. The
  obligations here are stated as theorems, and the locale of @{text System_Obligations} keeps only
  the ones that need more (the facts about the statuses and the lists of the removal tails).
\<close>

lemma others_stepE:
  assumes "others_step component sys sys'"
    and "\<And>participants. system_guarantee sys \<Longrightarrow> component \<notin> participants \<Longrightarrow>
           system_step participants sys sys' \<Longrightarrow> thesis"
  shows thesis
  using assms by (auto simp: others_step_def)

subsection \<open>The store of a view\<close>

lemma shard_store_view [simp]: "shard_store (shard_view shared) = system_store shared"
  by (simp add: shard_view_def)

lemma root_store_view [simp]: "root_store (root_view shared) = system_store shared"
  by (simp add: root_view_def)

lemma restore_store_view [simp]: "restore_store (restore_view shared) = system_store shared"
  by (simp add: restore_view_def)

subsection \<open>The kinds of blob\<close>

lemma metadata_blob_not_shard: "is_metadata_blob blob_name \<Longrightarrow> blob_shard blob_name = None"
  by (cases blob_name) simp_all

lemma system_footprint_blob_stays:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
    and "blob_name \<in> system_protected (removal_shared_of sys)"
    and "system_store (system_common sys) blob_name \<noteq> None"
  shows "system_store (system_common sys') blob_name \<noteq> None"
  using system_step_store(1)[OF assms(1,2)] assms(3,4) by fastforce

subsection \<open>The used UUIDs, no overwrite, and the write-once discipline\<close>

lemma obligation_shard_fresh:
  assumes "others_step Shard_component sys sys'"
  shows "rely_shard_fresh (shard_view (system_common sys)) (shard_view (system_common sys'))"
  using assms
  by (elim others_stepE)
     (auto simp: rely_shard_fresh_def shard_view_def dest: system_step_store(3,4))

lemma obligation_finalize_fresh:
  assumes "others_step Finalize_component sys sys'"
  shows "rely_finalize_fresh (finalize_view (system_common sys)) (finalize_view (system_common sys'))"
  using assms
proof (elim others_stepE)
  fix participants
  assume "system_guarantee sys" "system_step participants sys sys'"
  from system_step_store(3,4,5)[OF this]
  show ?thesis by (auto simp: rely_finalize_fresh_def finalize_view_def)
qed

lemma obligation_delete_fresh:
  assumes "others_step Delete_component sys sys'"
  shows "rely_delete_fresh (delete_view (system_common sys)) (delete_view (system_common sys'))"
  using assms
proof (elim others_stepE)
  fix participants
  assume "system_guarantee sys" "system_step participants sys sys'"
  from system_step_store(3,4,5)[OF this]
  show ?thesis by (auto simp: rely_delete_fresh_def delete_view_def)
qed

lemma obligation_root_blobs_write_once:
  assumes "others_step Root_component sys sys'"
  shows "rely_root_blobs_write_once (root_view (system_common sys)) (root_view (system_common sys'))"
  using assms
proof (elim others_stepE)
  fix participants
  assume "system_guarantee sys" "system_step participants sys sys'"
  from system_step_store(1)[OF this]
  show ?thesis by (auto simp: rely_root_blobs_write_once_def root_view_def)
qed

lemma obligation_finalize_blobs_write_once:
  assumes "others_step Finalize_component sys sys'"
  shows "rely_finalize_blobs_write_once (finalize_view (system_common sys))
           (finalize_view (system_common sys'))"
  using assms
proof (elim others_stepE)
  fix participants
  assume "system_guarantee sys" "system_step participants sys sys'"
  from system_step_store(1)[OF this]
  show ?thesis by (auto simp: rely_finalize_blobs_write_once_def finalize_view_def)
qed

lemma obligation_delete_blobs_write_once:
  assumes "others_step Delete_component sys sys'"
  shows "rely_delete_blobs_write_once (delete_view (system_common sys)) (delete_view (system_common sys'))"
  using assms
proof (elim others_stepE)
  fix participants
  assume "system_guarantee sys" "system_step participants sys sys'"
  from system_step_store(1)[OF this]
  show ?thesis by (auto simp: rely_delete_blobs_write_once_def delete_view_def)
qed

subsection \<open>The register and the kinds of blob the others write\<close>

lemma obligation_root_register_unchanged:
  assumes "others_step Root_component sys sys'"
  shows "rely_root_register_unchanged (root_view (system_common sys)) (root_view (system_common sys'))"
  using assms
  by (elim others_stepE)
     (auto simp: rely_root_register_unchanged_def root_view_def
      dest: system_step_frame_metadata)

lemma obligation_root_roots_unwritten:
  assumes "others_step Root_component sys sys'"
  shows "rely_root_roots_unwritten (root_view (system_common sys)) (root_view (system_common sys'))"
  using assms
proof (elim others_stepE)
  fix participants
  assume guarantee: "system_guarantee sys" and not_root: "Root_component \<notin> participants"
    and step: "system_step participants sys sys'"
  show ?thesis
    unfolding rely_root_roots_unwritten_def
  proof (intro allI impI)
    fix root_generation
    assume absent: "root_store (root_view (system_common sys)) (Index_generation_blob root_generation) = None"
    show "root_store (root_view (system_common sys')) (Index_generation_blob root_generation) = None"
    proof (rule ccontr)
      assume "root_store (root_view (system_common sys')) (Index_generation_blob root_generation) \<noteq> None"
      then have present: "system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None"
        by (simp add: root_view_def)
      from absent have absent': "system_store (system_common sys) (Index_generation_blob root_generation) = None"
        by (simp add: root_view_def)
      from system_step_store(2)[OF guarantee step, THEN spec, THEN mp, THEN mp, OF absent' present]
      show False using not_root by (auto simp: new_blob_written_def)
    qed
  qed
qed

lemma obligation_finalize_metadata_unwritten:
  assumes "others_step Finalize_component sys sys'"
  shows "rely_finalize_metadata_unwritten (finalize_view (system_common sys))
           (finalize_view (system_common sys'))"
  using assms
proof (elim others_stepE)
  fix participants
  assume guarantee: "system_guarantee sys" and not_finalize: "Finalize_component \<notin> participants"
    and step: "system_step participants sys sys'"
  show ?thesis
    unfolding rely_finalize_metadata_unwritten_def
  proof (intro allI impI)
    fix blob_name
    assume "is_metadata_blob blob_name
            \<and> finalize_store (finalize_view (system_common sys)) blob_name = None"
    then have metadata: "is_metadata_blob blob_name"
      and absent: "system_store (system_common sys) blob_name = None"
      by (simp_all add: finalize_view_def)
    show "finalize_store (finalize_view (system_common sys')) blob_name = None"
    proof (rule ccontr)
      assume "finalize_store (finalize_view (system_common sys')) blob_name \<noteq> None"
      then have "system_store (system_common sys') blob_name \<noteq> None" by (simp add: finalize_view_def)
      from system_step_store(2)[OF guarantee step, THEN spec, THEN mp, THEN mp, OF absent this]
      show False using not_finalize metadata
        by (auto simp: new_blob_written_def metadata_blob_not_shard)
    qed
  qed
qed

text \<open>
  The delete is the one other component that creates a blob in a shard container. Its blob has a
  UUID that it had not used, and the blobs that a record of the shard snapshotter reads have used
  UUIDs, so the new blob is none of those the records read.
\<close>

lemma obligation_shard_confined:
  assumes "others_step Shard_component sys sys'"
  shows "rely_shard_confined
             (system_shard sys)
             (shard_view (system_common sys))
             (shard_view (system_common sys'))"
  using assms
proof (elim others_stepE)
  fix participants
  assume guarantee: "system_guarantee sys" and not_shard: "Shard_component \<notin> participants"
    and step: "system_step participants sys sys'"
  from guarantee have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    by (simp add: system_guarantee_def)
  show ?thesis
    unfolding rely_shard_confined_def
  proof (intro allI impI)
    fix blob_name
    assume shard: "blob_shard blob_name \<noteq> None"
    show "shard_store (shard_view (system_common sys')) blob_name
          = shard_store (shard_view (system_common sys)) blob_name
          \<or> shard_store (shard_view (system_common sys')) blob_name = None
          \<or> (shard_store (shard_view (system_common sys)) blob_name = None
             \<and> (\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                                   \<and> uuid \<in> chosen_uuids (shard_view (system_common sys')))
             \<and> (\<forall>key operation. system_shard sys key = Some operation
                   \<longrightarrow> blob_name \<notin> record_read_blobs operation))"
    proof (cases "system_store (system_common sys) blob_name = None")
      case False
      with system_step_store(1)[OF guarantee step]
      show ?thesis by (auto simp: shard_view_def)
    next
      case absent: True
      show ?thesis
      proof (cases "system_store (system_common sys') blob_name = None")
        case True
        then show ?thesis by (simp add: shard_view_def)
      next
        case False
        from system_step_store(2)[OF guarantee step] absent False
        have "new_blob_written participants (system_common sys) (system_common sys') blob_name" by blast
        with not_shard shard obtain index shard_id uuid where
          name: "blob_name = Shard_generation_blob index shard_id uuid"
          and fresh: "uuid \<notin> chosen_uuids (system_common sys)"
          and used: "uuid \<in> chosen_uuids (system_common sys')"
          by (auto simp: new_blob_written_def metadata_blob_not_shard)
        have "\<forall>key operation. system_shard sys key = Some operation \<longrightarrow> blob_name \<notin> record_read_blobs operation"
        proof (intro allI impI notI)
          fix key operation
          assume "system_shard sys key = Some operation" "blob_name \<in> record_read_blobs operation"
          from record_read_uuid_used[OF shard_g this(1) this(2)] name fresh
          show False by (simp add: shard_view_def)
        qed
        with absent False name used show ?thesis by (auto simp: shard_view_def)
      qed
    qed
  qed
qed

subsection \<open>What a component relies on stays\<close>

text \<open>
  Each component's footprint is a part of the protected set. No step of the others removes a blob
  of the footprint that is present: a writer only adds blobs, and the removal tails skip the
  protected set (DC-G2). The rely conjuncts that keep the blobs a component relies on are exactly
  that, by the footprint lemmas of the components.
\<close>

lemma footprint_stays:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
    and "footprint \<subseteq> system_protected (removal_shared_of sys)"
  shows "\<forall>blob_name \<in> footprint. system_store (system_common sys) blob_name \<noteq> None
           \<longrightarrow> system_store (system_common sys') blob_name \<noteq> None"
  using system_footprint_blob_stays[OF assms(1,2)] assms(3) by blast

text \<open>
  A complete blob of a protected footprint stays complete: no step changes the content of a stored
  blob, and a protected blob is not removed.
\<close>

lemma footprint_present_stays:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
    and "footprint \<subseteq> system_protected (removal_shared_of sys)"
  shows "\<forall>blob_name \<in> footprint. blob_name \<in> present_blobs (system_store (system_common sys))
           \<longrightarrow> blob_name \<in> present_blobs (system_store (system_common sys'))"
proof (intro ballI impI)
  fix blob_name
  assume member: "blob_name \<in> footprint" and present: "blob_name \<in> present_blobs (system_store (system_common sys))"
  then have stored: "system_store (system_common sys) blob_name \<noteq> None"
    by (simp add: present_blobs_def)
  from assms(3) member have protected: "blob_name \<in> system_protected (removal_shared_of sys)" by blast
  from system_step_store(1)[OF assms(1,2), rule_format, OF stored] protected
  have "system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
    by blast
  with present show "blob_name \<in> present_blobs (system_store (system_common sys'))"
    by (simp add: present_blobs_def)
qed

lemma obligation_shard_history_stays:
  assumes "others_step Shard_component sys sys'"
  shows "rely_shard_history_stays
             (system_shard sys)
             (shard_view (system_common sys))
             (shard_view (system_common sys'))"
  using assms
proof (elim others_stepE)
  fix participants
  assume "system_guarantee sys" "system_step participants sys sys'"
  moreover have "shard_protects (system_shard sys) (shard_view (system_common sys))
                   \<subseteq> system_protected (removal_shared_of sys)"
    by (auto simp: system_protected_views)
  ultimately show ?thesis
    using footprint_stays by (simp add: rely_shard_history_stays_iff_protects)
qed

lemma root_environment_stays:
  assumes "others_step Root_component sys sys'"
  shows "rely_root_roots_stay (root_view (system_common sys)) (root_view (system_common sys'))
         \<and> rely_root_safe_data_stays (root_view (system_common sys)) (root_view (system_common sys'))
         \<and> rely_root_references_stay
               (system_root sys)
               (root_view (system_common sys))
               (root_view (system_common sys'))
         \<and> rely_root_unresolved_stay (root_view (system_common sys)) (root_view (system_common sys'))
         \<and> rely_root_inflight_stay
               (system_root sys)
               (root_view (system_common sys))
               (root_view (system_common sys'))"
  using assms
proof (elim others_stepE)
  fix participants
  assume "system_guarantee sys" "system_step participants sys sys'"
  moreover have "root_protects (system_root sys) (root_view (system_common sys))
                   \<subseteq> system_protected (removal_shared_of sys)"
    by (auto simp: system_protected_views)
  ultimately show ?thesis
    using footprint_stays by (simp add: root_rely_stays_iff_protects)
qed

lemma obligation_root_roots_stay:
  "others_step Root_component sys sys' \<Longrightarrow>
    rely_root_roots_stay (root_view (system_common sys)) (root_view (system_common sys'))"
  using root_environment_stays by blast

lemma obligation_root_safe_data_stays:
  "others_step Root_component sys sys' \<Longrightarrow>
    rely_root_safe_data_stays (root_view (system_common sys)) (root_view (system_common sys'))"
  using root_environment_stays by blast

lemma obligation_root_references_stay:
  "others_step Root_component sys sys' \<Longrightarrow>
    rely_root_references_stay
        (system_root sys)
        (root_view (system_common sys))
        (root_view (system_common sys'))"
  using root_environment_stays by blast

lemma obligation_root_unresolved_stay:
  "others_step Root_component sys sys' \<Longrightarrow>
    rely_root_unresolved_stay (root_view (system_common sys)) (root_view (system_common sys'))"
  using root_environment_stays by blast

lemma obligation_root_inflight_stay:
  "others_step Root_component sys sys' \<Longrightarrow>
    rely_root_inflight_stay
        (system_root sys)
        (root_view (system_common sys))
        (root_view (system_common sys'))"
  using root_environment_stays by blast

lemma finalize_environment_stays:
  assumes "others_step Finalize_component sys sys'"
  shows "rely_finalize_shard_results_stay
             (system_finalize sys)
             (finalize_view (system_common sys))
             (finalize_view (system_common sys'))
         \<and> rely_finalize_expected_stays
               (system_finalize sys)
               (finalize_view (system_common sys))
               (finalize_view (system_common sys'))
         \<and> rely_finalize_references_stay
               (system_finalize sys)
               (finalize_view (system_common sys))
               (finalize_view (system_common sys'))"
  using assms
proof (elim others_stepE)
  fix participants
  assume "system_guarantee sys" "system_step participants sys sys'"
  moreover have "finalize_protects (system_finalize sys) (finalize_view (system_common sys))
                   \<subseteq> system_protected (removal_shared_of sys)"
    by (auto simp: system_protected_views)
  ultimately show ?thesis
    using footprint_stays by (simp add: finalizer_rely_stays_iff_protects)
qed

lemma obligation_finalize_shard_results_stay:
  "others_step Finalize_component sys sys' \<Longrightarrow>
    rely_finalize_shard_results_stay
        (system_finalize sys)
        (finalize_view (system_common sys))
        (finalize_view (system_common sys'))"
  using finalize_environment_stays by blast

lemma obligation_finalize_expected_stays:
  "others_step Finalize_component sys sys' \<Longrightarrow>
    rely_finalize_expected_stays
        (system_finalize sys)
        (finalize_view (system_common sys))
        (finalize_view (system_common sys'))"
  using finalize_environment_stays by blast

lemma obligation_finalize_references_stay:
  "others_step Finalize_component sys sys' \<Longrightarrow>
    rely_finalize_references_stay
        (system_finalize sys)
        (finalize_view (system_common sys))
        (finalize_view (system_common sys'))"
  using finalize_environment_stays by blast

lemma delete_environment_stays:
  assumes "others_step Delete_component sys sys'"
  shows "rely_delete_expected_stays
             (system_delete sys)
             (delete_view (system_common sys))
             (delete_view (system_common sys'))
         \<and> rely_delete_references_stay
               (system_delete sys)
               (delete_view (system_common sys))
               (delete_view (system_common sys'))"
  using assms
proof (elim others_stepE)
  fix participants
  assume "system_guarantee sys" "system_step participants sys sys'"
  moreover have "delete_protects (system_delete sys) (delete_view (system_common sys))
                   \<subseteq> system_protected (removal_shared_of sys)"
    by (auto simp: system_protected_views)
  ultimately show ?thesis
    using footprint_stays by (simp add: delete_rely_stays_iff_protects)
qed

lemma obligation_delete_expected_stays:
  "others_step Delete_component sys sys' \<Longrightarrow>
    rely_delete_expected_stays
        (system_delete sys)
        (delete_view (system_common sys))
        (delete_view (system_common sys'))"
  using delete_environment_stays by blast

lemma obligation_delete_references_stay:
  "others_step Delete_component sys sys' \<Longrightarrow>
    rely_delete_references_stay
        (system_delete sys)
        (delete_view (system_common sys))
        (delete_view (system_common sys'))"
  using delete_environment_stays by blast

subsection \<open>Restore\<close>

text \<open>
  The footprint of a restore is present (its guarantee), and stays present for the same reason as
  the others. The shard-level blobs in it also keep their content: they were present, and no step
  changes a present blob but by removing it.
\<close>

lemma obligation_restore_protected_present:
  assumes "others_step Restore_component sys sys'"
  shows "rely_restore_protected_present
             (system_restore sys)
             (restore_view (system_common sys))
             (restore_view (system_common sys'))"
  using assms
proof (elim others_stepE)
  fix participants
  assume guarantee: "system_guarantee sys" and step: "system_step participants sys sys'"
  from guarantee have present: "restore_protects_present (system_restore sys)
                                  (restore_view (system_common sys))"
    by (simp add: system_guarantee_def restore_guarantee_def)
  have "restore_protects (system_restore sys) (restore_view (system_common sys))
          \<subseteq> system_protected (removal_shared_of sys)"
    by (auto simp: system_protected_views)
  from footprint_present_stays[OF guarantee step this] present
  show ?thesis
    by (auto simp: rely_restore_protected_present_def restore_protects_present_def)
qed

lemma obligation_restore_shard_snapshots_unchanged:
  assumes "others_step Restore_component sys sys'"
  shows "rely_restore_shard_snapshots_unchanged
             (system_restore sys)
             (restore_view (system_common sys))
             (restore_view (system_common sys'))"
  using assms
proof (elim others_stepE)
  fix participants
  assume guarantee: "system_guarantee sys" and step: "system_step participants sys sys'"
  from guarantee have present: "restore_protects_present (system_restore sys)
                                  (restore_view (system_common sys))"
    by (simp add: system_guarantee_def restore_guarantee_def)
  show ?thesis
    unfolding rely_restore_shard_snapshots_unchanged_def
  proof (intro ballI impI)
    fix blob_name
    assume member: "blob_name \<in> restore_protects (system_restore sys) (restore_view (system_common sys))"
    from member present have stored: "system_store (system_common sys) blob_name \<noteq> None"
      by (auto simp: restore_protects_present_def present_blobs_def restore_view_def)
    from member have "blob_name \<in> system_protected (removal_shared_of sys)"
      by (simp add: system_protected_views)
    with system_step_store(1)[OF guarantee step] stored
    show "restore_store (restore_view (system_common sys')) blob_name
          = restore_store (restore_view (system_common sys)) blob_name"
      by (auto simp: restore_view_def)
  qed
qed

subsection \<open>The statuses\<close>

text \<open>
  Only the shard snapshotter, the master's publication and the full-cluster restart change the statuses,
  so a step in which the shard snapshotter does not move leaves them as they are, adds the one the
  master publishes or, in a restart, drops them all.
\<close>

lemma system_step_snapshot_statuses:
  assumes "system_step participants sys sys'" and "Shard_component \<notin> participants"
  shows "system_snapshot_statuses (system_common sys') = system_snapshot_statuses (system_common sys)
         \<or> snapshot_status_published sys sys'
         \<or> system_restart sys sys'"
  using system_step_writer[OF assms(1)] assms(2)
  by (elim disjE)
     (auto simp: shard_writes_def root_writes_def finalize_writes_def delete_writes_def
      removal_writes_def restore_writes_def root_inject_def finalize_inject_def delete_inject_def
      removal_inject_def restore_inject_def)

lemma snapshot_status_published_adds:
  assumes "snapshot_status_published sys sys'"
  shows "system_snapshot_statuses (system_common sys) \<subseteq> system_snapshot_statuses (system_common sys')"
    and "system_store (system_common sys') = system_store (system_common sys)"
  using assms by (auto simp: snapshot_status_published_def publish_statuses_def split: option.splits)

text \<open>
  A status names a shard generation blob that the data node will read, with the data blobs below
  it. They are in the protected set, so no step of the others removes them, and none replaces them.
\<close>

lemma snapshot_status_generation_stays:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
    and "shard_generation_blob_ok (system_store (system_common sys)) index shard uuid"
    and "Init_shard_snapshot_status snapshot_status_snapshot index shard (Shard_generation uuid) \<in> system_snapshot_statuses (system_common sys)"
  shows "shard_generation_blob_ok (system_store (system_common sys')) index shard uuid"
proof -
  let ?store = "system_store (system_common sys)"
  let ?store' = "system_store (system_common sys')"
  from assms(3) obtain entries where
    content: "?store (Shard_generation_blob index shard uuid) = Some (Shard_generation_content entries)"
    and present: "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs ?store"
    by (auto simp: shard_generation_blob_ok_def)
  have children: "blob_children ?store (Shard_generation_blob index shard uuid)
                  = stored_data_blobs index shard (listed_files entries)"
    using content by (simp add: blob_children_def)
  have protected: "insert (Shard_generation_blob index shard uuid)
                      (stored_data_blobs index shard (listed_files entries))
                   \<subseteq> system_protected (removal_shared_of sys)"
    using assms(4) children
    by (auto simp: system_protected_views snapshot_status_blobs_def intro!: bexI[of _ "Init_shard_snapshot_status
                                                                                           snapshot_status_snapshot
                                                                                           index
                                                                                           shard
                                                                                           (Shard_generation uuid)"])
  have kept: "\<And>blob_name. blob_name \<in> insert (Shard_generation_blob index shard uuid)
                                         (stored_data_blobs index shard (listed_files entries)) \<Longrightarrow>
        ?store blob_name \<noteq> None \<Longrightarrow> ?store' blob_name = ?store blob_name"
    using system_step_store(1)[OF assms(1,2)] protected by fastforce
  from kept content have "?store' (Shard_generation_blob index shard uuid)
                          = Some (Shard_generation_content entries)" by simp
  moreover have "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs ?store'"
  proof
    fix blob_name
    assume member: "blob_name \<in> stored_data_blobs index shard (listed_files entries)"
    with present have old: "blob_name \<in> present_blobs ?store" by blast
    then have "?store blob_name \<noteq> None" by (simp add: present_blobs_def)
    from kept[of blob_name] member this old show "blob_name \<in> present_blobs ?store'"
      by (simp add: present_blobs_def)
  qed
  ultimately show ?thesis by (auto simp: shard_generation_blob_ok_def)
qed

subsection \<open>DC-G2 for the system\<close>

text \<open>
  A step of the system removes no blob of the protected set, and changes none: a writer only adds
  blobs, and the removal tails skip the protected set. The first part of the statement is the
  theorem the removal side of the closure rests on.
\<close>

theorem system_dc_g2:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
    and "blob_name \<in> system_protected (removal_shared_of sys)"
    and "system_store (system_common sys) blob_name \<noteq> None"
  shows "system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
  using system_step_store(1)[OF assms(1,2)] assms(3,4) by fastforce

end
