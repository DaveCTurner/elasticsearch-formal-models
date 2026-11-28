theory Finalizer_Rely
  imports Finalizer_Contract
begin

section \<open>The environment keeps the finalizer's guarantee\<close>

text \<open>
  The environment obligation of the framework: any step that satisfies the rely keeps the
  guarantee, whether or not the state is reachable. The rely says what survives: nothing is
  replaced, the blobs the finalize relies on are not removed, and nobody else creates a metadata
  blob or uses a fresh name. The lemmas below turn that into statements about the reference
  graph.
\<close>

subsection \<open>The reference graph under the rely\<close>

lemma finalize_referenced_blobs_reachable:
  "referenced_blobs repository_data \<subseteq> reachable_blobs repository_store repository_data"
  by (auto simp: reachable_blobs_def blob_closure_def)

text \<open>
  The closure of the reference graph from the data depends on the store only through the content
  of the blobs the data references directly.
\<close>

lemma finalize_reachable_blobs_same:
  assumes "\<forall>blob_name \<in> referenced_blobs repository_data.
             repository_store' blob_name = repository_store blob_name"
  shows "reachable_blobs repository_store' repository_data
         = reachable_blobs repository_store repository_data"
proof -
  have children: "(\<Union>root \<in> referenced_blobs repository_data. blob_children repository_store' root)
                  = (\<Union>root \<in> referenced_blobs repository_data. blob_children repository_store root)"
  proof (rule SUP_cong[OF refl])
    fix root
    assume "root \<in> referenced_blobs repository_data"
    with assms have "repository_store' root = repository_store root" by blast
    then show "blob_children repository_store' root = blob_children repository_store root"
      by (cases root) (simp_all add: blob_children_def)
  qed
  with assms show ?thesis
    by (auto simp: reachable_blobs_def blob_closure_def)
qed

lemma finalize_kept_content:
  assumes "rely_finalize_blobs_write_once shared shared'"
    and "finalize_store shared blob_name \<noteq> None"
    and "finalize_store shared' blob_name \<noteq> None"
  shows "finalize_store shared' blob_name = finalize_store shared blob_name"
  using assms by (auto simp: rely_finalize_blobs_write_once_def)

text \<open>
  Data whose references are present, and whose references the environment does not remove, still
  has the same references and they are still present.
\<close>

lemma finalize_reachable_stays:
  assumes "finalize_references_present (finalize_store shared) repository_data"
    and "rely_finalize_blobs_write_once shared shared'"
    and "\<forall>blob_name \<in> reachable_blobs (finalize_store shared) repository_data.
           finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
  shows "reachable_blobs (finalize_store shared') repository_data
           = reachable_blobs (finalize_store shared) repository_data
         \<and> finalize_references_present (finalize_store shared') repository_data"
proof -
  have present: "\<forall>blob_name \<in> reachable_blobs (finalize_store shared) repository_data.
                   finalize_store shared blob_name \<noteq> None"
    using assms(1) by (auto simp: finalize_references_present_def present_blobs_def)
  have "\<forall>blob_name \<in> referenced_blobs repository_data.
          finalize_store shared' blob_name = finalize_store shared blob_name"
    using finalize_referenced_blobs_reachable present assms(2,3) finalize_kept_content by blast
  from finalize_reachable_blobs_same[OF this] have same:
    "reachable_blobs (finalize_store shared') repository_data
       = reachable_blobs (finalize_store shared) repository_data" .
  have "reachable_blobs (finalize_store shared') repository_data
          \<subseteq> present_blobs (finalize_store shared')"
    using same present assms(3) by (auto simp: present_blobs_def)
  with same show ?thesis by (simp add: finalize_references_present_def)
qed

lemma finalize_root_blob_data:
  assumes "repository_data_at repository_store root_generation = Some repository_data"
    and "root_generation \<noteq> empty_repo_gen"
  shows "repository_store (Index_generation_blob root_generation)
           = Some (Repository_data_blob repository_data)"
  using assms by (auto simp: repository_data_at_def split: option.splits blob_content.splits)

text \<open>The data a root blob holds does not change while the blob stays.\<close>

lemma finalize_data_at_stays:
  assumes "repository_data_at (finalize_store shared) expected = Some repository_data"
    and "rely_finalize_blobs_write_once shared shared'"
    and "expected \<noteq> empty_repo_gen \<longrightarrow> finalize_store shared' (Index_generation_blob expected) \<noteq> None"
  shows "repository_data_at (finalize_store shared') expected = Some repository_data"
proof (cases "expected = empty_repo_gen")
  case True
  with assms(1) show ?thesis by (simp add: repository_data_at_def)
next
  case False
  from finalize_root_blob_data[OF assms(1) False] have blob:
    "finalize_store shared (Index_generation_blob expected) = Some (Repository_data_blob repository_data)" .
  from assms(3) False have "finalize_store shared' (Index_generation_blob expected) \<noteq> None" by simp
  from finalize_kept_content[OF assms(2) _ this] blob
  have
    "finalize_store shared' (Index_generation_blob expected)
       = Some (Repository_data_blob repository_data)" by simp
  with False show ?thesis by (simp add: repository_data_at_def)
qed

subsection \<open>The shard results stay complete\<close>

lemma finalize_blob_closure_single:
  assumes "root \<in> roots"
  shows "blob_closure repository_store {root} \<subseteq> blob_closure repository_store roots"
  using assms by (auto simp: blob_closure_def)

lemma finalize_shard_snapshot_blob_ok_stays:
  assumes "shard_snapshot_blob_ok (finalize_store shared) index shard snapshot"
    and "rely_finalize_blobs_write_once shared shared'"
    and "\<forall>blob_name \<in> blob_closure (finalize_store shared) {Shard_snapshot_blob index shard snapshot}.
           finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
  shows "shard_snapshot_blob_ok (finalize_store shared') index shard snapshot"
proof -
  from assms(1) obtain files where
    content: "finalize_store shared (Shard_snapshot_blob index shard snapshot)
              = Some (Shard_snapshot_content files)"
    and present: "stored_data_blobs index shard files \<subseteq> present_blobs (finalize_store shared)"
    by (auto simp: shard_snapshot_blob_ok_def)
  have root: "Shard_snapshot_blob index shard snapshot
                \<in> blob_closure (finalize_store shared) {Shard_snapshot_blob index shard snapshot}"
    by (simp add: blob_closure_def)
  with assms(3) content have "finalize_store shared' (Shard_snapshot_blob index shard snapshot) \<noteq> None"
    by auto
  from finalize_kept_content[OF assms(2) _ this] content
  have content':
    "finalize_store shared' (Shard_snapshot_blob index shard snapshot)
       = Some (Shard_snapshot_content files)" by simp
  have "stored_data_blobs index shard files \<subseteq> present_blobs (finalize_store shared')"
  proof
    fix blob_name
    assume member: "blob_name \<in> stored_data_blobs index shard files"
    with present have "finalize_store shared blob_name \<noteq> None" by (auto simp: present_blobs_def)
    moreover from member content have "blob_name \<in> blob_closure (finalize_store shared)
                                          {Shard_snapshot_blob index shard snapshot}"
      by (auto simp: blob_closure_def blob_children_def)
    ultimately show "blob_name \<in> present_blobs (finalize_store shared')"
      using assms(3) by (auto simp: present_blobs_def)
  qed
  with content' show ?thesis by (auto simp: shard_snapshot_blob_ok_def)
qed

lemma finalize_shard_generation_blob_ok_stays:
  assumes "shard_generation_blob_ok (finalize_store shared) index shard uuid"
    and "rely_finalize_blobs_write_once shared shared'"
    and "\<forall>blob_name \<in> blob_closure (finalize_store shared) {Shard_generation_blob index shard uuid}.
           finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
  shows "shard_generation_blob_ok (finalize_store shared') index shard uuid"
proof -
  from assms(1) obtain entries where
    content: "finalize_store shared (Shard_generation_blob index shard uuid)
              = Some (Shard_generation_content entries)"
    and present: "stored_data_blobs index shard (listed_files entries)
                    \<subseteq> present_blobs (finalize_store shared)"
    by (auto simp: shard_generation_blob_ok_def)
  have root: "Shard_generation_blob index shard uuid
                \<in> blob_closure (finalize_store shared) {Shard_generation_blob index shard uuid}"
    by (simp add: blob_closure_def)
  with assms(3) content have "finalize_store shared' (Shard_generation_blob index shard uuid) \<noteq> None"
    by auto
  from finalize_kept_content[OF assms(2) _ this] content
  have content':
    "finalize_store shared' (Shard_generation_blob index shard uuid)
       = Some (Shard_generation_content entries)" by simp
  have "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs (finalize_store shared')"
  proof
    fix blob_name
    assume member: "blob_name \<in> stored_data_blobs index shard (listed_files entries)"
    with present have "finalize_store shared blob_name \<noteq> None" by (auto simp: present_blobs_def)
    moreover from member content have "blob_name \<in> blob_closure (finalize_store shared)
                                          {Shard_generation_blob index shard uuid}"
      by (auto simp: blob_closure_def blob_children_def)
    ultimately show "blob_name \<in> present_blobs (finalize_store shared')"
      using assms(3) by (auto simp: present_blobs_def)
  qed
  with content' show ?thesis by (auto simp: shard_generation_blob_ok_def)
qed

lemma finalize_results_ok_stays:
  assumes "finalize_results_ok (finalize_store shared) snapshot results"
    and "rely_finalize_blobs_write_once shared shared'"
    and "\<forall>blob_name \<in> blob_closure (finalize_store shared) (snapshot_shard_blobs snapshot results).
           finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
  shows "finalize_results_ok (finalize_store shared') snapshot results"
  unfolding finalize_results_ok_def
proof (intro allI impI conjI)
  fix index shard generation
  assume result: "results (index, shard) = Some generation"
  with assms(1) have ok: "shard_snapshot_blob_ok (finalize_store shared) index shard snapshot"
    and generation_ok: "\<forall>uuid. generation = Shard_generation uuid
         \<longrightarrow> shard_generation_blob_ok (finalize_store shared) index shard uuid"
    by (auto simp: finalize_results_ok_def)
  have member: "Shard_snapshot_blob index shard snapshot \<in> snapshot_shard_blobs snapshot results"
    using result by (auto simp: snapshot_shard_blobs_def)
  from finalize_blob_closure_single[OF member, of "finalize_store shared"] assms(3)
  have "\<forall>blob_name \<in> blob_closure (finalize_store shared) {Shard_snapshot_blob index shard snapshot}.
          finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
    by blast
  from finalize_shard_snapshot_blob_ok_stays[OF ok assms(2) this]
  show "shard_snapshot_blob_ok (finalize_store shared') index shard snapshot" .
  fix uuid
  assume "generation = Shard_generation uuid"
  with generation_ok have gen_ok: "shard_generation_blob_ok (finalize_store shared) index shard uuid"
    by blast
  have member': "Shard_generation_blob index shard uuid \<in> snapshot_shard_blobs snapshot results"
    using result \<open>generation = Shard_generation uuid\<close> by (auto simp: snapshot_shard_blobs_def)
  from finalize_blob_closure_single[OF member', of "finalize_store shared"] assms(3)
  have "\<forall>blob_name \<in> blob_closure (finalize_store shared) {Shard_generation_blob index shard uuid}.
          finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
    by blast
  from finalize_shard_generation_blob_ok_stays[OF gen_ok assms(2) this]
  show "shard_generation_blob_ok (finalize_store shared') index shard uuid" .
qed

subsection \<open>The positions\<close>

text \<open>The expected generation stays intact, with the same data.\<close>

lemma finalize_intact_stays:
  assumes "intact (finalize_store shared) expected"
    and "rely_finalize_blobs_write_once shared shared'"
    and "expected \<noteq> empty_repo_gen \<longrightarrow> finalize_store shared' (Index_generation_blob expected) \<noteq> None"
    and "\<forall>repository_data. repository_data_at (finalize_store shared) expected = Some repository_data
           \<longrightarrow> (\<forall>blob_name \<in> reachable_blobs (finalize_store shared) repository_data.
                 finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None)"
  shows "intact (finalize_store shared') expected"
proof -
  from assms(1) obtain repository_data where
    data: "repository_data_at (finalize_store shared) expected = Some repository_data"
    and refs: "finalize_references_present (finalize_store shared) repository_data"
    by (auto simp: intact_def finalize_references_present_def)
  from finalize_data_at_stays[OF data assms(2,3)] have data':
    "repository_data_at (finalize_store shared') expected = Some repository_data" .
  from finalize_reachable_stays[OF refs assms(2)] assms(4) data
  have
    "finalize_references_present (finalize_store shared') repository_data" by blast
  with data' show ?thesis by (auto simp: intact_def finalize_references_present_def)
qed

lemma finalize_position_ok_after_rely:
  assumes "finalize_position_ok shared position"
    and "local = Some position"
    and "finalizer_rely local shared shared'"
  shows "finalize_position_ok shared' position"
proof -
  from assms(3) have results_stay: "rely_finalize_shard_results_stay local shared shared'"
    and expected_stays: "rely_finalize_expected_stays local shared shared'"
    and references_stay: "rely_finalize_references_stay local shared shared'"
    and unwritten: "rely_finalize_metadata_unwritten shared shared'"
    and once: "rely_finalize_blobs_write_once shared shared'"
    and fresh: "rely_finalize_fresh shared shared'"
    by (simp_all add: finalizer_rely_def)
  from references_stay assms(2) have protected:
    "\<forall>blob_name \<in> finalize_position_protected (finalize_store shared) position.
       finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
    by (simp add: rely_finalize_references_stay_def)
  show ?thesis
  proof (cases position)
    case (Read_existing_data snapshot results expected)
    from assms(1) have
      intact: "intact (finalize_store shared) expected"
      and ok: "finalize_results_ok (finalize_store shared) snapshot results"
      and info: "finalize_store shared (Snapshot_info_blob snapshot) = None"
      and global: "finalize_store shared (Global_metadata_blob snapshot) = None"
      unfolding Read_existing_data finalize_position_ok.simps by blast+
    from results_stay assms(2) Read_existing_data have
      "\<forall>blob_name \<in> blob_closure (finalize_store shared) (snapshot_shard_blobs snapshot results).
         finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
      by (simp add: rely_finalize_shard_results_stay_def)
    note ok' = finalize_results_ok_stays[OF ok once this]
    from expected_stays assms(2) Read_existing_data
    have expected:
      "\<forall>repository_data. repository_data_at (finalize_store shared) expected = Some repository_data
         \<longrightarrow> (expected \<noteq> empty_repo_gen \<longrightarrow> finalize_store shared' (Index_generation_blob expected) \<noteq> None)
           \<and> (\<forall>blob_name \<in> reachable_blobs (finalize_store shared) repository_data.
                finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None)"
      by (simp add: rely_finalize_expected_stays_def)
    from intact obtain repository_data where
      data: "repository_data_at (finalize_store shared) expected = Some repository_data"
      by (auto simp: intact_def)
    from expected data have root: "expected \<noteq> empty_repo_gen
        \<longrightarrow> finalize_store shared' (Index_generation_blob expected) \<noteq> None" by blast
    from finalize_intact_stays[OF intact once root] expected
    have intact':
      "intact (finalize_store shared') expected" by blast
    from unwritten info global have
      "finalize_store shared' (Snapshot_info_blob snapshot) = None"
      "finalize_store shared' (Global_metadata_blob snapshot) = None"
      by (simp_all add: rely_finalize_metadata_unwritten_def)
    with intact' ok' show ?thesis by (simp add: Read_existing_data)
  next
    case (Write_snapshot_metadata snapshot results expected existing metas outstanding)
    from assms(1) have
      data: "repository_data_at (finalize_store shared) expected = Some existing"
      and refs: "finalize_references_present (finalize_store shared) existing"
      and ok: "finalize_results_ok (finalize_store shared) snapshot results"
      and confined: "outstanding \<subseteq> snapshot_metadata_blobs snapshot metas"
      and absent: "\<forall>blob_name \<in> outstanding. finalize_store shared blob_name = None
                                             \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> finalize_used_uuids shared)"
      and others: "snapshot_metadata_blobs snapshot metas - outstanding
                     \<subseteq> present_blobs (finalize_store shared)"
      unfolding Write_snapshot_metadata finalize_position_ok.simps by blast+
    from results_stay assms(2) Write_snapshot_metadata
    have
      "\<forall>blob_name \<in> blob_closure (finalize_store shared) (snapshot_shard_blobs snapshot results).
         finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
      by (simp add: rely_finalize_shard_results_stay_def)
    note ok' = finalize_results_ok_stays[OF ok once this]
    from expected_stays assms(2) Write_snapshot_metadata data
    have expected:
      "(expected \<noteq> empty_repo_gen \<longrightarrow> finalize_store shared' (Index_generation_blob expected) \<noteq> None)
       \<and> (\<forall>blob_name \<in> reachable_blobs (finalize_store shared) existing.
            finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None)"
      by (simp add: rely_finalize_expected_stays_def)
    from finalize_data_at_stays[OF data once] expected
    have data':
      "repository_data_at (finalize_store shared') expected = Some existing" by blast
    from finalize_reachable_stays[OF refs once] expected
    have refs':
      "finalize_references_present (finalize_store shared') existing" by blast
    have absent': "\<forall>blob_name \<in> outstanding. finalize_store shared' blob_name = None
                                             \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> finalize_used_uuids shared')"
    proof
      fix blob_name
      assume member: "blob_name \<in> outstanding"
      with confined have "is_metadata_blob blob_name"
        by (auto simp: snapshot_metadata_blobs_def)
      with unwritten absent member have "finalize_store shared' blob_name = None"
        by (auto simp: rely_finalize_metadata_unwritten_def)
      moreover from absent member fresh have
        "\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> finalize_used_uuids shared'"
        by (auto simp: rely_finalize_fresh_def)
      ultimately show "finalize_store shared' blob_name = None
                       \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> finalize_used_uuids shared')" by blast
    qed
    have others': "snapshot_metadata_blobs snapshot metas - outstanding
                     \<subseteq> present_blobs (finalize_store shared')"
    proof
      fix blob_name
      assume member: "blob_name \<in> snapshot_metadata_blobs snapshot metas - outstanding"
      with others have "finalize_store shared blob_name \<noteq> None" by (auto simp: present_blobs_def)
      with protected member Write_snapshot_metadata
      show "blob_name \<in> present_blobs (finalize_store shared')"
        by (auto simp: present_blobs_def)
    qed
    show ?thesis
      using data' refs' ok' confined absent' others' by (simp add: Write_snapshot_metadata)
  next
    case (Await_publication snapshot expected existing new_data)
    from assms(1) have
      refs: "finalize_references_present (finalize_store shared) new_data"
      and member: "snapshot \<in> snapshots new_data"
      and keeps: "keeps_snapshots existing new_data"
      unfolding Await_publication finalize_position_ok.simps by blast+
    from protected Await_publication have
      "\<forall>blob_name \<in> reachable_blobs (finalize_store shared) new_data.
         finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
      by simp
    from finalize_reachable_stays[OF refs once this] member keeps
    show ?thesis
      by (simp add: Await_publication)
  next
    case (Report_finalized snapshot expected existing new_data published cleanup_list)
    from assms(1) have
      blob: "finalize_store shared (Index_generation_blob published)
               = Some (Repository_data_blob new_data)"
      and refs: "finalize_references_present (finalize_store shared) new_data"
      and rest: "empty_repo_gen < published
                 \<and> snapshot \<in> snapshots new_data
                 \<and> keeps_snapshots existing new_data
                 \<and> cleanup_list = cleanup_old_metadata_blobs expected published existing new_data"
      unfolding Report_finalized finalize_position_ok.simps by blast+
    from protected Report_finalized have
      reach: "\<forall>blob_name \<in> reachable_blobs (finalize_store shared) new_data.
         finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
      and root: "finalize_store shared' (Index_generation_blob published) \<noteq> None"
      using blob by auto
    from finalize_kept_content[OF once _ root] blob
    have blob':
      "finalize_store shared' (Index_generation_blob published) = Some (Repository_data_blob new_data)"
      by simp
    from finalize_reachable_stays[OF refs once reach] blob' rest
    show ?thesis
      by (simp add: Report_finalized)
  next
    case (Emit_cleanup_list snapshot expected existing new_data published cleanup_list)
    with assms(1) show ?thesis by simp
  qed
qed

subsection \<open>The environment obligation\<close>

lemma finalizer_guarantee_after_rely:
  assumes "finalizer_guarantee local shared" and "finalizer_rely local shared shared'"
  shows "finalizer_guarantee local shared'"
proof -
  from assms(2) have fresh: "rely_finalize_fresh shared shared'"
    by (simp add: finalizer_rely_def)
  from assms(1) have overwritten: "\<not> finalize_overwritten shared"
    and positions: "\<forall>position. local = Some position \<longrightarrow> finalize_position_ok shared position"
    by (simp_all add: finalizer_guarantee_def)
  from fresh overwritten have "\<not> finalize_overwritten shared'"
    by (auto simp: rely_finalize_fresh_def)
  moreover from fresh have "finalize_uuid_blobs_used shared'"
    by (auto simp: rely_finalize_fresh_def finalize_uuid_blobs_used_def)
  moreover have "\<forall>position. local = Some position \<longrightarrow> finalize_position_ok shared' position"
    using positions finalize_position_ok_after_rely[OF _ _ assms(2)] by blast
  ultimately show ?thesis by (simp add: finalizer_guarantee_def)
qed

end
