theory Finalizer_Footprint
  imports Finalizer_Contract Repository_Data_Footprints
begin

section \<open>The footprint of the finalizer\<close>

text \<open>
  The blobs the finalize in flight currently relies on (D14), as a function of its position. It is
  the union of the blobs the three conjuncts of the rely that say that blobs stay keep present:

  \<^item> @{const rely_finalize_shard_results_stay}: until the data is built, every blob of the shard
    results of the snapshot, with the data blobs they name (@{text finalize_results_protects});
  \<^item> @{const rely_finalize_expected_stays}: until the request is sent, the root blob of the
    expected generation and every blob its data reaches (@{text finalize_expected_protects});
  \<^item> @{const rely_finalize_references_stay}: the blobs the finalize has written or built a
    reference to (@{const finalize_position_protected}): the metadata blobs of the snapshot, then
    every blob the new data reaches, and after the commit the root blob that holds it, until it
    reports.

  The footprint reads the finalize in flight (the local state) and the blob store. It reads the
  store through the content of the root blob of the expected generation (to find its data), and
  the content of the shard blobs the data and the shard results name (to find the data blobs below
  them). It does not read the view of the shard results, which the finalize copied when it started,
  and not the ghosts. The expected root and the metadata blobs are names that the footprint holds
  whether they are present or not.
\<close>

definition finalize_results_protects :: "repository_blob_store \<Rightarrow> finalize_position \<Rightarrow> blob_name set"
  where "finalize_results_protects repository_store position =
    (case finalize_position_results position of
       None \<Rightarrow> {}
     | Some (snapshot, results) \<Rightarrow> blob_closure repository_store (snapshot_shard_blobs snapshot results))"

text \<open>
  The expected generation's root blob and what its data reaches. The rely names them only if the
  store holds data for the generation: the empty generation has no blob.
\<close>

definition finalize_expected_protects :: "repository_blob_store \<Rightarrow> finalize_position \<Rightarrow> blob_name set"
  where "finalize_expected_protects repository_store position =
    (case finalize_position_expected position of
       None \<Rightarrow> {}
     | Some expected \<Rightarrow>
         (case repository_data_at repository_store expected of
            None \<Rightarrow> {}
          | Some repository_data \<Rightarrow>
              (if expected = empty_repo_gen then {} else {Index_generation_blob expected})
              \<union> reachable_blobs repository_store repository_data))"

definition finalize_position_footprint :: "repository_blob_store \<Rightarrow> finalize_position \<Rightarrow> blob_name set"
  where "finalize_position_footprint repository_store position =
    finalize_results_protects repository_store position
    \<union> finalize_expected_protects repository_store position
    \<union> finalize_position_protected repository_store position"

definition finalize_protects :: "finalize_local \<Rightarrow> finalize_shared \<Rightarrow> blob_name set"
  where "finalize_protects local shared =
    (case local of
       None \<Rightarrow> {}
     | Some position \<Rightarrow> finalize_position_footprint (finalize_store shared) position)"

subsection \<open>What the guarantee says about the footprint\<close>

lemma finalize_position_ok_results:
  assumes "finalize_position_ok shared position"
    and "finalize_position_results position = Some (snapshot, results)"
  shows "finalize_results_ok (finalize_store shared) snapshot results"
  using assms by (cases position) auto

lemma finalize_position_ok_expected:
  assumes "finalize_position_ok shared position"
    and "finalize_position_expected position = Some expected"
  shows "\<exists>repository_data.
           repository_data_at (finalize_store shared) expected = Some repository_data
           \<and> references_present (finalize_store shared) repository_data"
  using assms by (cases position) (auto simp: intact_def references_present_def)

lemma shard_results_roots_present:
  assumes "finalize_results_ok repository_store snapshot results"
  shows "snapshot_shard_blobs snapshot results \<subseteq> present_blobs repository_store"
proof
  fix blob_name
  assume "blob_name \<in> snapshot_shard_blobs snapshot results"
  then consider
      (snapshot_blob) index shard where "blob_name = Shard_snapshot_blob index shard snapshot"
        "results (index, shard) \<noteq> None"
    | (generation_blob) index shard uuid where "blob_name = Shard_generation_blob index shard uuid"
        "results (index, shard) = Some (Shard_generation uuid)"
    by (auto simp: snapshot_shard_blobs_def)
  then show "blob_name \<in> present_blobs repository_store"
  proof cases
    case snapshot_blob
    then obtain generation where "results (index, shard) = Some generation" by auto
    with assms have "shard_snapshot_blob_ok repository_store index shard snapshot"
      by (auto simp: finalize_results_ok_def)
    from shard_snapshot_blob_ok_closure[OF this] snapshot_blob(1)
    show ?thesis by blast
  next
    case generation_blob
    with assms have "shard_generation_blob_ok repository_store index shard uuid"
      by (auto simp: finalize_results_ok_def)
    from shard_generation_blob_ok_closure[OF this] generation_blob(1)
    show ?thesis by blast
  qed
qed

subsection \<open>Where the footprint changes\<close>

text \<open>A start takes on the footprint of the position it begins at, and the finalizer had none.\<close>

lemma finalize_protects_start:
  assumes "finalize_start snapshot expected request_results local shared local' shared'"
  shows "\<exists>position. local' = Some position
                    \<and> finalize_protects local shared = {}
                    \<and> finalize_protects local' shared' = finalize_position_footprint (finalize_store shared) position"
  using assms by (auto simp: finalize_start_def finalize_protects_def)

lemma finalize_read_existing_data_store:
  assumes "finalize_read_existing_data local shared local' shared'"
  shows "finalize_store shared' = finalize_store shared"
  using assms
  by (auto simp: finalize_read_existing_data_def read_blob_def split: if_splits)

text \<open>
  Reading the existing data and choosing the index metadata blobs makes the finalize responsible for
  the metadata blobs of the snapshot, which it is about to write: the footprint grows by those names
  and by nothing else.
\<close>

lemma finalize_protects_read_existing_data:
  assumes "finalize_read_existing_data local shared local' shared'"
  shows "\<exists>snapshot metas.
           finalize_protects local' shared'
           = finalize_protects local shared \<union> snapshot_metadata_blobs snapshot metas"
proof -
  from assms obtain snapshot results expected existing metas outstanding where
    old: "local = Some (Read_existing_data snapshot results expected)"
    and new: "local' = Some (Write_snapshot_metadata
                                 snapshot
                                 results
                                 expected
                                 existing
                                 metas
                                 outstanding)"
    by (auto simp: finalize_read_existing_data_def)
  from finalize_read_existing_data_store[OF assms]
  show ?thesis
    using old new
    by (auto simp: finalize_protects_def finalize_position_footprint_def finalize_results_protects_def
        finalize_expected_protects_def)
qed

text \<open>
  A metadata blob is written: a blob outside the shard containers, and not a root blob. What the
  footprint reads does not change.
\<close>

lemma finalize_protects_write_metadata_blob:
  assumes "finalize_write_metadata_blob local shared local' shared'"
    and "finalizer_guarantee local shared"
  shows "finalize_protects local' shared' = finalize_protects local shared"
proof -
  from assms(1) obtain snapshot results expected existing metas outstanding blob_name response where
    old: "local = Some (Write_snapshot_metadata snapshot results expected existing metas outstanding)"
    and member: "blob_name \<in> outstanding"
    and wrote: "(response, finalize_store shared') \<in>
                  write_blob
                      False
                      blob_name
                      (metadata_blob_content blob_name)
                      (finalize_store shared)"
    and new: "local' = Some (Write_snapshot_metadata
                                 snapshot
                                 results
                                 expected
                                 existing
                                 metas
                                 (outstanding - {blob_name}))"
    by (auto simp: finalize_write_metadata_blob_def)
  from assms(2) old have "finalize_position_ok shared
                            (Write_snapshot_metadata
                                 snapshot
                                 results
                                 expected
                                 existing
                                 metas
                                 outstanding)"
    by (simp add: finalizer_guarantee_def)
  then have "outstanding \<subseteq> snapshot_metadata_blobs snapshot metas" by simp
  with member have metadata: "blob_name \<in> snapshot_metadata_blobs snapshot metas" by blast
  have frame: "\<forall>other. other \<noteq> blob_name \<longrightarrow> finalize_store shared' other = finalize_store shared other"
    using wrote by (auto simp: write_blob_def write_blob_effect_def)
  have outside: "\<forall>other. blob_shard other \<noteq> None
                    \<longrightarrow> finalize_store shared' other = finalize_store shared other"
  proof (intro allI impI)
    fix other
    assume "blob_shard other \<noteq> None"
    with blob_shard_metadata[OF metadata] have "other \<noteq> blob_name" by auto
    with frame show "finalize_store shared' other = finalize_store shared other" by blast
  qed
  have not_root: "\<And>root_generation. Index_generation_blob root_generation \<noteq> blob_name"
    using snapshot_metadata_blobs_not_root[OF metadata] by auto
  have same_data: "\<And>generation. repository_data_at (finalize_store shared') generation
                                  = repository_data_at (finalize_store shared) generation"
    by (intro repository_data_at_same_root) (simp add: frame not_root)
  have expected_same: "\<And>position. finalize_expected_protects (finalize_store shared') position
                          = finalize_expected_protects (finalize_store shared) position"
    unfolding finalize_expected_protects_def same_data
    by (auto split: option.splits simp: reachable_blobs_same_outside_shards[OF outside])
  have outstanding_same: "finalize_expected_protects (finalize_store shared)
        (Write_snapshot_metadata
             snapshot
             results
             expected
             existing
             metas
             (outstanding - {blob_name}))
                          =
                           finalize_expected_protects (finalize_store shared)
          (Write_snapshot_metadata snapshot results expected existing metas outstanding)"
    by (simp add: finalize_expected_protects_def)
  have "finalize_expected_protects (finalize_store shared')
          (Write_snapshot_metadata
               snapshot
               results
               expected
               existing
               metas
               (outstanding - {blob_name}))
        =
         finalize_expected_protects (finalize_store shared)
            (Write_snapshot_metadata snapshot results expected existing metas outstanding)"
    by (rule trans[OF expected_same outstanding_same])
  then show ?thesis
    using old new
    by (simp add: finalize_protects_def finalize_position_footprint_def finalize_results_protects_def
        blob_closure_same_outside_shards[OF outside])
qed

text \<open>
  Every blob the data built by @{const finalize_add_snapshot} reaches is one the existing data
  reached, one the finalize wrote, or one below the shard results.
\<close>

lemma reachable_blobs_finalize_add_snapshot:
  "reachable_blobs repository_store (finalize_add_snapshot snapshot results metas existing)
     \<subseteq> reachable_blobs repository_store existing \<union> snapshot_metadata_blobs snapshot metas
       \<union> blob_closure repository_store (snapshot_shard_blobs snapshot results)"
proof (cases "snapshot \<in> snapshots existing")
  case True
  then show ?thesis by (auto simp: finalize_add_snapshot_def)
next
  case False
  then have "finalize_add_snapshot snapshot results metas existing
             = add_snapshot snapshot results metas existing"
    by (simp add: finalize_add_snapshot_def)
  moreover have "reachable_blobs repository_store (add_snapshot snapshot results metas existing)
                  \<subseteq> blob_closure repository_store
                      (referenced_blobs existing \<union> snapshot_metadata_blobs snapshot metas
                       \<union> snapshot_shard_blobs snapshot results)"
    unfolding reachable_blobs_def
    by (rule blob_closure_mono[OF referenced_blobs_add_snapshot])
  ultimately show ?thesis
    by (auto simp: blob_closure_union blob_closure_metadata reachable_blobs_def)
qed

text \<open>
  Sending the request builds the new data. What it reaches was in the footprint already (the
  expected data, the metadata blobs, the shard results), and the footprint shrinks to it: the shard
  results and the expected generation are no longer relied on.
\<close>

lemma finalize_protects_send_write_index_gen:
  assumes "finalize_send_write_index_gen new_data expected local shared local' shared'"
    and "finalizer_guarantee local shared"
  shows "finalize_protects local' shared' \<subseteq> finalize_protects local shared"
proof -
  from assms(1) obtain snapshot results existing metas where
    old: "local = Some (Write_snapshot_metadata snapshot results expected existing metas {})"
    and built: "new_data = finalize_add_snapshot snapshot results metas existing"
    and new: "local' = Some (Await_publication snapshot expected existing new_data)"
    and store: "shared' = shared"
    by (auto simp: finalize_send_write_index_gen_def)
  from assms(2) old have "finalize_position_ok shared
                            (Write_snapshot_metadata snapshot results expected existing metas {})"
    by (simp add: finalizer_guarantee_def)
  then have at: "repository_data_at (finalize_store shared) expected = Some existing" by simp
  show ?thesis
  proof
    fix blob_name
    assume "blob_name \<in> finalize_protects local' shared'"
    then have "blob_name \<in> reachable_blobs (finalize_store shared) new_data"
      using new store by (simp add: finalize_protects_def finalize_position_footprint_def
          finalize_results_protects_def finalize_expected_protects_def)
    with reachable_blobs_finalize_add_snapshot built
    have "blob_name \<in> reachable_blobs (finalize_store shared) existing
          \<or> blob_name \<in> snapshot_metadata_blobs snapshot metas
          \<or> blob_name \<in> blob_closure (finalize_store shared) (snapshot_shard_blobs snapshot results)"
      by blast
    then show "blob_name \<in> finalize_protects local shared"
      using old at
      by (auto simp: finalize_protects_def finalize_position_footprint_def finalize_results_protects_def
          finalize_expected_protects_def)
  qed
qed

text \<open>The commit adds the root blob that holds the new data to the footprint, and nothing else.\<close>

lemma finalize_protects_receive_published:
  assumes "finalize_receive_published new_generation local shared local' shared'"
  shows "finalize_protects local' shared'
          = finalize_protects local shared \<union> {Index_generation_blob new_generation}"
  using assms
  by (auto simp: finalize_receive_published_def finalize_protects_def finalize_position_footprint_def
      finalize_results_protects_def finalize_expected_protects_def)

text \<open>The report, and the hand-over of the cleanup list, only shrink it: the finalize ends.\<close>

lemma finalize_protects_report_done:
  assumes "finalize_report_done snapshot new_generation local shared local' shared'"
  shows "finalize_protects local' shared' \<subseteq> finalize_protects local shared"
  using assms
  by (auto simp: finalize_report_done_def finalize_protects_def finalize_position_footprint_def
      finalize_results_protects_def finalize_expected_protects_def)

lemma finalize_protects_emit_cleanup_list:
  assumes "finalize_emit_cleanup_list cleanup_list local shared local' shared'"
  shows "finalize_protects local' shared' = {}"
  using assms by (auto simp: finalize_emit_cleanup_list_def finalize_protects_def)

subsection \<open>The footprint under the environment\<close>

text \<open>
  The footprint is stable under any step that satisfies the rely (D14): the same set after the
  step as before it. It needs the guarantee for the facts that make the sets well defined: the
  shard results are complete, the expected generation is intact, the references of the data built
  are present, so that the rely, which keeps present blobs present and replaces none, keeps what
  they reach the same.
\<close>

lemma finalize_position_footprint_stable:
  assumes rely: "finalizer_rely (Some position) shared shared'"
    and ok: "finalize_position_ok shared position"
  shows "finalize_position_footprint (finalize_store shared') position
          = finalize_position_footprint (finalize_store shared) position"
proof -
  from rely have results_stay: "rely_finalize_shard_results_stay (Some position) shared shared'"
    and expected_stay: "rely_finalize_expected_stays (Some position) shared shared'"
    and references_stay: "rely_finalize_references_stay (Some position) shared shared'"
    and write_once: "rely_finalize_blobs_write_once shared shared'"
    by (simp_all add: finalizer_rely_def)
  from write_once have once: "blobs_write_once (finalize_store shared) (finalize_store shared')"
    by (simp add: rely_finalize_blobs_write_once_def blobs_write_once_def)
  have results: "finalize_results_protects (finalize_store shared') position
                  = finalize_results_protects (finalize_store shared) position"
  proof (cases "finalize_position_results position")
    case None
    then show ?thesis by (simp add: finalize_results_protects_def)
  next
    case (Some pair)
    then obtain snapshot results where pair: "finalize_position_results position = Some (snapshot, results)"
      by (cases pair) auto
    from shard_results_roots_present[OF finalize_position_ok_results[OF ok pair]]
    have present: "snapshot_shard_blobs snapshot results \<subseteq> present_blobs (finalize_store shared)" .
    have "blob_closure (finalize_store shared') (snapshot_shard_blobs snapshot results)
            = blob_closure (finalize_store shared) (snapshot_shard_blobs snapshot results)"
    proof (rule blob_closure_stable[OF once present])
      show "\<forall>blob_name \<in> snapshot_shard_blobs snapshot results. finalize_store shared' blob_name \<noteq> None"
        using results_stay pair present
        by (auto simp: rely_finalize_shard_results_stay_def blob_closure_def present_blobs_def)
    qed
    with pair show ?thesis by (simp add: finalize_results_protects_def)
  qed
  have expected: "finalize_expected_protects (finalize_store shared') position
                   = finalize_expected_protects (finalize_store shared) position"
  proof (cases "finalize_position_expected position")
    case None
    then show ?thesis by (simp add: finalize_expected_protects_def)
  next
    case (Some expected)
    from finalize_position_ok_expected[OF ok Some]
    obtain repository_data where
      at: "repository_data_at (finalize_store shared) expected = Some repository_data"
      and present: "references_present (finalize_store shared) repository_data" by blast
    from expected_stay Some at
    have root: "expected \<noteq> empty_repo_gen \<longrightarrow> finalize_store shared' (Index_generation_blob expected) \<noteq> None"
      and reach: "\<forall>blob_name \<in> reachable_blobs (finalize_store shared) repository_data.
                    finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
      by (auto simp: rely_finalize_expected_stays_def)
    have at': "repository_data_at (finalize_store shared') expected = Some repository_data"
      by (rule repository_data_at_stable[OF once at root])
    have "reachable_blobs (finalize_store shared') repository_data
            = reachable_blobs (finalize_store shared) repository_data"
      by (rule reachable_blobs_stable[OF once present reach])
    with Some at at' show ?thesis by (simp add: finalize_expected_protects_def)
  qed
  have protected: "finalize_position_protected (finalize_store shared') position
                    = finalize_position_protected (finalize_store shared) position"
  proof (cases position)
    case (Await_publication snapshot expected existing new_data)
    with ok have present: "references_present (finalize_store shared) new_data" by simp
    from references_stay Await_publication
    have "\<forall>blob_name \<in> reachable_blobs (finalize_store shared) new_data.
            finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
      by (auto simp: rely_finalize_references_stay_def)
    from reachable_blobs_stable[OF once present this] Await_publication
    show ?thesis by simp
  next
    case (Report_finalized snapshot expected existing new_data published cleanup_list)
    with ok have present: "references_present (finalize_store shared) new_data" by simp
    from references_stay Report_finalized
    have "\<forall>blob_name \<in> reachable_blobs (finalize_store shared) new_data.
            finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
      by (auto simp: rely_finalize_references_stay_def)
    from reachable_blobs_stable[OF once present this] Report_finalized
    show ?thesis by simp
  qed simp_all
  show ?thesis
    unfolding finalize_position_footprint_def results expected protected ..
qed

lemma finalize_protects_stable_after_rely:
  assumes "finalizer_rely local shared shared'" and "finalizer_guarantee local shared"
  shows "finalize_protects local shared' = finalize_protects local shared"
proof (cases local)
  case None
  then show ?thesis by (simp add: finalize_protects_def)
next
  case (Some position)
  with assms(2) have "finalize_position_ok shared position" by (simp add: finalizer_guarantee_def)
  from finalize_position_footprint_stable[OF _ this] assms(1) Some
  show ?thesis
    by (simp add: finalize_protects_def)
qed

subsection \<open>Removing blobs never grows the footprint\<close>

lemma finalize_position_protected_removed:
  assumes "blobs_removed repository_store repository_store'"
  shows "finalize_position_protected repository_store' position
          \<subseteq> finalize_position_protected repository_store position"
  using reachable_blobs_removed[OF assms] by (cases position) auto

lemma finalize_position_footprint_removed:
  assumes "blobs_removed repository_store repository_store'"
  shows "finalize_position_footprint repository_store' position
          \<subseteq> finalize_position_footprint repository_store position"
proof
  fix blob_name
  assume "blob_name \<in> finalize_position_footprint repository_store' position"
  then consider
      (results) "blob_name \<in> finalize_results_protects repository_store' position"
    | (expected) "blob_name \<in> finalize_expected_protects repository_store' position"
    | (protected) "blob_name \<in> finalize_position_protected repository_store' position"
    by (auto simp: finalize_position_footprint_def)
  then show "blob_name \<in> finalize_position_footprint repository_store position"
  proof cases
    case results
    then show ?thesis
      using blob_closure_removed[OF assms subset_refl]
      by (auto simp: finalize_position_footprint_def finalize_results_protects_def
          split: option.splits prod.splits)
  next
    case expected
    then obtain expected_generation repository_data where
      position: "finalize_position_expected position = Some expected_generation"
      and at': "repository_data_at repository_store' expected_generation = Some repository_data"
      and member: "blob_name \<in> (if expected_generation = empty_repo_gen then {}
                                  else {Index_generation_blob expected_generation})
                                 \<union> reachable_blobs repository_store' repository_data"
      by (auto simp: finalize_expected_protects_def split: option.splits)
    from repository_data_at_removed[OF assms at'] reachable_blobs_removed[OF assms] member position
    show ?thesis
      by (auto simp: finalize_position_footprint_def finalize_expected_protects_def)
  next
    case protected
    with finalize_position_protected_removed[OF assms]
    show ?thesis
      by (auto simp: finalize_position_footprint_def)
  qed
qed

lemma finalize_protects_removed:
  assumes "blobs_removed (finalize_store shared) repository_store'"
  shows "finalize_protects local (shared\<lparr>finalize_store := repository_store'\<rparr>)
           \<subseteq> finalize_protects local shared"
  using finalize_position_footprint_removed[OF assms]
  by (cases local) (auto simp: finalize_protects_def)

text \<open>The form the removal component's assumption takes.\<close>

lemma finalize_protects_shrink_on_removal:
  "finalize_protects local (shared\<lparr>finalize_store := delete_blobs_effect blob_names (finalize_store shared)\<rparr>)
     \<subseteq> finalize_protects local shared"
  by (rule finalize_protects_removed[OF delete_blobs_effect_removed])

subsection \<open>The footprint and the rely\<close>

text \<open>
  The three conjuncts of the rely that say that blobs stay are the footprint staying present: a
  step of the environment satisfies them exactly when it removes no blob of the footprint. With
  @{text finalize_protects_shrink_on_removal} this is what discharges the removal component's
  guarantee for the finalizer's blobs.
\<close>

lemma finalizer_rely_stays_iff_protects:
  "(rely_finalize_shard_results_stay local shared shared'
    \<and> rely_finalize_expected_stays local shared shared'
    \<and> rely_finalize_references_stay local shared shared')
   = (\<forall>blob_name \<in> finalize_protects local shared.
        finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None)"
proof (cases local)
  case None
  then show ?thesis
    by (simp add: finalize_protects_def rely_finalize_shard_results_stay_def
        rely_finalize_expected_stays_def rely_finalize_references_stay_def)
next
  case (Some position)
  show ?thesis
  proof
    assume rely: "rely_finalize_shard_results_stay local shared shared'
                  \<and> rely_finalize_expected_stays local shared shared'
                  \<and> rely_finalize_references_stay local shared shared'"
    show "\<forall>blob_name \<in> finalize_protects local shared.
            finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
    proof
      fix blob_name
      assume "blob_name \<in> finalize_protects local shared"
      with Some have "blob_name \<in> finalize_position_footprint (finalize_store shared) position"
        by (simp add: finalize_protects_def)
      then consider
          (results) "blob_name \<in> finalize_results_protects (finalize_store shared) position"
        | (expected) "blob_name \<in> finalize_expected_protects (finalize_store shared) position"
        | (protected) "blob_name \<in> finalize_position_protected (finalize_store shared) position"
        by (auto simp: finalize_position_footprint_def)
      then show "finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
      proof cases
        case results
        with rely Some show ?thesis
          by (auto simp: finalize_results_protects_def rely_finalize_shard_results_stay_def
              split: option.splits prod.splits)
      next
        case expected
        with rely Some show ?thesis
          by (auto simp: finalize_expected_protects_def rely_finalize_expected_stays_def
              split: option.splits if_splits)
      next
        case protected
        with rely Some show ?thesis
          by (auto simp: rely_finalize_references_stay_def)
      qed
    qed
  next
    assume stays: "\<forall>blob_name \<in> finalize_protects local shared.
                     finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
    with Some have stays': "\<forall>blob_name \<in> finalize_position_footprint (finalize_store shared) position.
                     finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None"
      by (simp add: finalize_protects_def)
    have "rely_finalize_shard_results_stay local shared shared'"
      using stays' Some
      by (auto simp: rely_finalize_shard_results_stay_def finalize_position_footprint_def
          finalize_results_protects_def)
    moreover have "rely_finalize_references_stay local shared shared'"
      using stays' Some
      by (auto simp: rely_finalize_references_stay_def finalize_position_footprint_def)
    moreover have "rely_finalize_expected_stays local shared shared'"
      unfolding rely_finalize_expected_stays_def
    proof (intro allI impI)
      fix other_position expected repository_data
      assume local: "local = Some other_position"
        and position: "finalize_position_expected other_position = Some expected"
        and at: "repository_data_at (finalize_store shared) expected = Some repository_data"
      from local Some have same: "other_position = position" by simp
      show "(expected \<noteq> empty_repo_gen \<longrightarrow> finalize_store shared' (Index_generation_blob expected) \<noteq> None)
            \<and> (\<forall>blob_name \<in> reachable_blobs (finalize_store shared) repository_data.
                 finalize_store shared blob_name \<noteq> None \<longrightarrow> finalize_store shared' blob_name \<noteq> None)"
      proof (intro conjI impI ballI)
        assume not_empty: "expected \<noteq> empty_repo_gen"
        have "Index_generation_blob expected \<in> finalize_position_footprint (finalize_store shared) position"
          using position at not_empty same
          by (auto simp: finalize_position_footprint_def finalize_expected_protects_def)
        moreover from root_blob_data[OF at not_empty]
        have "finalize_store shared (Index_generation_blob expected) \<noteq> None" by simp
        ultimately show "finalize_store shared' (Index_generation_blob expected) \<noteq> None"
          using stays' by blast
      next
        fix blob_name
        assume "blob_name \<in> reachable_blobs (finalize_store shared) repository_data"
          and present: "finalize_store shared blob_name \<noteq> None"
        then have "blob_name \<in> finalize_position_footprint (finalize_store shared) position"
          using position at same
          by (auto simp: finalize_position_footprint_def finalize_expected_protects_def)
        with stays' present show "finalize_store shared' blob_name \<noteq> None" by blast
      qed
    qed
    ultimately show "rely_finalize_shard_results_stay local shared shared'
                     \<and> rely_finalize_expected_stays local shared shared'
                     \<and> rely_finalize_references_stay local shared shared'" by blast
  qed
qed

end
