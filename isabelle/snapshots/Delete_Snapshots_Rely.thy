theory Delete_Snapshots_Rely
  imports Delete_Snapshots_Contract
begin

section \<open>The environment keeps the delete's guarantee\<close>

text \<open>
  The environment obligation of the framework: any step that satisfies the rely keeps the
  guarantee, whether or not the state is reachable. The rely says what survives: nothing is
  replaced, the blobs the delete reads and the blobs it builds a reference to are not removed, and
  no UUID the delete chose is used again. The lemmas below turn that into statements about the
  reference graph and about the clauses of the guarantee, which depend on the store only through the
  blobs that the data references.
\<close>

subsection \<open>Blobs that stay\<close>

text \<open>
  A store @{text repository_store'} follows @{text repository_store} with the write-once discipline:
  a present blob keeps its content or is removed.
\<close>

definition write_once ::
  "repository_blob_store \<Rightarrow> repository_blob_store \<Rightarrow> bool"
  where "write_once repository_store repository_store' =
    (\<forall>blob_name. repository_store blob_name \<noteq> None
       \<longrightarrow> repository_store' blob_name = repository_store blob_name
         \<or> repository_store' blob_name = None)"

text \<open>
  The blobs of a set that were present are present with the same content. This is what the data's
  clauses depend on.
\<close>

definition blobs_kept ::
  "blob_name set \<Rightarrow> repository_blob_store \<Rightarrow> repository_blob_store \<Rightarrow> bool"
  where "blobs_kept blob_names repository_store repository_store' =
    (\<forall>blob_name \<in> blob_names.
       repository_store blob_name \<noteq> None \<longrightarrow> repository_store' blob_name = repository_store blob_name)"

lemma blobs_kept_from_stay:
  assumes "write_once repository_store repository_store'"
    and "\<forall>blob_name \<in> blob_names.
           repository_store blob_name \<noteq> None \<longrightarrow> repository_store' blob_name \<noteq> None"
  shows "blobs_kept blob_names repository_store repository_store'"
  unfolding blobs_kept_def
proof (intro ballI impI)
  fix blob_name
  assume member: "blob_name \<in> blob_names" and present: "repository_store blob_name \<noteq> None"
  have "repository_store' blob_name = repository_store blob_name
        \<or> repository_store' blob_name = None"
    using assms(1)[unfolded write_once_def, rule_format, OF present] .
  moreover from assms(2) member present have "repository_store' blob_name \<noteq> None" by blast
  ultimately show "repository_store' blob_name = repository_store blob_name" by blast
qed

lemma blobs_kept_mono:
  "blobs_kept blob_names repository_store repository_store' \<Longrightarrow> blob_names' \<subseteq> blob_names
    \<Longrightarrow> blobs_kept blob_names' repository_store repository_store'"
  by (auto simp: blobs_kept_def)

subsection \<open>The reference graph under the rely\<close>

text \<open>
  Data whose references are present, and whose references the environment does not remove, still
  has the same references and they are still present.
\<close>

lemma reachable_stays:
  assumes "references_present repository_store repository_data"
    and "write_once repository_store repository_store'"
    and "\<forall>blob_name \<in> reachable_blobs repository_store repository_data.
           repository_store blob_name \<noteq> None \<longrightarrow> repository_store' blob_name \<noteq> None"
  shows "reachable_blobs repository_store' repository_data = reachable_blobs repository_store repository_data
         \<and> references_present repository_store' repository_data
         \<and> blobs_kept
               (reachable_blobs repository_store repository_data)
               repository_store
               repository_store'"
proof -
  have present: "\<forall>blob_name \<in> reachable_blobs repository_store repository_data.
                   repository_store blob_name \<noteq> None"
    using assms(1) by (auto simp: references_present_def present_blobs_def)
  from blobs_kept_from_stay[OF assms(2,3)] have kept:
    "blobs_kept
         (reachable_blobs repository_store repository_data)
         repository_store
         repository_store'" .
  have "\<forall>blob_name \<in> referenced_blobs repository_data.
          repository_store' blob_name = repository_store blob_name"
  proof
    fix blob_name
    assume "blob_name \<in> referenced_blobs repository_data"
    with referenced_blobs_reachable[of repository_data repository_store]
    have member: "blob_name \<in> reachable_blobs repository_store repository_data" by blast
    with present kept show "repository_store' blob_name = repository_store blob_name"
      by (auto simp: blobs_kept_def)
  qed
  from reachable_blobs_same[OF this] have same:
    "reachable_blobs repository_store' repository_data = reachable_blobs repository_store repository_data" .
  have "reachable_blobs repository_store' repository_data \<subseteq> present_blobs repository_store'"
  proof
    fix blob_name
    assume "blob_name \<in> reachable_blobs repository_store' repository_data"
    with same have member: "blob_name \<in> reachable_blobs repository_store repository_data" by simp
    with assms(1) have old: "blob_name \<in> present_blobs repository_store"
      by (auto simp: references_present_def)
    from present member have stored: "repository_store blob_name \<noteq> None" by blast
    from assms(3) member stored have "repository_store' blob_name \<noteq> None" by blast
    with kept member stored have "repository_store' blob_name = repository_store blob_name"
      by (auto simp: blobs_kept_def)
    with old show "blob_name \<in> present_blobs repository_store'" by (simp add: present_blobs_def)
  qed
  with same kept show ?thesis by (simp add: references_present_def)
qed

text \<open>The data a root blob holds does not change while the blob stays.\<close>

lemma data_at_stays:
  assumes "repository_data_at repository_store expected = Some repository_data"
    and "write_once repository_store repository_store'"
    and "expected \<noteq> empty_repo_gen \<longrightarrow> repository_store' (Index_generation_blob expected) \<noteq> None"
  shows "repository_data_at repository_store' expected = Some repository_data"
proof (cases "expected = empty_repo_gen")
  case True
  with assms(1) show ?thesis by (simp add: repository_data_at_def)
next
  case False
  from root_blob_data[OF assms(1) False] have blob:
    "repository_store (Index_generation_blob expected) = Some (Repository_data_blob repository_data)" .
  from assms(3) False have present: "repository_store' (Index_generation_blob expected) \<noteq> None" by simp
  from assms(2) blob present have
    "repository_store' (Index_generation_blob expected) = Some (Repository_data_blob repository_data)"
    by (auto simp: write_once_def)
  with False show ?thesis by (simp add: repository_data_at_def)
qed

text \<open>The expected generation stays intact, with the same data.\<close>

lemma intact_stays:
  assumes "intact repository_store expected"
    and "write_once repository_store repository_store'"
    and "expected \<noteq> empty_repo_gen \<longrightarrow> repository_store' (Index_generation_blob expected) \<noteq> None"
    and "\<forall>repository_data. repository_data_at repository_store expected = Some repository_data
           \<longrightarrow> (\<forall>blob_name \<in> reachable_blobs repository_store repository_data.
                 repository_store blob_name \<noteq> None \<longrightarrow> repository_store' blob_name \<noteq> None)"
  shows "intact repository_store' expected"
proof -
  from assms(1) obtain repository_data where
    data: "repository_data_at repository_store expected = Some repository_data"
    and refs: "references_present repository_store repository_data"
    by (auto simp: intact_def references_present_def)
  from data_at_stays[OF data assms(2,3)] have data':
    "repository_data_at repository_store' expected = Some repository_data" .
  from reachable_stays[OF refs assms(2)] assms(4) data
  have "references_present repository_store' repository_data" by blast
  with data' show ?thesis by (auto simp: intact_def references_present_def)
qed

subsection \<open>The clauses on the data stay\<close>

text \<open>
  The history of the data is sound in a store that keeps the blobs the data references: the blobs it
  mentions are shard generation blobs and shard-level @{text "snap-"} blobs the data references.
\<close>

lemma history_sound_stays:
  assumes "history_sound repository_store repository_data"
    and "blobs_kept (referenced_blobs repository_data) repository_store repository_store'"
  shows "history_sound repository_store' repository_data"
  unfolding history_sound_def
proof (intro ballI allI impI)
  fix snapshot index shard
  assume member: "snapshot \<in> snapshots repository_data"
    and covers: "(index, shard) \<in> snapshot_shards repository_data snapshot"
  from assms(1) member covers obtain uuid entries files where
    generation: "shard_generations repository_data index shard = Some (Shard_generation uuid)"
    and blob: "repository_store (Shard_generation_blob index shard uuid) = Some (Shard_generation_content entries)"
    and snapshot_blob: "repository_store (Shard_snapshot_blob index shard snapshot)
                          = Some (Shard_snapshot_content files)"
    and listed: "entry_includes entries (snapshot_name_of snapshot) files"
    unfolding history_sound_def by blast
  have "Shard_generation_blob index shard uuid \<in> referenced_blobs repository_data"
    using generation by (auto simp: referenced_blobs_def shard_generation_blobs_def)
  with assms(2) blob have blob': "repository_store' (Shard_generation_blob index shard uuid)
                                    = Some (Shard_generation_content entries)"
    by (auto simp: blobs_kept_def)
  have "Shard_snapshot_blob index shard snapshot \<in> referenced_blobs repository_data"
    using member covers by (auto simp: referenced_blobs_def snapshot_references_def)
  with assms(2) snapshot_blob have snapshot_blob': "repository_store' (Shard_snapshot_blob
                                                                           index
                                                                           shard
                                                                           snapshot)
                                                    =
                                                     Some (Shard_snapshot_content files)"
    by (auto simp: blobs_kept_def)
  show "\<exists>uuid entries files.
          shard_generations repository_data index shard = Some (Shard_generation uuid)
          \<and> repository_store' (Shard_generation_blob index shard uuid) = Some (Shard_generation_content entries)
          \<and> repository_store' (Shard_snapshot_blob index shard snapshot) = Some (Shard_snapshot_content files)
          \<and> entry_includes entries (snapshot_name_of snapshot) files"
    using generation blob' snapshot_blob' listed by blast
qed

lemma delete_data_sound_stays:
  assumes "delete_data_sound repository_store repository_data"
    and "blobs_kept (referenced_blobs repository_data) repository_store repository_store'"
  shows "delete_data_sound repository_store' repository_data"
  using assms history_sound_stays by (auto simp: delete_data_sound_def)

lemma old_shard_entries_stays:
  assumes "old_shard_entries repository_store repository_data index shard entries"
    and "blobs_kept (referenced_blobs repository_data) repository_store repository_store'"
  shows "old_shard_entries repository_store' repository_data index shard entries"
proof -
  from assms(1) show ?thesis
  proof (unfold old_shard_entries_def, elim disjE exE conjE)
    assume "shard_generations repository_data index shard = Some New_shard_generation" "entries_empty entries"
    then show "(shard_generations repository_data index shard = Some New_shard_generation
                \<and> entries_empty entries)
               \<or> (\<exists>uuid. shard_generations repository_data index shard = Some (Shard_generation uuid)
                         \<and> repository_store' (Shard_generation_blob index shard uuid)
                             = Some (Shard_generation_content entries))"
      by blast
  next
    fix uuid
    assume generation: "shard_generations repository_data index shard = Some (Shard_generation uuid)"
      and blob: "repository_store (Shard_generation_blob index shard uuid)
                   = Some (Shard_generation_content entries)"
    have "Shard_generation_blob index shard uuid \<in> referenced_blobs repository_data"
      using generation by (auto simp: referenced_blobs_def shard_generation_blobs_def)
    with assms(2) blob have "repository_store' (Shard_generation_blob index shard uuid)
                               = Some (Shard_generation_content entries)"
      by (auto simp: blobs_kept_def)
    with generation show "(shard_generations repository_data index shard = Some New_shard_generation
                           \<and> entries_empty entries)
                          \<or> (\<exists>uuid. shard_generations repository_data index shard = Some (Shard_generation uuid)
                                    \<and> repository_store' (Shard_generation_blob index shard uuid)
                                        = Some (Shard_generation_content entries))"
      by blast
  qed
qed

text \<open>
  What the delete did to a shard stays true when the blobs of the old data are kept and the new shard
  generation blob, which holds the entries it kept, is kept.
\<close>

lemma rewrite_matches_stays:
  assumes "rewrite_matches repository_store old removed index shard update retained"
    and "blobs_kept (referenced_blobs old) repository_store repository_store'"
    and "\<forall>uuid. update = Updated_shard_generation uuid
            \<longrightarrow> repository_store' (Shard_generation_blob index shard uuid)
                = repository_store (Shard_generation_blob index shard uuid)"
  shows "rewrite_matches repository_store' old removed index shard update retained"
proof -
  from assms(1) obtain entries where
    old_entries: "old_shard_entries repository_store old index shard entries"
    and retained: "retained = retain_entries (surviving_names old removed index) entries"
    and result: "case update of
            Updated_shard_generation uuid \<Rightarrow>
              \<not> entries_empty retained
            \<and> repository_store (Shard_generation_blob index shard uuid)
                = Some (Shard_generation_content retained)
          | Deleted_shard_generation \<Rightarrow> entries_empty retained"
    by (auto simp: rewrite_matches_def)
  from old_shard_entries_stays[OF old_entries assms(2)]
  have
    "old_shard_entries repository_store' old index shard entries" .
  moreover have "case update of
            Updated_shard_generation uuid \<Rightarrow>
              \<not> entries_empty retained
            \<and> repository_store' (Shard_generation_blob index shard uuid)
                = Some (Shard_generation_content retained)
          | Deleted_shard_generation \<Rightarrow> entries_empty retained"
    using result assms(3) by (cases update) auto
  ultimately show ?thesis using retained by (auto simp: rewrite_matches_def)
qed

text \<open>The removal list stays unreferenced when what the new data reaches is unchanged.\<close>

lemma removals_unreferenced_stays:
  "reachable_blobs repository_store' new_data = reachable_blobs repository_store new_data
    \<Longrightarrow> removals_unreferenced repository_store new_data removals
    \<Longrightarrow> removals_unreferenced repository_store' new_data removals"
  by (simp add: removals_unreferenced_def)

subsection \<open>The positions\<close>

text \<open>
  The positions before the data is built, as far as the expected generation: it stays intact, the
  data of the expected generation is the same and stays sound.
\<close>

lemma early_position_stays:
  assumes ok: "targets \<noteq> {}
               \<and> intact (delete_store shared) expected
               \<and> (\<forall>old. repository_data_at (delete_store shared) expected = Some old
                     \<longrightarrow> targets \<subseteq> snapshots old \<and> delete_data_sound (delete_store shared) old)"
    and once: "rely_delete_blobs_write_once shared shared'"
    and expected: "rely_delete_expected_stays (Some position) shared shared'"
    and position: "delete_position_expected position = Some expected"
  shows "targets \<noteq> {}
         \<and> intact (delete_store shared') expected
         \<and> (\<forall>old. repository_data_at (delete_store shared') expected = Some old
               \<longrightarrow> targets \<subseteq> snapshots old \<and> delete_data_sound (delete_store shared') old)"
proof -
  from once have once': "write_once (delete_store shared) (delete_store shared')"
    by (simp add: rely_delete_blobs_write_once_def write_once_def)
  from ok have nonempty: "targets \<noteq> {}" and intact: "intact (delete_store shared) expected"
    and sound: "\<forall>old. repository_data_at (delete_store shared) expected = Some old
                  \<longrightarrow> targets \<subseteq> snapshots old \<and> delete_data_sound (delete_store shared) old"
    by blast+
  from expected position have stays:
    "\<forall>old. repository_data_at (delete_store shared) expected = Some old
       \<longrightarrow> (expected \<noteq> empty_repo_gen \<longrightarrow> delete_store shared' (Index_generation_blob expected) \<noteq> None)
         \<and> (\<forall>blob_name \<in> reachable_blobs (delete_store shared) old.
              delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None)"
    by (simp add: rely_delete_expected_stays_def)
  from intact obtain old where data: "repository_data_at (delete_store shared) expected = Some old"
    and refs: "references_present (delete_store shared) old"
    by (auto simp: intact_def references_present_def)
  from stays data have root: "expected \<noteq> empty_repo_gen
      \<longrightarrow> delete_store shared' (Index_generation_blob expected) \<noteq> None" by blast
  from intact_stays[OF intact once' root] stays have intact':
    "intact (delete_store shared') expected" by blast
  from data_at_stays[OF data once' root] have data':
    "repository_data_at (delete_store shared') expected = Some old" .
  from reachable_stays[OF refs once'] stays data have kept:
    "blobs_kept
         (reachable_blobs (delete_store shared) old)
         (delete_store shared)
         (delete_store shared')"
    by blast
  from sound data have "targets \<subseteq> snapshots old" "delete_data_sound (delete_store shared) old" by blast+
  from delete_data_sound_stays[OF this(2) blobs_kept_mono[OF kept referenced_blobs_reachable]]
  have sound': "delete_data_sound (delete_store shared') old" .
  have "\<forall>old'. repository_data_at (delete_store shared') expected = Some old'
          \<longrightarrow> targets \<subseteq> snapshots old' \<and> delete_data_sound (delete_store shared') old'"
    using data' sound' \<open>targets \<subseteq> snapshots old\<close> by auto
  with nonempty intact' show ?thesis by blast
qed

lemma delete_list_uuids_used_rely:
  assumes "delete_list_uuids_used shared run rewrite_map" and "rely_delete_fresh shared shared'"
  shows "delete_list_uuids_used shared' run rewrite_map"
  using assms by (auto simp: delete_list_uuids_used_def rely_delete_fresh_def)

lemma delete_position_ok_emit_rely:
  assumes "delete_position_ok shared (Emit_removal_list run rewrite_map new_data published removals)"
    and "rely_delete_fresh shared shared'"
  shows "delete_position_ok shared' (Emit_removal_list run rewrite_map new_data published removals)"
proof -
  from assms(1) have used: "delete_list_uuids_used shared run rewrite_map"
    by (simp add: delete_position_ok.simps)
  from delete_list_uuids_used_rely[OF used assms(2)] assms(1)
  show ?thesis
    by (auto simp: delete_position_ok.simps)
qed

lemma delete_position_ok_after_rely:
  assumes "delete_position_ok shared position"
    and "local = Some position"
    and "delete_rely local shared shared'"
  shows "delete_position_ok shared' position"
proof -
  from assms(3) have expected_stays: "rely_delete_expected_stays local shared shared'"
    and references_stay: "rely_delete_references_stay local shared shared'"
    and once: "rely_delete_blobs_write_once shared shared'"
    and fresh: "rely_delete_fresh shared shared'"
    by (simp_all add: delete_rely_def)
  from once have once': "write_once (delete_store shared) (delete_store shared')"
    by (simp add: rely_delete_blobs_write_once_def write_once_def)
  from references_stay assms(2) have protected:
    "\<forall>blob_name \<in> delete_position_protected (delete_store shared) position.
       delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None"
    by (simp add: rely_delete_references_stay_def)
  from fresh have chosen: "chosen_uuids shared \<subseteq> chosen_uuids shared'"
    by (simp add: rely_delete_fresh_def)
  have listing_stays: "\<And>key names. listing_ok shared key names \<Longrightarrow> listing_ok shared' key names"
    using chosen by (auto simp: listing_ok_def)
  show ?thesis
  proof (cases position)
    case (List_root_blobs targets expected)
    have ok: "targets \<noteq> {}
              \<and> intact (delete_store shared) expected
              \<and> (\<forall>old. repository_data_at (delete_store shared) expected = Some old
                    \<longrightarrow> targets \<subseteq> snapshots old \<and> delete_data_sound (delete_store shared) old)"
      using assms(1) List_root_blobs by simp
    have exp: "rely_delete_expected_stays (Some position) shared shared'"
      using expected_stays assms(2) by simp
    have pe: "delete_position_expected position = Some expected" using List_root_blobs by simp
    from early_position_stays[OF ok once exp pe] show ?thesis by (simp add: List_root_blobs)
  next
    case (Read_old_data targets expected root_blobs)
    have ok: "targets \<noteq> {}
              \<and> intact (delete_store shared) expected
              \<and> (\<forall>old. repository_data_at (delete_store shared) expected = Some old
                    \<longrightarrow> targets \<subseteq> snapshots old \<and> delete_data_sound (delete_store shared) old)"
      using assms(1) Read_old_data by simp
    have exp: "rely_delete_expected_stays (Some position) shared shared'"
      using expected_stays assms(2) by simp
    have pe: "delete_position_expected position = Some expected" using Read_old_data by simp
    from early_position_stays[OF ok once exp pe] show ?thesis by (simp add: Read_old_data)
  next
    case (List_index_containers targets expected root_blobs old)
    from assms(1) have
      nonempty: "targets \<noteq> {}" and member: "targets \<subseteq> snapshots old"
      and data: "repository_data_at (delete_store shared) expected = Some old"
      and refs: "references_present (delete_store shared) old"
      and sound: "delete_data_sound (delete_store shared) old"
      unfolding List_index_containers delete_position_ok.simps by blast+
    from expected_stays assms(2) List_index_containers data
    have stays:
      "(expected \<noteq> empty_repo_gen \<longrightarrow> delete_store shared' (Index_generation_blob expected) \<noteq> None)
       \<and> (\<forall>blob_name \<in> reachable_blobs (delete_store shared) old.
            delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None)"
      by (simp add: rely_delete_expected_stays_def)
    from data_at_stays[OF data once'] stays have data':
      "repository_data_at (delete_store shared') expected = Some old" by blast
    from reachable_stays[OF refs once'] stays have refs': "references_present (delete_store shared') old"
      and kept: "blobs_kept
                     (reachable_blobs (delete_store shared) old)
                     (delete_store shared)
                     (delete_store shared')"
      by blast+
    from delete_data_sound_stays[OF sound blobs_kept_mono[OF kept referenced_blobs_reachable]]
    have sound': "delete_data_sound (delete_store shared') old" .
    show ?thesis using nonempty member data' refs' sound' by (simp add: List_index_containers)
  next
    case (Rewrite_shards run rewrite_map)
    from assms(1) have
      nonempty: "run_targets run \<noteq> {}" and member: "run_targets run \<subseteq> snapshots (run_old run)"
      and data: "repository_data_at (delete_store shared) (run_expected run) = Some (run_old run)"
      and refs: "references_present (delete_store shared) (run_old run)"
      and sound: "delete_data_sound (delete_store shared) (run_old run)"
      and complete: "\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run). rewrite_map key \<noteq> None"
      and progress: "\<forall>key progress. rewrite_map key = Some progress
           \<longrightarrow> key \<in> shards_to_rewrite (run_old run) (run_targets run)
             \<and> shard_progress_ok shared run key progress"
      unfolding Rewrite_shards delete_position_ok.simps by blast+
    from expected_stays assms(2) Rewrite_shards data
    have stays:
      "(run_expected run \<noteq> empty_repo_gen
          \<longrightarrow> delete_store shared' (Index_generation_blob (run_expected run)) \<noteq> None)
       \<and> (\<forall>blob_name \<in> reachable_blobs (delete_store shared) (run_old run).
            delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None)"
      by (simp add: rely_delete_expected_stays_def)
    from data_at_stays[OF data once'] stays have data':
      "repository_data_at (delete_store shared') (run_expected run) = Some (run_old run)" by blast
    from reachable_stays[OF refs once'] stays have refs':
      "references_present (delete_store shared') (run_old run)"
      and kept: "blobs_kept
                     (reachable_blobs (delete_store shared) (run_old run))
                     (delete_store shared)
                     (delete_store shared')"
      by blast+
    have kept_referenced: "blobs_kept
                               (referenced_blobs (run_old run))
                               (delete_store shared)
                               (delete_store shared')"
      by (rule blobs_kept_mono[OF kept referenced_blobs_reachable])
    from delete_data_sound_stays[OF sound kept_referenced]
    have sound': "delete_data_sound (delete_store shared') (run_old run)" .
    have progress': "\<forall>key progress. rewrite_map key = Some progress
           \<longrightarrow> key \<in> shards_to_rewrite (run_old run) (run_targets run)
             \<and> shard_progress_ok shared' run key progress"
    proof (intro allI impI)
      fix key progress
      assume rewrite: "rewrite_map key = Some progress"
      with progress have key: "key \<in> shards_to_rewrite (run_old run) (run_targets run)"
        and ok: "shard_progress_ok shared run key progress" by blast+
      have "shard_progress_ok shared' run key progress"
      proof (cases progress)
        case Shard_to_list
        then show ?thesis by simp
      next
        case (Shard_listed names)
        with ok show ?thesis using listing_stays by simp
      next
        case (Shard_read names entries)
        with ok have listing: "listing_ok shared key names"
          and entries: "old_shard_entries
                            (delete_store shared)
                            (run_old run)
                            (fst key)
                            (snd key)
                            entries"
          and nonempty: "\<not> entries_empty (retain_entries
                           (surviving_names (run_old run) (run_targets run) (fst key)) entries)"
          by simp_all
        from old_shard_entries_stays[OF entries kept_referenced]
        have "old_shard_entries (delete_store shared') (run_old run) (fst key) (snd key) entries" .
        with Shard_read listing_stays[OF listing] nonempty
        show ?thesis by simp
      next
        case (Shard_rewritten update retained blobs)
        with ok obtain names where listing: "listing_ok shared key names"
          and matches: "rewrite_matches
                            (delete_store shared)
                            (run_old run)
                            (run_targets run)
                            (fst key)
                            (snd key)
                            update
                            retained"
          and blobs: "blobs = shard_removal_blobs
                                  (index_snapshots (run_old run) (fst key) - run_targets run)
                                  retained
                                  names"
          and fresh_names: "\<forall>uuid. update = Updated_shard_generation uuid
               \<longrightarrow> Shard_generation_blob (fst key) (snd key) uuid \<notin> names \<and> uuid \<in> chosen_uuids shared"
          by auto
        have written: "\<forall>uuid. update = Updated_shard_generation uuid
              \<longrightarrow> delete_store shared' (Shard_generation_blob (fst key) (snd key) uuid)
                  = delete_store shared (Shard_generation_blob (fst key) (snd key) uuid)"
        proof (intro allI impI)
          fix uuid
          assume update: "update = Updated_shard_generation uuid"
          with matches have present: "delete_store shared (Shard_generation_blob
                                                               (fst key)
                                                               (snd key)
                                                               uuid) \<noteq> None"
            by (auto simp: rewrite_matches_def)
          have "Shard_generation_blob (fst key) (snd key) uuid
                  \<in> delete_position_protected (delete_store shared) position"
            using Shard_rewritten rewrite Rewrite_shards update
            by (cases key) (auto simp: written_shard_generation_blobs_def rewrite_updates_def)
          with protected present have "delete_store shared' (Shard_generation_blob
                                                                 (fst key)
                                                                 (snd key)
                                                                 uuid) \<noteq> None"
            by blast
          with once' present show "delete_store shared' (Shard_generation_blob
                                                             (fst key)
                                                             (snd key)
                                                             uuid)
                                   =
                                    delete_store shared (Shard_generation_blob
                                                             (fst key)
                                                             (snd key)
                                                             uuid)"
            by (auto simp: write_once_def)
        qed
        from rewrite_matches_stays[OF matches kept_referenced written]
        have
          "rewrite_matches
               (delete_store shared')
               (run_old run)
               (run_targets run)
               (fst key)
               (snd key)
               update
               retained" .
        have listing': "listing_ok shared' key names" by (rule listing_stays[OF listing])
        have matches': "rewrite_matches
                            (delete_store shared')
                            (run_old run)
                            (run_targets run)
                            (fst key)
                            (snd key)
                            update
                            retained" by fact
        have fresh_names': "\<forall>uuid. update = Updated_shard_generation uuid
                      \<longrightarrow> Shard_generation_blob (fst key) (snd key) uuid \<notin> names
                        \<and> uuid \<in> chosen_uuids shared'"
          using fresh_names chosen by blast
        have "\<exists>names. listing_ok shared' key names
                      \<and> rewrite_matches
                            (delete_store shared')
                            (run_old run)
                            (run_targets run)
                            (fst key)
                            (snd key)
                            update
                            retained
                      \<and> blobs = shard_removal_blobs
                                    (index_snapshots (run_old run) (fst key) - run_targets run)
                                    retained
                                    names
                      \<and> (\<forall>uuid. update = Updated_shard_generation uuid
                            \<longrightarrow> Shard_generation_blob (fst key) (snd key) uuid \<notin> names
                              \<and> uuid \<in> chosen_uuids shared')"
          by (intro exI[of _ names] conjI) fact+
        then show ?thesis by (simp add: Shard_rewritten)
      qed
      with key show "key \<in> shards_to_rewrite (run_old run) (run_targets run)
                     \<and> shard_progress_ok shared' run key progress" by blast
    qed
    show ?thesis
      using nonempty member data' refs' sound' complete progress' by (simp add: Rewrite_shards)
  next
    case (Await_publication run rewrite_map new_data)
    from assms(1) have
      member: "run_targets run \<subseteq> snapshots (run_old run)"
      and names: "inj_on snapshot_name_of (snapshots new_data)"
      and complete: "\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run). rewrite_map key \<noteq> None"
      and rewritten: "shards_rewritten rewrite_map"
      and in_shards: "rewrite_blobs_in_shards rewrite_map"
      and used: "delete_list_uuids_used shared run rewrite_map"
      and new: "new_data
                = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
      and refs: "references_present (delete_store shared) new_data"
      and history: "history_sound (delete_store shared) new_data"
      and removals: "\<forall>published preserved. removals_unreferenced
                                               (delete_store shared)
                                               new_data
                                               (delete_removals
                                                    run
                                                    rewrite_map
                                                    new_data
                                                    published
                                                    preserved)"
      unfolding Await_publication delete_position_ok.simps by blast+
    from protected Await_publication have reach:
      "\<forall>blob_name \<in> reachable_blobs (delete_store shared) new_data.
         delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None" by simp
    from reachable_stays[OF refs once' reach]
    have same: "reachable_blobs (delete_store shared') new_data = reachable_blobs (delete_store shared) new_data"
      and refs': "references_present (delete_store shared') new_data"
      and kept: "blobs_kept
                     (reachable_blobs (delete_store shared) new_data)
                     (delete_store shared)
                     (delete_store shared')"
      by blast+
    from history_sound_stays[OF history blobs_kept_mono[OF kept referenced_blobs_reachable]]
    have history': "history_sound (delete_store shared') new_data" .
    from removals have "\<forall>published preserved. removals_unreferenced
                                                  (delete_store shared')
                                                  new_data
                                                  (delete_removals
                                                       run
                                                       rewrite_map
                                                       new_data
                                                       published
                                                       preserved)"
      using removals_unreferenced_stays[OF same] by blast
    with member names complete rewritten in_shards delete_list_uuids_used_rely[OF used fresh] new refs' history'
    show ?thesis by (simp add: Await_publication)
  next
    case (Report_deleted run rewrite_map new_data published removals)
    from assms(1) have
      positive: "empty_repo_gen < published" "run_expected run < published"
      and blob: "delete_store shared (Index_generation_blob published) = Some (Repository_data_blob new_data)"
      and member: "run_targets run \<subseteq> snapshots (run_old run)"
      and names: "inj_on snapshot_name_of (snapshots new_data)"
      and complete: "\<forall>key \<in> shards_to_rewrite (run_old run) (run_targets run). rewrite_map key \<noteq> None"
      and rewritten: "shards_rewritten rewrite_map"
      and in_shards: "rewrite_blobs_in_shards rewrite_map"
      and used: "delete_list_uuids_used shared run rewrite_map"
      and new: "new_data
                = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
      and refs: "references_present (delete_store shared) new_data"
      and history: "history_sound (delete_store shared) new_data"
      and list: "\<exists>preserved. removals = delete_removals run rewrite_map new_data published preserved"
      and unreferenced: "removals_unreferenced (delete_store shared) new_data removals"
      unfolding Report_deleted delete_position_ok.simps by blast+
    from protected Report_deleted blob have
      reach: "\<forall>blob_name \<in> reachable_blobs (delete_store shared) new_data.
         delete_store shared blob_name \<noteq> None \<longrightarrow> delete_store shared' blob_name \<noteq> None"
      and root: "delete_store shared' (Index_generation_blob published) \<noteq> None" by auto
    from once' blob root have blob':
      "delete_store shared' (Index_generation_blob published) = Some (Repository_data_blob new_data)"
      by (auto simp: write_once_def)
    from reachable_stays[OF refs once' reach]
    have same: "reachable_blobs (delete_store shared') new_data = reachable_blobs (delete_store shared) new_data"
      and refs': "references_present (delete_store shared') new_data"
      and kept: "blobs_kept
                     (reachable_blobs (delete_store shared) new_data)
                     (delete_store shared)
                     (delete_store shared')"
      by blast+
    from history_sound_stays[OF history blobs_kept_mono[OF kept referenced_blobs_reachable]]
    have history': "history_sound (delete_store shared') new_data" .
    from removals_unreferenced_stays[OF same unreferenced]
    have
      "removals_unreferenced (delete_store shared') new_data removals" .
    with positive blob' member names complete rewritten in_shards delete_list_uuids_used_rely[OF used fresh] new refs' history' list
    show ?thesis
      by (simp add: Report_deleted)
  next
    case (Emit_removal_list run rewrite_map new_data published removals)
    note p = Emit_removal_list
    from assms(1) have ok: "delete_position_ok shared (Emit_removal_list
                                                           run
                                                           rewrite_map
                                                           new_data
                                                           published
                                                           removals)"
      by (simp only: p)
    show ?thesis by (simp only: p) (rule delete_position_ok_emit_rely[OF ok fresh])
  qed
qed

subsection \<open>The environment obligation\<close>

lemma delete_guarantee_after_rely:
  assumes "delete_guarantee local shared" and "delete_rely local shared shared'"
  shows "delete_guarantee local shared'"
proof -
  from assms(2) have fresh: "rely_delete_fresh shared shared'"
    by (simp add: delete_rely_def)
  from assms(1) have overwritten: "\<not> overwrote_blob shared"
    and positions: "\<forall>position. local = Some position \<longrightarrow> delete_position_ok shared position"
    by (simp_all add: delete_guarantee_def)
  from fresh overwritten have "\<not> overwrote_blob shared'"
    by (auto simp: rely_delete_fresh_def)
  moreover from fresh have "delete_uuid_blobs_used shared'"
    by (auto simp: rely_delete_fresh_def delete_uuid_blobs_used_def)
  moreover have "\<forall>position. local = Some position \<longrightarrow> delete_position_ok shared' position"
    using positions delete_position_ok_after_rely[OF _ _ assms(2)] by blast
  ultimately show ?thesis by (simp add: delete_guarantee_def)
qed

end
