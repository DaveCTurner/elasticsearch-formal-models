theory Repository_Data_Footprints
  imports Repository_Data_References
begin

section \<open>Facts about footprints over a changing store\<close>

text \<open>
  The lemmas that the footprints of the components share. A footprint is a set of blob names that
  a component computes from its own state and the blob store. It reads the store only through
  the content of a few blobs: the root blob that holds the data of a generation, and the shard
  generation and shard snapshot blobs that name data blobs. Three kinds of change to the store
  matter. Blobs are removed (a removal task). A step of the environment that satisfies a rely
  leaves the blobs a footprint names present with their content. A step of a component writes one
  blob, which changes the footprint only if the blob is one the footprint reads.
\<close>

subsection \<open>Removal\<close>

text \<open>The store after a removal: every blob keeps its content or is gone, and none appears.\<close>

definition blobs_removed :: "repository_blob_store \<Rightarrow> repository_blob_store \<Rightarrow> bool"
  where "blobs_removed repository_store repository_store' =
    (\<forall>blob_name. repository_store' blob_name = repository_store blob_name
                 \<or> repository_store' blob_name = None)"

lemma delete_blobs_effect_removed:
  "blobs_removed repository_store (delete_blobs_effect blob_names repository_store)"
  by (simp add: blobs_removed_def delete_blobs_effect_def)

lemma blob_children_same_content:
  assumes "repository_store' blob_name = repository_store blob_name"
  shows "blob_children repository_store' blob_name = blob_children repository_store blob_name"
  using assms by (cases blob_name) (simp_all add: blob_children_def)

lemma blob_children_removed:
  assumes "blobs_removed repository_store repository_store'"
  shows "blob_children repository_store' blob_name \<subseteq> blob_children repository_store blob_name"
proof (cases "repository_store' blob_name = repository_store blob_name")
  case True
  then have "blob_children repository_store' blob_name = blob_children repository_store blob_name"
    by (rule blob_children_same_content)
  then show ?thesis by simp
next
  case False
  with assms have "repository_store' blob_name = None" by (auto simp: blobs_removed_def)
  then show ?thesis by (cases blob_name) (simp_all add: blob_children_def)
qed

lemma blob_closure_removed:
  assumes "blobs_removed repository_store repository_store'" and "roots' \<subseteq> roots"
  shows "blob_closure repository_store' roots' \<subseteq> blob_closure repository_store roots"
proof
  fix blob_name
  assume "blob_name \<in> blob_closure repository_store' roots'"
  then consider (root) "blob_name \<in> roots'"
    | (child) root where "root \<in> roots'" "blob_name \<in> blob_children repository_store' root"
    by (auto simp: blob_closure_def)
  then show "blob_name \<in> blob_closure repository_store roots"
  proof cases
    case root
    with assms(2) show ?thesis by (auto simp: blob_closure_def)
  next
    case child
    with blob_children_removed[OF assms(1)] assms(2)
    show ?thesis
      by (auto simp: blob_closure_def)
  qed
qed

lemma reachable_blobs_removed:
  assumes "blobs_removed repository_store repository_store'"
  shows "reachable_blobs repository_store' repository_data \<subseteq> reachable_blobs repository_store repository_data"
  unfolding reachable_blobs_def using blob_closure_removed[OF assms subset_refl] .

lemma repository_data_at_removed:
  assumes "blobs_removed repository_store repository_store'"
    and "repository_data_at repository_store' root_generation = Some repository_data"
  shows "repository_data_at repository_store root_generation = Some repository_data"
proof (cases "root_generation = empty_repo_gen")
  case True
  with assms(2) show ?thesis by (simp add: repository_data_at_def)
next
  case False
  with assms(2) have "repository_store' (Index_generation_blob root_generation)
                       = Some (Repository_data_blob repository_data)"
    by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
  moreover from assms(1) have "repository_store' (Index_generation_blob root_generation)
                                = repository_store (Index_generation_blob root_generation)
                               \<or> repository_store' (Index_generation_blob root_generation) = None"
    by (simp add: blobs_removed_def)
  ultimately have "repository_store (Index_generation_blob root_generation)
                    = Some (Repository_data_blob repository_data)" by auto
  with False show ?thesis by (simp add: repository_data_at_def)
qed

subsection \<open>A change that leaves the shard blobs alone\<close>

text \<open>
  A write of a blob that is in no shard container (a root blob, a metadata blob) changes no
  @{const blob_children}: only shard blobs name other blobs.
\<close>

lemma blob_children_same_outside_shards:
  assumes "\<forall>blob_name. blob_shard blob_name \<noteq> None \<longrightarrow> repository_store' blob_name = repository_store blob_name"
  shows "blob_children repository_store' blob_name = blob_children repository_store blob_name"
proof (cases blob_name)
  case (Shard_generation_blob index shard uuid)
  with assms show ?thesis by (auto simp: blob_children_def)
next
  case (Shard_snapshot_blob index shard snapshot)
  with assms show ?thesis by (auto simp: blob_children_def)
qed (simp_all add: blob_children_def)

lemma blob_closure_same_outside_shards:
  assumes "\<forall>blob_name. blob_shard blob_name \<noteq> None \<longrightarrow> repository_store' blob_name = repository_store blob_name"
  shows "blob_closure repository_store' roots = blob_closure repository_store roots"
  using blob_children_same_outside_shards[OF assms] by (simp add: blob_closure_def)

lemma reachable_blobs_same_outside_shards:
  assumes "\<forall>blob_name. blob_shard blob_name \<noteq> None \<longrightarrow> repository_store' blob_name = repository_store blob_name"
  shows "reachable_blobs repository_store' repository_data = reachable_blobs repository_store repository_data"
  unfolding reachable_blobs_def using blob_closure_same_outside_shards[OF assms] .

lemma repository_data_at_same_root:
  assumes "root_generation \<noteq> empty_repo_gen \<longrightarrow>
             repository_store' (Index_generation_blob root_generation)
             = repository_store (Index_generation_blob root_generation)"
  shows "repository_data_at repository_store' root_generation = repository_data_at repository_store root_generation"
  using assms by (auto simp: repository_data_at_def)

lemma blob_closure_union:
  "blob_closure repository_store (roots \<union> other_roots) =
    blob_closure repository_store roots \<union> blob_closure repository_store other_roots"
  by (auto simp: blob_closure_def)

lemma blob_closure_mono:
  assumes "roots \<subseteq> roots'"
  shows "blob_closure repository_store roots \<subseteq> blob_closure repository_store roots'"
  using assms by (auto simp: blob_closure_def)

text \<open>The metadata blobs of a snapshot name no blob, so they are their own closure.\<close>

lemma blob_closure_metadata:
  "blob_closure repository_store (snapshot_metadata_blobs snapshot metas)
    = snapshot_metadata_blobs snapshot metas"
  by (auto simp: blob_closure_def snapshot_metadata_blobs_def blob_children_def)

lemma blob_shard_metadata:
  "blob_name \<in> snapshot_metadata_blobs snapshot metas \<Longrightarrow> blob_shard blob_name = None"
  by (auto simp: snapshot_metadata_blobs_def)

lemma blob_closure_same:
  assumes "\<forall>blob_name \<in> roots. repository_store' blob_name = repository_store blob_name"
  shows "blob_closure repository_store' roots = blob_closure repository_store roots"
proof -
  have "(\<Union>root \<in> roots. blob_children repository_store' root)
        = (\<Union>root \<in> roots. blob_children repository_store root)"
  proof (rule SUP_cong[OF refl])
    fix root
    assume "root \<in> roots"
    with assms have "repository_store' root = repository_store root" by blast
    then show "blob_children repository_store' root = blob_children repository_store root"
      by (rule blob_children_same_content)
  qed
  then show ?thesis by (simp add: blob_closure_def)
qed

subsection \<open>A step of the environment that keeps what is named\<close>

text \<open>
  Every rely of the components says that a blob the component relies on, if present, stays
  present, and that no present blob changes its content. Together they give that a blob that the
  footprint names and that is present keeps its content.
\<close>

definition blobs_write_once :: "repository_blob_store \<Rightarrow> repository_blob_store \<Rightarrow> bool"
  where "blobs_write_once repository_store repository_store' =
    (\<forall>blob_name. repository_store blob_name \<noteq> None
       \<longrightarrow> repository_store' blob_name = repository_store blob_name
         \<or> repository_store' blob_name = None)"

lemma blobs_write_once_kept:
  assumes "blobs_write_once repository_store repository_store'"
    and "repository_store blob_name \<noteq> None" and "repository_store' blob_name \<noteq> None"
  shows "repository_store' blob_name = repository_store blob_name"
  using assms by (auto simp: blobs_write_once_def)

text \<open>
  The closure of a set of present roots is the same after a step that keeps the roots. The blobs
  below the roots are data blobs, which name nothing, so only the content of the roots counts.
\<close>

lemma blob_closure_stable:
  assumes "blobs_write_once repository_store repository_store'"
    and "roots \<subseteq> present_blobs repository_store"
    and "\<forall>blob_name \<in> roots. repository_store' blob_name \<noteq> None"
  shows "blob_closure repository_store' roots = blob_closure repository_store roots"
proof (rule blob_closure_same)
  show "\<forall>blob_name \<in> roots. repository_store' blob_name = repository_store blob_name"
  proof
    fix blob_name
    assume "blob_name \<in> roots"
    with assms show "repository_store' blob_name = repository_store blob_name"
      by (intro blobs_write_once_kept) (auto simp: present_blobs_def)
  qed
qed

text \<open>
  What a data reaches is the same after a step that keeps the blobs it references, when they are
  present.
\<close>

lemma reachable_blobs_stable:
  assumes "blobs_write_once repository_store repository_store'"
    and "references_present repository_store repository_data"
    and "\<forall>blob_name \<in> reachable_blobs repository_store repository_data.
           repository_store blob_name \<noteq> None \<longrightarrow> repository_store' blob_name \<noteq> None"
  shows "reachable_blobs repository_store' repository_data
         = reachable_blobs repository_store repository_data"
proof (rule reachable_blobs_same)
  show "\<forall>blob_name \<in> referenced_blobs repository_data.
          repository_store' blob_name = repository_store blob_name"
  proof
    fix blob_name
    assume "blob_name \<in> referenced_blobs repository_data"
    then have reach: "blob_name \<in> reachable_blobs repository_store repository_data"
      using referenced_blobs_reachable by blast
    with assms(2) have "repository_store blob_name \<noteq> None"
      by (auto simp: references_present_def present_blobs_def)
    with reach assms(3) have "repository_store' blob_name \<noteq> None" by blast
    with assms(1) \<open>repository_store blob_name \<noteq> None\<close>
    show "repository_store' blob_name = repository_store blob_name"
      by (rule blobs_write_once_kept)
  qed
qed

text \<open>The data of a generation is the same after a step that keeps its root blob.\<close>

lemma repository_data_at_stable:
  assumes "blobs_write_once repository_store repository_store'"
    and "repository_data_at repository_store root_generation = Some repository_data"
    and "root_generation \<noteq> empty_repo_gen
           \<longrightarrow> repository_store' (Index_generation_blob root_generation) \<noteq> None"
  shows "repository_data_at repository_store' root_generation = Some repository_data"
proof (cases "root_generation = empty_repo_gen")
  case True
  with assms(2) show ?thesis by (simp add: repository_data_at_def)
next
  case False
  with assms(2) have present: "repository_store (Index_generation_blob root_generation)
                                = Some (Repository_data_blob repository_data)"
    by (rule root_blob_data)
  from assms(3) False have "repository_store' (Index_generation_blob root_generation) \<noteq> None" by simp
  from blobs_write_once_kept[OF assms(1) _ this] present
  have "repository_store' (Index_generation_blob root_generation)
          = Some (Repository_data_blob repository_data)" by simp
  with False show ?thesis by (simp add: repository_data_at_def)
qed

end
