theory Repository_Format
  imports Main
begin

section \<open>Repository format versions\<close>

text \<open>
  The format of the repository data depends on a version: the minimum of the version of the nodes
  that must be able to read it and of the version of every snapshot the data lists
  (@{text SnapshotsServiceUtils.minCompatibleVersion}). Only the order of versions matters, so a
  version is the number of an @{text IndexVersion}. The constants are the ids of the Java's
  @{text SnapshotsService} constants.
\<close>

type_synonym repository_version = nat

definition old_snapshot_format :: repository_version
  where "old_snapshot_format = 7050099"

definition shard_gen_in_repo_data_version :: repository_version
  where "shard_gen_in_repo_data_version = 7060099"

definition index_gen_in_repo_data_version :: repository_version
  where "index_gen_in_repo_data_version = 7090099"

definition uuids_in_repo_data_version :: repository_version
  where "uuids_in_repo_data_version = 7120099"

definition use_shard_generations :: "repository_version \<Rightarrow> bool"
  where "use_shard_generations version = (shard_gen_in_repo_data_version \<le> version)"

definition use_index_generations :: "repository_version \<Rightarrow> bool"
  where "use_index_generations version = (index_gen_in_repo_data_version \<le> version)"

definition includes_uuids :: "repository_version \<Rightarrow> bool"
  where "includes_uuids version = (uuids_in_repo_data_version \<le> version)"

lemma includes_uuids_use_index_generations:
  "includes_uuids version \<Longrightarrow> use_index_generations version"
  by (simp add: includes_uuids_def use_index_generations_def uuids_in_repo_data_version_def
      index_gen_in_repo_data_version_def)

lemma use_index_generations_use_shard_generations:
  "use_index_generations version \<Longrightarrow> use_shard_generations version"
  by (simp add: use_shard_generations_def use_index_generations_def
      shard_gen_in_repo_data_version_def index_gen_in_repo_data_version_def)

text \<open>
  What the root blob (@{text RepositoryData.snapshotsToXContent}) holds when it is written at a
  version: the shard generations, the index metadata generations (the lookup and the identifiers)
  and the repository and cluster uuids. A field that the version does not write is silently
  omitted by the serializer, except the uuids, whose loss throws (@{text "lost uuid"}).
\<close>

datatype root_feature = Shard_generations | Index_generations | Repository_uuids

definition root_feature_since :: "root_feature \<Rightarrow> repository_version"
  where "root_feature_since feature = (case feature of
           Shard_generations \<Rightarrow> shard_gen_in_repo_data_version
         | Index_generations \<Rightarrow> index_gen_in_repo_data_version
         | Repository_uuids \<Rightarrow> uuids_in_repo_data_version)"

definition written_features :: "repository_version \<Rightarrow> root_feature set"
  where "written_features version = {feature. root_feature_since feature \<le> version}"

lemma written_features_min:
  "written_features (min version_1 version_2) = written_features version_1 \<inter> written_features version_2"
  by (auto simp: written_features_def)

lemma written_features_mono:
  "version_1 \<le> version_2 \<Longrightarrow> written_features version_1 \<subseteq> written_features version_2"
  by (auto simp: written_features_def)

lemma written_features_node:
  assumes "uuids_in_repo_data_version \<le> version"
  shows "written_features version = UNIV"
proof -
  have "\<forall>feature. root_feature_since feature \<le> version"
  proof
    fix feature
    show "root_feature_since feature \<le> version"
      using assms by (cases feature)
         (simp_all add: root_feature_since_def uuids_in_repo_data_version_def
           shard_gen_in_repo_data_version_def index_gen_in_repo_data_version_def)
  qed
  then show ?thesis by (auto simp: written_features_def)
qed

section \<open>The version the repository must stay compatible with\<close>

text \<open>
  @{text SnapshotsServiceUtils.minCompatibleVersion}: the node version, lowered by the version
  of every snapshot of the data; a snapshot whose version is not cached (an entry of the legacy
  format, @{const None}) gives the old snapshot format. The snapshots are those that remain after
  a delete.
\<close>

definition min_compatible_version ::
  "repository_version \<Rightarrow> repository_version option list \<Rightarrow> repository_version"
  where "min_compatible_version node_version snapshot_versions =
    (if None \<in> set snapshot_versions then old_snapshot_format
     else foldr min (map the snapshot_versions) node_version)"

lemma written_features_old_snapshot_format: "written_features old_snapshot_format = {}"
  by (auto simp: written_features_def root_feature_since_def old_snapshot_format_def
      shard_gen_in_repo_data_version_def index_gen_in_repo_data_version_def
      uuids_in_repo_data_version_def split: root_feature.splits)

lemma written_features_foldr_min:
  "written_features (foldr min versions node_version)
   = written_features node_version \<inter> (\<Inter>version \<in> set versions. written_features version)"
  by (induction versions) (auto simp: written_features_min)

text \<open>
  The features of the format are the features common to the node version and to every snapshot
  version of the data, or none when a snapshot has no cached version.
\<close>

lemma written_features_min_compatible_version:
  "written_features (min_compatible_version node_version snapshot_versions)
   = (if None \<in> set snapshot_versions then {}
      else written_features node_version
           \<inter> (\<Inter>version \<in> set (map the snapshot_versions). written_features version))"
  by (simp add: min_compatible_version_def written_features_old_snapshot_format
      written_features_foldr_min)

section \<open>The format is readable by every node and covers every snapshot\<close>

definition format_readable_by :: "repository_version \<Rightarrow> repository_version \<Rightarrow> bool"
  where "format_readable_by node_version write_version = (
    if includes_uuids write_version then uuids_in_repo_data_version \<le> node_version
    else if use_index_generations write_version then index_gen_in_repo_data_version \<le> node_version
    else if use_shard_generations write_version then shard_gen_in_repo_data_version \<le> node_version
    else True)"

text \<open>
  The writer emits a @{text min_version} field no higher than its version, and a node reads data
  whose @{text min_version} it does not exceed (@{text RepositoryData.snapshotsFromXContent}), so
  any data written at a version at most the node's is readable by the node.
\<close>

lemma format_readable_by_le:
  assumes "write_version \<le> node_version"
  shows "format_readable_by node_version write_version"
  using assms
  by (auto simp: format_readable_by_def includes_uuids_def use_index_generations_def
      use_shard_generations_def)

lemma min_compatible_version_readable:
  assumes "old_snapshot_format \<le> node_version"
  shows "format_readable_by node_version (min_compatible_version node_version snapshot_versions)"
proof (rule format_readable_by_le)
  show "min_compatible_version node_version snapshot_versions \<le> node_version"
  proof (cases "None \<in> set snapshot_versions")
    case True
    then show ?thesis using assms by (simp add: min_compatible_version_def)
  next
    case False
    have "foldr min (map the snapshot_versions) node_version \<le> node_version"
      by (induction snapshot_versions) (auto simp: min_def)
    then show ?thesis using False by (simp add: min_compatible_version_def)
  qed
qed

lemma min_compatible_version_covers_snapshot:
  assumes "Some snapshot_version \<in> set snapshot_versions"
  shows "written_features (min_compatible_version node_version snapshot_versions)
         \<subseteq> written_features snapshot_version"
proof (cases "None \<in> set snapshot_versions")
  case True
  then show ?thesis by (simp add: written_features_min_compatible_version)
next
  case False
  from assms have "snapshot_version \<in> set (map the snapshot_versions)" by force
  with False show ?thesis by (auto simp: written_features_min_compatible_version)
qed

section \<open>The format does not depend on the nodes\<close>

text \<open>
  Every supported node has an index version above the newest repository format, so the node term
  never selects the format: it is chosen by the snapshots of the data alone. A rolling upgrade
  among supported nodes, a node leaving or joining between the read of the data and a write,
  changes no format.
\<close>

lemma format_independent_of_nodes:
  assumes "uuids_in_repo_data_version \<le> node_version_1"
    and "uuids_in_repo_data_version \<le> node_version_2"
  shows "written_features (min_compatible_version node_version_1 snapshot_versions)
         = written_features (min_compatible_version node_version_2 snapshot_versions)"
  by (simp add: written_features_min_compatible_version written_features_node[OF assms(1)]
      written_features_node[OF assms(2)])

section \<open>A delete advances the format; an older entry then writes a lossy root\<close>

text \<open>
  Removing snapshots from the data can only add features
  (@{text SnapshotsServiceUtils.minCompatibleVersion} with the deleted snapshots excluded).
\<close>

lemma delete_advances_format:
  assumes "set remaining \<subseteq> set snapshot_versions"
  shows "written_features (min_compatible_version node_version snapshot_versions)
         \<subseteq> written_features (min_compatible_version node_version remaining)"
proof (cases "None \<in> set snapshot_versions")
  case True
  then show ?thesis by (simp add: written_features_min_compatible_version)
next
  case False
  with assms have none_absent: "None \<notin> set remaining" by blast
  from assms have "set (map the remaining) \<subseteq> set (map the snapshot_versions)" by auto
  with False none_absent show ?thesis
    by (auto simp: written_features_min_compatible_version)
qed

text \<open>
  A root written at a version omits every feature of the data that the version does not write
  (@{text RepositoryData.snapshotsToXContent}: the shard generations below 7.6, the index metadata
  generations below 7.9; a missing repository uuid throws). The write is lossless when the
  features of the data are among those of the version of the write.
\<close>

definition lossless_write :: "repository_version \<Rightarrow> repository_version \<Rightarrow> bool"
  where "lossless_write data_version write_version =
    (written_features data_version \<subseteq> written_features write_version)"

lemma lossless_write_le:
  "data_version \<le> write_version \<Longrightarrow> lossless_write data_version write_version"
  by (simp add: lossless_write_def written_features_mono)

text \<open>
  The version of an entry is fixed when the entry is created, from the data then. If a delete
  advances the format before the entry's snapshot finalizes, the write at the entry's version is
  lossless only when the delete changed no feature: otherwise the root loses features of the data.
\<close>

lemma entry_version_lossless_after_delete:
  assumes "set remaining \<subseteq> set snapshot_versions"
    and "entry_version = min_compatible_version node_version snapshot_versions"
    and "data_version = min_compatible_version node_version remaining"
  shows "lossless_write data_version entry_version
         \<longleftrightarrow> written_features data_version = written_features entry_version"
  using delete_advances_format[OF assms(1), of node_version] assms(2,3)
  by (auto simp: lossless_write_def)

end
