theory Repository_Data
  imports Identifiers Blob_Container
begin

section \<open>Repository data and the blob layout\<close>

subsection \<open>Blob names and contents\<close>

text \<open>
  The names of the blobs in the repository's root container: @{text "index-<generation>"} and
  @{text "index.latest"}.
\<close>

datatype blob_name = Index_generation_blob generation | Index_latest_blob

subsection \<open>@{text RepositoryData}\<close>

text \<open>
  The parsed value of a root @{text "index-<generation>"} blob (@{text RepositoryData.java}). The
  generation is not a field: the blob name carries it.
\<close>

record repository_data = snapshots :: "snapshot_id set"

datatype blob_content = Repository_data_blob repository_data

type_synonym repository_blob_store = "(blob_name, blob_content) blob_store"

subsection \<open>The reference graph\<close>

text \<open>The blobs a single snapshot references.\<close>

definition snapshot_blobs :: "snapshot_id \<Rightarrow> blob_name set"
  where "snapshot_blobs snapshot_id = {}"

text \<open>
  The blob names referenced by a @{type repository_data}: the union over its snapshots of the
  blobs each one references.
\<close>

definition reachable_blobs :: "repository_data \<Rightarrow> blob_name set"
  where "reachable_blobs repository_data = (\<Union>snapshot_id \<in> snapshots
                                                               repository_data.
                                                               snapshot_blobs
                                                               snapshot_id)"

lemma reachable_blobs_no_snapshots:
  "snapshots repository_data = {} \<Longrightarrow> reachable_blobs repository_data = {}"
  by (simp add: reachable_blobs_def)

subsection \<open>@{text intact}\<close>

text \<open>
  The root blob @{text "index-<generation>"} exists, holds a @{type repository_data}, and every
  blob it references is present.
\<close>

definition intact :: "repository_blob_store \<Rightarrow> generation \<Rightarrow> bool"
  where "intact blob_store generation =
    (\<exists>repository_data.
       blob_store (Index_generation_blob generation) = Some (Repository_data_blob repository_data)
       \<and> reachable_blobs repository_data \<subseteq> {blob_name. blob_store blob_name \<noteq> None})"

subsection \<open>Sanity checks\<close>

definition empty_repository_data :: repository_data
  where "empty_repository_data = \<lparr>snapshots = {}\<rparr>"

text \<open>A repository holding only an empty root blob is intact.\<close>

lemma intact_empty_repository:
  "intact (Map.empty(Index_generation_blob 0 \<mapsto> Repository_data_blob empty_repository_data)) 0"
  by (simp add: intact_def reachable_blobs_def empty_repository_data_def)

text \<open>A repository with no root blob is not intact.\<close>

lemma not_intact_missing_root: "blob_store (Index_generation_blob generation) = None \<Longrightarrow> \<not> intact blob_store generation"
  by (simp add: intact_def)

lemma not_intact_empty_store: "\<not> intact Map.empty generation"
  by (simp add: not_intact_missing_root)

text \<open>
  A root blob that points at a missing blob cannot be expressed yet, because
  @{const snapshot_blobs} is empty, so @{const reachable_blobs} is always empty.
\<close>

text \<open>A root blob lost after an intact state: the store written by @{const write_blob} is intact.\<close>

lemma write_blob_root_intact:
  assumes "(response, blob_store') \<in>
      write_blob
          True
          (Index_generation_blob generation)
          (Repository_data_blob empty_repository_data)
          Map.empty"
  shows "intact blob_store' generation"
  using assms by (auto simp: write_blob_def write_blob_effect_def write_blob_response_def intact_def
      reachable_blobs_def empty_repository_data_def)

end
