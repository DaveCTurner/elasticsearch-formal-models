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

text \<open>
  The content of a root blob: a @{type repository_data} for @{text "index-<generation>"}, and
  for @{text "index.latest"} the generation it names (the Java writes it as 8 bytes).
\<close>

datatype blob_content = Repository_data_blob repository_data | Index_latest_generation generation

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

text \<open>The names of the blobs a store holds.\<close>

definition present_blobs :: "('name, 'content) blob_store \<Rightarrow> 'name set"
  where "present_blobs blob_store = {blob_name. blob_store blob_name \<noteq> None}"

text \<open>
  The root blob @{text "index-<generation>"} exists, holds a @{type repository_data}, and every
  blob it references is present. A repository whose generation is @{const empty_repo_gen} has no
  root blob and is intact: the Java returns @{text RepositoryData.EMPTY} for it
  (@{text "BlobStoreRepository.getRepositoryData(long)"}).
\<close>

definition intact :: "repository_blob_store \<Rightarrow> generation \<Rightarrow> bool"
  where "intact blob_store generation =
    (generation = empty_repo_gen
     \<or> (\<exists>repository_data.
          blob_store (Index_generation_blob generation) = Some (Repository_data_blob repository_data)
          \<and> reachable_blobs repository_data \<subseteq> present_blobs blob_store))"

subsection \<open>Sanity checks\<close>

definition empty_repository_data :: repository_data
  where "empty_repository_data = \<lparr>snapshots = {}\<rparr>"

text \<open>A repository holding only an empty root blob is intact.\<close>

lemma intact_empty_repo_gen: "intact blob_store empty_repo_gen"
  by (simp add: intact_def)

lemma intact_empty_repository:
  "intact (Map.empty(Index_generation_blob 0 \<mapsto> Repository_data_blob empty_repository_data)) 0"
  by (simp add: intact_def reachable_blobs_def empty_repository_data_def)

text \<open>A repository with no root blob is not intact.\<close>

lemma not_intact_missing_root:
  "blob_store (Index_generation_blob generation) = None \<Longrightarrow> generation \<noteq> empty_repo_gen
    \<Longrightarrow> \<not> intact blob_store generation"
  by (simp add: intact_def)

lemma not_intact_empty_store: "generation \<noteq> empty_repo_gen \<Longrightarrow> \<not> intact Map.empty generation"
  by (simp add: not_intact_missing_root)

text \<open>An intact generation other than the empty one has its root blob present.\<close>

lemma intact_root_present:
  "intact blob_store generation \<Longrightarrow> generation \<noteq> empty_repo_gen
    \<Longrightarrow> blob_store (Index_generation_blob generation) \<noteq> None"
  by (auto simp: intact_def)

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
      reachable_blobs_def empty_repository_data_def present_blobs_def)

end
