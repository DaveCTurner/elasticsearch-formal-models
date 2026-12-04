theory Blob_Container_Store_Types
  imports Blob_Container
begin

section \<open>Store types: the overwrite and the root write\<close>

text \<open>
  The container of a repository is a cloud store or a file store, and the two differ in two
  operations. The overwrite of a blob that exists (@{text writeMetadataBlob} with
  @{text failIfAlreadyExists} false and @{text atomic} false) replaces the object atomically on a
  cloud store and deletes the old file before it writes the new one on a file store
  (@{text FsBlobContainer.writeToPath}). The write of the root blob (@{text writeIndexGen},
  @{text atomic} true) is atomic on both (a temporary file that is linked, an object that appears
  when the upload completes); a store without that would be @{text Direct_root}.
\<close>

datatype overwrite_type = Atomic_replace | Delete_then_write

datatype root_write_type = Atomic_root | Direct_root

definition write_blob_replacing ::
  "overwrite_type \<Rightarrow> bool \<Rightarrow> 'name \<Rightarrow> 'content::partial_blob \<Rightarrow> ('name, 'content) blob_store
    \<Rightarrow> (write_response \<times> ('name, 'content) blob_store) set"
  where "write_blob_replacing
             overwrite_type
             fail_if_already_exists
             blob_name
             content
             repository_store
         =
    (case overwrite_type of
       Atomic_replace \<Rightarrow> write_blob fail_if_already_exists blob_name content repository_store
     | Delete_then_write \<Rightarrow> write_blob_overwriting
                               fail_if_already_exists
                               blob_name
                               content
                               repository_store)"

definition write_root_blob ::
  "root_write_type \<Rightarrow> bool \<Rightarrow> 'name \<Rightarrow> 'content::partial_blob \<Rightarrow> ('name, 'content) blob_store
    \<Rightarrow> (write_response \<times> ('name, 'content) blob_store) set"
  where "write_root_blob root_write_type fail_if_already_exists blob_name content repository_store =
    (case root_write_type of
       Atomic_root \<Rightarrow> write_blob_atomic fail_if_already_exists blob_name content repository_store
     | Direct_root \<Rightarrow> write_blob fail_if_already_exists blob_name content repository_store)"

section \<open>The overwrite of an existing blob on each store type\<close>

text \<open>
  The old blob survives an overwrite when it is still there afterwards, either unchanged or
  replaced by the content written. The finalizer's rewrite of a metadata blob writes the content
  that the name determines, so the old blob already holds it (@{text metadata_blob_content}) and
  survival is the guard A23 of @{text finalize_write_metadata_blob_failed}.
\<close>

definition old_blob_survives ::
  "('name, 'content) blob_store \<Rightarrow> ('name, 'content) blob_store \<Rightarrow> 'name \<Rightarrow> 'content \<Rightarrow> bool"
  where "old_blob_survives repository_store repository_store' blob_name content =
    (repository_store blob_name \<noteq> None
     \<longrightarrow> repository_store' blob_name = repository_store blob_name
       \<or> repository_store' blob_name = Some content)"

text \<open>
  On a store with an atomic replace the survival of the old blob is a theorem, for every
  outcome of the overwrite.
\<close>

lemma atomic_replace_old_blob_survives:
  assumes "(response, repository_store') \<in> write_blob_replacing
                                               Atomic_replace
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
  shows "old_blob_survives repository_store repository_store' blob_name content"
proof -
  from assms have "(response, repository_store') \<in> write_blob
                                                       fail_if_already_exists
                                                       blob_name
                                                       content
                                                       repository_store"
    by (simp add: write_blob_replacing_def)
  from write_blob_store_cases[OF this] show ?thesis
    by (auto simp: old_blob_survives_def write_blob_effect_def split: if_splits)
qed

text \<open>
  The guard of the finalizer's rewrite (the blob that exists is unchanged) therefore holds of
  every outcome on a store with an atomic replace, whenever the blob holds the content the
  name determines or nothing.
\<close>

lemma atomic_replace_guard:
  assumes "(response, repository_store') \<in> write_blob_replacing
                                               Atomic_replace
                                               False
                                               blob_name
                                               content
                                               repository_store"
    and "repository_store blob_name = None \<or> repository_store blob_name = Some content"
  shows "repository_store blob_name \<noteq> None
         \<longrightarrow> repository_store' blob_name = repository_store blob_name"
  using atomic_replace_old_blob_survives[OF assms(1)] assms(2) by (auto simp: old_blob_survives_def)

text \<open>
  On a store that deletes before it writes, the destructive outcomes exist: a write that fails
  between the delete and the write leaves the blob absent, or short. The guard is then a
  hypothesis (A23), the only store type for which it is one.
\<close>

lemma delete_then_write_may_destroy:
  assumes "repository_store blob_name \<noteq> None"
  shows "(Write_failed, repository_store(blob_name := None))
         \<in> write_blob_replacing Delete_then_write False blob_name content repository_store"
    and "(Write_failed, repository_store(blob_name \<mapsto> partial_content))
         \<in> write_blob_replacing Delete_then_write False blob_name content repository_store"
  using assms by (simp_all add: write_blob_replacing_def write_blob_overwriting_def)

lemma delete_then_write_not_survives:
  assumes "repository_store blob_name = Some old_content" and "old_content \<noteq> content"
  shows "\<not> old_blob_survives
               repository_store
               (repository_store(blob_name := None))
               blob_name
               content"
  using assms by (simp add: old_blob_survives_def)

text \<open>
  The model's overwrite @{const write_blob_overwriting} is the file store's.
\<close>

lemma write_blob_overwriting_is_delete_then_write:
  "write_blob_replacing Delete_then_write = write_blob_overwriting"
  by (simp add: write_blob_replacing_def fun_eq_iff)

section \<open>The root write on each store type\<close>

text \<open>
  The root protocol writes @{text "index-N"} with @{const write_blob_atomic}: that is the
  atomic root write (A15).
\<close>

lemma write_root_blob_atomic: "write_root_blob Atomic_root = write_blob_atomic"
  by (simp add: write_root_blob_def fun_eq_iff)

text \<open>
  An atomic root write leaves no partial blob: the store is unchanged or holds the content.
\<close>

lemma atomic_root_no_partial:
  assumes "(response, repository_store') \<in> write_root_blob
                                               Atomic_root
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
    and "repository_store blob_name \<noteq> Some partial_content" and "content \<noteq> partial_content"
  shows "repository_store' blob_name \<noteq> Some partial_content"
proof -
  from assms(1) have "(response, repository_store') \<in> write_blob_atomic
                                                          fail_if_already_exists
                                                          blob_name
                                                          content
                                                          repository_store"
    by (simp add: write_root_blob_def)
  from write_blob_atomic_store_cases[OF this] assms(2,3)
  show ?thesis
    by (auto simp: write_blob_effect_def split: if_splits)
qed

text \<open>
  Without it a failed write under a name that holds no blob can leave a truncated root, which
  every later read of the repository data would fail to parse.
\<close>

lemma direct_root_may_leave_partial:
  assumes "repository_store blob_name = None"
  shows "(Write_failed, repository_store(blob_name \<mapsto> partial_content))
         \<in> write_root_blob Direct_root fail_if_already_exists blob_name content repository_store"
  using assms by (simp add: write_root_blob_def write_blob_def)

end
