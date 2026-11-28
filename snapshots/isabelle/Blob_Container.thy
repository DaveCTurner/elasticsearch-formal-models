theory Blob_Container
  imports Main
begin

section \<open>Blob container\<close>

text \<open>
  The operations of the Java @{text BlobContainer}. A blob store maps a blob name to its content,
  and a missing blob is @{const None}. Blob names and contents are type parameters: their
  definitions live in @{text Repository_Data}.

  Every operation returns the set of its possible outcomes, each a pair of a response and the
  store after the operation. The store is reliable here, so each set is a singleton. A fault mode
  (took effect but reported failure, failed without effect, partial) is a further element of the
  set, so adding one extends the definition of the operation and no use of it is rewritten. Each
  interface lemma is stated for an arbitrary element of the set. The lemmas that hold under every
  fault mode (for instance that only the named blob can change) stay as they are, and those that
  hold only for a reliable store (for instance that a write succeeds) are the ones to restate
  with the response as a premise.
\<close>

type_synonym ('name, 'content) blob_store = "'name \<Rightarrow> 'content option"

subsection \<open>Responses\<close>

text \<open>
  The response of a write. @{text Already_exists} is the Java @{text FileAlreadyExistsException}
  of a create-if-absent write (@{text failIfAlreadyExists} is true) of an existing blob.
\<close>

datatype write_response = Write_succeeded | Already_exists

text \<open>The response of a read: the content, or the Java @{text NoSuchFileException}.\<close>

datatype 'content read_response = Blob_content 'content | No_such_blob

text \<open>
  The response of a delete. The Java @{text deleteBlobsIgnoringIfNotExists} returns nothing and
  signals an I/O failure by an exception. The store is reliable here, so the only response is
  success. A failed delete (with or without a partial effect) is a further element of the outcome
  set when a fault mode is added.
\<close>

datatype delete_response = Delete_succeeded

subsection \<open>Operations\<close>

text \<open>
  @{text write_blob} (@{text BlobContainer.writeBlob}, @{text writeMetadataBlob}). With
  @{text fail_if_already_exists} the write leaves an existing blob untouched and reports
  @{const Already_exists}. Without it, the write replaces any existing blob. The atomic variant
  @{text write_blob_atomic} is not modelled separately, since it differs only under partial writes,
  which the model does not have.
\<close>

definition write_blob_effect ::
  "bool \<Rightarrow> 'name \<Rightarrow> 'content \<Rightarrow> ('name, 'content) blob_store \<Rightarrow> ('name, 'content) blob_store"
  where "write_blob_effect fail_if_already_exists blob_name content repository_store =
    (if fail_if_already_exists \<and> repository_store blob_name \<noteq> None then repository_store
     else repository_store(blob_name \<mapsto> content))"

definition write_blob_response ::
  "bool \<Rightarrow> 'name \<Rightarrow> ('name, 'content) blob_store \<Rightarrow> write_response"
  where "write_blob_response fail_if_already_exists blob_name repository_store =
    (if fail_if_already_exists \<and> repository_store blob_name \<noteq> None then Already_exists
     else Write_succeeded)"

definition write_blob ::
  "bool \<Rightarrow> 'name \<Rightarrow> 'content \<Rightarrow> ('name, 'content) blob_store
    \<Rightarrow> (write_response \<times> ('name, 'content) blob_store) set"
  where "write_blob fail_if_already_exists blob_name content repository_store =
    {(write_blob_response fail_if_already_exists blob_name repository_store,
      write_blob_effect fail_if_already_exists blob_name content repository_store)}"

text \<open>@{text read_blob} (@{text BlobContainer.readBlob}). It does not change the store.\<close>

definition read_blob ::
  "'name \<Rightarrow> ('name, 'content) blob_store
    \<Rightarrow> ('content read_response \<times> ('name, 'content) blob_store) set"
  where "read_blob blob_name repository_store =
    {(case repository_store blob_name of None \<Rightarrow> No_such_blob | Some content \<Rightarrow> Blob_content content,
      repository_store)}"

text \<open>@{text blob_exists} (@{text BlobContainer.blobExists}).\<close>

definition blob_exists ::
  "'name \<Rightarrow> ('name, 'content) blob_store \<Rightarrow> (bool \<times> ('name, 'content) blob_store) set"
  where "blob_exists blob_name repository_store = {(repository_store blob_name \<noteq> None, repository_store)}"

text \<open>
  @{text list_blobs_by_prefix} (@{text BlobContainer.listBlobsByPrefix}). The result is the set
  of names. Prefixes are a parameter, @{text has_prefix}, because the blob names of the model are
  structured and are given their string form only in @{text Repository_Data}.
\<close>

definition list_blobs_by_prefix ::
  "('name \<Rightarrow> 'prefix \<Rightarrow> bool) \<Rightarrow> 'prefix \<Rightarrow> ('name, 'content) blob_store
    \<Rightarrow> ('name set \<times> ('name, 'content) blob_store) set"
  where "list_blobs_by_prefix has_prefix prefix repository_store =
    {({blob_name. repository_store blob_name \<noteq> None \<and> has_prefix blob_name prefix}, repository_store)}"

text \<open>
  @{text delete_blobs_ignoring_if_not_exists} (@{text BlobContainer.deleteBlobsIgnoringIfNotExists}).
  It removes the named blobs, and a name that is not present is not an error. The Java call takes
  a bulk list, and the model's callers apply it to one blob at a time (DESIGN.md section 3.1,
  decision 3), so that the blobs of one call disappear in any order and one at a time.
\<close>

definition delete_blobs_effect ::
  "'name set \<Rightarrow> ('name, 'content) blob_store \<Rightarrow> ('name, 'content) blob_store"
  where "delete_blobs_effect blob_names repository_store =
    (\<lambda>blob_name. if blob_name \<in> blob_names then None else repository_store blob_name)"

definition delete_blobs_ignoring_if_not_exists ::
  "'name set \<Rightarrow> ('name, 'content) blob_store
    \<Rightarrow> (delete_response \<times> ('name, 'content) blob_store) set"
  where "delete_blobs_ignoring_if_not_exists blob_names repository_store =
    {(Delete_succeeded, delete_blobs_effect blob_names repository_store)}"

subsection \<open>Interface lemmas\<close>

text \<open>A write changes the store only at the blob it names.\<close>

lemma write_blob_frame:
  assumes "(response, repository_store') \<in> write_blob
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
    and "other \<noteq> blob_name"
  shows "repository_store' other = repository_store other"
  using assms by (simp add: write_blob_def write_blob_effect_def)

text \<open>Hence the content and the existence of every other blob are unchanged.\<close>

lemma write_blob_frame_exists:
  assumes "(response, repository_store') \<in> write_blob
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
    and "other \<noteq> blob_name"
  shows "(repository_store' other \<noteq> None) = (repository_store other \<noteq> None)"
  using write_blob_frame[OF assms] by simp

text \<open>A write never removes a blob.\<close>

lemma write_blob_keeps_present:
  assumes "(response, repository_store') \<in> write_blob
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
    and "repository_store other \<noteq> None"
  shows "repository_store' other \<noteq> None"
  using assms by (cases "other = blob_name") (auto simp: write_blob_def write_blob_effect_def)

text \<open>
  A create-if-absent write of an existing blob leaves the store unchanged and reports
  @{const Already_exists}. It is not a silent success.
\<close>

lemma write_blob_create_if_absent_exists:
  assumes "(response, repository_store') \<in> write_blob True blob_name content repository_store"
    and "repository_store blob_name = Some existing"
  shows "response = Already_exists \<and> repository_store' = repository_store"
  using assms by (simp add: write_blob_def write_blob_effect_def write_blob_response_def)

lemma write_blob_create_if_absent_missing:
  assumes "(response, repository_store') \<in> write_blob True blob_name content repository_store"
    and "repository_store blob_name = None"
  shows "response = Write_succeeded \<and> repository_store' = repository_store(blob_name \<mapsto> content)"
  using assms by (simp add: write_blob_def write_blob_effect_def write_blob_response_def)

text \<open>A create-if-absent write never changes an existing blob's content.\<close>

lemma write_blob_create_if_absent_keeps_content:
  assumes "(response, repository_store') \<in> write_blob True blob_name content repository_store"
    and "repository_store blob_name = Some existing"
  shows "repository_store' blob_name = Some existing"
  using write_blob_create_if_absent_exists[OF assms] assms(2) by simp

text \<open>A write without the flag replaces the blob.\<close>

lemma write_blob_overwrite:
  assumes "(response, repository_store') \<in> write_blob False blob_name content repository_store"
  shows "response = Write_succeeded \<and> repository_store' = repository_store(blob_name \<mapsto> content)"
  using assms by (simp add: write_blob_def write_blob_effect_def write_blob_response_def)

text \<open>A write that reports success leaves the blob holding the written content.\<close>

lemma write_blob_succeeded:
  assumes "(response, repository_store') \<in> write_blob
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
    and "response = Write_succeeded"
  shows "repository_store' blob_name = Some content"
  using assms
  by (auto simp: write_blob_def write_blob_effect_def write_blob_response_def split: if_splits)

text \<open>Reading and probing do not change the store.\<close>

lemma read_blob_store: "(response, repository_store') \<in> read_blob blob_name repository_store \<Longrightarrow> repository_store' = repository_store"
  by (simp add: read_blob_def)

lemma blob_exists_store:
  "(response, repository_store') \<in> blob_exists blob_name repository_store \<Longrightarrow> repository_store' = repository_store"
  by (simp add: blob_exists_def)

lemma list_blobs_by_prefix_store:
  "(response, repository_store') \<in> list_blobs_by_prefix has_prefix prefix repository_store
    \<Longrightarrow> repository_store' = repository_store"
  by (simp add: list_blobs_by_prefix_def)

text \<open>A read directly after a write that reported success returns the written content.\<close>

lemma read_blob_after_write_blob:
  assumes "(write_result, repository_store') \<in> write_blob
                                                   fail_if_already_exists
                                                   blob_name
                                                   content
                                                   repository_store"
    and "write_result = Write_succeeded"
    and "(read_result, repository_store'') \<in> read_blob blob_name repository_store'"
  shows "read_result = Blob_content content"
  using assms write_blob_succeeded[OF assms(1,2)] by (simp add: read_blob_def)

lemma read_blob_response:
  assumes "(response, repository_store') \<in> read_blob blob_name repository_store"
  shows "(response = Blob_content content) = (repository_store blob_name = Some content)"
    and "(response = No_such_blob) = (repository_store blob_name = None)"
  using assms by (auto simp: read_blob_def split: option.splits)

lemma blob_exists_response:
  assumes "(response, repository_store') \<in> blob_exists blob_name repository_store"
  shows "response = (repository_store blob_name \<noteq> None)"
  using assms by (simp add: blob_exists_def)

text \<open>Listing returns exactly the present blobs whose names have the prefix.\<close>

lemma list_blobs_by_prefix_response:
  assumes "(names, repository_store') \<in> list_blobs_by_prefix has_prefix prefix repository_store"
  shows "(blob_name \<in> names) = (repository_store blob_name \<noteq> None \<and> has_prefix blob_name prefix)"
  using assms by (simp add: list_blobs_by_prefix_def)

text \<open>A delete changes the store only at the blobs it names.\<close>

lemma delete_blobs_frame:
  assumes "(response, repository_store') \<in> delete_blobs_ignoring_if_not_exists
                                               blob_names
                                               repository_store"
    and "other \<notin> blob_names"
  shows "repository_store' other = repository_store other"
  using assms by (simp add: delete_blobs_ignoring_if_not_exists_def delete_blobs_effect_def)

text \<open>After a delete every named blob is absent.\<close>

lemma delete_blobs_absent:
  assumes "(response, repository_store') \<in> delete_blobs_ignoring_if_not_exists
                                               blob_names
                                               repository_store"
    and "blob_name \<in> blob_names"
  shows "repository_store' blob_name = None"
  using assms by (simp add: delete_blobs_ignoring_if_not_exists_def delete_blobs_effect_def)

text \<open>
  Deleting blobs that are all absent changes nothing, and is not an error: the response is
  success.
\<close>

lemma delete_blobs_absent_unchanged:
  assumes "(response, repository_store') \<in> delete_blobs_ignoring_if_not_exists
                                               blob_names
                                               repository_store"
    and "\<forall>blob_name \<in> blob_names. repository_store blob_name = None"
  shows "response = Delete_succeeded \<and> repository_store' = repository_store"
proof -
  from assms(1) have "repository_store' = delete_blobs_effect blob_names repository_store"
    and "response = Delete_succeeded"
    by (simp_all add: delete_blobs_ignoring_if_not_exists_def)
  moreover from assms(2) have "delete_blobs_effect blob_names repository_store = repository_store"
    by (auto simp: delete_blobs_effect_def)
  ultimately show ?thesis by simp
qed

text \<open>A delete never creates a blob and never changes the content of a blob that remains.\<close>

lemma delete_blobs_keeps_content:
  assumes "(response, repository_store') \<in> delete_blobs_ignoring_if_not_exists
                                               blob_names
                                               repository_store"
    and "repository_store' blob_name \<noteq> None"
  shows "repository_store' blob_name = repository_store blob_name"
  using assms
  by (auto simp: delete_blobs_ignoring_if_not_exists_def delete_blobs_effect_def split: if_splits)

text \<open>Deleting one blob is the update of that blob to absent.\<close>

lemma delete_blobs_single:
  assumes "(response, repository_store') \<in> delete_blobs_ignoring_if_not_exists
                                               {blob_name}
                                               repository_store"
  shows "repository_store' = repository_store(blob_name := None)"
  using assms
  by (auto simp: delete_blobs_ignoring_if_not_exists_def delete_blobs_effect_def fun_eq_iff)

end
