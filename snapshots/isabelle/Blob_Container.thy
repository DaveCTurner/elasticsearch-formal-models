theory Blob_Container
  imports Main
begin

section \<open>Blob container\<close>

text \<open>
  The operations of the Java @{text BlobContainer}. A blob store maps a blob name to its content,
  and a missing blob is @{const None}. Blob names and contents are type parameters: their
  definitions live in @{text Repository_Data}.

  Every operation returns the set of its possible outcomes, each a pair of a response and the
  store after the operation. A write has the outcomes of a store that can fail: it succeeds, it
  fails without effect, or it takes effect and reports failure (an ambiguous write: the caller
  learns only that it failed, not whether the blob changed). The other operations have one outcome.
  A write that is not atomic (@{text write_blob}) has a fourth outcome: it fails and leaves a
  partial blob under its final name. Each interface lemma is stated for an
  arbitrary element of the set. The lemmas that hold under every outcome (for instance that only
  the named blob can change) say so, and those that hold only for a reported success carry the
  response as a premise.
\<close>

type_synonym ('name, 'content) blob_store = "'name \<Rightarrow> 'content option"

subsection \<open>Responses\<close>

text \<open>
  The response of a write. @{text Already_exists} is the Java @{text FileAlreadyExistsException}
  of a create-if-absent write (@{text failIfAlreadyExists} is true) of an existing blob.
  @{text Write_failed} is any other @{text IOException}: the write may or may not have taken
  effect, and the caller cannot tell.
\<close>

datatype write_response = Write_succeeded | Already_exists | Write_failed

text \<open>
  The response of a read: the content, the Java @{text NoSuchFileException}, or a read that fails
  part-way (@{text Read_failed}: the Java @{text BlobVersionMismatchException} of a resumed read that
  finds another version, or a torn or short blob that the checksum of the format rejects).
\<close>

datatype 'content read_response = Blob_content 'content | No_such_blob | Read_failed

text \<open>
  The response of a delete. The Java @{text deleteBlobsIgnoringIfNotExists} returns nothing and
  signals an I/O failure by an exception, after removing some of the blobs it was given (or none).
\<close>

datatype delete_response = Delete_succeeded | Delete_failed

subsection \<open>Operations\<close>

text \<open>
  @{text write_blob_atomic} (@{text BlobContainer.writeMetadataBlob} with @{text atomic} true, and
  @{text writeBlobAtomic}: the file-system container writes a temporary blob and moves it, the
  cloud containers make an object appear only when its upload completes). With
  @{text fail_if_already_exists} the write leaves an existing blob untouched and reports
  @{const Already_exists}. Without it, the write replaces any existing blob. The atomic variant
  A write may also fail, either leaving the store unchanged or
  after taking effect (the same effect as a success). A create-if-absent write of an existing
  blob changes nothing under every outcome.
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

definition write_blob_atomic ::
  "bool \<Rightarrow> 'name \<Rightarrow> 'content \<Rightarrow> ('name, 'content) blob_store
    \<Rightarrow> (write_response \<times> ('name, 'content) blob_store) set"
  where "write_blob_atomic fail_if_already_exists blob_name content repository_store =
    {(write_blob_response fail_if_already_exists blob_name repository_store,
      write_blob_effect fail_if_already_exists blob_name content repository_store),
     (Write_failed, repository_store),
     (Write_failed, write_blob_effect fail_if_already_exists blob_name content repository_store)}"

text \<open>
  The content of a partial blob: what a write that failed part-way left under its final name. It
  is not the intended content and no reader can use it. The class gives the blob contents one such
  value.
\<close>

class partial_blob =
  fixes partial_content :: 'a

text \<open>
  @{text write_blob} (@{text BlobContainer.writeBlob} and @{text writeMetadataBlob} with
  @{text atomic} false, JAVA-4). The file-system container writes such a blob directly under its
  final name, so a write that fails part-way leaves a partial blob there: the same outcomes as
  @{const write_blob_atomic} and, for a name that holds no blob, a failure that left
  @{const partial_content}. The model has no partial effect on an existing blob: a write that
  replaces an existing blob is atomic (assumption A9). The cloud containers have no such outcome
  and are covered, since the outcome is only an additional possibility.
\<close>

definition write_blob ::
  "bool \<Rightarrow> 'name \<Rightarrow> 'content::partial_blob \<Rightarrow> ('name, 'content) blob_store
    \<Rightarrow> (write_response \<times> ('name, 'content) blob_store) set"
  where "write_blob fail_if_already_exists blob_name content repository_store
         = write_blob_atomic fail_if_already_exists blob_name content repository_store
    \<union> (if repository_store blob_name = None
        then {(Write_failed, repository_store(blob_name \<mapsto> partial_content))} else {})"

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
  A read that fails (A9 weakened). The store the model keeps for a name holds one complete content
  at every step. The file store overwrites a blob by deleting it and writing it again under the same
  name (@{text FsBlobContainer.writeToPath}), so a read that overlaps the overwrite finds the blob
  missing or short, and the cloud stores' retrying streams raise @{text BlobVersionMismatchException}
  when the version changes under a resumed read. Such a read fails cleanly: it returns no content and
  changes nothing. The model lets a read of any blob fail so (an over-approximation of the blobs that
  are ever overwritten): the content a successful @{const read_blob} returns is still the one
  content the store holds, and a failed read is a different outcome that a reader must handle.
\<close>

definition read_blob_failed ::
  "'name \<Rightarrow> ('name, 'content) blob_store
    \<Rightarrow> ('content read_response \<times> ('name, 'content) blob_store) set"
  where "read_blob_failed blob_name repository_store = {(Read_failed, repository_store)}"

lemma read_blob_failed_store:
  "(response, repository_store') \<in> read_blob_failed blob_name repository_store
    \<Longrightarrow> response = Read_failed \<and> repository_store' = repository_store"
  by (simp add: read_blob_failed_def)

text \<open>
  @{text list_blobs_by_prefix_consistent} (@{text BlobContainer.listBlobsByPrefix} on the recovery path,
  A8): the result is exactly the set of present names that have the prefix. Prefixes are a parameter,
  @{text has_prefix}, because the blob names of the model are structured and are given their string
  form only in @{text Repository_Data}.
\<close>

definition list_blobs_by_prefix_consistent ::
  "('name \<Rightarrow> 'prefix \<Rightarrow> bool) \<Rightarrow> 'prefix \<Rightarrow> ('name, 'content) blob_store
    \<Rightarrow> ('name set \<times> ('name, 'content) blob_store) set"
  where "list_blobs_by_prefix_consistent has_prefix prefix repository_store =
    {({blob_name. repository_store blob_name \<noteq> None \<and> has_prefix blob_name prefix}, repository_store)}"

text \<open>
  @{text list_blobs_by_prefix} (@{text BlobContainer.listBlobsByPrefix} elsewhere, BC-G5, A10): the
  result is any subset of the present names that have the prefix. A listing may miss a blob that was
  written recently (the Java's stores list eventually, and the file store lists a directory that is
  changing), so a caller may not assume that a blob it knows to be present is listed. The other
  direction of staleness, a listing that still shows a blob deleted a moment ago, is not modelled: it
  needs the history of the store, and every caller removes what it finds with a delete that ignores an
  absent blob (@{text delete_blobs_ignoring_if_not_exists}), so the extra name only makes an
  absent blob the target of a removal. The caller that needs the exact set (the resolution of the root
  generation, A8) uses @{const list_blobs_by_prefix_consistent}.
\<close>

definition list_blobs_by_prefix ::
  "('name \<Rightarrow> 'prefix \<Rightarrow> bool) \<Rightarrow> 'prefix \<Rightarrow> ('name, 'content) blob_store
    \<Rightarrow> ('name set \<times> ('name, 'content) blob_store) set"
  where "list_blobs_by_prefix has_prefix prefix repository_store =
    {(names, repository_store) | names.
       names \<subseteq> {blob_name. repository_store blob_name \<noteq> None \<and> has_prefix blob_name prefix}}"

text \<open>
  @{text delete_blobs_ignoring_if_not_exists} (@{text BlobContainer.deleteBlobsIgnoringIfNotExists}).
  It removes the named blobs, and a name that is not present is not an error. The Java call takes
  a bulk list, and the model's callers apply it to one blob at a time (DESIGN.md section 3.1,
  decision 3), so that the blobs of one call disappear in any order and one at a time. A failing
  call has removed any subset of the named blobs (none, some or all) and reports failure; the blobs
  it did not remove stay. A success removes every named blob.
\<close>

definition delete_blobs_effect ::
  "'name set \<Rightarrow> ('name, 'content) blob_store \<Rightarrow> ('name, 'content) blob_store"
  where "delete_blobs_effect blob_names repository_store =
    (\<lambda>blob_name. if blob_name \<in> blob_names then None else repository_store blob_name)"

definition delete_blobs_ignoring_if_not_exists ::
  "'name set \<Rightarrow> ('name, 'content) blob_store
    \<Rightarrow> (delete_response \<times> ('name, 'content) blob_store) set"
  where "delete_blobs_ignoring_if_not_exists blob_names repository_store =
    {(Delete_succeeded, delete_blobs_effect blob_names repository_store)}
    \<union> {(Delete_failed, delete_blobs_effect removed repository_store) | removed. removed \<subseteq> blob_names}"

subsection \<open>Interface lemmas of an atomic write\<close>

text \<open>
  The three outcomes of a write: the store after it is the store before, or the store with the
  blob written. The first is a failure without effect, the second a success or an ambiguous
  failure (BC-G1: the blob named is the only one that can change).
\<close>

lemma write_blob_atomic_store_cases:
  assumes "(response, repository_store') \<in> write_blob_atomic
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
  shows "repository_store' = repository_store
         \<or> repository_store'
           = write_blob_effect fail_if_already_exists blob_name content repository_store"
  using assms by (auto simp: write_blob_atomic_def)

text \<open>A write changes the store only at the blob it names, whatever it reports.\<close>

lemma write_blob_atomic_frame:
  assumes "(response, repository_store') \<in> write_blob_atomic
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
    and "other \<noteq> blob_name"
  shows "repository_store' other = repository_store other"
  using write_blob_atomic_store_cases[OF assms(1)] assms(2) by (auto simp: write_blob_effect_def)

text \<open>Hence the content and the existence of every other blob are unchanged.\<close>

lemma write_blob_atomic_frame_exists:
  assumes "(response, repository_store') \<in> write_blob_atomic
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
    and "other \<noteq> blob_name"
  shows "(repository_store' other \<noteq> None) = (repository_store other \<noteq> None)"
  using write_blob_atomic_frame[OF assms] by simp

text \<open>
  A create-if-absent write of an existing blob leaves the store unchanged, whatever it reports
  (BC-G3). It reports @{const Already_exists}, or failure when the store fails first. It is not a
  silent success.
\<close>

lemma write_blob_atomic_create_if_absent_exists:
  assumes "(response, repository_store') \<in> write_blob_atomic True blob_name content repository_store"
    and "repository_store blob_name = Some existing"
  shows "(response = Already_exists \<or> response = Write_failed)
         \<and> repository_store' = repository_store"
  using assms by (auto simp: write_blob_atomic_def write_blob_effect_def write_blob_response_def)

text \<open>A create-if-absent write that reports success of a missing blob writes it.\<close>

lemma write_blob_atomic_create_if_absent_missing:
  assumes "(Write_succeeded, repository_store') \<in> write_blob_atomic
                                                      True
                                                      blob_name
                                                      content
                                                      repository_store"
    and "repository_store blob_name = None"
  shows "repository_store' = repository_store(blob_name \<mapsto> content)"
  using assms by (auto simp: write_blob_atomic_def write_blob_effect_def write_blob_response_def)

text \<open>
  A create-if-absent write of a missing blob, that does not report failure, reports success and
  writes the blob.
\<close>

lemma write_blob_atomic_create_if_absent_absent:
  assumes "(response, repository_store') \<in> write_blob_atomic True blob_name content repository_store"
    and "repository_store blob_name = None"
    and "response \<noteq> Write_failed"
  shows "response = Write_succeeded \<and> repository_store' = repository_store(blob_name \<mapsto> content)"
  using assms by (auto simp: write_blob_atomic_def write_blob_effect_def write_blob_response_def)

text \<open>A create-if-absent write never changes an existing blob's content.\<close>

lemma write_blob_atomic_create_if_absent_keeps_content:
  assumes "(response, repository_store') \<in> write_blob_atomic True blob_name content repository_store"
    and "repository_store blob_name = Some existing"
  shows "repository_store' blob_name = Some existing"
  using write_blob_atomic_create_if_absent_exists[OF assms] assms(2) by simp

text \<open>A write without the flag, reported as a success, replaces the blob.\<close>

lemma write_blob_atomic_overwrite:
  assumes "(Write_succeeded, repository_store') \<in> write_blob_atomic
                                                      False
                                                      blob_name
                                                      content
                                                      repository_store"
  shows "repository_store' = repository_store(blob_name \<mapsto> content)"
  using assms by (auto simp: write_blob_atomic_def write_blob_effect_def write_blob_response_def)

text \<open>A write that reports success leaves the blob holding the written content.\<close>

lemma write_blob_atomic_succeeded:
  assumes "(response, repository_store') \<in> write_blob_atomic
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
    and "response = Write_succeeded"
  shows "repository_store' blob_name = Some content"
  using assms
  by (auto simp: write_blob_atomic_def write_blob_effect_def write_blob_response_def split: if_splits)

text \<open>
  A write that reports failure, or a create-if-absent write that reports that the blob exists,
  either changes nothing or writes the blob: it never writes anything else, and it never removes
  a blob.
\<close>

lemma write_blob_atomic_failed:
  assumes "(Write_failed, repository_store') \<in> write_blob_atomic
                                                   fail_if_already_exists
                                                   blob_name
                                                   content
                                                   repository_store"
  shows "repository_store' = repository_store
         \<or> repository_store'
           = write_blob_effect fail_if_already_exists blob_name content repository_store"
  using write_blob_atomic_store_cases[OF assms] .

subsection \<open>Interface lemmas of a write that is not atomic\<close>

text \<open>
  The outcomes of a write that is not atomic: the store is unchanged, the blob is written, or the
  blob did not exist and is left partial (BC-G1: the blob named is the only one that can change).
\<close>

lemma write_blob_store_cases:
  assumes "(response, repository_store') \<in> write_blob
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
  shows "repository_store' = repository_store
         \<or> repository_store'
           = write_blob_effect fail_if_already_exists blob_name content repository_store
         \<or> (repository_store blob_name = None
            \<and> repository_store' = repository_store(blob_name \<mapsto> partial_content))"
proof -
  from assms have "(response, repository_store')
      \<in> write_blob_atomic fail_if_already_exists blob_name content repository_store
                   \<or> (repository_store blob_name = None
                      \<and> repository_store' = repository_store(blob_name \<mapsto> partial_content))"
    by (auto simp: write_blob_def split: if_splits)
  then show ?thesis
  proof (elim disjE)
    assume "(response, repository_store')
      \<in> write_blob_atomic fail_if_already_exists blob_name content repository_store"
    from write_blob_atomic_store_cases[OF this] show ?thesis by blast
  qed blast
qed

text \<open>
  The overwrite of a blob that exists, as the file store performs it (A9 weakened,
  @{text FsBlobContainer.writeToPath}): it deletes the old file and writes the new one under the same
  name, with no temporary file. A write that fails between the two (or part-way through the new
  file) has destroyed the old content: the blob is gone, or short. The cloud stores replace an object
  atomically and have none of these outcomes, so they are covered as the weaker case. The
  outcomes are those of @{const write_blob}, and for an existing blob that is not written
  create-if-absent the two destructive failures. Callers that overwrite a blob that may exist use
  this operation; callers whose target is a name that no other write uses (a generated name that is
  absent) have no overwrite and use @{const write_blob}.
\<close>

definition write_blob_overwriting ::
  "bool \<Rightarrow> 'name \<Rightarrow> 'content::partial_blob \<Rightarrow> ('name, 'content) blob_store
    \<Rightarrow> (write_response \<times> ('name, 'content) blob_store) set"
  where "write_blob_overwriting fail_if_already_exists blob_name content repository_store
         = write_blob fail_if_already_exists blob_name content repository_store
    \<union> (if repository_store blob_name \<noteq> None \<and> \<not> fail_if_already_exists
        then {(Write_failed, repository_store(blob_name := None)),
              (Write_failed, repository_store(blob_name \<mapsto> partial_content))}
        else {})"

lemma write_blob_overwriting_cases:
  assumes "(response, repository_store') \<in> write_blob_overwriting
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
  shows "repository_store' = repository_store
         \<or> repository_store'
           = write_blob_effect fail_if_already_exists blob_name content repository_store
         \<or> (repository_store blob_name = None
            \<and> repository_store' = repository_store(blob_name \<mapsto> partial_content))
         \<or> (repository_store blob_name \<noteq> None
            \<and> \<not> fail_if_already_exists
            \<and> (repository_store' = repository_store(blob_name := None)
               \<or> repository_store' = repository_store(blob_name \<mapsto> partial_content)))"
proof -
  from assms consider
      "(response, repository_store') \<in> write_blob
                                           fail_if_already_exists
                                           blob_name
                                           content
                                           repository_store"
    | "repository_store blob_name \<noteq> None
       \<and> \<not> fail_if_already_exists
       \<and> (repository_store' = repository_store(blob_name := None)
          \<or> repository_store' = repository_store(blob_name \<mapsto> partial_content))"
    by (auto simp: write_blob_overwriting_def split: if_splits)
  then show ?thesis
  proof cases
    case 1
    from write_blob_store_cases[OF 1] show ?thesis by blast
  next
    case 2
    then show ?thesis by blast
  qed
qed

lemma write_blob_overwriting_frame:
  assumes "(response, repository_store') \<in> write_blob_overwriting
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
    and "other \<noteq> blob_name"
  shows "repository_store' other = repository_store other"
  using write_blob_overwriting_cases[OF assms(1)] assms(2) by (auto simp: write_blob_effect_def)

lemma write_blob_overwriting_keeps_old:
  assumes "(response, repository_store') \<in> write_blob_overwriting
                                               False
                                               blob_name
                                               content
                                               repository_store"
    and "repository_store blob_name \<noteq> None \<longrightarrow> repository_store' blob_name = repository_store blob_name"
  shows "repository_store' = repository_store
         \<or> repository_store' = repository_store(blob_name \<mapsto> content)
         \<or> (repository_store blob_name = None
            \<and> repository_store' = repository_store(blob_name \<mapsto> partial_content))"
proof -
  from write_blob_overwriting_cases[OF assms(1)]
  have "repository_store' = repository_store
        \<or> repository_store' = repository_store(blob_name \<mapsto> content)
        \<or> (repository_store blob_name = None
           \<and> repository_store' = repository_store(blob_name \<mapsto> partial_content))
        \<or> (repository_store blob_name \<noteq> None
           \<and> (repository_store' = repository_store(blob_name := None)
              \<or> repository_store' = repository_store(blob_name \<mapsto> partial_content)))"
    by (auto simp: write_blob_effect_def)
  then show ?thesis
  proof (elim disjE)
    assume "repository_store blob_name \<noteq> None
            \<and> (repository_store' = repository_store(blob_name := None)
               \<or> repository_store' = repository_store(blob_name \<mapsto> partial_content))"
    then have present: "repository_store blob_name \<noteq> None"
      and cases: "repository_store' = repository_store(blob_name := None)
                  \<or> repository_store' = repository_store(blob_name \<mapsto> partial_content)" by blast+
    from cases show ?thesis
    proof
      assume "repository_store' = repository_store(blob_name := None)"
      with assms(2) present show ?thesis by simp
    next
      assume partial: "repository_store' = repository_store(blob_name \<mapsto> partial_content)"
      with assms(2) present have "repository_store blob_name = Some partial_content" by simp
      with partial show ?thesis by (simp add: fun_upd_idem)
    qed
  qed blast+
qed

text \<open>A write changes the store only at the blob it names, whatever it reports.\<close>

lemma write_blob_frame:
  assumes "(response, repository_store') \<in> write_blob
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
    and "other \<noteq> blob_name"
  shows "repository_store' other = repository_store other"
  using write_blob_store_cases[OF assms(1)] assms(2) by (auto simp: write_blob_effect_def)

lemma write_blob_frame_exists:
  assumes "(response, repository_store') \<in> write_blob
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
    and "other \<noteq> blob_name"
  shows "(repository_store' other \<noteq> None) = (repository_store other \<noteq> None)"
  using write_blob_frame[OF assms] by simp

text \<open>
  A create-if-absent write of an existing blob leaves the store unchanged, whatever it reports
  (BC-G3): also when the existing blob is a partial one.
\<close>

lemma write_blob_create_if_absent_exists:
  assumes "(response, repository_store') \<in> write_blob True blob_name content repository_store"
    and "repository_store blob_name = Some existing"
  shows "(response = Already_exists \<or> response = Write_failed)
         \<and> repository_store' = repository_store"
  using assms by (auto simp: write_blob_def write_blob_atomic_def write_blob_effect_def write_blob_response_def split: if_splits)

lemma write_blob_create_if_absent_keeps_content:
  assumes "(response, repository_store') \<in> write_blob True blob_name content repository_store"
    and "repository_store blob_name = Some existing"
  shows "repository_store' blob_name = Some existing"
  using write_blob_create_if_absent_exists[OF assms] assms(2) by simp

text \<open>A create-if-absent write that reports success of a missing blob writes it.\<close>

lemma write_blob_create_if_absent_missing:
  assumes "(Write_succeeded, repository_store') \<in> write_blob True blob_name content repository_store"
    and "repository_store blob_name = None"
  shows "repository_store' = repository_store(blob_name \<mapsto> content)"
  using assms
  by (auto simp: write_blob_def write_blob_atomic_def write_blob_effect_def write_blob_response_def split: if_splits)

text \<open>
  A create-if-absent write of a missing blob, that does not report failure, reports success and
  writes the blob.
\<close>

lemma write_blob_create_if_absent_absent:
  assumes "(response, repository_store') \<in> write_blob True blob_name content repository_store"
    and "repository_store blob_name = None"
    and "response \<noteq> Write_failed"
  shows "response = Write_succeeded \<and> repository_store' = repository_store(blob_name \<mapsto> content)"
  using assms
  by (auto simp: write_blob_def write_blob_atomic_def write_blob_effect_def write_blob_response_def split: if_splits)

text \<open>A write without the flag, reported as a success, replaces the blob.\<close>

lemma write_blob_overwrite:
  assumes "(Write_succeeded, repository_store') \<in> write_blob
                                                      False
                                                      blob_name
                                                      content
                                                      repository_store"
  shows "repository_store' = repository_store(blob_name \<mapsto> content)"
  using assms
  by (auto simp: write_blob_def write_blob_atomic_def write_blob_effect_def write_blob_response_def split: if_splits)

text \<open>The outcomes of a write that reports success are those of an atomic write.\<close>

lemma write_blob_Write_succeeded:
  "((Write_succeeded, repository_store') \<in> write_blob fail blob_name content repository_store)
   = ((Write_succeeded, repository_store')
        \<in> write_blob_atomic fail blob_name content repository_store)"
  by (auto simp: write_blob_def split: if_splits)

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
  by (auto simp: write_blob_def write_blob_atomic_def write_blob_effect_def write_blob_response_def
      split: if_splits)

text \<open>
  A write that reports failure changes nothing, writes the blob, or leaves a partial blob where
  none existed: it never writes anything else, and it never removes a blob.
\<close>

lemma write_blob_failed:
  assumes "(Write_failed, repository_store') \<in> write_blob
                                                   fail_if_already_exists
                                                   blob_name
                                                   content
                                                   repository_store"
  shows "repository_store' = repository_store
         \<or> repository_store'
           = write_blob_effect fail_if_already_exists blob_name content repository_store
         \<or> (repository_store blob_name = None
            \<and> repository_store' = repository_store(blob_name \<mapsto> partial_content))"
  using write_blob_store_cases[OF assms] .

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

subsection \<open>Interface lemmas of reads and deletes\<close>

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

lemma list_blobs_by_prefix_consistent_store:
  "(response, repository_store') \<in> list_blobs_by_prefix_consistent has_prefix prefix repository_store
    \<Longrightarrow> repository_store' = repository_store"
  by (simp add: list_blobs_by_prefix_consistent_def)

text \<open>A read directly after a write that reported success returns the written content.\<close>

lemma read_blob_after_write_blob_atomic:
  assumes "(write_result, repository_store') \<in> write_blob_atomic
                                                   fail_if_already_exists
                                                   blob_name
                                                   content
                                                   repository_store"
    and "write_result = Write_succeeded"
    and "(read_result, repository_store'') \<in> read_blob blob_name repository_store'"
  shows "read_result = Blob_content content"
  using assms write_blob_atomic_succeeded[OF assms(1,2)] by (simp add: read_blob_def)

lemma read_blob_response:
  assumes "(response, repository_store') \<in> read_blob blob_name repository_store"
  shows "(response = Blob_content content) = (repository_store blob_name = Some content)"
    and "(response = No_such_blob) = (repository_store blob_name = None)"
  using assms by (auto simp: read_blob_def split: option.splits)

text \<open>A consistent listing returns exactly the present blobs whose names have the prefix.\<close>

lemma list_blobs_by_prefix_consistent_response:
  assumes "(names, repository_store') \<in> list_blobs_by_prefix_consistent has_prefix prefix repository_store"
  shows "(blob_name \<in> names) = (repository_store blob_name \<noteq> None \<and> has_prefix blob_name prefix)"
  using assms by (simp add: list_blobs_by_prefix_consistent_def)

text \<open>Every name a listing returns is a present blob that has the prefix.\<close>

lemma list_blobs_by_prefix_response:
  assumes "(names, repository_store') \<in> list_blobs_by_prefix has_prefix prefix repository_store"
    and "blob_name \<in> names"
  shows "repository_store blob_name \<noteq> None \<and> has_prefix blob_name prefix"
  using assms by (auto simp: list_blobs_by_prefix_def)

text \<open>
  Every outcome of a delete is a removal of some subset of the named blobs: the success removes all
  of them, a failure any subset.
\<close>

lemma delete_blobs_cases:
  assumes "(response, repository_store') \<in> delete_blobs_ignoring_if_not_exists
                                               blob_names
                                               repository_store"
  obtains (succeeded) "response = Delete_succeeded"
    "repository_store' = delete_blobs_effect blob_names repository_store"
  | (failed) removed where "response = Delete_failed" "removed \<subseteq> blob_names"
    "repository_store' = delete_blobs_effect removed repository_store"
  using assms by (auto simp: delete_blobs_ignoring_if_not_exists_def)

text \<open>A delete, whatever its outcome, changes the store only at the blobs it names (BC-G1).\<close>

lemma delete_blobs_frame:
  assumes "(response, repository_store') \<in> delete_blobs_ignoring_if_not_exists
                                               blob_names
                                               repository_store"
    and "other \<notin> blob_names"
  shows "repository_store' other = repository_store other"
  using assms
  by (cases rule: delete_blobs_cases) (auto simp: delete_blobs_effect_def)

text \<open>
  A blob that is named is either as it was or absent, whatever the outcome; after a success it is
  absent.
\<close>

lemma delete_blobs_named:
  assumes "(response, repository_store') \<in> delete_blobs_ignoring_if_not_exists
                                               blob_names
                                               repository_store"
  shows "repository_store' blob_name = repository_store blob_name
         \<or> repository_store' blob_name = None"
  using assms by (cases rule: delete_blobs_cases) (auto simp: delete_blobs_effect_def)

lemma delete_blobs_absent:
  assumes "(response, repository_store') \<in> delete_blobs_ignoring_if_not_exists
                                               blob_names
                                               repository_store"
    and "blob_name \<in> blob_names" and "response = Delete_succeeded"
  shows "repository_store' blob_name = None"
  using assms by (cases rule: delete_blobs_cases) (auto simp: delete_blobs_effect_def)

text \<open>
  A delete never creates or changes a blob: a blob present afterwards is present before with the
  same content.
\<close>

lemma delete_blobs_only_removes:
  assumes "(response, repository_store') \<in> delete_blobs_ignoring_if_not_exists
                                               blob_names
                                               repository_store"
    and "repository_store' blob_name = Some content"
  shows "repository_store blob_name = Some content"
  using assms by (cases rule: delete_blobs_cases) (auto simp: delete_blobs_effect_def split: if_splits)

text \<open>
  Deleting blobs that are all absent changes nothing, and is not an error for a success (BC-G4:
  idempotence); a failure changes nothing either.
\<close>

lemma delete_blobs_absent_unchanged:
  assumes "(response, repository_store') \<in> delete_blobs_ignoring_if_not_exists
                                               blob_names
                                               repository_store"
    and "\<forall>blob_name \<in> blob_names. repository_store blob_name = None"
  shows "repository_store' = repository_store"
  using assms
  by (cases rule: delete_blobs_cases) (auto simp: delete_blobs_effect_def fun_eq_iff)

text \<open>Deleting one blob successfully is the update of that blob to absent.\<close>

lemma delete_blobs_single:
  assumes "(response, repository_store') \<in> delete_blobs_ignoring_if_not_exists
                                               {blob_name}
                                               repository_store"
    and "response = Delete_succeeded"
  shows "repository_store' = repository_store(blob_name := None)"
  using assms
  by (auto simp: delete_blobs_ignoring_if_not_exists_def delete_blobs_effect_def fun_eq_iff)

subsection \<open>The late landing of a write that was reported failed\<close>

text \<open>
  A cloud repository client that gives up on a request (a timeout, a failed connection, an abort of
  the call) does not stop the object store from executing the request it had already sent: the
  request lands later, after the issuer was told that it failed. The store applies it as it would
  have applied it when it was issued, to the store as it is then: a create-if-absent request finds
  the blob present or absent as of the landing, an overwrite replaces whatever is there.
  @{text land_blob} is that late effect; it is the effect of the write at the time of the landing.
  The local file system container has no such outcome (its calls return when the effect is done).
\<close>

definition land_blob ::
  "bool \<Rightarrow> 'name \<Rightarrow> 'content \<Rightarrow> ('name, 'content) blob_store \<Rightarrow> ('name, 'content) blob_store"
  where "land_blob fail_if_already_exists blob_name content repository_store
         = write_blob_effect fail_if_already_exists blob_name content repository_store"

lemma land_blob_cases:
  "land_blob fail_if_already_exists blob_name content repository_store = repository_store
   \<or> land_blob fail_if_already_exists blob_name content repository_store
     = repository_store(blob_name \<mapsto> content)"
  by (auto simp: land_blob_def write_blob_effect_def)

lemma land_blob_frame:
  assumes "other \<noteq> blob_name"
  shows "land_blob fail_if_already_exists blob_name content repository_store other
         = repository_store other"
  using assms by (auto simp: land_blob_def write_blob_effect_def)

lemma land_blob_create_if_absent_present:
  assumes "repository_store blob_name \<noteq> None"
  shows "land_blob True blob_name content repository_store = repository_store"
  using assms by (simp add: land_blob_def write_blob_effect_def)

lemma land_blob_never_removes:
  assumes "repository_store other \<noteq> None"
  shows "land_blob fail_if_already_exists blob_name content repository_store other \<noteq> None"
  using assms by (auto simp: land_blob_def write_blob_effect_def)

end
