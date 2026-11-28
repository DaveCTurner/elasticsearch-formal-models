theory Repository_Data
  imports Identifiers Blob_Container
begin

section \<open>Repository data and the blob layout\<close>

text \<open>
  The contents of a repository as a blob store: the names of the blobs, the parsed value of a root
  blob (@{text RepositoryData}), and the reference graph from that value to the blobs it needs.
  On top of the graph the theory defines @{text intact} (every blob reachable from a root blob
  is present) and @{text restorable} (every blob a restore of a snapshot reads is present),
  which the safety theorems are about, and the lemmas that say they survive a store that only
  grows.
\<close>

subsection \<open>Blob names\<close>

text \<open>
  A data file of a shard snapshot. The Java names a new file @{text "__<uuid>"} when it is uploaded
  as a blob, or @{text "v__<uuid>"} when it is virtual: its content is carried in the shard
  snapshot's metadata and no blob is ever written for it.
\<close>

datatype data_file = Stored_file uuid | Virtual_file uuid

text \<open>The UUID in a data file's name.\<close>

primrec data_file_uuid :: "data_file \<Rightarrow> uuid"
  where "data_file_uuid (Stored_file uuid) = uuid"
  | "data_file_uuid (Virtual_file uuid) = uuid"

text \<open>
  The names of the blobs in the repository:

  \<^item> @{text "index-<generation>"} and @{text "index.latest"} in the root container;
  \<^item> @{text "snap-<snapshot uuid>.dat"} (the @{text SnapshotInfo}) and
    @{text "meta-<snapshot uuid>.dat"} (the global metadata) in the root container;
  \<^item> @{text "indices/<index id>/meta-<uuid>.dat"}, the metadata of an index;
  \<^item> under @{text "indices/<index id>/<shard id>/"}: the shard generation blob
    @{text "index-<shard generation>"}, the shard snapshot @{text "snap-<snapshot uuid>.dat"}
    and the data blobs @{text "__<uuid>"}.

  The model gives the snapshot-level and shard-level names by the snapshot id, and the others by
  a UUID, as the Java does.
\<close>

datatype blob_name =
    Index_generation_blob generation
  | Index_latest_blob
  | Snapshot_info_blob snapshot_id
  | Global_metadata_blob snapshot_id
  | Index_metadata_blob index_id uuid
  | Shard_generation_blob index_id shard_id uuid
  | Shard_snapshot_blob index_id shard_id snapshot_id
  | Data_blob index_id shard_id uuid

text \<open>The UUID a blob's name contains, if it is a name generated at write time.\<close>

primrec blob_uuid :: "blob_name \<Rightarrow> uuid option"
  where "blob_uuid (Index_generation_blob generation) = None"
  | "blob_uuid Index_latest_blob = None"
  | "blob_uuid (Snapshot_info_blob snapshot) = None"
  | "blob_uuid (Global_metadata_blob snapshot) = None"
  | "blob_uuid (Index_metadata_blob index uuid) = Some uuid"
  | "blob_uuid (Shard_generation_blob index shard uuid) = Some uuid"
  | "blob_uuid (Shard_snapshot_blob index shard snapshot) = None"
  | "blob_uuid (Data_blob index shard uuid) = Some uuid"

text \<open>The snapshot a blob's name contains, if it is named after a snapshot.\<close>

primrec blob_snapshot :: "blob_name \<Rightarrow> snapshot_id option"
  where "blob_snapshot (Index_generation_blob generation) = None"
  | "blob_snapshot Index_latest_blob = None"
  | "blob_snapshot (Snapshot_info_blob snapshot) = Some snapshot"
  | "blob_snapshot (Global_metadata_blob snapshot) = Some snapshot"
  | "blob_snapshot (Index_metadata_blob index uuid) = None"
  | "blob_snapshot (Shard_generation_blob index shard uuid) = None"
  | "blob_snapshot (Shard_snapshot_blob index shard snapshot) = Some snapshot"
  | "blob_snapshot (Data_blob index shard uuid) = None"

text \<open>
  The shard container a blob lives in, @{text "indices/<index id>/<shard id>/"}: the shard generation
  blob, the shard snapshot blob and the data blobs of one shard. The root blobs, the root
  metadata blobs and the index metadata blobs are in no shard container.
\<close>

primrec blob_shard :: "blob_name \<Rightarrow> (index_id \<times> shard_id) option"
  where "blob_shard (Index_generation_blob generation) = None"
  | "blob_shard Index_latest_blob = None"
  | "blob_shard (Snapshot_info_blob snapshot) = None"
  | "blob_shard (Global_metadata_blob snapshot) = None"
  | "blob_shard (Index_metadata_blob index uuid) = None"
  | "blob_shard (Shard_generation_blob index shard uuid) = Some (index, shard)"
  | "blob_shard (Shard_snapshot_blob index shard snapshot) = Some (index, shard)"
  | "blob_shard (Data_blob index shard uuid) = Some (index, shard)"

subsection \<open>@{text RepositoryData}\<close>

text \<open>
  The parsed value of a root @{text "index-<generation>"} blob (@{text RepositoryData.java}). The
  generation is not a field: the blob name carries it. The fields are:

  \<^item> @{text snapshots}: the snapshots;
  \<^item> @{text snapshot_shards}: the shards each snapshot covers. The Java derives these from the
    number of shards in the snapshot's index metadata, and the model records them here instead of
    parsing metadata;
  \<^item> @{text shard_generations} (@{text ShardGenerations}): the latest generation of each shard.
    It is cumulative across snapshots;
  \<^item> @{text index_meta_data_generations} (@{text IndexMetaDataGenerations}): the blob that holds
    each snapshot's metadata of each of its indices. Two snapshots may share a blob. The Java maps
    the snapshot to an identifier and the identifier to the blob's UUID, and the model maps to the
    UUID directly.
\<close>

record repository_data =
  snapshots :: "snapshot_id set"
  snapshot_shards :: "snapshot_id \<Rightarrow> (index_id \<times> shard_id) set"
  shard_generations :: "index_id \<Rightarrow> shard_id \<Rightarrow> shard_generation option"
  index_meta_data_generations :: "snapshot_id \<Rightarrow> index_id \<Rightarrow> uuid option"

subsection \<open>Blob contents\<close>

text \<open>
  The content of a blob. The contents the model does not look inside are constants.

  \<^item> a @{type repository_data} for @{text "index-<generation>"}, and for @{text "index.latest"}
    the generation it names (the Java writes it as 8 bytes);
  \<^item> @{text Snapshot_info}, @{text Global_metadata}, @{text Index_metadata}: opaque;
  \<^item> @{text Shard_generation_content}: the data files of every snapshot of the shard
    (@{text BlobStoreIndexShardSnapshots}, which also lists the snapshots);
  \<^item> @{text Shard_snapshot_content}: the data files of one shard snapshot
    (@{text BlobStoreIndexShardSnapshot});
  \<^item> @{text Data_content}: the bytes of a data blob, opaque.
\<close>

datatype blob_content =
    Repository_data_blob repository_data
  | Index_latest_generation generation
  | Snapshot_info
  | Global_metadata
  | Index_metadata
  | Shard_generation_content "data_file set"
  | Shard_snapshot_content "data_file set"
  | Data_content

type_synonym repository_blob_store = "(blob_name, blob_content) blob_store"

text \<open>The kind of content a blob name holds.\<close>

definition content_fits :: "blob_name \<Rightarrow> blob_content \<Rightarrow> bool"
  where "content_fits blob_name content =
    (case blob_name of
       Index_generation_blob generation \<Rightarrow>
         (case content of Repository_data_blob repository_data \<Rightarrow> True | _ \<Rightarrow> False)
     | Index_latest_blob \<Rightarrow>
         (case content of Index_latest_generation generation \<Rightarrow> True | _ \<Rightarrow> False)
     | Snapshot_info_blob snapshot \<Rightarrow> content = Snapshot_info
     | Global_metadata_blob snapshot \<Rightarrow> content = Global_metadata
     | Index_metadata_blob index uuid \<Rightarrow> content = Index_metadata
     | Shard_generation_blob index shard uuid \<Rightarrow>
         (case content of Shard_generation_content files \<Rightarrow> True | _ \<Rightarrow> False)
     | Shard_snapshot_blob index shard snapshot \<Rightarrow>
         (case content of Shard_snapshot_content files \<Rightarrow> True | _ \<Rightarrow> False)
     | Data_blob index shard uuid \<Rightarrow> content = Data_content)"

subsection \<open>The reference graph\<close>

text \<open>The names of the blobs a store holds.\<close>

definition present_blobs :: "('name, 'content) blob_store \<Rightarrow> 'name set"
  where "present_blobs repository_store = {blob_name. repository_store blob_name \<noteq> None}"

text \<open>The stored data blobs of a set of data files, which are the non-virtual ones.\<close>

definition stored_data_blobs :: "index_id \<Rightarrow> shard_id \<Rightarrow> data_file set \<Rightarrow> blob_name set"
  where "stored_data_blobs index shard files = {Data_blob index shard uuid | uuid. Stored_file uuid \<in> files}"

text \<open>
  The blobs a blob names in its content: a shard generation blob and a shard snapshot name the
  data blobs they list. Virtual files have no blob. The blob is read from the store, so a missing
  blob names nothing.
\<close>

definition blob_children :: "repository_blob_store \<Rightarrow> blob_name \<Rightarrow> blob_name set"
  where "blob_children repository_store blob_name =
    (case blob_name of
       Shard_generation_blob index shard uuid \<Rightarrow>
         (case repository_store blob_name of
            Some (Shard_generation_content files) \<Rightarrow> stored_data_blobs index shard files
          | _ \<Rightarrow> {})
     | Shard_snapshot_blob index shard snapshot \<Rightarrow>
         (case repository_store blob_name of
            Some (Shard_snapshot_content files) \<Rightarrow> stored_data_blobs index shard files
          | _ \<Rightarrow> {})
     | _ \<Rightarrow> {})"

text \<open>
  A shard blob names data blobs of its own shard only. A data file that a shard snapshot reuses
  from the history it read is therefore a blob of the same shard container, and no shard's blobs
  can name another shard's.
\<close>

lemma blob_children_own_shard:
  assumes "blob_shard parent = Some key"
    and "child \<in> blob_children repository_store parent"
  shows "blob_shard child = Some key"
  using assms
  by (cases parent)
    (auto simp: blob_children_def stored_data_blobs_def split: option.splits blob_content.splits)

text \<open>The blobs a snapshot's own metadata blobs: the root and index metadata.\<close>

definition snapshot_metadata_blobs :: "snapshot_id \<Rightarrow> (index_id \<Rightarrow> uuid option) \<Rightarrow> blob_name set"
  where "snapshot_metadata_blobs snapshot metas =
    {Snapshot_info_blob snapshot, Global_metadata_blob snapshot}
    \<union> {Index_metadata_blob index uuid | index uuid. metas index = Some uuid}"

text \<open>
  The content a finalizing master writes for each of the snapshot's metadata blobs. The model
  does not look inside any of them.
\<close>

definition metadata_blob_content :: "blob_name \<Rightarrow> blob_content"
  where "metadata_blob_content blob_name =
    (case blob_name of
       Global_metadata_blob snapshot \<Rightarrow> Global_metadata
     | Index_metadata_blob index uuid \<Rightarrow> Index_metadata
     | _ \<Rightarrow> Snapshot_info)"

lemma snapshot_metadata_blobs_not_root:
  "blob_name \<in> snapshot_metadata_blobs snapshot metas \<Longrightarrow> blob_name \<noteq> Index_generation_blob generation"
  by (auto simp: snapshot_metadata_blobs_def)

lemma metadata_blob_content_fits:
  "blob_name \<in> snapshot_metadata_blobs snapshot metas
    \<Longrightarrow> content_fits blob_name (metadata_blob_content blob_name)"
  by (auto simp: snapshot_metadata_blobs_def metadata_blob_content_def content_fits_def)

text \<open>The shard-level blobs a snapshot's successful shards wrote.\<close>

definition snapshot_shard_blobs ::
  "snapshot_id \<Rightarrow> (index_id \<times> shard_id \<Rightarrow> shard_generation option) \<Rightarrow> blob_name set"
  where "snapshot_shard_blobs snapshot generations =
    {Shard_snapshot_blob index shard snapshot | index shard. generations (index, shard) \<noteq> None}
    \<union> {Shard_generation_blob index shard uuid
       | index shard uuid. generations (index, shard) = Some (Shard_generation uuid)}"

text \<open>
  The blobs a @{type repository_data} names directly, for one snapshot: its root metadata, its
  index metadata and its shard snapshots.
\<close>

definition snapshot_references :: "repository_data \<Rightarrow> snapshot_id \<Rightarrow> blob_name set"
  where "snapshot_references repository_data snapshot =
    {Snapshot_info_blob snapshot, Global_metadata_blob snapshot}
    \<union> {Index_metadata_blob index uuid
       | index uuid. index_meta_data_generations repository_data snapshot index = Some uuid}
    \<union> {Shard_snapshot_blob index shard snapshot
       | index shard. (index, shard) \<in> snapshot_shards repository_data snapshot}"

text \<open>
  The shard generation blobs a @{type repository_data} names. A shard has exactly one reachable
  shard generation blob, the latest, which is why they are not per snapshot.
\<close>

definition shard_generation_blobs :: "repository_data \<Rightarrow> blob_name set"
  where "shard_generation_blobs repository_data =
    {Shard_generation_blob index shard uuid
     | index shard uuid. shard_generations repository_data index shard = Some (Shard_generation uuid)}"

definition referenced_blobs :: "repository_data \<Rightarrow> blob_name set"
  where "referenced_blobs repository_data =
    (\<Union>snapshot \<in> snapshots repository_data. snapshot_references repository_data snapshot)
    \<union> shard_generation_blobs repository_data"

text \<open>A set of blobs together with the data blobs their contents name.\<close>

definition blob_closure :: "repository_blob_store \<Rightarrow> blob_name set \<Rightarrow> blob_name set"
  where "blob_closure repository_store roots = roots \<union> (\<Union>root \<in> roots.
                                                                    blob_children
                                                                    repository_store
                                                                    root)"

text \<open>
  The blobs a single snapshot references, with the data blobs of its shards. The reference graph
  has depth two, so one step of @{const blob_children} gives the closure.
\<close>

definition snapshot_blobs :: "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> snapshot_id \<Rightarrow> blob_name set"
  where "snapshot_blobs repository_store repository_data snapshot =
    blob_closure repository_store (snapshot_references repository_data snapshot)"

text \<open>
  The closure of the reference graph from a @{type repository_data}, which depends on the store
  because the contents of the shard blobs name further blobs.
\<close>

definition reachable_blobs :: "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> blob_name set"
  where "reachable_blobs repository_store repository_data =
    blob_closure repository_store (referenced_blobs repository_data)"

text \<open>The empty @{type repository_data}.\<close>

definition empty_repository_data :: repository_data
  where "empty_repository_data =
    \<lparr>
      snapshots                   = {},
      snapshot_shards             = \<lambda>snapshot. {},
      shard_generations           = \<lambda>index shard. None,
      index_meta_data_generations = \<lambda>snapshot index. None
    \<rparr>"

lemma reachable_blobs_empty: "reachable_blobs repository_store empty_repository_data = {}"
  by (simp add: reachable_blobs_def blob_closure_def referenced_blobs_def
      shard_generation_blobs_def empty_repository_data_def)

subsection \<open>@{text RepositoryData.addSnapshot}\<close>

text \<open>
  The @{type repository_data} after a snapshot has been added (@{text "RepositoryData.java:351-402"}):
  the snapshot with its shards and index metadata blobs, and the new shard generations replacing
  the old ones. The Java returns the data unchanged if the snapshot is already present. The model
  does not need that case, because a snapshot is finalized once. @{text generations} are the shard
  generations reported by the successful shards, and @{text metas} the index metadata blob of each
  of the snapshot's indices.
\<close>

definition add_snapshot ::
  "snapshot_id \<Rightarrow> (index_id \<times> shard_id \<Rightarrow> shard_generation option)
    \<Rightarrow> (index_id \<Rightarrow> uuid option) \<Rightarrow> repository_data \<Rightarrow> repository_data"
  where "add_snapshot snapshot generations metas repository_data =
    repository_data\<lparr>
      snapshots                   := insert snapshot (snapshots repository_data),
      snapshot_shards             := (snapshot_shards repository_data)
                      (snapshot := {(index, shard). generations (index, shard) \<noteq> None}),
      shard_generations           := (\<lambda>index shard.
                    case generations (index, shard) of
                      Some generation \<Rightarrow> Some generation
                    | None \<Rightarrow> shard_generations repository_data index shard),
      index_meta_data_generations := (index_meta_data_generations repository_data)(snapshot := metas)
    \<rparr>"

text \<open>Every blob the new data names is one the old data named or one the snapshot wrote.\<close>

lemma referenced_blobs_add_snapshot:
  "referenced_blobs (add_snapshot snapshot generations metas repository_data)
    \<subseteq> referenced_blobs repository_data \<union> snapshot_metadata_blobs snapshot metas
      \<union> snapshot_shard_blobs snapshot generations"
  by (auto simp: referenced_blobs_def snapshot_references_def shard_generation_blobs_def
      add_snapshot_def snapshot_metadata_blobs_def snapshot_shard_blobs_def split: if_splits option.splits)

text \<open>
  A @{type repository_data} keeps the snapshots of an older one: each snapshot of the older data is
  in the newer, with the same shards and the same direct references. The older snapshots then
  keep every blob they referenced.
\<close>

definition keeps_snapshots :: "repository_data \<Rightarrow> repository_data \<Rightarrow> bool"
  where "keeps_snapshots old new =
    (\<forall>other \<in> snapshots old.
       other \<in> snapshots new
       \<and> snapshot_shards new other = snapshot_shards old other
       \<and> snapshot_references new other = snapshot_references old other)"

lemma keeps_snapshots_snapshots: "keeps_snapshots old new \<Longrightarrow> snapshots old \<subseteq> snapshots new"
  by (auto simp: keeps_snapshots_def)

text \<open>
  Adding a snapshot whose id is new keeps every earlier snapshot. If the id were already in the
  data, the new snapshot's shards and index metadata would replace the earlier ones.
\<close>

lemma add_snapshot_keeps_snapshots:
  assumes "snapshot \<notin> snapshots repository_data"
  shows "keeps_snapshots repository_data (add_snapshot snapshot generations metas repository_data)"
  using assms
  by (auto simp: keeps_snapshots_def add_snapshot_def snapshot_references_def)

subsection \<open>Shard blobs that are complete\<close>

text \<open>
  The shard generation blob exists, lists data files, and every stored data blob it lists is
  present.
\<close>

definition shard_generation_blob_ok ::
  "repository_blob_store \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> uuid \<Rightarrow> bool"
  where "shard_generation_blob_ok repository_store index shard uuid =
    (\<exists>files. repository_store (Shard_generation_blob index shard uuid) = Some (Shard_generation_content files)
             \<and> stored_data_blobs index shard files \<subseteq> present_blobs repository_store)"

text \<open>The shard snapshot blob exists and every stored data blob it lists is present.\<close>

definition shard_snapshot_blob_ok ::
  "repository_blob_store \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> snapshot_id \<Rightarrow> bool"
  where "shard_snapshot_blob_ok repository_store index shard snapshot =
    (\<exists>files. repository_store (Shard_snapshot_blob index shard snapshot) = Some (Shard_snapshot_content files)
             \<and> stored_data_blobs index shard files \<subseteq> present_blobs repository_store)"

lemma shard_generation_blob_ok_closure:
  "shard_generation_blob_ok repository_store index shard uuid
    \<Longrightarrow> insert (Shard_generation_blob index shard uuid)
          (blob_children repository_store (Shard_generation_blob index shard uuid))
        \<subseteq> present_blobs repository_store"
  by (auto simp: shard_generation_blob_ok_def blob_children_def present_blobs_def)

lemma shard_snapshot_blob_ok_closure:
  "shard_snapshot_blob_ok repository_store index shard snapshot
    \<Longrightarrow> insert (Shard_snapshot_blob index shard snapshot)
          (blob_children repository_store (Shard_snapshot_blob index shard snapshot))
        \<subseteq> present_blobs repository_store"
  by (auto simp: shard_snapshot_blob_ok_def blob_children_def present_blobs_def)

text \<open>
  A snapshot that has been added references only present blobs, given that the old data's blobs
  are present, the snapshot's metadata blobs are present, and its successful shards wrote
  complete shard blobs.
\<close>

lemma reachable_blobs_add_snapshot:
  assumes "reachable_blobs repository_store repository_data \<subseteq> present_blobs repository_store"
    and "snapshot_metadata_blobs snapshot metas \<subseteq> present_blobs repository_store"
    and "\<And>index shard generation.
           generations (index, shard) = Some generation
           \<Longrightarrow> shard_snapshot_blob_ok repository_store index shard snapshot
             \<and> (\<forall>uuid. generation = Shard_generation uuid
                  \<longrightarrow> shard_generation_blob_ok repository_store index shard uuid)"
  shows "reachable_blobs repository_store (add_snapshot snapshot generations metas repository_data)
          \<subseteq> present_blobs repository_store"
proof
  fix blob_name
  assume "blob_name \<in> reachable_blobs repository_store
                         (add_snapshot snapshot generations metas repository_data)"
  then obtain root where
    root: "root \<in> referenced_blobs (add_snapshot snapshot generations metas repository_data)"
    and name: "blob_name = root \<or> blob_name \<in> blob_children repository_store root"
    by (auto simp: reachable_blobs_def blob_closure_def)
  from root referenced_blobs_add_snapshot
  have "root \<in> referenced_blobs repository_data
        \<or> root \<in> snapshot_metadata_blobs snapshot metas
        \<or> root \<in> snapshot_shard_blobs snapshot generations"
    by blast
  then show "blob_name \<in> present_blobs repository_store"
  proof (elim disjE)
    assume "root \<in> referenced_blobs repository_data"
    then show ?thesis
      using assms(1) name by (auto simp: reachable_blobs_def blob_closure_def)
  next
    assume "root \<in> snapshot_metadata_blobs snapshot metas"
    then show ?thesis
      using assms(2) name
      by (auto simp: snapshot_metadata_blobs_def blob_children_def split: blob_name.splits)
  next
    assume "root \<in> snapshot_shard_blobs snapshot generations"
    then consider
      index shard generation where "root = Shard_snapshot_blob index shard snapshot"
        and "generations (index, shard) = Some generation"
    | index shard uuid where "root = Shard_generation_blob index shard uuid"
        and "generations (index, shard) = Some (Shard_generation uuid)"
      by (auto simp: snapshot_shard_blobs_def)
    then show ?thesis
    proof cases
      case (1 index shard generation)
      from assms(3)[OF 1(2)] have "shard_snapshot_blob_ok repository_store index shard snapshot" by blast
      from shard_snapshot_blob_ok_closure[OF this] name 1(1)
      show ?thesis by auto
    next
      case (2 index shard uuid)
      from assms(3)[OF 2(2)] have "shard_generation_blob_ok repository_store index shard uuid" by blast
      from shard_generation_blob_ok_closure[OF this] name 2(1)
      show ?thesis by auto
    qed
  qed
qed

text \<open>
  A shard generation blob that the repository data names, whose store is intact, and whose content
  has the right kind, is complete: it lists data files and every stored data blob it lists is
  present.
\<close>

lemma shard_generation_blob_ok_reachable:
  assumes "reachable_blobs repository_store repository_data \<subseteq> present_blobs repository_store"
    and "shard_generations repository_data index shard = Some (Shard_generation uuid)"
    and "\<forall>blob_name content. repository_store blob_name = Some content
           \<longrightarrow> content_fits blob_name content"
  shows "shard_generation_blob_ok repository_store index shard uuid"
proof -
  have root: "Shard_generation_blob index shard uuid \<in> referenced_blobs repository_data"
    using assms(2) by (auto simp: referenced_blobs_def shard_generation_blobs_def)
  then have present: "Shard_generation_blob index shard uuid \<in> present_blobs repository_store"
    using assms(1) by (auto simp: reachable_blobs_def blob_closure_def)
  then obtain content where
    content: "repository_store (Shard_generation_blob index shard uuid) = Some content"
    by (auto simp: present_blobs_def)
  with assms(3) have "content_fits (Shard_generation_blob index shard uuid) content" by blast
  then obtain files where files: "content = Shard_generation_content files"
    by (cases content) (auto simp: content_fits_def)
  have "stored_data_blobs index shard files \<subseteq> present_blobs repository_store"
  proof
    fix blob_name
    assume "blob_name \<in> stored_data_blobs index shard files"
    then have "blob_name \<in> blob_children repository_store (Shard_generation_blob index shard uuid)"
      using content files by (simp add: blob_children_def)
    with root assms(1) show "blob_name \<in> present_blobs repository_store"
      by (auto simp: reachable_blobs_def blob_closure_def)
  qed
  with content files show ?thesis by (auto simp: shard_generation_blob_ok_def)
qed

subsection \<open>@{text intact}\<close>

text \<open>
  The @{type repository_data} that reading the root blob of a generation returns. A repository whose
  generation is @{const empty_repo_gen} has no root blob and reads as @{const empty_repository_data}
  (@{text "BlobStoreRepository.getRepositoryData(long)"} returns @{text RepositoryData.EMPTY}). A
  missing blob or a blob of the wrong kind reads as nothing.
\<close>

definition repository_data_at :: "repository_blob_store \<Rightarrow> generation \<Rightarrow> repository_data option"
  where "repository_data_at repository_store generation =
    (if generation = empty_repo_gen then Some empty_repository_data
     else case repository_store (Index_generation_blob generation) of
            Some (Repository_data_blob repository_data) \<Rightarrow> Some repository_data
          | _ \<Rightarrow> None)"

text \<open>
  The root blob @{text "index-<generation>"} reads, and every blob it references, with the data
  blobs they name, is present.
\<close>

definition intact :: "repository_blob_store \<Rightarrow> generation \<Rightarrow> bool"
  where "intact repository_store generation =
    (\<exists>repository_data.
       repository_data_at repository_store generation = Some repository_data
       \<and> reachable_blobs repository_store repository_data \<subseteq> present_blobs repository_store)"

subsection \<open>@{text restorable}\<close>

text \<open>
  The blobs a restore of one snapshot reads are present, given the @{type repository_data} the
  restore resolved the snapshot in. The snapshot is in the data, the blobs it references directly
  are present (the root @{text "snap-"} and @{text "meta-"} blobs, the index metadata blobs found
  through @{const index_meta_data_generations}), and for each of its shards the shard-level
  @{text "snap-"} blob is present and every stored data blob it names is present. Virtual data
  files have no blob. The shard generation blob is not read by a restore, so it is not required.
\<close>

definition restorable_data ::
  "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> snapshot_id \<Rightarrow> bool"
  where "restorable_data repository_store repository_data snapshot =
    (snapshot \<in> snapshots repository_data
     \<and> snapshot_references repository_data snapshot \<subseteq> present_blobs repository_store
     \<and> (\<forall>index shard. (index, shard) \<in> snapshot_shards repository_data snapshot
          \<longrightarrow> shard_snapshot_blob_ok repository_store index shard snapshot))"

text \<open>A snapshot that was restorable in older data is restorable in newer data that keeps it.\<close>

lemma restorable_data_keeps_snapshots:
  assumes "restorable_data repository_store old snapshot"
    and "keeps_snapshots old new"
  shows "restorable_data repository_store new snapshot"
proof -
  from assms(1) have member: "snapshot \<in> snapshots old" by (simp add: restorable_data_def)
  from assms(2) member have "snapshot \<in> snapshots new"
    and "snapshot_shards new snapshot = snapshot_shards old snapshot"
    and "snapshot_references new snapshot = snapshot_references old snapshot"
    by (auto simp: keeps_snapshots_def)
  with assms(1) show ?thesis by (simp add: restorable_data_def)
qed

text \<open>
  A snapshot is restorable at a generation when it is in the data of that generation's root blob and
  a restore resolving it there finds every blob it reads. This is a statement about the blobs: it
  does not say that a restore succeeds (version compatibility, snapshots marked incompatible,
  metadata transformation and the allocation of the restored shards are outside it). It differs
  from @{const intact}, which requires the whole reference graph of the generation, including the
  shard generation blobs and the other snapshots' blobs, to be present.
\<close>

definition restorable :: "repository_blob_store \<Rightarrow> generation \<Rightarrow> snapshot_id \<Rightarrow> bool"
  where "restorable repository_store generation snapshot =
    (\<exists>repository_data.
       repository_data_at repository_store generation = Some repository_data
       \<and> restorable_data repository_store repository_data snapshot)"

text \<open>
  An intact generation makes every snapshot in it restorable, provided every blob holds content of
  the kind its name says, which is what lets the shard snapshot's content be read as a list of data
  files.
\<close>

lemma intact_restorable:
  assumes "intact repository_store generation"
    and "repository_data_at repository_store generation = Some repository_data"
    and "snapshot \<in> snapshots repository_data"
    and "\<forall>blob_name content. repository_store blob_name = Some content
           \<longrightarrow> content_fits blob_name content"
  shows "restorable repository_store generation snapshot"
proof -
  from assms(1,2) have reachable:
    "reachable_blobs repository_store repository_data \<subseteq> present_blobs repository_store"
    by (auto simp: intact_def)
  have references:
    "snapshot_references repository_data snapshot \<subseteq> reachable_blobs repository_store repository_data"
    using assms(3)
    by (auto simp: reachable_blobs_def blob_closure_def referenced_blobs_def)
  have "\<And>index shard. (index, shard) \<in> snapshot_shards repository_data snapshot
          \<Longrightarrow> shard_snapshot_blob_ok repository_store index shard snapshot"
  proof -
    fix index shard
    assume shard: "(index, shard) \<in> snapshot_shards repository_data snapshot"
    then have root: "Shard_snapshot_blob index shard snapshot \<in> snapshot_references repository_data snapshot"
      by (auto simp: snapshot_references_def)
    with references reachable have present:
      "Shard_snapshot_blob index shard snapshot \<in> present_blobs repository_store" by blast
    then obtain content where
      content: "repository_store (Shard_snapshot_blob index shard snapshot) = Some content"
      by (auto simp: present_blobs_def)
    with assms(4) have "content_fits (Shard_snapshot_blob index shard snapshot) content" by blast
    then obtain files where files: "content = Shard_snapshot_content files"
      by (cases content) (auto simp: content_fits_def)
    have "stored_data_blobs index shard files \<subseteq> present_blobs repository_store"
    proof
      fix blob_name
      assume "blob_name \<in> stored_data_blobs index shard files"
      then have child: "blob_name \<in> blob_children repository_store (Shard_snapshot_blob
                                                                        index
                                                                        shard
                                                                        snapshot)"
        using content files by (simp add: blob_children_def)
      have "Shard_snapshot_blob index shard snapshot \<in> referenced_blobs repository_data"
        using root assms(3) by (auto simp: referenced_blobs_def)
      with child reachable show "blob_name \<in> present_blobs repository_store"
        by (auto simp: reachable_blobs_def blob_closure_def)
    qed
    with content files show "shard_snapshot_blob_ok repository_store index shard snapshot"
      by (auto simp: shard_snapshot_blob_ok_def)
  qed
  with assms(2,3) references reachable show ?thesis
    by (auto simp: restorable_def restorable_data_def)
qed

subsection \<open>The blobs a restore reads and the blobs a cleanup removes\<close>

text \<open>
  A restore reads the root @{text "snap-"} and @{text "meta-"} blobs, the index metadata blobs, the
  shard-level @{text "snap-"} blobs and the data blobs. It never reads a root
  @{text "index-<generation>"} blob, a shard generation blob or @{text "index.latest"}: the master
  reads the root blob of the safe generation to resolve the snapshot, and that is the read of
  @{text get_repository_data}, not of the restore's own record. These are the blobs the restore
  records of the model name.
\<close>

primrec restore_read_blob :: "blob_name \<Rightarrow> bool"
  where "restore_read_blob (Index_generation_blob generation) = False"
  | "restore_read_blob Index_latest_blob = False"
  | "restore_read_blob (Snapshot_info_blob snapshot) = True"
  | "restore_read_blob (Global_metadata_blob snapshot) = True"
  | "restore_read_blob (Index_metadata_blob index uuid) = True"
  | "restore_read_blob (Shard_generation_blob index shard uuid) = False"
  | "restore_read_blob (Shard_snapshot_blob index shard snapshot) = True"
  | "restore_read_blob (Data_blob index shard uuid) = True"

text \<open>
  The kinds of blob the cleanup that follows a finalize may remove: the root
  @{text "index-<generation>"} blobs of old generations and the shard generation blobs that the new
  repository data no longer names (@{text "BlobStoreRepository.cleanupOldMetadata"}).
\<close>

primrec cleanup_blob :: "blob_name \<Rightarrow> bool"
  where "cleanup_blob (Index_generation_blob generation) = True"
  | "cleanup_blob Index_latest_blob = False"
  | "cleanup_blob (Snapshot_info_blob snapshot) = False"
  | "cleanup_blob (Global_metadata_blob snapshot) = False"
  | "cleanup_blob (Index_metadata_blob index uuid) = False"
  | "cleanup_blob (Shard_generation_blob index shard uuid) = True"
  | "cleanup_blob (Shard_snapshot_blob index shard snapshot) = False"
  | "cleanup_blob (Data_blob index shard uuid) = False"

text \<open>
  The set a restore reads and the set a cleanup removes are disjoint. The reason is the kind of
  the blob name alone.
\<close>

lemma restore_read_blob_not_cleanup_blob: "restore_read_blob blob_name \<Longrightarrow> \<not> cleanup_blob blob_name"
  by (cases blob_name) simp_all

text \<open>
  A store keeps what a restore reads when every such blob that was present is present with the
  same content afterwards. A restore record's clause depends on nothing else.
\<close>

definition store_keeps_read_blobs :: "repository_blob_store \<Rightarrow> repository_blob_store \<Rightarrow> bool"
  where "store_keeps_read_blobs repository_store repository_store' =
    (\<forall>blob_name. restore_read_blob blob_name \<and> repository_store blob_name \<noteq> None
       \<longrightarrow> repository_store' blob_name = repository_store blob_name)"

lemma store_keeps_read_blobs_present:
  assumes "store_keeps_read_blobs repository_store repository_store'"
    and "restore_read_blob blob_name"
    and "blob_name \<in> present_blobs repository_store"
  shows "blob_name \<in> present_blobs repository_store'"
  using assms by (auto simp: store_keeps_read_blobs_def present_blobs_def)

lemma shard_snapshot_blob_ok_keeps_read_blobs:
  assumes "store_keeps_read_blobs repository_store repository_store'"
    and "shard_snapshot_blob_ok repository_store index shard snapshot"
  shows "shard_snapshot_blob_ok repository_store' index shard snapshot"
proof -
  from assms(2) obtain files where
    content: "repository_store (Shard_snapshot_blob index shard snapshot)
              = Some (Shard_snapshot_content files)"
    and present: "stored_data_blobs index shard files \<subseteq> present_blobs repository_store"
    by (auto simp: shard_snapshot_blob_ok_def)
  from assms(1) content have "repository_store' (Shard_snapshot_blob index shard snapshot)
                               = Some (Shard_snapshot_content files)"
    by (simp add: store_keeps_read_blobs_def)
  moreover have "stored_data_blobs index shard files \<subseteq> present_blobs repository_store'"
    using present store_keeps_read_blobs_present[OF assms(1)]
    by (auto simp: stored_data_blobs_def)
  ultimately show ?thesis by (auto simp: shard_snapshot_blob_ok_def)
qed

text \<open>
  What a restore of a snapshot reads, in the repository data it resolved the snapshot in, is
  present after any step that keeps the blobs a restore reads.
\<close>

lemma restorable_data_keeps_read_blobs:
  assumes "store_keeps_read_blobs repository_store repository_store'"
    and "restorable_data repository_store repository_data snapshot"
  shows "restorable_data repository_store' repository_data snapshot"
proof -
  have "snapshot_references repository_data snapshot \<subseteq> present_blobs repository_store
          \<Longrightarrow> snapshot_references repository_data snapshot \<subseteq> present_blobs repository_store'"
  proof
    fix blob_name
    assume subset: "snapshot_references repository_data snapshot \<subseteq> present_blobs repository_store"
      and member: "blob_name \<in> snapshot_references repository_data snapshot"
    then have "restore_read_blob blob_name"
      by (auto simp: snapshot_references_def)
    moreover from subset member have "blob_name \<in> present_blobs repository_store" by blast
    ultimately show "blob_name \<in> present_blobs repository_store'"
      by (rule store_keeps_read_blobs_present[OF assms(1)])
  qed
  with assms(2) shard_snapshot_blob_ok_keeps_read_blobs[OF assms(1)]
  show ?thesis
    unfolding restorable_data_def by blast
qed

subsection \<open>The cleanup list of a finalize\<close>

text \<open>
  The root @{text "index-<generation>"} blobs that @{text cleanupOldMetadata} deletes
  (@{text "BlobStoreRepository.java:2231-2240"}): every generation from the previous one (the
  expected generation minus one, and not below zero), but not more than 1000 below the new
  generation, up to the generation before the new one. The Java comment says normally only the
  previous generation, which here is the one the finalize built on.
\<close>

definition obsolete_root_blobs :: "generation \<Rightarrow> generation \<Rightarrow> blob_name set"
  where "obsolete_root_blobs expected new =
    {Index_generation_blob old |old. max (max (expected - 1) 0) (new - 1000) \<le> old \<and> old < new}"

text \<open>
  The shard generation blobs that the old data named and the new data replaces
  (@{text "ShardGenerations.obsoleteShardGenerations"}, @{text "ShardGenerations.java:105-130"}): a
  shard with a generation in the old data and a different one in the new. The contribution of the
  finalize context (@{text "FinalizeSnapshotContext.obsoleteShardGenerations"}, from shard
  generations replaced in the cluster state by operations that the model does not have) is empty.
\<close>

definition obsolete_shard_generation_blobs :: "repository_data \<Rightarrow> repository_data \<Rightarrow> blob_name set"
  where "obsolete_shard_generation_blobs old new =
    {Shard_generation_blob index shard uuid |index shard uuid. shard_generations old index shard = Some (Shard_generation uuid)
                                             \<and> (\<exists>updated. shard_generations new index shard = Some updated
                                                          \<and> updated \<noteq> Shard_generation uuid)}"

text \<open>
  The list a finalize fixes when its new root becomes the safe one, from the expected and new
  generations and the old and new data.
\<close>

definition cleanup_old_metadata_blobs ::
  "generation \<Rightarrow> generation \<Rightarrow> repository_data \<Rightarrow> repository_data \<Rightarrow> blob_name set"
  where "cleanup_old_metadata_blobs expected new old updated =
    obsolete_root_blobs expected new \<union> obsolete_shard_generation_blobs old updated"

lemma cleanup_old_metadata_blobs_kind:
  "blob_name \<in> cleanup_old_metadata_blobs expected new old updated \<Longrightarrow> cleanup_blob blob_name"
  by (auto simp: cleanup_old_metadata_blobs_def obsolete_root_blobs_def
      obsolete_shard_generation_blobs_def)

text \<open>A root blob in the list is of a generation below the new one.\<close>

lemma cleanup_old_metadata_blobs_root_below:
  "Index_generation_blob old \<in> cleanup_old_metadata_blobs expected new old_data updated
    \<Longrightarrow> old < new"
  by (auto simp: cleanup_old_metadata_blobs_def obsolete_root_blobs_def
      obsolete_shard_generation_blobs_def)

text \<open>
  A shard generation blob in the list was named by the old data and is not named by the new data,
  and the name is a name the old data held.
\<close>

lemma cleanup_old_metadata_blobs_shard_generation:
  assumes "Shard_generation_blob index shard uuid \<in> cleanup_old_metadata_blobs
                                                        expected
                                                        new
                                                        old_data
                                                        updated"
  shows "shard_generations old_data index shard = Some (Shard_generation uuid)"
    and "Shard_generation_blob index shard uuid \<notin> referenced_blobs updated"
  using assms
  by (auto simp: cleanup_old_metadata_blobs_def obsolete_root_blobs_def
      obsolete_shard_generation_blobs_def referenced_blobs_def shard_generation_blobs_def
      snapshot_references_def)

text \<open>
  The blobs of the cleanup's kinds that a @{type repository_data} reaches are the ones it names
  directly: the children of a blob are data blobs.
\<close>

lemma blob_children_data_blob:
  assumes "child \<in> blob_children repository_store parent"
  shows "\<exists>index shard uuid. child = Data_blob index shard uuid"
  using assms
  by (cases parent)
    (auto simp: blob_children_def stored_data_blobs_def split: option.splits blob_content.splits)

lemma reachable_blobs_cleanup_blob:
  assumes "cleanup_blob blob_name"
  shows "(blob_name \<in> reachable_blobs repository_store repository_data)
         = (blob_name \<in> referenced_blobs repository_data)"
proof
  assume "blob_name \<in> reachable_blobs repository_store repository_data"
  then obtain root where "root \<in> referenced_blobs repository_data"
    and "blob_name = root \<or> blob_name \<in> blob_children repository_store root"
    by (auto simp: reachable_blobs_def blob_closure_def)
  then show "blob_name \<in> referenced_blobs repository_data"
    using assms blob_children_data_blob by fastforce
next
  assume "blob_name \<in> referenced_blobs repository_data"
  then show "blob_name \<in> reachable_blobs repository_store repository_data"
    by (auto simp: reachable_blobs_def blob_closure_def)
qed

subsection \<open>Deleting a blob of the cleanup's kinds\<close>

text \<open>
  A blob that no data blob, shard blob or root names in its content is a leaf of the reference
  graph, so removing a cleanup-kind blob that a @{type repository_data} does not reference leaves
  what that data reaches as it was. The lemmas below are stated for the store with one blob
  removed, which is what a one-blob delete produces.
\<close>

lemma reachable_blobs_delete:
  assumes "cleanup_blob removed"
    and "removed \<notin> referenced_blobs repository_data"
  shows "reachable_blobs (repository_store(removed := None)) repository_data
         = reachable_blobs repository_store repository_data"
proof -
  have "\<And>root. root \<in> referenced_blobs repository_data
         \<Longrightarrow> blob_children (repository_store(removed := None)) root
             = blob_children repository_store root"
  proof -
    fix root
    assume "root \<in> referenced_blobs repository_data"
    with assms(2) have "root \<noteq> removed" by auto
    then show "blob_children (repository_store(removed := None)) root
               = blob_children repository_store root"
      by (cases root) (auto simp: blob_children_def)
  qed
  then show ?thesis by (auto simp: reachable_blobs_def blob_closure_def)
qed

lemma intact_delete:
  assumes "intact repository_store root_generation"
    and "repository_data_at repository_store root_generation = Some repository_data"
    and "cleanup_blob removed"
    and "removed \<notin> referenced_blobs repository_data"
    and "removed \<noteq> Index_generation_blob root_generation"
  shows "intact (repository_store(removed := None)) root_generation"
proof -
  from assms(1,2) have reachable:
    "reachable_blobs repository_store repository_data \<subseteq> present_blobs repository_store"
    by (auto simp: intact_def)
  have read: "repository_data_at (repository_store(removed := None)) root_generation
              = Some repository_data"
  proof (cases "root_generation = empty_repo_gen")
    case True
    then show ?thesis using assms(2) by (simp add: repository_data_at_def)
  next
    case False
    then show ?thesis using assms(2,5) by (auto simp: repository_data_at_def split: option.splits)
  qed
  have "removed \<notin> reachable_blobs repository_store repository_data"
    using assms(3,4) reachable_blobs_cleanup_blob by blast
  with reachable have "reachable_blobs repository_store repository_data
                       \<subseteq> present_blobs (repository_store(removed := None))"
    by (auto simp: present_blobs_def)
  with read reachable_blobs_delete[OF assms(3,4)] show ?thesis by (auto simp: intact_def)
qed

lemma shard_generation_blob_ok_delete:
  assumes "shard_generation_blob_ok repository_store index shard uuid"
    and "cleanup_blob removed"
    and "removed \<noteq> Shard_generation_blob index shard uuid"
  shows "shard_generation_blob_ok (repository_store(removed := None)) index shard uuid"
proof -
  from assms(1) obtain files where
    content: "repository_store (Shard_generation_blob index shard uuid)
              = Some (Shard_generation_content files)"
    and present: "stored_data_blobs index shard files \<subseteq> present_blobs repository_store"
    by (auto simp: shard_generation_blob_ok_def)
  have "stored_data_blobs index shard files \<subseteq> present_blobs (repository_store(removed := None))"
    using present assms(2) by (auto simp: stored_data_blobs_def present_blobs_def)
  with content assms(3) show ?thesis by (auto simp: shard_generation_blob_ok_def)
qed

lemma shard_snapshot_blob_ok_delete:
  assumes "shard_snapshot_blob_ok repository_store index shard snapshot"
    and "cleanup_blob removed"
  shows "shard_snapshot_blob_ok (repository_store(removed := None)) index shard snapshot"
proof -
  from assms(1) obtain files where
    content: "repository_store (Shard_snapshot_blob index shard snapshot)
              = Some (Shard_snapshot_content files)"
    and present: "stored_data_blobs index shard files \<subseteq> present_blobs repository_store"
    by (auto simp: shard_snapshot_blob_ok_def)
  have "stored_data_blobs index shard files \<subseteq> present_blobs (repository_store(removed := None))"
    using present assms(2) by (auto simp: stored_data_blobs_def present_blobs_def)
  moreover have "removed \<noteq> Shard_snapshot_blob index shard snapshot" using assms(2) by auto
  ultimately show ?thesis using content by (auto simp: shard_snapshot_blob_ok_def)
qed

subsection \<open>Stores that only grow\<close>

text \<open>
  @{text store_extends}: no blob is removed, and no blob changes content, except
  @{text "index.latest"}, which is overwritten in place. Every write the model performs extends
  the store, because it creates a blob that is absent.
\<close>

definition store_extends :: "repository_blob_store \<Rightarrow> repository_blob_store \<Rightarrow> bool"
  where "store_extends repository_store repository_store' =
    (\<forall>blob_name. repository_store blob_name \<noteq> None
       \<longrightarrow> repository_store' blob_name \<noteq> None
         \<and> (blob_name \<noteq> Index_latest_blob \<longrightarrow> repository_store' blob_name = repository_store blob_name))"

lemma store_extends_refl: "store_extends repository_store repository_store"
  by (simp add: store_extends_def)

lemma store_extends_write:
  "repository_store blob_name = None \<Longrightarrow> store_extends repository_store (repository_store(blob_name \<mapsto> content))"
  by (auto simp: store_extends_def)

lemma store_extends_write_latest:
  "store_extends repository_store (repository_store(Index_latest_blob \<mapsto> content))"
  by (auto simp: store_extends_def)

lemma store_extends_present:
  "store_extends repository_store repository_store' \<Longrightarrow> present_blobs repository_store \<subseteq> present_blobs repository_store'"
  by (auto simp: store_extends_def present_blobs_def)

lemma shard_generation_blob_ok_extends:
  assumes "store_extends repository_store repository_store'"
    and "shard_generation_blob_ok repository_store index shard uuid"
  shows "shard_generation_blob_ok repository_store' index shard uuid"
proof -
  from assms(2) obtain files where
    content: "repository_store (Shard_generation_blob index shard uuid) = Some (Shard_generation_content files)"
    and present: "stored_data_blobs index shard files \<subseteq> present_blobs repository_store"
    by (auto simp: shard_generation_blob_ok_def)
  from assms(1) content have "repository_store' (Shard_generation_blob index shard uuid)
                               = Some (Shard_generation_content files)"
    by (simp add: store_extends_def)
  moreover from present store_extends_present[OF assms(1)]
  have "stored_data_blobs index shard files \<subseteq> present_blobs repository_store'" by blast
  ultimately show ?thesis by (auto simp: shard_generation_blob_ok_def)
qed

lemma shard_snapshot_blob_ok_extends:
  assumes "store_extends repository_store repository_store'"
    and "shard_snapshot_blob_ok repository_store index shard snapshot"
  shows "shard_snapshot_blob_ok repository_store' index shard snapshot"
proof -
  from assms(2) obtain files where
    content: "repository_store (Shard_snapshot_blob index shard snapshot) = Some (Shard_snapshot_content files)"
    and present: "stored_data_blobs index shard files \<subseteq> present_blobs repository_store"
    by (auto simp: shard_snapshot_blob_ok_def)
  from assms(1) content have "repository_store' (Shard_snapshot_blob index shard snapshot)
                               = Some (Shard_snapshot_content files)"
    by (simp add: store_extends_def)
  moreover from present store_extends_present[OF assms(1)]
  have "stored_data_blobs index shard files \<subseteq> present_blobs repository_store'" by blast
  ultimately show ?thesis by (auto simp: shard_snapshot_blob_ok_def)
qed

lemma restorable_data_extends:
  assumes "store_extends repository_store repository_store'"
    and "restorable_data repository_store repository_data snapshot"
  shows "restorable_data repository_store' repository_data snapshot"
  using assms store_extends_present[OF assms(1)] shard_snapshot_blob_ok_extends[OF assms(1)]
  unfolding restorable_data_def by blast

lemma reachable_blobs_extends:
  assumes "store_extends repository_store repository_store'"
    and "referenced_blobs repository_data \<subseteq> present_blobs repository_store"
  shows "reachable_blobs repository_store' repository_data = reachable_blobs repository_store repository_data"
proof -
  have "\<And>root. root \<in> referenced_blobs repository_data
         \<Longrightarrow> blob_children repository_store' root = blob_children repository_store root"
  proof -
    fix root
    assume "root \<in> referenced_blobs repository_data"
    with assms(2) have present: "repository_store root \<noteq> None" by (auto simp: present_blobs_def)
    with assms(1) have "repository_store' root \<noteq> None" "root \<noteq> Index_latest_blob \<longrightarrow> repository_store' root = repository_store root"
      by (auto simp: store_extends_def)
    then show "blob_children repository_store' root = blob_children repository_store root"
      by (cases root) (auto simp: blob_children_def)
  qed
  then show ?thesis
    by (auto simp: reachable_blobs_def blob_closure_def)
qed

lemma reachable_blobs_present_extends:
  assumes "store_extends repository_store repository_store'"
    and "reachable_blobs repository_store repository_data \<subseteq> present_blobs repository_store"
  shows "reachable_blobs repository_store' repository_data \<subseteq> present_blobs repository_store'"
proof -
  have "referenced_blobs repository_data \<subseteq> present_blobs repository_store"
    using assms(2) by (auto simp: reachable_blobs_def blob_closure_def)
  from reachable_blobs_extends[OF assms(1) this] store_extends_present[OF assms(1)] assms(2)
  show ?thesis by blast
qed

lemma repository_data_at_extends:
  assumes "store_extends repository_store repository_store'"
    and "repository_data_at repository_store generation = Some repository_data"
  shows "repository_data_at repository_store' generation = Some repository_data"
proof (cases "generation = empty_repo_gen")
  case True
  with assms(2) show ?thesis by (simp add: repository_data_at_def)
next
  case False
  with assms(2) have "repository_store (Index_generation_blob generation)
                       = Some (Repository_data_blob repository_data)"
    by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
  with assms(1) have "repository_store' (Index_generation_blob generation)
                       = Some (Repository_data_blob repository_data)"
    by (auto simp: store_extends_def)
  with False show ?thesis by (simp add: repository_data_at_def)
qed

lemma intact_extends:
  assumes "intact repository_store generation"
    and "store_extends repository_store repository_store'"
  shows "intact repository_store' generation"
proof -
  from assms(1) obtain repository_data where
    read: "repository_data_at repository_store generation = Some repository_data"
    and reachable: "reachable_blobs repository_store repository_data \<subseteq> present_blobs repository_store"
    by (auto simp: intact_def)
  have referenced: "referenced_blobs repository_data \<subseteq> present_blobs repository_store"
    using reachable by (auto simp: reachable_blobs_def blob_closure_def)
  have read': "repository_data_at repository_store' generation = Some repository_data"
  proof (cases "generation = empty_repo_gen")
    case True
    with read show ?thesis by (simp add: repository_data_at_def)
  next
    case False
    with read obtain present: "repository_store (Index_generation_blob generation)
                                = Some (Repository_data_blob repository_data)"
      by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
    with assms(2) have "repository_store' (Index_generation_blob generation)
                         = Some (Repository_data_blob repository_data)"
      by (auto simp: store_extends_def)
    with False show ?thesis by (simp add: repository_data_at_def)
  qed
  show ?thesis
    using read' reachable_blobs_extends[OF assms(2) referenced] reachable
      store_extends_present[OF assms(2)]
    by (auto simp: intact_def)
qed

text \<open>
  A store that extends another keeps the blobs a restore reads: none of them is
  @{text "index.latest"}, the one blob that may change.
\<close>

lemma store_extends_keeps_read_blobs:
  "store_extends repository_store repository_store' \<Longrightarrow> store_keeps_read_blobs repository_store repository_store'"
  by (auto simp: store_extends_def store_keeps_read_blobs_def)

subsection \<open>Sanity checks\<close>

text \<open>A repository with no snapshots and the empty generation is intact.\<close>

lemma intact_empty_repo_gen: "intact repository_store empty_repo_gen"
  by (simp add: intact_def repository_data_at_def reachable_blobs_empty)

lemma intact_empty_repository:
  "intact (Map.empty(Index_generation_blob 0 \<mapsto> Repository_data_blob empty_repository_data)) 0"
  by (simp add: intact_def repository_data_at_def reachable_blobs_empty empty_repo_gen_def)

text \<open>A repository with no root blob is not intact.\<close>

lemma not_intact_missing_root:
  "repository_store (Index_generation_blob generation) = None \<Longrightarrow> generation \<noteq> empty_repo_gen
    \<Longrightarrow> \<not> intact repository_store generation"
  by (simp add: intact_def repository_data_at_def)

lemma not_intact_empty_store: "generation \<noteq> empty_repo_gen \<Longrightarrow> \<not> intact Map.empty generation"
  by (simp add: not_intact_missing_root)

text \<open>An intact generation other than the empty one has its root blob present.\<close>

lemma intact_root_present:
  "intact repository_store generation \<Longrightarrow> generation \<noteq> empty_repo_gen
    \<Longrightarrow> repository_store (Index_generation_blob generation) \<noteq> None"
  by (auto simp: intact_def repository_data_at_def split: option.splits blob_content.splits)

text \<open>
  A root blob can now point at a missing blob. If a snapshot's shard snapshot lists a data blob
  that is not in the store, the generation is not intact, although the root blob and the shard
  snapshot are present.
\<close>

lemma not_intact_missing_data_blob:
  assumes "repository_store (Index_generation_blob generation) = Some (Repository_data_blob repository_data)"
    and "generation \<noteq> empty_repo_gen"
    and "snapshot \<in> snapshots repository_data"
    and "(index, shard) \<in> snapshot_shards repository_data snapshot"
    and "repository_store (Shard_snapshot_blob index shard snapshot) = Some (Shard_snapshot_content files)"
    and "Stored_file uuid \<in> files"
    and "repository_store (Data_blob index shard uuid) = None"
  shows "\<not> intact repository_store generation"
proof
  assume "intact repository_store generation"
  with assms(1,2) have "reachable_blobs repository_store repository_data \<subseteq> present_blobs repository_store"
    by (auto simp: intact_def repository_data_at_def)
  moreover have "Data_blob index shard uuid \<in> reachable_blobs repository_store repository_data"
  proof -
    have root: "Shard_snapshot_blob index shard snapshot \<in> referenced_blobs repository_data"
      using assms(3,4) by (auto simp: referenced_blobs_def snapshot_references_def)
    have "Data_blob index shard uuid
            \<in> blob_children repository_store (Shard_snapshot_blob index shard snapshot)"
      using assms(5,6) by (auto simp: blob_children_def stored_data_blobs_def)
    with root show ?thesis by (auto simp: reachable_blobs_def blob_closure_def)
  qed
  ultimately show False using assms(7) by (auto simp: present_blobs_def)
qed

text \<open>The same for a missing shard generation blob that the repository data names.\<close>

lemma not_intact_missing_shard_generation_blob:
  assumes "repository_store (Index_generation_blob generation) = Some (Repository_data_blob repository_data)"
    and "generation \<noteq> empty_repo_gen"
    and "shard_generations repository_data index shard = Some (Shard_generation uuid)"
    and "repository_store (Shard_generation_blob index shard uuid) = None"
  shows "\<not> intact repository_store generation"
proof
  assume "intact repository_store generation"
  with assms(1,2) have "reachable_blobs repository_store repository_data \<subseteq> present_blobs repository_store"
    by (auto simp: intact_def repository_data_at_def)
  moreover have "Shard_generation_blob index shard uuid \<in> reachable_blobs repository_store repository_data"
    using assms(3)
    by (auto simp: reachable_blobs_def blob_closure_def referenced_blobs_def shard_generation_blobs_def)
  ultimately show False using assms(4) by (auto simp: present_blobs_def)
qed

text \<open>A root blob written into an empty store is intact: the written store is intact.\<close>

lemma write_blob_root_intact:
  assumes "(response, repository_store') \<in>
      write_blob
          True
          (Index_generation_blob generation)
          (Repository_data_blob empty_repository_data)
          Map.empty"
  shows "intact repository_store' generation"
  using assms
  by (auto simp: write_blob_def write_blob_effect_def write_blob_response_def intact_def
      repository_data_at_def reachable_blobs_empty split: if_splits)

end
