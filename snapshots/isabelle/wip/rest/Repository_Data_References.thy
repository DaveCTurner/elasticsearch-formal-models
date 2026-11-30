theory Repository_Data_References
  imports Snapshots_Base.Repository_Data
begin

section \<open>The reference graph of repository data under a changing store\<close>

text \<open>
  Facts about the blobs that repository data references that the components which write or rely on
  root blobs share: the references of data are never root blobs, they are among the blobs the
  data reaches, and what the data reaches depends on the store only through the blobs it
  references directly. Also the clause @{text references_present} (every blob the data reaches is
  present) and the shape of a root blob that holds data.
\<close>

text \<open>The blobs the data reaches, with the data blobs they name, are all present.\<close>

definition references_present :: "repository_blob_store \<Rightarrow> repository_data \<Rightarrow> bool"
  where "references_present repository_store repository_data =
    (reachable_blobs repository_store repository_data \<subseteq> present_blobs repository_store)"

text \<open>The blobs a @{type repository_data} references directly are never root blobs.\<close>

lemma referenced_blobs_not_root:
  "blob_name \<in> referenced_blobs repository_data
    \<Longrightarrow> blob_name \<noteq> Index_generation_blob root_generation"
  by (auto simp: referenced_blobs_def snapshot_references_def shard_generation_blobs_def)

lemma referenced_blobs_reachable:
  "referenced_blobs repository_data \<subseteq> reachable_blobs repository_store repository_data"
  by (auto simp: reachable_blobs_def blob_closure_def)

text \<open>
  The closure of the reference graph from the data depends on the store only through the content
  of the blobs the data references directly: the blobs below them name data blobs, and the data
  blobs name nothing.
\<close>

lemma reachable_blobs_same:
  assumes "\<forall>blob_name \<in> referenced_blobs repository_data.
             repository_store' blob_name = repository_store blob_name"
  shows "reachable_blobs repository_store' repository_data
         = reachable_blobs repository_store repository_data"
proof -
  have children: "(\<Union>root \<in> referenced_blobs repository_data. blob_children repository_store' root)
                  = (\<Union>root \<in> referenced_blobs repository_data. blob_children repository_store root)"
  proof (rule SUP_cong[OF refl])
    fix root
    assume "root \<in> referenced_blobs repository_data"
    with assms have "repository_store' root = repository_store root" by blast
    then show "blob_children repository_store' root = blob_children repository_store root"
      by (cases root) (simp_all add: blob_children_def)
  qed
  with assms show ?thesis
    by (auto simp: reachable_blobs_def blob_closure_def)
qed

text \<open>A root blob that the data of a generation was read from holds exactly that data.\<close>

lemma root_blob_data:
  assumes "repository_data_at repository_store root_generation = Some repository_data"
    and "root_generation \<noteq> empty_repo_gen"
  shows "repository_store (Index_generation_blob root_generation)
           = Some (Repository_data_blob repository_data)"
  using assms by (auto simp: repository_data_at_def split: option.splits blob_content.splits)

text \<open>
  If the references of a data are present and every present blob named by a UUID has a used one, then
  a blob that the data names directly has a used UUID.
\<close>

lemma referenced_blob_uuid_used:
  assumes "references_present repository_store repository_data"
    and "\<And>blob_name uuid. repository_store blob_name \<noteq> None \<Longrightarrow> blob_uuid blob_name = Some uuid
           \<Longrightarrow> uuid \<in> chosen"
    and "blob_name \<in> referenced_blobs repository_data" and "blob_uuid blob_name = Some uuid"
  shows "uuid \<in> chosen"
proof -
  from assms(3) referenced_blobs_reachable have "blob_name \<in> reachable_blobs repository_store repository_data"
    by blast
  with assms(1) have "blob_name \<in> present_blobs repository_store" by (auto simp: references_present_def)
  then show ?thesis using assms(2,4) by (auto simp: present_blobs_def)
qed

end
