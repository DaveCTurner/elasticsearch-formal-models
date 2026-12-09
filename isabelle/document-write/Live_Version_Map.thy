theory Live_Version_Map
  imports Version_Type
begin

section \<open>Live version map\<close>

text \<open>
  Abstract \<^verbatim>\<open>LiveVersionMap\<close> (pin
  \<^verbatim>\<open>index/engine/LiveVersionMap.java\<close>): at most one live version per
  document id; index vs delete; safe-access mode vs unsafe skip of index
  versions. Per-id exclusion is assumed (Doc_Id_Lock / A5), not re-encoded here.
  M58: each entry carries the Lucene uid \<open>doc_version\<close> used by
  \<^verbatim>\<open>VersionType\<close> OCC.

  Refresh dual maps (\<open>current\<close> / \<open>old\<close>) are collapsed to a single index lookup
  plus a tombstone map: after each put, an id is either an index entry, a
  delete tombstone, or absent — never both index and tombstone.
\<close>

datatype live_version_value =
    Index_version (lvv_seq_no: seq_no) (lvv_primary_term: primary_term)
      (lvv_doc_version: doc_version)
  | Delete_version (lvv_seq_no: seq_no) (lvv_primary_term: primary_term)
      (lvv_doc_version: doc_version)

definition is_delete_version :: "live_version_value \<Rightarrow> bool" where
  "is_delete_version v \<longleftrightarrow>
     (case v of Delete_version _ _ _ \<Rightarrow> True | _ \<Rightarrow> False)"

record live_version_map =
  lvm_index :: "document_id \<rightharpoonup> live_version_value"
  lvm_tombstones :: "document_id \<rightharpoonup> live_version_value"
  lvm_needs_safe_access :: bool
  lvm_unsafe :: bool

definition lvm_initial :: live_version_map where
  "lvm_initial =
     \<lparr>
       lvm_index             = Map.empty,
       lvm_tombstones        = Map.empty,
       lvm_needs_safe_access = False,
       lvm_unsafe            = False
     \<rparr>"

definition lvm_well_formed :: "live_version_map \<Rightarrow> bool" where
  "lvm_well_formed m \<longleftrightarrow>
     (\<forall>document_id.
        lvm_index m document_id = None \<or> lvm_tombstones m document_id = None)
     \<and> (\<forall>document_id v. lvm_index m document_id = Some v \<longrightarrow> \<not> is_delete_version v)
     \<and> (\<forall>document_id v. lvm_tombstones m document_id = Some v \<longrightarrow> is_delete_version v)"

definition lvm_get :: "live_version_map \<Rightarrow> document_id \<Rightarrow> live_version_value option" where
  "lvm_get m document_id =
     (case lvm_index m document_id of
        Some v \<Rightarrow> Some v
      | None \<Rightarrow> lvm_tombstones m document_id)"

definition lvm_put_index ::
  "document_id \<Rightarrow> live_version_value \<Rightarrow> live_version_map \<Rightarrow> live_version_map"
  where
  "lvm_put_index document_id version m =
     m\<lparr>
       lvm_index      := (lvm_index m)(document_id \<mapsto> version),
       lvm_tombstones := (lvm_tombstones m)(document_id := None)
     \<rparr>"

definition lvm_put_delete ::
  "document_id \<Rightarrow> live_version_value \<Rightarrow> live_version_map \<Rightarrow> live_version_map"
  where
  "lvm_put_delete document_id version m =
     m\<lparr>
       lvm_tombstones := (lvm_tombstones m)(document_id \<mapsto> version),
       lvm_index      := (lvm_index m)(document_id := None)
     \<rparr>"

text \<open>
  \<^verbatim>\<open>maybePutIndexUnderLock\<close>: in safe-access mode record the index version;
  otherwise skip storing it, clear any tombstone, and mark the map unsafe.
\<close>

definition lvm_enforce_safe_access :: "live_version_map \<Rightarrow> live_version_map" where
  "lvm_enforce_safe_access m = m\<lparr>lvm_needs_safe_access := True\<rparr>"

definition lvm_is_safe_access_mode :: "live_version_map \<Rightarrow> bool" where
  "lvm_is_safe_access_mode m \<longleftrightarrow> lvm_needs_safe_access m"

definition lvm_maybe_put_index ::
  "document_id \<Rightarrow> live_version_value \<Rightarrow> live_version_map \<Rightarrow> live_version_map"
  where
  "lvm_maybe_put_index document_id version m =
     (if lvm_is_safe_access_mode m
      then lvm_put_index document_id version m
      else m\<lparr>lvm_tombstones := (lvm_tombstones m)(document_id := None), lvm_unsafe := True\<rparr>)"

lemma lvm_initial_well_formed: "lvm_well_formed lvm_initial"
  by (simp add: lvm_well_formed_def lvm_initial_def is_delete_version_def)

lemma lvm_well_formed_exclusive:
  assumes "lvm_well_formed m"
  shows "lvm_index m document_id = None \<or> lvm_tombstones m document_id = None"
  using assms by (simp add: lvm_well_formed_def)

lemma lvm_get_unique:
  assumes "lvm_get m document_id = Some v"
    and "lvm_get m document_id = Some v'"
  shows "v = v'"
  using assms by simp

lemma lvm_put_index_clears_tombstone:
  assumes "\<not> is_delete_version version"
  shows "lvm_tombstones (lvm_put_index document_id version m) document_id = None"
    and "lvm_index (lvm_put_index document_id version m) document_id = Some version"
    and "lvm_get (lvm_put_index document_id version m) document_id = Some version"
  by (simp_all add: lvm_put_index_def lvm_get_def)

lemma lvm_put_delete_removes_index:
  assumes "is_delete_version version"
  shows "lvm_index (lvm_put_delete document_id version m) document_id = None"
    and "lvm_tombstones (lvm_put_delete document_id version m) document_id = Some version"
    and "lvm_get (lvm_put_delete document_id version m) document_id = Some version"
  by (simp_all add: lvm_put_delete_def lvm_get_def)

lemma lvm_put_index_well_formed:
  assumes "lvm_well_formed m"
    and "\<not> is_delete_version version"
  shows "lvm_well_formed (lvm_put_index document_id version m)"
  using assms
  by (auto simp: lvm_well_formed_def lvm_put_index_def)

lemma lvm_put_delete_well_formed:
  assumes "lvm_well_formed m"
    and "is_delete_version version"
  shows "lvm_well_formed (lvm_put_delete document_id version m)"
  using assms
  by (auto simp: lvm_well_formed_def lvm_put_delete_def)

lemma lvm_maybe_put_index_safe_records:
  assumes "lvm_is_safe_access_mode m"
    and "\<not> is_delete_version version"
  shows "lvm_get (lvm_maybe_put_index document_id version m) document_id = Some version"
  using assms by (simp add: lvm_maybe_put_index_def lvm_put_index_clears_tombstone)

lemma lvm_maybe_put_index_unsafe_marks:
  assumes "\<not> lvm_is_safe_access_mode m"
  shows "lvm_unsafe (lvm_maybe_put_index document_id version m)"
    and "lvm_tombstones (lvm_maybe_put_index document_id version m) document_id = None"
  using assms by (simp_all add: lvm_maybe_put_index_def)

lemma lvm_enforce_safe_access_mode:
  "lvm_is_safe_access_mode (lvm_enforce_safe_access m)"
  by (simp add: lvm_enforce_safe_access_def lvm_is_safe_access_mode_def)

lemma lvm_put_index_overrides_delete:
  assumes "\<not> is_delete_version index_version"
    and "is_delete_version delete_version"
  shows "lvm_get
           (lvm_put_index document_id index_version (lvm_put_delete document_id delete_version m))
           document_id
         = Some index_version"
  by (simp add: lvm_put_index_def lvm_put_delete_def lvm_get_def)

lemma lvm_put_delete_overrides_index:
  assumes "\<not> is_delete_version index_version"
    and "is_delete_version delete_version"
  shows "lvm_get
           (lvm_put_delete document_id delete_version (lvm_put_index document_id index_version m))
           document_id
         = Some delete_version"
  by (simp add: lvm_put_index_def lvm_put_delete_def lvm_get_def)

end
