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
  M59: dual \<open>current\<close> / \<open>old\<close> VersionLookup maps — \<^verbatim>\<open>beforeRefresh\<close> moves
  current→old with a fresh current; \<^verbatim>\<open>afterRefresh\<close> drops old; get consults
  current then old then tombstones. Deletes live in the tombstone map (and are
  removed from current/old), matching \<^verbatim>\<open>putDeleteUnderLock\<close>.
  \<open>lvm_last_unsafe_generation_for_gets\<close> abstracts
  \<^verbatim>\<open>InternalEngine.lastUnsafeSegmentGenerationForGets\<close>.
\<close>

datatype live_version_value =
    Index_version (lvv_seq_no: seq_no) (lvv_primary_term: primary_term)
      (lvv_doc_version: doc_version)
  | Delete_version (lvv_seq_no: seq_no) (lvv_primary_term: primary_term)
      (lvv_doc_version: doc_version)

definition is_delete_version :: "live_version_value \<Rightarrow> bool" where
  "is_delete_version v \<longleftrightarrow>
     (case v of Delete_version _ _ _ \<Rightarrow> True | _ \<Rightarrow> False)"

record version_lookup =
  vl_map :: "document_id \<rightharpoonup> live_version_value"
  vl_unsafe :: bool

definition version_lookup_empty :: version_lookup where
  "version_lookup_empty = \<lparr>vl_map = Map.empty, vl_unsafe = False\<rparr>"

record live_version_map =
  lvm_current :: version_lookup
  lvm_old :: version_lookup
  lvm_tombstones :: "document_id \<rightharpoonup> live_version_value"
  lvm_needs_safe_access :: bool
  lvm_previous_needed_safe_access :: bool
  lvm_last_unsafe_generation_for_gets :: int

definition lvm_initial :: live_version_map where
  "lvm_initial =
     \<lparr>
       lvm_current                         = version_lookup_empty,
       lvm_old                             = version_lookup_empty,
       lvm_tombstones                      = Map.empty,
       lvm_needs_safe_access               = False,
       lvm_previous_needed_safe_access     = False,
       lvm_last_unsafe_generation_for_gets = -1
     \<rparr>"

definition lvm_is_safe_access_mode :: "live_version_map \<Rightarrow> bool" where
  "lvm_is_safe_access_mode m \<longleftrightarrow>
     lvm_needs_safe_access m \<or> lvm_previous_needed_safe_access m"

definition lvm_unsafe :: "live_version_map \<Rightarrow> bool" where
  "lvm_unsafe m \<longleftrightarrow> vl_unsafe (lvm_current m) \<or> vl_unsafe (lvm_old m)"

definition lvm_well_formed :: "live_version_map \<Rightarrow> bool" where
  "lvm_well_formed m \<longleftrightarrow>
     (\<forall>document_id v.
        vl_map (lvm_current m) document_id = Some v \<longrightarrow> \<not> is_delete_version v)
     \<and> (\<forall>document_id v.
          vl_map (lvm_old m) document_id = Some v \<longrightarrow> \<not> is_delete_version v)
     \<and> (\<forall>document_id v.
          lvm_tombstones m document_id = Some v \<longrightarrow> is_delete_version v)"

definition lvm_get_for_write ::
  "live_version_map \<Rightarrow> document_id \<Rightarrow> live_version_value option"
  where
  "lvm_get_for_write m document_id =
     (case vl_map (lvm_current m) document_id of
        Some v \<Rightarrow> Some v
      | None \<Rightarrow>
          (case vl_map (lvm_old m) document_id of
             Some v \<Rightarrow> Some v
           | None \<Rightarrow> lvm_tombstones m document_id))"

definition lvm_get :: "live_version_map \<Rightarrow> document_id \<Rightarrow> live_version_value option" where
  "lvm_get m document_id = lvm_get_for_write m document_id"

definition lvm_put_index ::
  "document_id \<Rightarrow> live_version_value \<Rightarrow> live_version_map \<Rightarrow> live_version_map"
  where
  "lvm_put_index document_id version m =
     m\<lparr>
       lvm_current :=
         (lvm_current m)\<lparr>vl_map :=
            (vl_map (lvm_current m))(document_id \<mapsto> version)\<rparr>,
       lvm_tombstones := (lvm_tombstones m)(document_id := None)
     \<rparr>"

definition lvm_put_delete ::
  "document_id \<Rightarrow> live_version_value \<Rightarrow> live_version_map \<Rightarrow> live_version_map"
  where
  "lvm_put_delete document_id version m =
     m\<lparr>
       lvm_tombstones := (lvm_tombstones m)(document_id \<mapsto> version),
       lvm_current :=
         (lvm_current m)\<lparr>vl_map :=
            (vl_map (lvm_current m))(document_id := None)\<rparr>,
       lvm_old :=
         (lvm_old m)\<lparr>vl_map :=
            (vl_map (lvm_old m))(document_id := None)\<rparr>
     \<rparr>"

definition lvm_enforce_safe_access :: "live_version_map \<Rightarrow> live_version_map" where
  "lvm_enforce_safe_access m = m\<lparr>lvm_needs_safe_access := True\<rparr>"

definition lvm_maybe_put_index ::
  "document_id \<Rightarrow> live_version_value \<Rightarrow> live_version_map \<Rightarrow> live_version_map"
  where
  "lvm_maybe_put_index document_id version m =
     (if lvm_is_safe_access_mode m
      then lvm_put_index document_id version m
      else m\<lparr>
             lvm_tombstones := (lvm_tombstones m)(document_id := None),
             lvm_current := (lvm_current m)\<lparr>vl_unsafe := True\<rparr>
           \<rparr>)"

definition lvm_should_inherit_safe_access :: "live_version_map \<Rightarrow> bool" where
  "lvm_should_inherit_safe_access m \<longleftrightarrow>
     lvm_needs_safe_access m
     \<or> (vl_map (lvm_current m) = Map.empty
        \<and> \<not> vl_unsafe (lvm_current m)
        \<and> lvm_previous_needed_safe_access m)"

definition lvm_before_refresh :: "live_version_map \<Rightarrow> live_version_map" where
  "lvm_before_refresh m =
     \<lparr>
       lvm_current                         = version_lookup_empty,
       lvm_old                             = lvm_current m,
       lvm_tombstones                      = lvm_tombstones m,
       lvm_needs_safe_access               = False,
       lvm_previous_needed_safe_access     = lvm_should_inherit_safe_access m,
       lvm_last_unsafe_generation_for_gets =
         lvm_last_unsafe_generation_for_gets m
     \<rparr>"

definition lvm_after_refresh :: "live_version_map \<Rightarrow> live_version_map" where
  "lvm_after_refresh m =
     m\<lparr>lvm_old := version_lookup_empty\<rparr>"

definition lvm_safe_generation_for_gets ::
  "live_version_map \<Rightarrow> int \<Rightarrow> int"
  where
  "lvm_safe_generation_for_gets m last_committed =
     (if lvm_unsafe m then -1 else last_committed)"

definition lvm_note_unsafe_generation_for_gets ::
  "int \<Rightarrow> live_version_map \<Rightarrow> live_version_map"
  where
  "lvm_note_unsafe_generation_for_gets gen m =
     m\<lparr>lvm_last_unsafe_generation_for_gets :=
         max (lvm_last_unsafe_generation_for_gets m) gen\<rparr>"

lemma lvm_initial_well_formed: "lvm_well_formed lvm_initial"
  by (simp add: lvm_well_formed_def lvm_initial_def version_lookup_empty_def
                is_delete_version_def)

lemma lvm_get_unique:
  assumes "lvm_get m document_id = Some v"
    and "lvm_get m document_id = Some v'"
  shows "v = v'"
  using assms by simp

lemma lvm_put_index_clears_tombstone:
  assumes "\<not> is_delete_version version"
  shows "lvm_tombstones (lvm_put_index document_id version m) document_id = None"
    and "vl_map (lvm_current (lvm_put_index document_id version m)) document_id =
           Some version"
    and "lvm_get (lvm_put_index document_id version m) document_id = Some version"
  by (simp_all add: lvm_put_index_def lvm_get_def lvm_get_for_write_def)

lemma lvm_put_delete_removes_index:
  assumes "is_delete_version version"
  shows "vl_map (lvm_current (lvm_put_delete document_id version m)) document_id = None"
    and "vl_map (lvm_old (lvm_put_delete document_id version m)) document_id = None"
    and "lvm_tombstones (lvm_put_delete document_id version m) document_id = Some version"
    and "lvm_get (lvm_put_delete document_id version m) document_id = Some version"
  by (simp_all add: lvm_put_delete_def lvm_get_def lvm_get_for_write_def)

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
  using assms
  by (simp_all add: lvm_maybe_put_index_def lvm_unsafe_def)

lemma lvm_enforce_safe_access_mode:
  "lvm_is_safe_access_mode (lvm_enforce_safe_access m)"
  by (simp add: lvm_enforce_safe_access_def lvm_is_safe_access_mode_def)

lemma lvm_put_index_overrides_delete:
  assumes "\<not> is_delete_version index_version"
    and "is_delete_version delete_version"
  shows "lvm_get
           (lvm_put_index document_id index_version
              (lvm_put_delete document_id delete_version m))
           document_id
         = Some index_version"
  by (simp add: lvm_put_index_def lvm_put_delete_def lvm_get_def lvm_get_for_write_def)

lemma lvm_put_delete_overrides_index:
  assumes "\<not> is_delete_version index_version"
    and "is_delete_version delete_version"
  shows "lvm_get
           (lvm_put_delete document_id delete_version
              (lvm_put_index document_id index_version m))
           document_id
         = Some delete_version"
  by (simp add: lvm_put_index_def lvm_put_delete_def lvm_get_def lvm_get_for_write_def)

lemma lvm_get_prefers_current_over_old:
  assumes "vl_map (lvm_current m) document_id = Some v"
  shows "lvm_get m document_id = Some v"
  using assms by (simp add: lvm_get_def lvm_get_for_write_def)

lemma lvm_get_falls_back_to_old:
  assumes "vl_map (lvm_current m) document_id = None"
    and "vl_map (lvm_old m) document_id = Some v"
  shows "lvm_get m document_id = Some v"
  using assms by (simp add: lvm_get_def lvm_get_for_write_def)

lemma lvm_get_falls_back_to_tombstone:
  assumes "vl_map (lvm_current m) document_id = None"
    and "vl_map (lvm_old m) document_id = None"
    and "lvm_tombstones m document_id = Some v"
  shows "lvm_get m document_id = Some v"
  using assms by (simp add: lvm_get_def lvm_get_for_write_def)

lemma lvm_before_refresh_moves_current_to_old:
  "lvm_old (lvm_before_refresh m) = lvm_current m"
  "vl_map (lvm_current (lvm_before_refresh m)) = Map.empty"
  "\<not> vl_unsafe (lvm_current (lvm_before_refresh m))"
  by (simp_all add: lvm_before_refresh_def version_lookup_empty_def)

lemma lvm_after_refresh_clears_old:
  "lvm_old (lvm_after_refresh m) = version_lookup_empty"
  "lvm_current (lvm_after_refresh m) = lvm_current m"
  "lvm_tombstones (lvm_after_refresh m) = lvm_tombstones m"
  by (simp_all add: lvm_after_refresh_def)

lemma lvm_refresh_round_trip_drops_prior_current:
  assumes "vl_map (lvm_current m) document_id = Some v"
    and "vl_map (lvm_current (lvm_before_refresh m)) document_id = None"
  shows "lvm_get (lvm_after_refresh (lvm_before_refresh m)) document_id =
           lvm_tombstones m document_id"
  using assms
  by (simp add: lvm_before_refresh_def lvm_after_refresh_def lvm_get_def
                lvm_get_for_write_def version_lookup_empty_def)

lemma lvm_safe_generation_negative_when_unsafe:
  assumes "lvm_unsafe m"
  shows "lvm_safe_generation_for_gets m last_committed = -1"
  using assms by (simp add: lvm_safe_generation_for_gets_def)

lemma lvm_safe_generation_committed_when_safe:
  assumes "\<not> lvm_unsafe m"
  shows "lvm_safe_generation_for_gets m last_committed = last_committed"
  using assms by (simp add: lvm_safe_generation_for_gets_def)

lemma lvm_note_unsafe_generation_monotone:
  "lvm_last_unsafe_generation_for_gets m
     \<le> lvm_last_unsafe_generation_for_gets
          (lvm_note_unsafe_generation_for_gets gen m)"
  by (simp add: lvm_note_unsafe_generation_for_gets_def)

end
