theory System_Obligations
  imports System_Discharge System_Live_Set
begin

section \<open>The obligations: the rely conjuncts that cross components\<close>

text \<open>
  Each component is proved under a rely, a relation on its view of the shared part that it assumes
  of everything else. A rely conjunct that is a property of the component's own guarantees would be
  proved by the component. The conjuncts that remain are not: each says something about what the
  other components do. Each is stated over the system, in the same form: in any step of the others
  (a step from a reachable state that satisfies every component's guarantee, in which the
  component does not move), the conjunct holds between the component's view before and its view
  after. They are named after the rely definition of the component, as
  @{text obligation_component_conjunct}.

  The obligations that follow from what the writers do to the blob store, and from the removal
  guarantee, are theorems of @{text System_Discharge}. The locale below keeps the ones that need
  facts about the markers of the shard snapshotter and about the lists of the removal tails, and
  that are the hypotheses of the closure theorem.

  The one for the markers is not a rely conjunct either. It says what the master's publication of
  a marker establishes: the marker names a snapshot id with no shard-level blob yet, and a shard
  generation blob that is intact. The rely conjuncts on the markers follow from it: the other steps
  do not add a marker, and they do not remove the blobs the markers name (the protected set).

  Two obligations are not conjuncts of a rely. The removal tails receive a list only when it avoids
  the protected set, which is a guard of their receive rule (@{text removal_create_record}). That
  the list that the finalizer or the delete emits satisfies the guard in the state of the emission
  is what keeps the emission from being blocked. It is not needed for safety (a blocked step is
  not a step) but it is the statement that DC-G2 holds of the lists the system produces, so it is
  an obligation too.
\<close>

text \<open>
  The live set (@{text System_Live_Set}) is what the six obligations need: each takes it as a
  premise. The closure proves it together with the guarantees in one induction
  (@{text System_Closure}), because the obligations need it and its preservation needs the
  guarantees. Its preservation by every step is the last three hypotheses of the locale, one per clause, and the work of
  the proof that remains.
\<close>

locale system_obligations =
  assumes obligation_marker_published:
    "\<lbrakk> system_reachable sys; system_guarantee sys; live_set sys; marker_published sys sys' \<rbrakk> \<Longrightarrow>
       (\<forall>marker_snapshot index shard previous.
          Init_marker marker_snapshot index shard previous \<in> system_markers (system_common sys')
          \<longrightarrow> Init_marker marker_snapshot index shard previous \<notin> system_markers (system_common sys)
          \<longrightarrow> system_store (system_common sys) (Shard_snapshot_blob index shard marker_snapshot) = None)
       \<and> (\<forall>marker_snapshot index shard uuid.
             Init_marker marker_snapshot index shard (Shard_generation uuid)
               \<in> system_markers (system_common sys')
             \<longrightarrow> shard_generation_blob_ok (system_store (system_common sys)) index shard uuid)"
    and obligation_removal_listed_blobs_unprotected:
    "\<lbrakk> live_set sys; others_step Removal_component sys sys' \<rbrakk> \<Longrightarrow>
       system_removal.rely_removal_listed_blobs_unprotected
           (system_removal sys)
           (removal_shared_of sys)
           (removal_shared_of sys')"
    and obligation_removal_container_blobs_unprotected:
    "\<lbrakk> live_set sys; others_step Removal_component sys sys' \<rbrakk> \<Longrightarrow>
       system_removal.rely_removal_container_blobs_unprotected
           (system_removal sys)
           (removal_shared_of sys)
           (removal_shared_of sys')"
    and obligation_removal_containers_unwritten:
    "\<lbrakk> live_set sys; others_step Removal_component sys sys' \<rbrakk> \<Longrightarrow>
       system_removal.rely_removal_containers_unwritten
           (system_removal sys)
           (removal_shared_of sys)
           (removal_shared_of sys')"
    and obligation_removal_finalize_list_unprotected:
    "\<lbrakk> system_reachable sys; system_guarantee sys; live_set sys;
       system_finalize sys = Some (Emit_cleanup_list
                                       snapshot_id
                                       expected
                                       existing
                                       new_data
                                       published
                                       cleanup_list) \<rbrakk> \<Longrightarrow>
       cleanup_list \<inter> system_protected (removal_shared_of sys) = {}"
    and obligation_removal_delete_list_unprotected:
    "\<lbrakk> system_reachable sys; system_guarantee sys; live_set sys;
       system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals) \<rbrakk> \<Longrightarrow>
       fst removals \<inter> system_protected (removal_shared_of sys) = {}
       \<and> container_blobs (system_store (system_common sys)) (snd removals)
           \<inter> system_protected (removal_shared_of sys) = {}"
    and obligation_live_set_preserved_l1:
    "\<lbrakk> system_reachable sys; system_guarantee sys; live_set sys; system_step participants sys sys' \<rbrakk> \<Longrightarrow>
       live_used_identifiers sys'"
    and obligation_live_set_preserved_l3:
    "\<lbrakk> system_reachable sys; system_guarantee sys; live_set sys; system_step participants sys sys' \<rbrakk> \<Longrightarrow>
       live_containers sys'"
    and obligation_live_set_preserved_l4:
    "\<lbrakk> system_reachable sys; system_guarantee sys; live_set sys; system_step participants sys sys' \<rbrakk> \<Longrightarrow>
       live_root_blobs sys'"

context system_obligations
begin

lemma shard_markers_view [simp]: "shard_markers (shard_view shared) = system_markers shared"
  by (simp add: shard_view_def)

text \<open>
  The rely conjuncts on the markers (SH-R2, SH-R3, the hand-over of SIP-G2), from the publication
  fact and from the protected set.
\<close>

lemma obligation_shard_markers:
  assumes "others_step Shard_component sys sys'" and "live_set sys"
  shows "rely_shard_markers
             (system_shard sys)
             (shard_view (system_common sys))
             (shard_view (system_common sys'))"
proof -
  from assms obtain participants where reachable: "system_reachable sys"
    and guarantee: "system_guarantee sys" and not_shard: "Shard_component \<notin> participants"
    and step: "system_step participants sys sys'"
    by (auto simp: others_step_def)
  from guarantee have pending: "pending_generations_ok (shard_view (system_common sys))"
    by (simp add: system_guarantee_def shard_guarantee_def)
  from system_step_markers[OF step not_shard]
  have markers: "system_markers (system_common sys') = system_markers (system_common sys)
                 \<or> marker_published sys sys'" .
  have grows: "system_markers (system_common sys) \<subseteq> system_markers (system_common sys')"
    using markers marker_published_adds(1) by blast
  show ?thesis
    unfolding rely_shard_markers_def
  proof (intro conjI allI impI)
    fix marker_snapshot index shard previous
    assume new: "Init_marker marker_snapshot index shard previous \<in> shard_markers (shard_view (system_common sys'))"
      "Init_marker marker_snapshot index shard previous \<notin> shard_markers (shard_view (system_common sys))"
    then have published: "marker_published sys sys'" using markers by auto
    from obligation_marker_published[OF reachable guarantee \<open>live_set sys\<close> published] new
    have "system_store (system_common sys) (Shard_snapshot_blob index shard marker_snapshot) = None"
      by auto
    with marker_published_adds(2)[OF published]
    show "shard_store (shard_view (system_common sys')) (Shard_snapshot_blob
                                                             index
                                                             shard
                                                             marker_snapshot)
          =
           None"
      by simp
  next
    fix key operation marker_snapshot index shard previous
    assume "Init_marker marker_snapshot index shard previous \<in> shard_markers (shard_view (system_common sys))"
    with grows show "Init_marker marker_snapshot index shard previous
                     \<in> shard_markers (shard_view (system_common sys'))" by auto
  next
    fix marker_snapshot index shard uuid
    assume marker: "Init_marker marker_snapshot index shard (Shard_generation uuid)
                    \<in> shard_markers (shard_view (system_common sys'))"
    show "shard_generation_blob_ok (shard_store (shard_view (system_common sys'))) index shard uuid"
    proof (cases "system_markers (system_common sys') = system_markers (system_common sys)")
      case True
      with marker pending have "shard_generation_blob_ok
                                    (system_store (system_common sys))
                                    index
                                    shard
                                    uuid"
        by (auto simp: pending_generations_ok_def)
      from marker_generation_stays[OF guarantee step this] marker True
      show ?thesis by simp
    next
      case False
      with markers have published: "marker_published sys sys'" by blast
      from obligation_marker_published[OF reachable guarantee \<open>live_set sys\<close> published] marker
      have "shard_generation_blob_ok (system_store (system_common sys)) index shard uuid" by auto
      with marker_published_adds(2)[OF published] show ?thesis by simp
    qed
  qed
qed

end

end
