theory System_Obligations
  imports System_Discharge System_Removal_Obligations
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
  facts about the statuses of the shard snapshotter and about the lists of the removal tails, and
  that are the hypotheses of the closure theorem.

  The one for the statuses is not a rely conjunct either. It says what the master's publication of
  a status establishes: the status names a snapshot id with no shard-level blob yet, and a shard
  generation blob that is intact. The rely conjuncts on the statuses follow from it: the other steps
  do not add a status, and they do not remove the blobs the statuses name (the protected set).

  The statements that the lists the finalizer and the delete emit avoid the protected set (so that
  the guard of @{text removal_create_record} does not block the emission) are not obligations: a
  blocked step is not a step, so safety does not need them, and that the emission is never blocked
  is a progress property, which this model does not state.
\<close>

text \<open>
  The live set (@{text System_Live_Set}) is what the two obligations need: each takes it as a
  premise. The closure proves it together with the guarantees in one induction
  (@{text System_Closure}), because the obligations need it and its preservation needs the
  guarantees. Its preservation by every step is a theorem of @{text System_Closure}.
\<close>

text \<open>
  The status obligation is a theorem: the new status names a generation that an entry of the
  snapshots in progress holds as the initial generation of its shard (the publication step reads it
  from the entry; the older statuses by the exact statuses), and the master holds the generation of
  every entry (K1), so its blob is intact.
\<close>

lemma obligation_snapshot_status_previous:
  assumes "system_reachable sys" and "system_guarantee sys" and "live_set sys"
    and "snapshot_status_published sys sys'"
  shows "(\<forall>snapshot_status_snapshot index shard uuid.
             Init_shard_snapshot_status snapshot_status_snapshot index shard (Shard_generation uuid)
               \<in> system_snapshot_statuses (system_common sys')
             \<longrightarrow> shard_generation_blob_ok (system_store (system_common sys)) index shard uuid)"
proof (intro allI impI)
  fix snapshot_status_snapshot index shard uuid
  assume status: "Init_shard_snapshot_status
                      snapshot_status_snapshot
                      index
                      shard
                      (Shard_generation uuid)
                    \<in> system_snapshot_statuses (system_common sys')"
  from assms(3) have held_ok: "link_held_ok sys" and exact: "link_snapshot_statuses_exact sys"
    by (simp_all add: live_set_def live_set_held_def)
  from assms(4) obtain entry index' shard' previous where entry: "entry \<in> set (entries (system_sip sys))"
    and holds: "shards entry (index', shard') = Some (Shard_Snapshot_Status.Shard_init previous)"
    and common: "system_common sys' = (system_common sys)\<lparr>system_snapshot_statuses :=
        publish_statuses entry index' shard' previous (system_snapshot_statuses (system_common sys))\<rparr>"
    by (auto simp: snapshot_status_published_def)
  have "held_generation sys index shard uuid"
  proof (cases "Init_shard_snapshot_status
                    snapshot_status_snapshot
                    index
                    shard
                    (Shard_generation uuid)
                  \<in> system_snapshot_statuses (system_common sys)")
    case True
    from exact[unfolded link_snapshot_statuses_exact_def, rule_format, OF True]
    obtain entry2 where "entry2 \<in> set (entries (system_sip sys))"
      and "shards entry2 (index, shard) = Some (Shard_Snapshot_Status.Shard_init (Shard_generation uuid))"
      by blast
    then show ?thesis by (auto simp: held_generation_def shard_held_def)
  next
    case False
    with status common have "Init_shard_snapshot_status
                                 snapshot_status_snapshot
                                 index
                                 shard
                                 (Shard_generation uuid)
                             =
                              Init_shard_snapshot_status (snapshot entry) index' shard' previous" by simp
    with entry holds show ?thesis by (auto simp: held_generation_def shard_held_def)
  qed
  with held_ok show "shard_generation_blob_ok (system_store (system_common sys)) index shard uuid"
    by (simp add: link_held_ok_def)
qed

lemma obligation_snapshot_status_published:
  assumes "system_reachable sys" and "system_guarantee sys" and "live_set sys"
    and "snapshot_status_published sys sys'"
  shows "(\<forall>snapshot_status_snapshot index shard previous.
          Init_shard_snapshot_status snapshot_status_snapshot index shard previous \<in> system_snapshot_statuses (system_common sys')
          \<longrightarrow> Init_shard_snapshot_status snapshot_status_snapshot index shard previous \<notin> system_snapshot_statuses (system_common sys)
          \<longrightarrow> system_store (system_common sys) (Shard_snapshot_blob
                                                  index
                                                  shard
                                                  snapshot_status_snapshot)
            =
             None)
         \<and> (\<forall>snapshot_status_snapshot index shard uuid.
               Init_shard_snapshot_status
                   snapshot_status_snapshot
                   index
                   shard
                   (Shard_generation uuid)
                 \<in> system_snapshot_statuses (system_common sys')
               \<longrightarrow> shard_generation_blob_ok (system_store (system_common sys)) index shard uuid)"
proof -
  from assms(3) have "link_shard_blobs sys" "link_snapshot_status_unique sys" by (simp_all add: live_set_def live_set_held_def live_set_base_def)
  from snapshot_status_published_blob_absent[OF this assms(4)] obligation_snapshot_status_previous[OF assms]
  show ?thesis by blast
qed

lemma shard_snapshot_statuses_view [simp]: "shard_snapshot_statuses (shard_view shared) = system_snapshot_statuses shared"
  by (simp add: shard_view_def)

text \<open>
  The rely conjuncts on the statuses (SH-R2, SH-R3, the hand-over of SIP-G2), from the publication
  fact and from the protected set.
\<close>

lemma obligation_shard_snapshot_statuses:
  assumes "others_step Shard_component sys sys'" and "live_set sys"
  shows "rely_shard_snapshot_statuses
             (system_shard sys)
             (shard_view (system_common sys))
             (shard_view (system_common sys'))"
proof -
  from assms obtain participants where reachable: "system_reachable sys"
    and guarantee: "system_guarantee sys" and not_shard: "Shard_component \<notin> participants"
    and step: "system_step participants sys sys'"
    by (auto simp: others_step_def)
  show ?thesis
  proof (cases "system_restart sys sys'")
    case True
    then show ?thesis unfolding rely_shard_snapshot_statuses_def by (auto simp: shard_view_def)
  next
    case False
    then have not_restart: "\<not> system_restart sys sys'" by simp
  from guarantee have pending: "pending_generations_ok (shard_view (system_common sys))"
    by (simp add: system_guarantee_def shard_guarantee_def)
  from system_step_snapshot_statuses[OF step not_shard] not_restart
  have statuses: "system_snapshot_statuses (system_common sys') = system_snapshot_statuses (system_common sys)
                  \<or> snapshot_status_published sys sys'" by blast
  have grows: "system_snapshot_statuses (system_common sys) \<subseteq> system_snapshot_statuses (system_common sys')"
    using statuses snapshot_status_published_adds(1) by blast
  show ?thesis
    unfolding rely_shard_snapshot_statuses_def
  proof (intro conjI allI impI)
    fix snapshot_status_snapshot index shard previous
    assume new: "Init_shard_snapshot_status snapshot_status_snapshot index shard previous \<in> shard_snapshot_statuses (shard_view (system_common sys'))"
      "Init_shard_snapshot_status snapshot_status_snapshot index shard previous \<notin> shard_snapshot_statuses (shard_view (system_common sys))"
    then have published: "snapshot_status_published sys sys'" using statuses by auto
    from obligation_snapshot_status_published[OF reachable guarantee \<open>live_set sys\<close> published] new
    have "system_store (system_common sys) (Shard_snapshot_blob index shard snapshot_status_snapshot) = None"
      by auto
    with snapshot_status_published_adds(2)[OF published]
    show "shard_store (shard_view (system_common sys')) (Shard_snapshot_blob
                                                             index
                                                             shard
                                                             snapshot_status_snapshot)
          =
           None"
      by simp
  next
    fix key operation snapshot_status_snapshot index shard previous
    assume "Init_shard_snapshot_status snapshot_status_snapshot index shard previous \<in> shard_snapshot_statuses (shard_view (system_common sys))"
    with grows show "Init_shard_snapshot_status snapshot_status_snapshot index shard previous
                     \<in> shard_snapshot_statuses (shard_view (system_common sys'))" by auto
  next
    fix snapshot_status_snapshot index shard uuid
    assume status: "Init_shard_snapshot_status
                        snapshot_status_snapshot
                        index
                        shard
                        (Shard_generation uuid)
                    \<in> shard_snapshot_statuses (shard_view (system_common sys'))"
    show "shard_generation_blob_ok (shard_store (shard_view (system_common sys'))) index shard uuid"
    proof (cases "system_snapshot_statuses (system_common sys') = system_snapshot_statuses (system_common sys)")
      case True
      with status pending have "shard_generation_blob_ok
                                    (system_store (system_common sys))
                                    index
                                    shard
                                    uuid"
        by (auto simp: pending_generations_ok_def)
      from snapshot_status_generation_stays[OF guarantee step this] status True
      show ?thesis by simp
    next
      case False
      with statuses have published: "snapshot_status_published sys sys'" by blast
      from obligation_snapshot_status_published[OF reachable guarantee \<open>live_set sys\<close> published] status
      have "shard_generation_blob_ok (system_store (system_common sys)) index shard uuid" by auto
      with snapshot_status_published_adds(2)[OF published]
      show ?thesis by simp
    qed
  qed
  qed
qed

end
