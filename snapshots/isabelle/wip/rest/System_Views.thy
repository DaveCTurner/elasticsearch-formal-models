theory System_Views
  imports System_State
begin

section \<open>The views of the components, the injections and the protected set\<close>

text \<open>
  Each component is proved over its own shared-state record. In the system that record is a
  projection of the system's shared part, the component's view, and a step of the component takes
  the view before the step to the component's after-state. The system's shared part after the step
  is the injection of the after-state: the fields the component writes are taken from it and every
  other field is kept. A view followed by the injection of the same value changes nothing, and an
  injection followed by the view gives back the injected value. A field that the component only
  reads (the shard results for the finalizer) is not injected.
\<close>

subsection \<open>The shard snapshotter\<close>

definition shard_view :: "system_shared \<Rightarrow> shard_shared"
  where "shard_view shared =
    \<lparr>
      chosen_uuids            = chosen_uuids shared,
      overwrote_blob          = overwrote_blob shared,
      shard_store             = system_store shared,
      shard_snapshot_statuses = system_snapshot_statuses shared
    \<rparr>"

definition shard_inject :: "shard_shared \<Rightarrow> system_shared \<Rightarrow> system_shared"
  where "shard_inject component shared =
    shared\<lparr>
      chosen_uuids             := chosen_uuids component,
      overwrote_blob           := overwrote_blob component,
      system_store             := shard_store component,
      system_snapshot_statuses := shard_snapshot_statuses component
    \<rparr>"

lemma shard_view_inject: "shard_view (shard_inject component shared) = component"
  by (cases component) (simp add: shard_view_def shard_inject_def)

subsection \<open>The root protocol\<close>

definition root_view :: "system_shared \<Rightarrow> root_shared"
  where "root_view shared =
    \<lparr>root_store = system_store shared, root_metadata = system_metadata shared\<rparr>"

definition root_inject :: "root_shared \<Rightarrow> system_shared \<Rightarrow> system_shared"
  where "root_inject component shared =
    shared\<lparr>system_store := root_store component, system_metadata := root_metadata component\<rparr>"

lemma root_view_inject: "root_view (root_inject component shared) = component"
  by (cases component) (simp add: root_view_def root_inject_def)

subsection \<open>The finalizer\<close>

text \<open>
  The finalizer reads the shard results and never writes them, so its injection leaves the system's
  results alone, and the injection followed by the view gives back the after-state only when the
  after-state has the system's results.
\<close>

definition finalize_view :: "system_shared \<Rightarrow> finalize_shared"
  where "finalize_view shared =
    \<lparr>
      chosen_uuids   = chosen_uuids shared,
      overwrote_blob = overwrote_blob shared,
      finalize_store = system_store shared
    \<rparr>"

definition finalize_inject :: "finalize_shared \<Rightarrow> system_shared \<Rightarrow> system_shared"
  where "finalize_inject component shared =
    shared\<lparr>
      chosen_uuids   := chosen_uuids component,
      overwrote_blob := overwrote_blob component,
      system_store   := finalize_store component
    \<rparr>"

lemma finalize_view_inject:
  shows "finalize_view (finalize_inject component shared) = component"
  by (cases component) (simp add: finalize_view_def finalize_inject_def)

subsection \<open>The delete\<close>

definition delete_view :: "system_shared \<Rightarrow> delete_shared"
  where "delete_view shared =
    \<lparr>
      chosen_uuids   = chosen_uuids shared,
      overwrote_blob = overwrote_blob shared,
      delete_store   = system_store shared
    \<rparr>"

definition delete_inject :: "delete_shared \<Rightarrow> system_shared \<Rightarrow> system_shared"
  where "delete_inject component shared =
    shared\<lparr>
      chosen_uuids   := chosen_uuids component,
      overwrote_blob := overwrote_blob component,
      system_store   := delete_store component
    \<rparr>"

lemma delete_view_inject: "delete_view (delete_inject component shared) = component"
  by (cases component) (simp add: delete_view_def delete_inject_def)

subsection \<open>Restore\<close>

definition restore_view :: "system_shared \<Rightarrow> restore_shared"
  where "restore_view shared = \<lparr>restore_store = system_store shared\<rparr>"

definition restore_inject :: "restore_shared \<Rightarrow> system_shared \<Rightarrow> system_shared"
  where "restore_inject component shared = shared\<lparr>system_store := restore_store component\<rparr>"

lemma restore_view_inject: "restore_view (restore_inject component shared) = component"
  by (cases component) (simp add: restore_view_def restore_inject_def)

subsection \<open>The removal tails\<close>

text \<open>
  The tails' shared state is the blob store and the view the protected set reads
  (@{type protection_view}). The tails never change the view, so the injection takes the store
  only: a step of the tails that changes the view does not exist, which the frame lemma proves.
\<close>

definition protection_view_of :: "system \<Rightarrow> protection_view"
  where "protection_view_of sys =
    \<lparr>
      protection_shard             = system_shard sys,
      protection_snapshot_statuses = system_snapshot_statuses (system_common sys),
      protection_root              = system_root sys,
      protection_metadata          = system_metadata (system_common sys),
      protection_finalize          = system_finalize sys,
      protection_delete            = system_delete sys,
      protection_restore           = system_restore sys
    \<rparr>"

definition removal_shared_of :: "system \<Rightarrow> protection_view removal_shared"
  where "removal_shared_of sys =
    \<lparr>removal_store = system_store (system_common sys), removal_view = protection_view_of sys\<rparr>"

definition removal_inject ::
  "protection_view removal_shared \<Rightarrow> system_shared \<Rightarrow> system_shared"
  where "removal_inject component shared = shared\<lparr>system_store := removal_store component\<rparr>"

subsection \<open>The protected set\<close>

text \<open>
  The protected set is the union of the footprints of the components that rely on blobs
  (@{const shard_protects}, @{const root_protects}, @{const finalize_protects},
  @{const delete_protects}, @{const restore_protects}, D14) and the blobs of the statuses. The
  removal tails skip it (DC-G2). The footprints are functions of the component's local state and its
  shared-state record, and read only the store and, for the root protocol, the register. The
  records they are applied to here carry the store of the tails' shared state and the view's
  fields, with empty ghosts: no footprint reads a ghost (@{text system_protected_views} says that
  this is the footprint the components have in the system).

  The status blobs: a status names the shard generation blob the data node will read, and the
  data blobs below it. They are in no component's stay conjunct, since the shard snapshotter's
  rely keeps them only through the status clause (@{const rely_shard_snapshot_statuses}), so the set adds
  them as a term of its own.
\<close>

definition snapshot_status_blobs :: "repository_blob_store \<Rightarrow> data_node_status set \<Rightarrow> blob_name set"
  where "snapshot_status_blobs repository_store statuses =
    (\<Union>status \<in> statuses.
       case status of
         Init_shard_snapshot_status
             _
             snapshot_status_index
             snapshot_status_shard
             (Shard_generation uuid) \<Rightarrow>
           insert (Shard_generation_blob snapshot_status_index snapshot_status_shard uuid)
             (blob_children repository_store (Shard_generation_blob
                                                  snapshot_status_index
                                                  snapshot_status_shard
                                                  uuid))
       | _ \<Rightarrow> {})"

definition shard_footprint_state :: "repository_blob_store \<Rightarrow> protection_view \<Rightarrow> shard_shared"
  where "shard_footprint_state repository_store view =
    \<lparr>
      chosen_uuids            = {},
      overwrote_blob          = False,
      shard_store             = repository_store,
      shard_snapshot_statuses = protection_snapshot_statuses view
    \<rparr>"

definition root_footprint_state :: "repository_blob_store \<Rightarrow> protection_view \<Rightarrow> root_shared"
  where "root_footprint_state repository_store view =
    \<lparr>root_store = repository_store, root_metadata = protection_metadata view\<rparr>"

definition finalize_footprint_state :: "repository_blob_store \<Rightarrow> finalize_shared"
  where "finalize_footprint_state repository_store =
    \<lparr>
      chosen_uuids   = {},
      overwrote_blob = False,
      finalize_store = repository_store
    \<rparr>"

definition delete_footprint_state :: "repository_blob_store \<Rightarrow> delete_shared"
  where "delete_footprint_state repository_store =
    \<lparr>
      chosen_uuids   = {},
      overwrote_blob = False,
      delete_store   = repository_store
    \<rparr>"

definition restore_footprint_state :: "repository_blob_store \<Rightarrow> restore_shared"
  where "restore_footprint_state repository_store = \<lparr>restore_store = repository_store\<rparr>"

definition system_protected :: "protection_view removal_shared \<Rightarrow> blob_name set"
  where "system_protected shared =
    snapshot_status_blobs (removal_store shared) (protection_snapshot_statuses (removal_view shared))
    \<union> shard_protects
        (protection_shard (removal_view shared))
        (shard_footprint_state (removal_store shared) (removal_view shared))
    \<union> root_protects
        (protection_root (removal_view shared))
        (root_footprint_state (removal_store shared) (removal_view shared))
    \<union> finalize_protects
        (protection_finalize (removal_view shared))
        (finalize_footprint_state (removal_store shared))
    \<union> delete_protects
        (protection_delete (removal_view shared))
        (delete_footprint_state (removal_store shared))
    \<union> restore_protects
        (protection_restore (removal_view shared))
        (restore_footprint_state (removal_store shared))"

lemma finalize_store_footprint_state [simp]:
  "finalize_store (finalize_footprint_state repository_store) = repository_store"
  by (simp add: finalize_footprint_state_def)

lemma finalize_store_view [simp]: "finalize_store (finalize_view shared) = system_store shared"
  by (simp add: finalize_view_def)

lemma delete_store_footprint_state [simp]:
  "delete_store (delete_footprint_state repository_store) = repository_store"
  by (simp add: delete_footprint_state_def)

lemma delete_store_view [simp]: "delete_store (delete_view shared) = system_store shared"
  by (simp add: delete_view_def)

text \<open>
  The set is the union of the footprints of the components as they are in the system, each on its
  own view of the shared part.
\<close>

lemma protection_view_of_simps [simp]:
  "protection_shard (protection_view_of sys) = system_shard sys"
  "protection_snapshot_statuses (protection_view_of sys) = system_snapshot_statuses (system_common sys)"
  "protection_root (protection_view_of sys) = system_root sys"
  "protection_metadata (protection_view_of sys) = system_metadata (system_common sys)"
  "protection_finalize (protection_view_of sys) = system_finalize sys"
  "protection_delete (protection_view_of sys) = system_delete sys"
  "protection_restore (protection_view_of sys) = system_restore sys"
  by (simp_all add: protection_view_of_def)

lemma system_protected_views:
  "system_protected (removal_shared_of sys) =
    snapshot_status_blobs (system_store (system_common sys)) (system_snapshot_statuses (system_common sys))
    \<union> shard_protects (system_shard sys) (shard_view (system_common sys))
    \<union> root_protects (system_root sys) (root_view (system_common sys))
    \<union> finalize_protects (system_finalize sys) (finalize_view (system_common sys))
    \<union> delete_protects (system_delete sys) (delete_view (system_common sys))
    \<union> restore_protects (system_restore sys) (restore_view (system_common sys))"
proof -
  have shard: "shard_protects (system_shard sys)
                  (shard_footprint_state (system_store (system_common sys)) (protection_view_of sys))
               = shard_protects (system_shard sys) (shard_view (system_common sys))"
    by (rule shard_protects_store_only)
       (simp add: shard_footprint_state_def shard_view_def)
  have root: "root_protects (system_root sys)
                  (root_footprint_state (system_store (system_common sys)) (protection_view_of sys))
               = root_protects (system_root sys) (root_view (system_common sys))"
    by (simp add: root_footprint_state_def root_view_def)
  have finalize: "finalize_protects (system_finalize sys)
                    (finalize_footprint_state (system_store (system_common sys)))
                  = finalize_protects (system_finalize sys) (finalize_view (system_common sys))"
    by (cases "system_finalize sys") (simp_all add: finalize_protects_def)
  have delete: "delete_protects (system_delete sys)
                    (delete_footprint_state (system_store (system_common sys)))
                  = delete_protects (system_delete sys) (delete_view (system_common sys))"
    by (cases "system_delete sys") (simp_all add: delete_protects_def)
  have restore: "restore_protects (system_restore sys)
                    (restore_footprint_state (system_store (system_common sys)))
                  = restore_protects (system_restore sys) (restore_view (system_common sys))"
    by (simp add: restore_footprint_state_def restore_view_def)
  show ?thesis
    unfolding system_protected_def removal_shared_of_def
    by (simp only: removal_shared.select_convs protection_view_of_simps shard root finalize delete
        restore)
qed

subsection \<open>Removal never grows the protected set\<close>

lemma snapshot_status_blobs_removed:
  assumes "blobs_removed repository_store repository_store'"
  shows "snapshot_status_blobs repository_store' statuses \<subseteq> snapshot_status_blobs repository_store statuses"
proof
  fix blob_name
  assume "blob_name \<in> snapshot_status_blobs repository_store' statuses"
  then obtain status where member: "status \<in> statuses"
    and in_snapshot_status: "blob_name \<in> (case status of
        Init_shard_snapshot_status
            _
            snapshot_status_index
            snapshot_status_shard
            (Shard_generation uuid) \<Rightarrow>
          insert (Shard_generation_blob snapshot_status_index snapshot_status_shard uuid)
            (blob_children repository_store' (Shard_generation_blob
                                                  snapshot_status_index
                                                  snapshot_status_shard
                                                  uuid))
      | _ \<Rightarrow> {})"
    unfolding snapshot_status_blobs_def by blast
  from in_snapshot_status have "blob_name \<in> (case status of
        Init_shard_snapshot_status
            _
            snapshot_status_index
            snapshot_status_shard
            (Shard_generation uuid) \<Rightarrow>
          insert (Shard_generation_blob snapshot_status_index snapshot_status_shard uuid)
            (blob_children repository_store (Shard_generation_blob
                                                 snapshot_status_index
                                                 snapshot_status_shard
                                                 uuid))
      | _ \<Rightarrow> {})"
    using blob_children_removed[OF assms]
    by (cases status rule: data_node_status.exhaust)
       (auto split: shard_generation.splits)
  with member show "blob_name \<in> snapshot_status_blobs repository_store statuses"
    unfolding snapshot_status_blobs_def by blast
qed

lemma restore_shard_protects_removed:
  assumes "blobs_removed repository_store repository_store'"
  shows "restore_shard_protects repository_store' snapshot_id index_id shard_number position
           \<subseteq> restore_shard_protects repository_store snapshot_id index_id shard_number position"
proof (cases position)
  case None
  then show ?thesis by (simp add: restore_shard_protects_def)
next
  case (Some shard_position)
  show ?thesis
  proof (cases shard_position)
    case Load_shard_snapshot
    with Some blob_children_removed[OF assms,
        of "Shard_snapshot_blob index_id shard_number snapshot_id"] show ?thesis
      by (auto simp: restore_shard_protects_def)
  next
    case (Restore_files outstanding)
    with Some show ?thesis by (simp add: restore_shard_protects_def)
  qed
qed

lemma restore_protects_removed:
  assumes "blobs_removed (restore_store shared) repository_store'"
  shows "restore_protects local (shared\<lparr>restore_store := repository_store'\<rparr>)
           \<subseteq> restore_protects local shared"
proof
  fix blob_name
  assume "blob_name \<in> restore_protects local (shared\<lparr>restore_store := repository_store'\<rparr>)"
  then obtain key run where run: "restore_runs local key = Some run"
    and member: "blob_name \<in> restore_run_protects repository_store' run"
    unfolding restore_protects_def by (auto split: option.splits)
  have "blob_name \<in> restore_run_protects (restore_store shared) run"
  proof -
    from member have "blob_name \<in> restore_master_protects run
                      \<or> (\<exists>key. blob_name \<in> restore_shard_protects
                                               repository_store'
                                               (restore_run_snapshot run)
                                               (fst key)
                                               (snd key)
                                               (restore_pending_shard run key))"
      by (simp add: restore_run_protects_def)
    then show ?thesis
    proof
      assume "blob_name \<in> restore_master_protects run"
      then show ?thesis by (simp add: restore_run_protects_def)
    next
      assume "\<exists>key. blob_name \<in> restore_shard_protects
                                    repository_store'
                                    (restore_run_snapshot run)
                                    (fst key)
                                    (snd key)
                                    (restore_pending_shard run key)"
      then obtain shard_key where in_shard: "blob_name \<in> restore_shard_protects
                                                             repository_store'
                                                             (restore_run_snapshot run)
                                                             (fst shard_key)
                                                             (snd shard_key)
                                                             (restore_pending_shard run shard_key)" by blast
      from restore_shard_protects_removed[OF assms] in_shard
      have "blob_name \<in> restore_shard_protects
                            (restore_store shared)
                            (restore_run_snapshot run)
                            (fst shard_key)
                            (snd shard_key)
                            (restore_pending_shard run shard_key)" by blast
      then show ?thesis
        unfolding restore_run_protects_def by (intro UnI2 UN_I[of shard_key]) simp_all
    qed
  qed
  with run show "blob_name \<in> restore_protects local shared"
    using restore_protects_run[OF run] by blast
qed

text \<open>
  A removal changes the store only by taking blobs out of it, so every footprint can only shrink,
  and so can the set. This is the assumption of the removal tails' locale.
\<close>

lemma system_protected_shrink_on_removal:
  "system_protected (shared\<lparr>removal_store := delete_blobs_effect blob_names (removal_store shared)\<rparr>)
     \<subseteq> system_protected shared"
proof -
  let ?store = "removal_store shared"
  let ?view = "removal_view shared"
  let ?store' = "delete_blobs_effect blob_names ?store"
  have removed: "blobs_removed ?store ?store'" by (rule delete_blobs_effect_removed)
  have shard: "shard_protects (protection_shard ?view) (shard_footprint_state ?store' ?view)
                 \<subseteq> shard_protects (protection_shard ?view) (shard_footprint_state ?store ?view)"
    using shard_protects_removed[of "shard_footprint_state ?store ?view" ?store'
        "protection_shard ?view"] removed
    by (simp add: shard_footprint_state_def)
  have root: "root_protects (protection_root ?view) (root_footprint_state ?store' ?view)
                 \<subseteq> root_protects (protection_root ?view) (root_footprint_state ?store ?view)"
    using root_protects_removed[of "root_footprint_state ?store ?view" ?store'
        "protection_root ?view"] removed
    by (simp add: root_footprint_state_def)
  have finalize: "finalize_protects (protection_finalize ?view) (finalize_footprint_state ?store')
                 \<subseteq> finalize_protects (protection_finalize ?view) (finalize_footprint_state ?store)"
    using finalize_protects_removed[of "finalize_footprint_state ?store" ?store'
        "protection_finalize ?view"] removed
    by (simp add: finalize_footprint_state_def)
  have delete: "delete_protects (protection_delete ?view) (delete_footprint_state ?store')
                 \<subseteq> delete_protects (protection_delete ?view) (delete_footprint_state ?store)"
    using delete_protects_removed[of "delete_footprint_state ?store" ?store'
        "protection_delete ?view"] removed
    by (simp add: delete_footprint_state_def)
  have restore: "restore_protects (protection_restore ?view) (restore_footprint_state ?store')
                 \<subseteq> restore_protects (protection_restore ?view) (restore_footprint_state ?store)"
    using restore_protects_removed[of "restore_footprint_state ?store" ?store'
        "protection_restore ?view"] removed
    by (simp add: restore_footprint_state_def)
  show ?thesis
    unfolding system_protected_def
    using snapshot_status_blobs_removed[OF removed, of "protection_snapshot_statuses ?view"] shard root finalize delete
      restore
    by auto
qed

interpretation system_removal: removal_tails system_protected
  by unfold_locales (rule system_protected_shrink_on_removal)

end
