theory System_Obligations
  imports System_Frame
begin

section \<open>The obligations: the rely conjuncts that cross components\<close>

text \<open>
  Each component is proved under a rely, a relation on its view of the shared part that it assumes
  of everything else. A rely conjunct that is a property of the component's own guarantees would be
  proved by the component. The conjuncts below are not: each says something about what the other
  components do. In the system they are the hypotheses of the closure theorem. Each is stated over
  the system, in the same form: in any step of the others (a step from a reachable state that
  satisfies every component's guarantee, in which the component does not move), the conjunct
  holds between the component's view before and its view after. The conjuncts are named after the
  rely definition of the component, as @{text obligation_component_conjunct}, and each is
  discharged in the proof of the next step by the component that the table of the report names.

  Two obligations are not conjuncts of a rely. The removal tails receive a list only when it avoids
  the protected set, which is a guard of their receive rule (@{text removal_create_record}). That
  the list that the finalizer or the delete emits satisfies the guard in the state of the emission
  is what keeps the emission from being blocked. It is not needed for safety (a blocked step is
  not a step) but it is the statement that DC-G2 holds of the lists the system produces, so it is
  an obligation too.
\<close>

locale system_obligations =
  assumes obligation_shard_history_stays:
    "others_step Shard_component sys sys' \<Longrightarrow>
       rely_shard_history_stays
           (system_shard sys)
           (shard_view (system_common sys))
           (shard_view (system_common sys'))"
    and obligation_shard_confined:
    "others_step Shard_component sys sys' \<Longrightarrow>
       rely_shard_confined
           (system_shard sys)
           (shard_view (system_common sys))
           (shard_view (system_common sys'))"
    and obligation_shard_markers:
    "others_step Shard_component sys sys' \<Longrightarrow>
       rely_shard_markers
           (system_shard sys)
           (shard_view (system_common sys))
           (shard_view (system_common sys'))"
    and obligation_shard_fresh:
    "others_step Shard_component sys sys' \<Longrightarrow>
       rely_shard_fresh (shard_view (system_common sys)) (shard_view (system_common sys'))"
    and obligation_root_register_unchanged:
    "others_step Root_component sys sys' \<Longrightarrow>
       rely_root_register_unchanged (root_view (system_common sys)) (root_view (system_common sys'))"
    and obligation_root_roots_unwritten:
    "others_step Root_component sys sys' \<Longrightarrow>
       rely_root_roots_unwritten (root_view (system_common sys)) (root_view (system_common sys'))"
    and obligation_root_blobs_write_once:
    "others_step Root_component sys sys' \<Longrightarrow>
       rely_root_blobs_write_once (root_view (system_common sys)) (root_view (system_common sys'))"
    and obligation_root_roots_stay:
    "others_step Root_component sys sys' \<Longrightarrow>
       rely_root_roots_stay (root_view (system_common sys)) (root_view (system_common sys'))"
    and obligation_root_safe_data_stays:
    "others_step Root_component sys sys' \<Longrightarrow>
       rely_root_safe_data_stays (root_view (system_common sys)) (root_view (system_common sys'))"
    and obligation_root_references_stay:
    "others_step Root_component sys sys' \<Longrightarrow>
       rely_root_references_stay
           (system_root sys)
           (root_view (system_common sys))
           (root_view (system_common sys'))"
    and obligation_finalize_shard_results_stay:
    "others_step Finalize_component sys sys' \<Longrightarrow>
       rely_finalize_shard_results_stay
           (system_finalize sys)
           (finalize_view (system_common sys))
           (finalize_view (system_common sys'))"
    and obligation_finalize_expected_stays:
    "others_step Finalize_component sys sys' \<Longrightarrow>
       rely_finalize_expected_stays
           (system_finalize sys)
           (finalize_view (system_common sys))
           (finalize_view (system_common sys'))"
    and obligation_finalize_references_stay:
    "others_step Finalize_component sys sys' \<Longrightarrow>
       rely_finalize_references_stay
           (system_finalize sys)
           (finalize_view (system_common sys))
           (finalize_view (system_common sys'))"
    and obligation_finalize_metadata_unwritten:
    "others_step Finalize_component sys sys' \<Longrightarrow>
       rely_finalize_metadata_unwritten (finalize_view (system_common sys))
         (finalize_view (system_common sys'))"
    and obligation_finalize_blobs_write_once:
    "others_step Finalize_component sys sys' \<Longrightarrow>
       rely_finalize_blobs_write_once (finalize_view (system_common sys))
         (finalize_view (system_common sys'))"
    and obligation_finalize_fresh:
    "others_step Finalize_component sys sys' \<Longrightarrow>
       rely_finalize_fresh (finalize_view (system_common sys)) (finalize_view (system_common sys'))"
    and obligation_delete_expected_stays:
    "others_step Delete_component sys sys' \<Longrightarrow>
       rely_delete_expected_stays
           (system_delete sys)
           (delete_view (system_common sys))
           (delete_view (system_common sys'))"
    and obligation_delete_references_stay:
    "others_step Delete_component sys sys' \<Longrightarrow>
       rely_delete_references_stay
           (system_delete sys)
           (delete_view (system_common sys))
           (delete_view (system_common sys'))"
    and obligation_delete_blobs_write_once:
    "others_step Delete_component sys sys' \<Longrightarrow>
       rely_delete_blobs_write_once (delete_view (system_common sys)) (delete_view (system_common sys'))"
    and obligation_delete_fresh:
    "others_step Delete_component sys sys' \<Longrightarrow>
       rely_delete_fresh (delete_view (system_common sys)) (delete_view (system_common sys'))"
    and obligation_removal_listed_blobs_unprotected:
    "others_step Removal_component sys sys' \<Longrightarrow>
       system_removal.rely_removal_listed_blobs_unprotected
           (system_removal sys)
           (removal_shared_of sys)
           (removal_shared_of sys')"
    and obligation_removal_container_blobs_unprotected:
    "others_step Removal_component sys sys' \<Longrightarrow>
       system_removal.rely_removal_container_blobs_unprotected
           (system_removal sys)
           (removal_shared_of sys)
           (removal_shared_of sys')"
    and obligation_removal_containers_unwritten:
    "others_step Removal_component sys sys' \<Longrightarrow>
       system_removal.rely_removal_containers_unwritten
           (system_removal sys)
           (removal_shared_of sys)
           (removal_shared_of sys')"
    and obligation_restore_protected_present:
    "others_step Restore_component sys sys' \<Longrightarrow>
       rely_restore_protected_present
           (system_restore sys)
           (restore_view (system_common sys))
           (restore_view (system_common sys'))"
    and obligation_restore_shard_snapshots_unchanged:
    "others_step Restore_component sys sys' \<Longrightarrow>
       rely_restore_shard_snapshots_unchanged
           (system_restore sys)
           (restore_view (system_common sys))
           (restore_view (system_common sys'))"
    and obligation_removal_finalize_list_unprotected:
    "\<lbrakk> system_reachable sys; system_guarantee sys;
       system_finalize sys = Some (Emit_cleanup_list
                                       snapshot_id
                                       expected
                                       existing
                                       new_data
                                       published
                                       cleanup_list) \<rbrakk> \<Longrightarrow>
       cleanup_list \<inter> system_protected (removal_shared_of sys) = {}"
    and obligation_removal_delete_list_unprotected:
    "\<lbrakk> system_reachable sys; system_guarantee sys;
       system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals) \<rbrakk> \<Longrightarrow>
       fst removals \<inter> system_protected (removal_shared_of sys) = {}
       \<and> container_blobs (system_store (system_common sys)) (snd removals)
           \<inter> system_protected (removal_shared_of sys) = {}"

end
