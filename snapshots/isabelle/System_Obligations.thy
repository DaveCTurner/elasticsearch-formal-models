theory System_Obligations
  imports System_Discharge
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

  Two obligations are not conjuncts of a rely. The removal tails receive a list only when it avoids
  the protected set, which is a guard of their receive rule (@{text removal_create_record}). That
  the list that the finalizer or the delete emits satisfies the guard in the state of the emission
  is what keeps the emission from being blocked. It is not needed for safety (a blocked step is
  not a step) but it is the statement that DC-G2 holds of the lists the system produces, so it is
  an obligation too.
\<close>

locale system_obligations =
  assumes obligation_shard_markers:
    "others_step Shard_component sys sys' \<Longrightarrow>
       rely_shard_markers
           (system_shard sys)
           (shard_view (system_common sys))
           (shard_view (system_common sys'))"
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
