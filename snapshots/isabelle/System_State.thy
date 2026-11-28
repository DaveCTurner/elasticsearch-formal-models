theory System_State
  imports
    Snapshots_In_Progress_Guarantees
    Shard_Snapshotter_Footprint
    Shard_Snapshotter_Guarantees
    Root_Protocol_Footprint
    Root_Protocol_Guarantees
    Finalizer_Footprint
    Finalizer_Guarantees
    Delete_Snapshots_Footprint
    Delete_Snapshots_Guarantees
    Removal_Tails_Guarantees
    Restore_Snapshot_Guarantees
begin

section \<open>The state of the system\<close>

text \<open>
  The system is the composition of the components of one repository: the snapshots-in-progress
  machine (SIP), the shard snapshotter (SH), the root protocol (RP), the finalizer (FN), the
  snapshot delete (DC), the removal tails (the second part of DC) and restore (RS). It is built
  from the components' own state types and rules, and from nothing else: no theory of the
  monolithic model is imported (D1, D2).

  The state has two parts.

  \<^item> The local states, one per component, exactly the component's own local state type: the
    queue of the master (@{type sip_state}), the data node's shard snapshots, the write in flight
    of the root protocol, the finalize and the delete in flight, the removal tails, the restores.
  \<^item> One shared part, @{text system_shared}, which holds every object that more than one component
    reads or writes: the blob store, the repository metadata register, the two ghosts that the
    components that write blobs share (the used UUIDs and the overwrite flag, @{type repository_ghosts}),
    the @{text INIT} markers that the master has published for the data node, and the shard results
    that snapshots in progress holds for the finalizer to read.

  Each component's own shared-state record (@{type shard_shared}, @{type root_shared}, @{type finalize_shared},
  @{type delete_shared}, @{type restore_shared}, @{type removal_shared}) is a projection of the system's
  shared part, its view, and the update of the shared part by a component's after-state is the
  component's injection (@{text System_Views}). SIP has no shared state of its own: its guarantee
  and its rules mention only its own state, and what it exchanges with the others is events.
\<close>

subsection \<open>The shared part\<close>

text \<open>
  \<^item> @{text system_store}: the blob container of the repository, one object that SH, FN, DC, the
    removal tails and RS read, and SH, FN, DC, RP and the removal tails write.
  \<^item> @{text system_metadata}: the repository metadata register (the safe and the pending
    generation). Only RP writes it (RP-R5).
  \<^item> @{text system_markers}: the @{text INIT} markers published for the data node
    (@{const Init_marker}). The master publishes a marker for a shard it has started
    (@{text publish_markers} in @{text System_Steps}), the data node's report removes it.
  \<^item> @{text system_results}: the generation each shard of each snapshot in progress reported.
    The master records a result when the data node's report is accepted, and the finalizer reads
    the results of its snapshot when it starts (D8).
  \<^item> @{const chosen_uuids} and @{const overwrote_blob}, from @{type repository_ghosts}: ghosts of the
    proofs, not Java state.
\<close>

record system_shared = repository_ghosts +
  system_store :: repository_blob_store
  system_metadata :: repository_metadata
  system_markers :: "shard_marker set"
  system_results :: "snapshot_id \<Rightarrow> shard_results"

subsection \<open>The local states and the system state\<close>

record system =
  system_sip :: sip_state
  system_shard :: shard_records
  system_root :: root_local
  system_finalize :: finalize_local
  system_delete :: delete_local
  system_removal :: removal_local
  system_restore :: restore_local
  system_created :: "snapshot_id set"
  system_minted_indices :: "index_id set"
  system_common :: system_shared

text \<open>
  @{text system_created} is a ghost of the proofs, not Java state: the snapshot ids that a create
  has ever used. It is the model of assumption A3 for snapshot ids (JAVA-8): the create task
  generates the snapshot UUID afresh each time it executes, so a snapshot id is never used twice,
  and the names derived from it (@{text "snap-<uuid>.dat"}, @{text "meta-<uuid>.dat"}) are never
  written again after the snapshot has gone. The create rule of the system chooses an id outside
  this set (@{text System_Steps}). It is not in the shared part, since no component reads it.

  @{text system_minted_indices} is the same kind of ghost for index ids (A3 for index ids): the index
  ids that a create has ever taken as new. A create resolves an index name as the Java does
  (@{text RepositoryData.resolveNewIndices}): the id in the safe data if the name is there, the id of
  an entry in flight if one has the name, and otherwise a fresh id, which is outside this set.
\<close>

subsection \<open>The view the protected set reads\<close>

text \<open>
  The removal tails are parameterised by the protected set, a function of the blob store and of a
  view, the rest of the system that the set reads and that the tails never change
  (@{type removal_shared}). The protected set is the union of the footprints of the other components
  (D14), and a footprint reads the component's local state, so the view holds the local states of
  the components that have a footprint, the register (the root protocol's footprint reads the safe
  generation) and the markers. It does not hold the blob store, which the tails change, nor the
  tails' own state.
\<close>

record protection_view =
  protection_shard :: shard_records
  protection_markers :: "shard_marker set"
  protection_root :: root_local
  protection_metadata :: repository_metadata
  protection_finalize :: finalize_local
  protection_delete :: delete_local
  protection_restore :: restore_local

subsection \<open>The components\<close>

text \<open>
  The components that can take part in a step. A system step names the set of components that move;
  every other component is the environment of the step.
\<close>

datatype component =
    Sip_component
  | Shard_component
  | Root_component
  | Finalize_component
  | Delete_component
  | Removal_component
  | Restore_component

end
