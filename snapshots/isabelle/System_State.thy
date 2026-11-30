theory System_State
  imports
    Snapshots_In_Progress_Guarantees
    Shard_Snapshotter_Footprint
    Shard_Snapshotter_Guarantees
    Root_Protocol_Footprint
    Root_Protocol_Faults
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
  from the components' own state types and rules, and from nothing else.

  The state has two parts.

  \<^item> The local states, one per component, exactly the component's own local state type: the
    queue of the master (@{type sip_state}), the data node's shard snapshots, the write in flight
    of the root protocol, the finalize and the delete in flight, the removal tails, the restores.
  \<^item> One shared part, @{text system_shared}, which holds every object that more than one component
    reads or writes: the blob store, the repository metadata register, the two ghosts that the
    components that write blobs share (the used UUIDs and the overwrite flag, @{type repository_ghosts}),
    the @{text INIT} statuses that the master has published for the data node, and the shard results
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
  \<^item> @{text system_snapshot_statuses}: the @{text INIT} statuses published for the data node
    (@{const Init_shard_snapshot_status}). The master publishes a status for a shard it has started
    (@{text publish_snapshot_statuses} in @{text System_Steps}), the data node's report removes it.
  \<^item> @{const chosen_uuids} and @{const overwrote_blob}, from @{type repository_ghosts}: ghosts of the
    proofs, not Java state.
\<close>

record system_shared = repository_ghosts +
  system_store :: repository_blob_store
  system_metadata :: repository_metadata
  system_snapshot_statuses :: "data_node_status set"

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
  system_orphans :: "blob_name set"
  system_handed :: "(shard_key \<times> shard_generation) set"
  system_unresolved :: "repository_data set"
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

  @{text system_orphans} is a ghost of the proofs too: the blobs that a failed or ambiguous write
  may have created and that no data, position or record references any more. The Java leaves such a
  blob in the repository (a failed finalize cleans nothing up, a failed shard snapshot leaves its new
  generation blob), and nothing lists it for removal. Every clause that says a present blob is
  referenced or minted admits a blob of this set. The failure steps of the system add to it; it is
  empty initially.

  @{text system_handed} is a ghost of the proofs too: the shard generations that a failed finalize
  handed over. The master's copy of the shard generations is the generation that a snapshot starts
  a shard from when no earlier entry has a result. When a finalize fails, the snapshots queued behind
  it start from the generations of the failed snapshot (the Java passes them on when it removes the
  failed entry), and the copy takes them too, though no repository data names them. The copy is
  therefore the data's generation or a handed-over one.

  @{text system_unresolved} is a ghost of the proofs too: the data that the write of a failed publish
  may have left as a root blob above the safe generation (the new data of the finalize or of the delete
  whose write failed), or may still leave there (a write reported failed may land later), until the
  next resolution adopts a root blob above the safe generation. The adoption of the safe generation
  itself keeps the set: the failed write may still land. The
  resolution adopts a root blob whose data is the data at the safe generation (a copy of it) or a
  member of this set; the clauses about the members say what such an adoption keeps true.
\<close>

subsection \<open>The view the protected set reads\<close>

text \<open>
  The removal tails are parameterised by the protected set, a function of the blob store and of a
  view, the rest of the system that the set reads and that the tails never change
  (@{type removal_shared}). The protected set is the union of the footprints of the other components
  (D14), and a footprint reads the component's local state, so the view holds the local states of
  the components that have a footprint, the register (the root protocol's footprint reads the safe
  generation) and the statuses. It does not hold the blob store, which the tails change, nor the
  tails' own state.
\<close>

record protection_view =
  protection_shard :: shard_records
  protection_snapshot_statuses :: "data_node_status set"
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
