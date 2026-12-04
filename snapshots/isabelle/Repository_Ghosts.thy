theory Repository_Ghosts
  imports Identifiers
begin

section \<open>The ghosts that the components that write blobs share\<close>

text \<open>
  Two ghosts of the proofs, carried in the shared state of every component that writes blobs (the
  shard snapshotter, the finalizer and the delete). They are not Java state.

  \<^item> @{text chosen_uuids}: every UUID a component has chosen for a blob name or a shard
    generation, so that a fresh choice is one outside the set. That generated UUIDs never
    collide is assumption A3, and a locale assumption could not say it because freshness is
    relative to the UUIDs chosen so far in the run;
  \<^item> @{text overwrote_blob}: set when a write that may overwrite found its target present. The
    guarantees show that it is never set (the write-once clauses, and for a derived name the same content, A9).

  A component's shared state extends this record, so the two fields are selected and updated in
  it directly.
\<close>

record repository_ghosts =
  chosen_uuids :: "uuid set"
  overwrote_blob :: bool

end
