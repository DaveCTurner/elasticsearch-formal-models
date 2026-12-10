theory Relocation
  imports Identifiers
begin

section \<open>Primary relocation (M95)\<close>

text \<open>
  The source primary's side of a primary relocation (pin
  \<^verbatim>\<open>IndexShard.relocated\<close>, \<^verbatim>\<open>IndexShard.java:874-968\<close>). Java blocks
  operations, waits for in-flight permits to drain, checks that the routing still
  relocates to the target (\<^verbatim>\<open>verifyRelocatingState\<close>), starts the tracker
  handoff, hands the primary context to the target, and then completes the handoff
  under the mutex, all while holding the block; any failure aborts the handoff
  and releases the block. The state here is only the phase and the target: the
  permits, the tracker and the routing it acts on are the system's own
  (\<open>System\<close>).
\<close>

datatype relocation_phase =
    Relocation_blocked
  | Relocation_drained
  | Relocation_handoff_started

record relocation_state =
  rel_phase :: relocation_phase
  rel_target :: allocation_id

definition relocation_initial :: "allocation_id \<Rightarrow> relocation_state" where
  "relocation_initial target = \<lparr>rel_phase = Relocation_blocked, rel_target = target\<rparr>"

lemma relocation_initial_fields [simp]:
  "rel_phase (relocation_initial target) = Relocation_blocked"
  "rel_target (relocation_initial target) = target"
  by (simp_all add: relocation_initial_def)

end
