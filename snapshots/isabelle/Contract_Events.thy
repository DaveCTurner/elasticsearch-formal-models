theory Contract_Events
  imports Rely_Guarantee
begin

section \<open>Events at the interface of a subsystem\<close>

text \<open>
  A contract is an abstract machine over the events of its interface. The implementation model of a
  subsystem is shown to refine it, in the usual way for safety: every visible event the
  implementation emits is an event the contract allows in the corresponding contract state, and
  internal steps leave the contract state alone (they stutter).

  The local step is labelled: it either emits no event (@{text None}, an internal step) or one
  event (@{text "Some event"}). The unlabelled local step of @{text rely_guarantee} is the
  existential closure, so the guarantee machinery applies unchanged.

  The contract machine is given by an initial predicate and an event relation
  @{text "contract_step contract_state event contract_state'"}. The refinement relation
  @{text abstraction} relates the local and the shared state of the implementation to a contract
  state. Because the shared state can be changed by the environment, the refinement relation must
  also be preserved by every environment step that satisfies the rely.

  Deliberately left out: refinement of the complete trace in the other direction (the contract
  allowing an event the implementation never emits), which is liveness; fairness; and prophecy
  (the refinement relation is a forward simulation, which is all that a happy-path subsystem
  needs).
\<close>

locale labelled_rely_guarantee =
  fixes initial :: "'local \<Rightarrow> 'shared \<Rightarrow> bool"
    and labelled_step :: "'local \<Rightarrow> 'shared \<Rightarrow> 'event option \<Rightarrow> 'local \<Rightarrow> 'shared \<Rightarrow> bool"
    and rely :: "'local \<Rightarrow> 'shared \<Rightarrow> 'shared \<Rightarrow> bool"
begin

definition local_step :: "'local \<Rightarrow> 'shared \<Rightarrow> 'local \<Rightarrow> 'shared \<Rightarrow> bool"
  where "local_step local shared local' shared' \<longleftrightarrow>
    (\<exists>event. labelled_step local shared event local' shared')"

sublocale rely_guarantee initial local_step rely .

end

text \<open>
  The refinement of a contract. @{text guarantee_holds} of the underlying locale gives the guarantee
  in every reachable state, and the refinement obligations may use it.

  The four obligations are separate: @{text refines_initial}, @{text refines_internal},
  @{text refines_visible} (the one that cites the contract) and @{text refines_environment}.
  @{text refinement_holds} concludes that every reachable implementation state is related to a
  reachable contract state.
\<close>

locale contract_refinement = labelled_rely_guarantee initial labelled_step rely
  for initial :: "'local \<Rightarrow> 'shared \<Rightarrow> bool"
    and labelled_step :: "'local \<Rightarrow> 'shared \<Rightarrow> 'event option \<Rightarrow> 'local \<Rightarrow> 'shared \<Rightarrow> bool"
    and rely :: "'local \<Rightarrow> 'shared \<Rightarrow> 'shared \<Rightarrow> bool" +
  fixes contract_initial :: "'contract_state \<Rightarrow> bool"
    and contract_step :: "'contract_state \<Rightarrow> 'event \<Rightarrow> 'contract_state \<Rightarrow> bool"
    and abstraction :: "'local \<Rightarrow> 'shared \<Rightarrow> 'contract_state \<Rightarrow> bool"
begin

sublocale contract: transition_system contract_initial
  "\<lambda>contract_state contract_state'. \<exists>event. contract_step contract_state event contract_state'" .

definition refines_initial :: bool
  where "refines_initial \<longleftrightarrow>
    (\<forall>local shared. initial local shared \<longrightarrow>
      (\<exists>contract_state. contract_initial contract_state \<and> abstraction local shared contract_state))"

definition refines_internal :: "('local \<Rightarrow> 'shared \<Rightarrow> bool) \<Rightarrow> bool"
  where "refines_internal guarantee \<longleftrightarrow>
    (\<forall>local shared local' shared' contract_state.
      reachable_state local shared \<longrightarrow> guarantee local shared \<longrightarrow>
      abstraction local shared contract_state \<longrightarrow>
      labelled_step local shared None local' shared' \<longrightarrow>
      abstraction local' shared' contract_state)"

definition refines_visible :: "('local \<Rightarrow> 'shared \<Rightarrow> bool) \<Rightarrow> bool"
  where "refines_visible guarantee \<longleftrightarrow>
    (\<forall>local shared local' shared' contract_state event.
      reachable_state local shared \<longrightarrow> guarantee local shared \<longrightarrow>
      abstraction local shared contract_state \<longrightarrow>
      labelled_step local shared (Some event) local' shared' \<longrightarrow>
      (\<exists>contract_state'. contract_step contract_state event contract_state'
                         \<and> abstraction local' shared' contract_state'))"

definition refines_environment :: "('local \<Rightarrow> 'shared \<Rightarrow> bool) \<Rightarrow> bool"
  where "refines_environment guarantee \<longleftrightarrow>
    (\<forall>local shared shared' contract_state.
      reachable_state local shared \<longrightarrow> guarantee local shared \<longrightarrow>
      abstraction local shared contract_state \<longrightarrow> rely local shared shared' \<longrightarrow>
      abstraction local shared' contract_state)"

theorem refinement_holds:
  assumes "refines_initial" and "refines_internal guarantee" and "refines_visible guarantee"
    and "refines_environment guarantee"
    and "\<And>local shared. reachable_state local shared \<Longrightarrow> guarantee local shared"
  shows "reachable_state local shared \<Longrightarrow>
    \<exists>contract_state. contract.reachable contract_state \<and> abstraction local shared contract_state"
proof (induction "(local, shared)" arbitrary: local shared rule: system.reachable.induct)
  case reachable_initial
  with assms(1) obtain contract_state where
    "contract_initial contract_state" "abstraction local shared contract_state"
    by (auto simp: refines_initial_def)
  then show ?case by (auto intro: contract.reachable_initial)
next
  case (reachable_step previous)
  obtain local_before shared_before where previous_def: "previous = (local_before, shared_before)"
    by (cases previous)
  with reachable_step obtain contract_state where
    reachable: "reachable_state local_before shared_before"
    and contract_reachable: "contract.reachable contract_state"
    and related: "abstraction local_before shared_before contract_state"
    and step: "composite_step (local_before, shared_before) (local, shared)"
    by auto
  from reachable assms(5) have holds: "guarantee local_before shared_before" by blast
  from step show ?case
  proof (cases rule: composite_step_cases)
    case 1
    then obtain event where labelled: "labelled_step local_before shared_before event local shared"
      by (auto simp: local_step_def)
    show ?thesis
    proof (cases event)
      case None
      with assms(2) reachable holds related labelled
      have "abstraction local shared contract_state"
        by (auto simp: refines_internal_def)
      with contract_reachable show ?thesis by blast
    next
      case (Some visible_event)
      with labelled have "labelled_step local_before shared_before (Some visible_event) local shared"
        by simp
      with assms(3) reachable holds related obtain contract_state' where
        "contract_step contract_state visible_event contract_state'"
        "abstraction local shared contract_state'"
        unfolding refines_visible_def by blast
      then have "contract.reachable contract_state'"
        using contract_reachable by (blast intro: contract.reachable_step)
      with \<open>abstraction local shared contract_state'\<close>
      show ?thesis by blast
    qed
  next
    case 2
    with assms(4) reachable holds related have "abstraction local shared contract_state"
      by (auto simp: refines_environment_def)
    with contract_reachable show ?thesis by blast
  qed
qed

end

section \<open>Events that belong to two subsystems\<close>

text \<open>
  Some events belong to two subsystems (@{text report_shard_generation} belongs to the shard
  snapshotter and to the snapshots-in-progress machine). Each subsystem states its own side of the
  event as a step of its own labelled local step that emits it: the first side relates its local
  state and the shared state, and the second side relates its own local state and the same shared
  state. The shared effect is the same for both sides, which is what @{text joint_event_step}
  says. It is a step of both local systems at once, and every other local state is untouched.

  How to use it: each subsystem's own proofs (guarantee, refinement) use only its side, as a
  labelled step with that event. Only the system layer, which composes the two contracts, uses the
  joint step, and it needs the two projection lemmas to show that a joint step is a step of each
  side.

  Deliberately left out: a composite of more than two sides, and the interleaving of the two
  local systems' other steps, which the system layer builds when it needs them.
\<close>

definition joint_event_step ::
  "('local_1 \<Rightarrow> 'shared \<Rightarrow> 'local_1 \<Rightarrow> 'shared \<Rightarrow> bool) \<Rightarrow>
   ('local_2 \<Rightarrow> 'shared \<Rightarrow> 'local_2 \<Rightarrow> 'shared \<Rightarrow> bool) \<Rightarrow>
   'local_1 \<times> 'local_2 \<Rightarrow> 'shared \<Rightarrow> 'local_1 \<times> 'local_2 \<Rightarrow> 'shared \<Rightarrow> bool"
  where "joint_event_step first_side second_side locals shared locals' shared' \<longleftrightarrow>
    first_side (fst locals) shared (fst locals') shared'
    \<and> second_side (snd locals) shared (snd locals') shared'"

lemma joint_event_step_first_side:
  "joint_event_step first_side second_side locals shared locals' shared' \<Longrightarrow>
    first_side (fst locals) shared (fst locals') shared'"
  by (simp add: joint_event_step_def)

lemma joint_event_step_second_side:
  "joint_event_step first_side second_side locals shared locals' shared' \<Longrightarrow>
    second_side (snd locals) shared (snd locals') shared'"
  by (simp add: joint_event_step_def)

lemma joint_event_step_intro:
  "first_side local_1 shared local_1' shared' \<Longrightarrow> second_side local_2 shared local_2' shared' \<Longrightarrow>
    joint_event_step first_side second_side (local_1, local_2) shared (local_1', local_2') shared'"
  by (simp add: joint_event_step_def)

end
