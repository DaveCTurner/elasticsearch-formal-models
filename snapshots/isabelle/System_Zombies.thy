theory System_Zombies
  imports System_Headline
begin

section \<open>Zombie masters: a deposed master's operations\<close>

text \<open>
  A master is deposed when another node becomes master. The Java does not stop its operations
  (@{text "SnapshotsService.applyClusterState"} fails the listeners of the finalizations and the
  deletions with a @{text NotMasterException} and nothing else): a finalize, a delete or a removal
  tail that has already started goes on writing the repository, and a write in flight stays in
  flight until it ends on its own. What the deposed master can no longer do is change the cluster
  state: every cluster-state task it submits fails with @{text NotMasterException} or
  @{text FailedToCommitClusterStateException} and has no effect (CS-G2). A finalize that fails this
  way does not remove its entry: the next master ends that snapshot again
  (@{text handleFinalizationFailure}). That restart is the takeover of a snapshot of an older session, which the model does not describe.

  This theory models the master's tenure and the deposed master (the \<^emph>\<open>zombie\<close>) as a world: the system
  and the tenure of the master that started the operations in flight.

  \<^item> @{text Master_in_office}: every step of @{const system_step} is allowed.
  \<^item> @{text Master_deposed}: a step of the system is allowed only if it is a step of the old master's
    operations that touches no cluster state: no step of the cluster state (@{text Sip_component} does
    not take part) and none that writes the repository metadata register or the shard snapshot statuses
    (@{text cluster_state_frozen}). The component steps that write the blob store alone (the data
    nodes' shard snapshots, the finalizer's, the delete's and the removal tails' blob writes, the root
    generation blob create) remain allowed: they are the zombie's late writes. The steps that need a
    cluster-state task (a commit, a claim, a publish, a status report) are not allowed: the task fails
    and has no effect.
  \<^item> The new master takes office when the old master has no operation in flight
    (@{text takeover_at_rest}, assumption A16): the write slot is free or between two writes, the
    finalize, the delete and the root write are at rest, and no clone of the master is running. The
    cluster state may hold entries, deletions and a cleanup. A master that has just taken office
    holds no local state beyond what the cluster state and the repository give it (the Java new
    master starts with an empty set of repositories running a write task, and re-runs the ready
    entries by the same rules as a fresh operation, @{text runNextRepositoryDataWriteTask}), and at
    a rest point so does the old master, so the takeover leaves the system as it is: the entries
    are continued by the ordinary rules of the system. The old master's removal tails and the
    data nodes' shard snapshots carry on. What the model does not describe is a new master that
    takes office while the old master's finalize, delete, root write or clone is in flight (that
    operation would continue beside the new master's own, as a zombie): such an execution is
    outside the model, which restricts the executions and so loses no safety property.
\<close>

datatype master_tenure = Master_in_office | Master_deposed

record zombie_world =
  world_system :: system
  world_tenure :: master_tenure

text \<open>
  The positions of the shard snapshotter that belong to the master: the clone of a shard is run by
  the master itself (@{text runReadyShardClone}), unlike the shard snapshot, which a data node runs.
\<close>

definition master_clone_position :: "shard_snapshot \<Rightarrow> bool"
  where "master_clone_position position \<longleftrightarrow>
    (case position of
       Clone_write_snapshot _ _ _ _ _ \<Rightarrow> True
     | Clone_write_generation _ _ _ _ _ \<Rightarrow> True
     | _ \<Rightarrow> False)"

text \<open>
  The guard of A16: nothing that a master of an older session is running is in flight. The write
  slot is not held by a finalization or a delete (@{const write_task}), the finalize, the delete and
  the root protocol are at rest, and no shard record is a clone of the master, or a report of a
  shard of a cloning entry (the clone reports from the master's own record). The entries, the
  deletions and the cleanup entry of the cluster state are not constrained.
\<close>

definition takeover_at_rest :: "system \<Rightarrow> bool"
  where "takeover_at_rest sys \<longleftrightarrow>
    write_task (system_sip sys) \<in> {Write_idle, Write_choosing}
    \<and> system_finalize sys = None
    \<and> system_delete sys = None
    \<and> root_operation (system_root sys) = None
    \<and> (\<forall>key position. system_shard sys key = Some position
         \<longrightarrow> \<not> master_clone_position position
           \<and> (\<forall>entry \<in> set (entries (system_sip sys)).
                 snapshot entry = fst (shard_position_target position) \<longrightarrow> clone_source entry = None))"

text \<open>
  CS-G2: a step that submits no cluster-state task that applies leaves the cluster state as it was.
  The cluster state of the model is the entries, the deletions and the write slot of
  @{const system_sip}, the repository metadata register and the published shard snapshot statuses.
\<close>

definition cluster_state_frozen :: "system \<Rightarrow> system \<Rightarrow> bool"
  where "cluster_state_frozen sys sys' \<longleftrightarrow>
    system_sip sys' = system_sip sys
    \<and> system_metadata (system_common sys') = system_metadata (system_common sys)
    \<and> system_snapshot_statuses (system_common sys') = system_snapshot_statuses (system_common sys)"

inductive zombie_step :: "zombie_world \<Rightarrow> zombie_world \<Rightarrow> bool"
  where
    master_deposed:
      "\<lbrakk> world_tenure world = Master_in_office;
         world' = world\<lparr>world_tenure := Master_deposed\<rparr> \<rbrakk> \<Longrightarrow>
       zombie_step world world'"
  | master_takes_office:
      "\<lbrakk> world_tenure world = Master_deposed;
         takeover_at_rest (world_system world);
         world' = world\<lparr>world_tenure := Master_in_office\<rparr> \<rbrakk> \<Longrightarrow>
       zombie_step world world'"
  | master_step:
      "\<lbrakk> world_tenure world = Master_in_office;
         system_step participants (world_system world) sys';
         world' = world\<lparr>world_system := sys'\<rparr> \<rbrakk> \<Longrightarrow>
       zombie_step world world'"
  | zombie_write:
      "\<lbrakk> world_tenure world = Master_deposed;
         system_step participants (world_system world) sys';
         Sip_component \<notin> participants;
         cluster_state_frozen (world_system world) sys';
         world' = world\<lparr>world_system := sys'\<rparr> \<rbrakk> \<Longrightarrow>
       zombie_step world world'"

definition zombie_initial :: "zombie_world \<Rightarrow> bool"
  where "zombie_initial world \<longleftrightarrow>
    system_initial (world_system world) \<and> world_tenure world = Master_in_office"

interpretation zombie: transition_system zombie_initial zombie_step .

lemma zombie_step_system:
  assumes "zombie_step world world'"
  shows "world_system world' = world_system world
         \<or> system_any_step (world_system world) (world_system world')"
  using assms unfolding system_any_step_def
  by (cases rule: zombie_step.cases) auto

text \<open>
  The projection of a reachable world is a reachable system state: the zombie adds no behaviour that
  the system did not already have. The tenure only forbids steps, and the two steps of the tenure
  leave the system alone. Every theorem about the reachable states of the system is therefore a
  theorem about the executions with zombies.
\<close>

theorem zombie_reachable_projects:
  assumes "zombie.reachable world"
  shows "system_reachable (world_system world)"
  using assms
proof (induction rule: zombie.reachable.induct)
  case (reachable_initial world)
  then have "system_initial (world_system world)"
    unfolding zombie_initial_def by simp
  then show ?case by (rule system.reachable_initial)
next
  case (reachable_step world world')
  from zombie_step_system[OF reachable_step.hyps(2)]
  show ?case
  proof
    assume "world_system world' = world_system world"
    with reachable_step.IH show ?thesis by simp
  next
    assume "system_any_step (world_system world) (world_system world')"
    from system.reachable_step[OF reachable_step.IH this]
    show ?thesis .
  qed
qed

lemma zombie_step_deposed:
  assumes "zombie_step world world'" and "world_tenure world = Master_deposed"
    and "world_system world' \<noteq> world_system world"
  shows "\<exists>participants. system_step participants (world_system world) (world_system world')
                        \<and> Sip_component \<notin> participants
                        \<and> cluster_state_frozen (world_system world) (world_system world')"
  using assms by (cases rule: zombie_step.cases) auto

text \<open>
  CS-G2 for the zombie: a step of the system taken while the master is deposed changes no entry, no
  deletion, no write slot, no safe or pending generation and no published status. The zombie therefore
  cannot claim a generation, publish a root, finish a finalize or remove a deletion: its late writes
  are blob-store steps only, and the new master's tasks (the claim of a generation above the pending
  one among them) act on a cluster state that no zombie has changed since the deposition.
\<close>

theorem deposed_step_cluster_state_frozen:
  assumes "zombie_step world world'" and "world_tenure world = Master_deposed"
  shows "system_sip (world_system world') = system_sip (world_system world)
         \<and> system_metadata (system_common (world_system world')) =
             system_metadata (system_common (world_system world))
         \<and> system_snapshot_statuses (system_common (world_system world')) =
             system_snapshot_statuses (system_common (world_system world))"
proof (cases "world_system world' = world_system world")
  case True
  then show ?thesis by simp
next
  case False
  from zombie_step_deposed[OF assms False] show ?thesis
    unfolding cluster_state_frozen_def by blast
qed

subsection \<open>The headline theorems for executions with zombies\<close>

theorem zombie_repository_never_corrupted:
  assumes "zombie.reachable world"
  shows "intact (system_store (system_common (world_system world)))
           (safe_generation (system_sip (world_system world)))"
  using System_Headline.repository_never_corrupted[OF zombie_reachable_projects[OF assms]] .

theorem zombie_created_snapshot_restorable:
  assumes "zombie.reachable world" and "finalized (world_system world) snapshot_id"
  shows "restorable
             (system_store (system_common (world_system world)))
             (safe_generation (system_sip (world_system world)))
             snapshot_id"
  using System_Headline.created_snapshot_restorable[OF zombie_reachable_projects[OF assms(1)]
      assms(2)] .

theorem zombie_delete_is_all_or_nothing:
  assumes "zombie.reachable world" and "delete_started (world_system world) snapshot_id"
  shows "\<not> finalized (world_system world) snapshot_id
         \<or> restorable
               (system_store (system_common (world_system world)))
               (safe_generation (system_sip (world_system world)))
               snapshot_id"
  using System_Headline.delete_is_all_or_nothing[OF zombie_reachable_projects[OF assms(1)]
      assms(2)] .

theorem zombie_index_blobs_write_once:
  assumes "zombie.reachable world"
  shows "\<not> root_index_blob_written_twice (system_root (world_system world))"
    and "\<not> overwrote_blob (system_common (world_system world))"
  using System_Headline.index_blobs_write_once[OF zombie_reachable_projects[OF assms]] by blast+

theorem zombie_scheduling_exclusion:
  assumes "zombie.reachable world"
  shows "at_most_one_active_shard_snapshot (world_system world)"
    and "no_delete_overlap (world_system world)"
    and "cleanup_exclusive (world_system world)"
    and "at_most_one_root_writer (world_system world)"
  using System_Headline.scheduling_exclusion[OF zombie_reachable_projects[OF assms]] by blast+

text \<open>
  The generation never decreases in a step of a world: either the system does not move, or it takes a
  step of @{const system_step}. A deposed step does not move it at all.
\<close>

theorem zombie_generation_monotonic:
  assumes "zombie.reachable world" and "zombie_step world world'"
  shows "safe_generation (system_sip (world_system world))
           \<le> safe_generation (system_sip (world_system world'))"
  using zombie_step_system[OF assms(2)]
proof
  assume "world_system world' = world_system world"
  then show ?thesis by simp
next
  assume "system_any_step (world_system world) (world_system world')"
  then obtain participants where
    "system_step participants (world_system world) (world_system world')"
    unfolding system_any_step_def by blast
  from System_Headline.generation_monotonic[OF zombie_reachable_projects[OF assms(1)] this]
  show ?thesis .
qed

theorem zombie_no_lost_updates:
  assumes "zombie.reachable world" and "zombie_step world world'"
    and "world_system world' \<noteq> world_system world"
    and "finalized (world_system world) snapshot_id"
    and "\<not> delete_started (world_system world) snapshot_id"
    and "system_store (system_common (world_system world)) (Index_generation_blob root_generation) = None"
    and "system_store (system_common (world_system world')) (Index_generation_blob root_generation)
           = Some (Repository_data_blob written)"
  shows "snapshot_id \<in> snapshots written
         \<or> ((root_generation, written) \<in> root_inflight (system_root (world_system world))
            \<and> root_generation \<le> generation (system_metadata (system_common (world_system world))))"
proof -
  from zombie_step_system[OF assms(2)] assms(3) obtain participants where
    "system_step participants (world_system world) (world_system world')"
    unfolding system_any_step_def by blast
  from System_Headline.no_lost_updates[OF zombie_reachable_projects[OF assms(1)] this assms(4-7)]
  show ?thesis .
qed

subsection \<open>The interleavings of a zombie with the new master\<close>

text \<open>
  (b) A removal tail that outlives its master: the tail's list was fixed in the old session, but a
  step of it, in any tenure, removes a blob only if it is outside the protected set of the state
  it runs in, which includes the footprints of every operation the new master has started.
\<close>

lemma zombie_step_participants:
  assumes "zombie_step world world'" and "world_system world' \<noteq> world_system world"
  shows "\<exists>participants. system_step participants (world_system world) (world_system world')"
  using zombie_step_system[OF assms(1)] assms(2) unfolding system_any_step_def by blast

theorem zombie_removal_removes_only_unprotected:
  assumes "zombie.reachable world" and "zombie_step world world'"
    and "system_store (system_common (world_system world)) blob_name \<noteq> None"
    and "system_store (system_common (world_system world')) blob_name = None"
  shows "\<exists>participants. system_step participants (world_system world) (world_system world')
                        \<and> Removal_component \<in> participants
                        \<and> blob_name \<notin> system_protected (removal_shared_of (world_system world))"
proof -
  have changed: "world_system world' \<noteq> world_system world" using assms(3,4) by auto
  from zombie_step_participants[OF assms(2) changed]
  obtain participants where
    step: "system_step participants (world_system world) (world_system world')" by blast
  from System_Delete_Safety.removal_removes_only_unprotected[OF zombie_reachable_projects[OF assms(1)]
      step assms(3,4)]
  show ?thesis using step by blast
qed

text \<open>
  (c) A late write never replaces a blob (the overwrite of a derived name, A9, is the one exception
  and is atomic): in a step of a world, a stored blob keeps its content or is removed.
\<close>

theorem zombie_blobs_immutable:
  assumes "zombie.reachable world" and "zombie_step world world'"
    and "system_store (system_common (world_system world)) blob_name = Some content"
  shows "system_store (system_common (world_system world')) blob_name = Some content
         \<or> system_store (system_common (world_system world')) blob_name = None"
proof (cases "world_system world' = world_system world")
  case True
  with assms(3) show ?thesis by simp
next
  case False
  from zombie_step_participants[OF assms(2) False]
  obtain participants where
    "system_step participants (world_system world) (world_system world')" by blast
  from System_Create_Safety.blobs_immutable[OF zombie_reachable_projects[OF assms(1)] this assms(3)]
  show ?thesis .
qed

end
