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
  (@{text handleFinalizationFailure}). That restart is the takeover of a snapshot of an older session.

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
  \<^item> A full-cluster restart (@{const system_restart}) ends the tenure too: every node is down, the old master's
    operations are gone with their processes, and the cluster comes back with a master in office.
  \<^item> The new master takes office at any time while the old master is deposed (@{const system_takeover}, guarded by
    assumption A21, @{const takeover_allowed}). It starts with an empty write slot and no operation of its own
    in flight, and re-runs the ready entries by the same rules as a fresh operation
    (@{text runNextRepositoryDataWriteTask}). The old master's finalize, delete and root write may be in
    flight: the finalize and the delete are dropped (the blobs they may have written stay in the repository
    and the system records them as orphans), and the root write is dropped from the root's operation but may
    still land, as a late write in the root's set of writes in flight. The entries, the deletions, the cleanup,
    the metadata register and the shard snapshot statuses stay as the cluster state holds them. The old
    master's removal tails and the data nodes' shard snapshots carry on.
\<close>

datatype master_tenure = Master_in_office | Master_deposed

record zombie_world =
  world_system :: system
  world_tenure :: master_tenure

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
         system_takeover (world_system world) sys';
         takeover_allowed (world_system world);
         world' = world\<lparr>world_system := sys', world_tenure := Master_in_office\<rparr> \<rbrakk> \<Longrightarrow>
       zombie_step world world'"
  | master_step:
      "\<lbrakk> world_tenure world = Master_in_office;
         system_step participants (world_system world) sys';
         world' = world\<lparr>world_system := sys'\<rparr> \<rbrakk> \<Longrightarrow>
       zombie_step world world'"
  | master_restarts:
      "\<lbrakk> world_tenure world = Master_deposed;
         restarted (world_system world) sys';
         world' = world\<lparr>world_system := sys', world_tenure := Master_in_office\<rparr> \<rbrakk> \<Longrightarrow>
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

lemma zombie_takeover_step:
  "system_takeover sys sys' \<Longrightarrow> takeover_allowed sys \<Longrightarrow> \<exists>participants. system_step
                                                                        participants
                                                                        sys
                                                                        sys'"
  by (blast intro: system_step.master_takeover)

lemma zombie_restart_step:
  "restarted sys sys' \<Longrightarrow> \<exists>participants. system_step participants sys sys'"
  unfolding restarted_def by (blast intro: system_step.full_cluster_restart)

lemma zombie_step_system:
  assumes "zombie_step world world'"
  shows "world_system world' = world_system world
         \<or> system_any_step (world_system world) (world_system world')"
  using assms unfolding system_any_step_def
  by (cases rule: zombie_step.cases)
     (auto intro: zombie_takeover_step zombie_restart_step)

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
    and "world_tenure world' = Master_deposed"
    and "world_system world' \<noteq> world_system world"
  shows "\<exists>participants. system_step participants (world_system world) (world_system world')
                        \<and> Sip_component \<notin> participants
                        \<and> cluster_state_frozen (world_system world) (world_system world')"
  using assms by (cases rule: zombie_step.cases) auto

text \<open>
  CS-G2 for the zombie: a step of the system taken while the master is deposed (and stays deposed: the
  takeover is the step that ends it) changes no entry, no
  deletion, no write slot, no safe or pending generation and no published status. The zombie therefore
  cannot claim a generation, publish a root, finish a finalize or remove a deletion: its late writes
  are blob-store steps only, and the new master's tasks (the claim of a generation above the pending
  one among them) act on a cluster state that no zombie has changed since the deposition.
\<close>

theorem deposed_step_cluster_state_frozen:
  assumes "zombie_step world world'" and "world_tenure world = Master_deposed"
    and "world_tenure world' = Master_deposed"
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
  from zombie_step_deposed[OF assms(1,2,3) False] show ?thesis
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
  (c) A late write never replaces a blob (the rewrite of a derived name, A22, is the one exception
  and writes the same content): in a step of a world, a stored blob keeps its content or is removed.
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

subsection \<open>The full-cluster restart\<close>

text \<open>
  Every node goes down and the cluster comes back with its persistent state only (the repository
  metadata register). The step @{const system_restart} drops the four queues, the published statuses,
  the restores and the master's finalize, delete and root write, and keeps the register and the store.
  It is a step of the system, so every theorem about the reachable states holds across it. These
  theorems say what it does to the repository: nothing is written or removed, the safe and the
  pending generation are kept, and so no published snapshot becomes unrestorable and no generation
  is lost. The blobs that the dropped operations wrote stay in the repository as orphans (a delete
  whose root was committed but whose cleanup was pending leaks, as the Java does); the root write
  that was in flight may still land, and the next write resolves it (RP-G7).
\<close>

theorem restart_reachable:
  assumes "system_reachable sys" and "restarted sys sys'"
  shows "system_reachable sys'"
proof -
  from zombie_restart_step[OF assms(2)] obtain participants where
    "system_step participants sys sys'" by blast
  then have "system_any_step sys sys'" unfolding system_any_step_def by blast
  from system.reachable_step[OF assms(1) this] show ?thesis .
qed

theorem restart_keeps_repository:
  assumes "restarted sys sys'"
  shows "system_store (system_common sys') = system_store (system_common sys)"
    and "system_metadata (system_common sys') = system_metadata (system_common sys)"
    and "safe_generation (system_sip sys') = safe_generation (system_sip sys)"
  using assms by (simp_all add: restarted_def)

theorem restart_drops_queues:
  assumes "restarted sys sys'"
  shows "entries (system_sip sys') = []" and "deletions (system_sip sys') = []"
    and "cleanup (system_sip sys') = None" and "restores (system_sip sys') = []"
    and "\<forall>key. restore_runs (system_restore sys') key = None"
    and "system_finalize sys' = None" and "system_delete sys' = None"
    and "root_operation (system_root sys') = None"
    and "system_snapshot_statuses (system_common sys') = {}"
  using assms by (simp_all add: restarted_def)

theorem restart_repository_never_corrupted:
  assumes "system_reachable sys" and "restarted sys sys'"
  shows "intact (system_store (system_common sys')) (safe_generation (system_sip sys'))"
  using System_Headline.repository_never_corrupted[OF restart_reachable[OF assms]] .

theorem restart_no_published_snapshot_lost:
  assumes "restarted sys sys'"
    and "restorable
             (system_store (system_common sys))
             (safe_generation (system_sip sys))
             snapshot_id"
  shows "restorable
             (system_store (system_common sys'))
             (safe_generation (system_sip sys'))
             snapshot_id"
  using assms(2) restarted_effects(1,2)[OF assms(1)] by simp

theorem restart_no_generation_lost:
  assumes "restarted sys sys'"
  shows "safe_generation (system_sip sys') = safe_generation (system_sip sys)"
    and "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
    and "pending_generation (system_metadata (system_common sys'))
           = pending_generation (system_metadata (system_common sys))"
  using assms by (simp_all add: restarted_def)

text \<open>
  The restart never removes a blob: a blob present before is present after, with the same content.
  Nothing a restore or a delete protects is removed by it, so the protection that safety needs (the
  protected set of the removal tails) is not relied on across it.
\<close>

theorem restart_removes_nothing:
  assumes "restarted sys sys'"
    and "system_store (system_common sys) blob_name = Some content"
  shows "system_store (system_common sys') blob_name = Some content"
  using assms(2) restarted_effects(2)[OF assms(1)] by simp

end
