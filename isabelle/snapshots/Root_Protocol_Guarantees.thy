theory Root_Protocol_Guarantees
  imports Root_Protocol_Steps
begin

section \<open>The root protocol's guarantees\<close>

text \<open>
  The three obligations of the framework, the guarantee in every reachable state, and the named
  guarantees RP-G1 to RP-G6 and RP-G8 of the contract as consequences of it. RP-G7 (resolution of
  an indeterminate root generation, JAVA-6) and every failure outcome are not modelled.
\<close>

subsection \<open>The three obligations and the guarantee in every reachable state\<close>

lemma root_guarantee_initial: "root_protocol.guarantee_initial root_guarantee"
  unfolding root_protocol.guarantee_initial_def
  by (auto simp: root_initial_def root_guarantee_def generations_ordered_def
      roots_not_above_pending_def roots_are_written_data_def root_safe_generation_intact_def
      initial_repository_metadata_def intact_empty_repo_gen)

lemma root_guarantee_local_step: "root_protocol.guarantee_local_step root_guarantee"
  unfolding root_protocol.guarantee_local_step_def root_protocol.local_step_def
  using root_step_guarantee by blast

lemma root_guarantee_environment_step: "root_protocol.guarantee_environment_step root_guarantee"
  unfolding root_protocol.guarantee_environment_step_def
  using root_guarantee_after_rely by blast

text \<open>The guarantee holds in every reachable composite state of the root protocol.\<close>

theorem root_guarantee_holds:
  "root_protocol.reachable_state local shared \<Longrightarrow> root_guarantee local shared"
  using root_protocol.guarantee_holds[OF root_guarantee_initial root_guarantee_local_step
      root_guarantee_environment_step] .

subsection \<open>The register moves only through the rules\<close>

lemma metadata_after_start:
  "root_start_write_index_gen repository_data expected local shared local' shared'
    \<Longrightarrow> root_metadata shared' = root_metadata shared"
  by (simp add: root_start_write_index_gen_def)

lemma metadata_after_ensure:
  "root_ensure_safe_generation_exists local shared local' shared'
    \<Longrightarrow> root_metadata shared' = root_metadata shared"
  by (auto simp: root_ensure_safe_generation_exists_def split: if_splits)

lemma metadata_after_write:
  "root_write_index_blob local shared local' shared' \<Longrightarrow> root_metadata shared' = root_metadata shared"
  by (auto simp: root_write_index_blob_def)

text \<open>
  A step of the root protocol never lowers the safe generation or the pending generation. The
  corruption detector's step would lower the safe generation: the guarantee shows that no reachable
  state is at its position.
\<close>

lemma root_step_generations:
  assumes "root_guarantee local shared" and "root_protocol_step local shared event local' shared'"
  shows "generation (root_metadata shared) \<le> generation (root_metadata shared')
         \<and> pending_generation (root_metadata shared) \<le> pending_generation (root_metadata shared')"
  using assms(2) unfolding root_protocol_step_def
proof (elim disjE conjE exE)
  assume "event = None" and "root_set_pending_generation local shared local' shared'"
  then show ?thesis
    by (auto simp: root_set_pending_generation_def set_pending_generation_task_def)
next
  assume "event = None" and "root_ensure_safe_generation_exists local shared local' shared'"
  then show ?thesis using metadata_after_ensure by simp
next
  assume "event = None" and "root_mark_repo_corrupted local shared local' shared'"
  then obtain expected where "root_operation local = Some (Mark_root_corrupted expected)"
    by (auto simp: root_mark_repo_corrupted_def)
  from root_guarantee_operation[OF assms(1) this] show ?thesis by simp
next
  assume "event = None" and "root_write_index_blob local shared local' shared'"
  then show ?thesis using metadata_after_write by simp
next
  fix repository_data expected
  assume "root_start_write_index_gen repository_data expected local shared local' shared'"
  then show ?thesis using metadata_after_start by simp
next
  fix new
  assume "root_set_safe_generation new local shared local' shared'"
  then obtain repository_data expected metadata' where
    operation: "root_operation local = Some (Commit_root repository_data expected new)"
    and task: "(True, metadata') = set_safe_generation_task expected new (root_metadata shared)"
    and shared': "shared' = shared\<lparr>root_metadata := metadata'\<rparr>"
    by (auto simp: root_set_safe_generation_def)
  from root_guarantee_operation[OF assms(1) operation, unfolded root_write_ok.simps]
  have "expected = generation (root_metadata shared)" "new = pending_generation (root_metadata shared)"
    "expected < new"
    by blast+
  with task shared' show ?thesis
    by (auto simp: set_safe_generation_task_def split: if_splits)
qed

subsection \<open>RP-G1 to RP-G6 and RP-G8\<close>

text \<open>
  RP-G1 (unique claims). A claim takes @{text "pending + 1"}, which is above every generation any
  write has claimed, so a generation number is claimed by at most one write.
\<close>

lemma rp_g1_unique_claims:
  assumes "root_protocol.reachable_state local shared"
    and "root_set_pending_generation local shared local' shared'"
  obtains new where
    "new = pending_generation (root_metadata shared) + 1"
    "new \<notin> root_claimed_generations local"
    "root_claimed_generations local' = insert new (root_claimed_generations local)"
proof -
  from assms(2) obtain repository_data expected new metadata' where
    task: "(new, metadata') = set_pending_generation_task (root_metadata shared)"
    and local': "local' = local\<lparr>
      root_operation           := Some (Ensure_root_exists repository_data expected new),
      root_claimed_generations := insert new (root_claimed_generations local)
    \<rparr>"
    by (auto simp: root_set_pending_generation_def)
  from task have new: "new = pending_generation (root_metadata shared) + 1"
    by (simp add: set_pending_generation_task_def)
  from root_guarantee_holds[OF assms(1)] have
    "\<forall>root_generation \<in> root_claimed_generations local.
       root_generation \<le> pending_generation (root_metadata shared)"
    by (simp add: root_guarantee_def roots_not_above_pending_def)
  with new have "new \<notin> root_claimed_generations local" by force
  with new local' that show thesis by simp
qed

text \<open>
  RP-G2 (write-once). The write of @{text "index-<new generation>"} finds the blob absent, because
  every existing root blob is below the claimed generation, which is the pending one. It is a
  create-if-absent write, so it creates the blob and changes no other root blob. A write never
  targets a generation at or below the pending generation of an earlier write.
\<close>

lemma rp_g2_write_creates_root:
  assumes "root_protocol.reachable_state local shared"
    and "root_operation local = Some (Write_root_blob repository_data expected new)"
    and "root_write_index_blob local shared local' shared'"
  shows "new = pending_generation (root_metadata shared)
         \<and> (\<forall>root_generation. root_store shared (Index_generation_blob root_generation) \<noteq> None
               \<longrightarrow> root_generation < new)
         \<and> root_store shared (Index_generation_blob new) = None
         \<and> root_store shared' = (root_store shared)(Index_generation_blob new
                                                        \<mapsto> Repository_data_blob repository_data)
         \<and> root_operation local' = Some (Commit_root repository_data expected new)"
proof -
  from root_guarantee_operation[OF root_guarantee_holds[OF assms(1)] assms(2),
      unfolded root_write_ok.simps] have
    new: "new = pending_generation (root_metadata shared)"
    and below: "roots_below (root_store shared) new"
    by blast+
  from below have absent: "root_store shared (Index_generation_blob new) = None"
    by (auto simp: roots_below_def)
  from assms(3) assms(2) obtain response repository_store' where
    blob_write: "(response, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob new)
            (Repository_data_blob repository_data)
            (root_store shared)"
    and local': "local' = local\<lparr>
      root_operation                := (case response of
                                          Write_succeeded \<Rightarrow> Some (Commit_root
                                                                      repository_data
                                                                      expected
                                                                      new)
                                        | _ \<Rightarrow> None),
      root_written_data             := (case response of
                                          Write_succeeded \<Rightarrow> (root_written_data local)(new \<mapsto> repository_data)
                                        | _ \<Rightarrow> root_written_data local),
      root_index_blob_written_twice := (root_index_blob_written_twice local
                                        \<or> response = Already_exists)
    \<rparr>"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    and not_failed: "response \<noteq> Write_failed"
    by (auto simp: root_write_index_blob_def)
  from write_blob_atomic_create_if_absent_absent[OF blob_write absent not_failed]
  have
    "response = Write_succeeded"
    "repository_store' = (root_store shared)(Index_generation_blob new
                                               \<mapsto> Repository_data_blob repository_data)"
    by simp_all
  with local' shared' new below show ?thesis by (auto simp: roots_below_def)
qed

text \<open>
  The component-level version of @{text root_index_blobs_write_once}: no create-if-absent write of an
  existing root blob is ever attempted.
\<close>

theorem root_index_blobs_write_once:
  "root_protocol.reachable_state local shared \<Longrightarrow> \<not> root_index_blob_written_twice local"
  using root_guarantee_holds by (simp add: root_guarantee_def)

text \<open>
  RP-G3 (write-before-reference). When the root blob is written, every blob the data references,
  with the data blobs they name, is present. It follows from the rely RP-R3 and the order of the
  rules: the guarantee carries the fact from the request to the write.
\<close>

lemma rp_g3_write_before_reference:
  assumes "root_protocol.reachable_state local shared"
    and "root_operation local = Some (Write_root_blob repository_data expected new)"
  shows "reachable_blobs (root_store shared) repository_data \<subseteq> present_blobs (root_store shared)"
  using root_guarantee_operation[OF root_guarantee_holds[OF assms(1)] assms(2),
      unfolded root_write_ok.simps]
  by (auto simp: references_present_def)

text \<open>
  RP-G4 (atomic commit). The commit takes effect only if the safe generation is the expected
  generation and the pending generation is the claimed one, and then it sets both in one task. A
  task whose claim was superseded changes nothing.
\<close>

lemma rp_g4_superseded_claim_fails:
  assumes "generation metadata \<noteq> expected \<or> pending_generation metadata \<noteq> new"
  shows "set_safe_generation_task expected new metadata = (False, metadata)"
  using assms by (auto simp: set_safe_generation_task_def)

lemma rp_g4_atomic_commit:
  assumes "root_set_safe_generation new local shared local' shared'"
  obtains repository_data expected where
    "root_operation local = Some (Commit_root repository_data expected new)"
    "generation (root_metadata shared) = expected"
    "pending_generation (root_metadata shared) = new"
    "root_metadata shared' = \<lparr>generation = new, pending_generation = new\<rparr>"
    "root_store shared' = root_store shared"
proof -
  from assms obtain repository_data expected metadata' where
    "root_operation local = Some (Commit_root repository_data expected new)"
    and task: "(True, metadata') = set_safe_generation_task expected new (root_metadata shared)"
    and "shared' = shared\<lparr>root_metadata := metadata'\<rparr>"
    by (auto simp: root_set_safe_generation_def)
  moreover from task have "generation (root_metadata shared) = expected"
    "pending_generation (root_metadata shared) = new" "metadata' = \<lparr>
      generation         = new,
      pending_generation = new
    \<rparr>"
    by (auto simp: set_safe_generation_task_def split: if_splits)
  ultimately show thesis using that by auto
qed

text \<open>
  RP-G5 (safe generation). In every reachable state the safe generation is intact: its root blob is
  present and so is everything it references. It is never the corrupted sentinel, and the pending
  generation is not below it. The corruption detector's position is never reached, so
  @{text markRepoCorrupted} never runs.
\<close>

theorem rp_g5_safe_generation:
  assumes "root_protocol.reachable_state local shared"
  shows "intact (root_store shared) (generation (root_metadata shared))
         \<and> generation (root_metadata shared) \<noteq> corrupted_repo_gen
         \<and> generation (root_metadata shared) \<le> pending_generation (root_metadata shared)"
  using root_guarantee_holds[OF assms]
  by (auto simp: root_guarantee_def generations_ordered_def root_safe_generation_intact_def
      empty_repo_gen_def corrupted_repo_gen_def)

theorem rp_g5_corruption_detector_never_fires:
  assumes "root_protocol.reachable_state local shared"
  shows "root_operation local \<noteq> Some (Mark_root_corrupted expected)"
  using root_guarantee_operation[OF root_guarantee_holds[OF assms]] by fastforce

text \<open>
  The component-level version of @{text root_generation_monotonic}: along every composite step, a local
  step or a step of the environment that satisfies the rely, the safe generation never decreases.
\<close>

theorem root_generation_monotonic:
  assumes "root_protocol.reachable_state local shared"
    and "root_protocol.composite_step (local, shared) (local', shared')"
  shows "generation (root_metadata shared) \<le> generation (root_metadata shared')"
  using assms(2)
proof (cases rule: root_protocol.composite_step_cases)
  case 1
  then show ?thesis
    using root_step_generations[OF root_guarantee_holds[OF assms(1)]]
    by (auto simp: root_protocol.local_step_def)
next
  case 2
  then show ?thesis by (simp add: root_rely_def rely_root_register_unchanged_def)
qed

text \<open>
  RP-G6, restated. The contract says that the published data keeps every snapshot of the data it
  was built on. That holds of a caller that adds a snapshot and not of a delete, which removes
  them. What the component guarantees, and what @{text no_lost_updates} needs, is this. The data
  published at the commit is exactly the caller's data (the rules carry the data from the request to
  the commit, see below). At the moment of the commit the safe generation is the expected
  generation, whose data was recorded when it was written, so the base the caller built on is not
  stale. After the commit the new generation is the safe one and its root blob holds the data.
\<close>

lemma rp_g6_commit_built_on_safe:
  assumes "root_protocol.reachable_state local shared"
    and "root_set_safe_generation new local shared local' shared'"
  obtains repository_data expected base where
    "root_operation local = Some (Commit_root repository_data expected new)"
    "generation (root_metadata shared) = expected"
    "repository_data_at (root_store shared) expected = Some base"
    "expected = empty_repo_gen \<or> root_written_data local expected = Some base"
    "root_store shared (Index_generation_blob new) = Some (Repository_data_blob repository_data)"
    "root_written_data local new = Some repository_data"
    "generation (root_metadata shared') = new"
    "repository_data_at (root_store shared') new = Some repository_data"
proof -
  from rp_g4_atomic_commit[OF assms(2)] obtain repository_data expected where
    operation: "root_operation local = Some (Commit_root repository_data expected new)"
    and safe: "generation (root_metadata shared) = expected"
    and metadata': "root_metadata shared' = \<lparr>generation = new, pending_generation = new\<rparr>"
    and store': "root_store shared' = root_store shared"
    by blast
  note holds = root_guarantee_holds[OF assms(1)]
  from root_guarantee_operation[OF holds operation, unfolded root_write_ok.simps]
  have
    blob: "root_store shared (Index_generation_blob new) = Some (Repository_data_blob repository_data)"
    "expected < new"
    by blast+
  from holds have intact: "intact (root_store shared) expected"
    and written: "roots_are_written_data local shared"
    and ordered: "generations_ordered (root_metadata shared)"
    by (simp_all add: root_guarantee_def root_safe_generation_intact_def safe)
  from intact obtain base where base: "repository_data_at (root_store shared) expected = Some base"
    by (auto simp: intact_def)
  have base_written: "expected = empty_repo_gen \<or> root_written_data local expected = Some base"
  proof (cases "expected = empty_repo_gen")
    case False
    from root_blob_data[OF base False] written obtain repository_data' where
      "Repository_data_blob base = Repository_data_blob repository_data'"
      "root_written_data local expected = Some repository_data'"
      by (auto simp: roots_are_written_data_def)
    then show ?thesis by simp
  qed simp
  from written blob(1) have "root_written_data local new = Some repository_data"
    by (auto simp: roots_are_written_data_def)
  moreover from ordered safe blob(2) have "new \<noteq> empty_repo_gen"
    by (simp add: generations_ordered_def empty_repo_gen_def)
  ultimately show thesis
    using that[OF operation safe base base_written blob(1)] metadata' store' blob(1)
    by (simp add: repository_data_at_def)
qed

text \<open>
  The rules carry the caller's data unchanged from the request to the commit: the start rule puts the
  data of the request event into the write, and each rule up to the commit keeps it (the position of
  the corruption detector is excluded, which no reachable state is at).
\<close>

lemma start_carries_request:
  "root_start_write_index_gen repository_data expected local shared local' shared'
    \<Longrightarrow> root_operation local' = Some (Claim_generation repository_data expected)"
  by (simp add: root_start_write_index_gen_def)

lemma internal_steps_carry_data:
  assumes "root_set_pending_generation local shared local' shared'
           \<or> root_ensure_safe_generation_exists local shared local' shared'
           \<or> root_write_index_blob local shared local' shared'"
    and "root_operation local = Some operation" and "root_operation local' = Some operation'"
    and "\<And>expected. operation' \<noteq> Mark_root_corrupted expected"
  shows "root_write_data operation' = root_write_data operation"
  using assms
  by (auto simp: root_set_pending_generation_def root_ensure_safe_generation_exists_def
      root_write_index_blob_def split: if_splits write_response.splits)
    (metis assms(4))

text \<open>
  RP-G8 (the master's reader). The master reads exactly the root blob of the safe generation and
  returns its data. In every reachable state that data is the data written at the safe generation
  (the empty data for the empty generation), and everything it references is present.
\<close>

lemma root_get_repository_data_at_safe:
  "root_get_repository_data shared repository_data
    = (repository_data_at (root_store shared) (generation (root_metadata shared)) = Some repository_data)"
  by (auto simp: root_get_repository_data_def repository_data_at_def read_blob_def
      split: option.splits blob_content.splits)

theorem rp_g8_master_read:
  assumes "root_protocol.reachable_state local shared"
    and "root_get_repository_data shared repository_data"
  shows "references_present (root_store shared) repository_data
         \<and> (generation (root_metadata shared) = empty_repo_gen
            \<and> repository_data = empty_repository_data
            \<or> root_written_data local (generation (root_metadata shared)) = Some repository_data)"
proof -
  note holds = root_guarantee_holds[OF assms(1)]
  from assms(2) have data: "repository_data_at (root_store shared) (generation (root_metadata shared))
                            = Some repository_data"
    by (simp add: root_get_repository_data_at_safe)
  from holds data show ?thesis
  proof (cases "generation (root_metadata shared) = empty_repo_gen")
    case True
    with data have "repository_data = empty_repository_data"
      by (simp add: repository_data_at_def)
    with True show ?thesis by (simp add: references_present_def reachable_blobs_empty)
  next
    case False
    from root_blob_data[OF data False] holds show ?thesis
      by (auto simp: root_guarantee_def roots_are_written_data_def root_safe_generation_intact_def
          intact_def data references_present_def)
  qed
qed

end
