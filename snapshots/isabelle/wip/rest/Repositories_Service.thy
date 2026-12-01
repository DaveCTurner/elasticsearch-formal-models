theory Repositories_Service
  imports "System_Remote_Reader" "HOL-Library.Sublist"
begin

section \<open>Several repositories and projects: the product of systems\<close>

text \<open>
  A cluster registers several repositories, in one project or in several. The Java keys every
  per-repository object by the project and the repository name (@{text ProjectRepo}): the entries of
  @{text SnapshotsInProgress}, the deletions, the cleanups and the repository metadata. The master,
  the cluster state and the data nodes are shared; each repository has its own blob container.

  A world is a function from the key of a repository to the state of that repository's own system.
  A step of the world is a step of one repository's system (the others stay as they are), so the
  frame property, that a step of one repository changes only that repository, holds by construction.
  The product is the independent one: the master change and the departure of a node are steps of
  every repository, and the independent product over-approximates the joint behaviour (a joint step
  is a finite sequence of single steps, @{text joint_step_rtranclp}), so safety proved here holds
  when the repositories move together.

  The product is generic in the local transition system, so that the same lifting serves the system
  (@{const system_step}), the system with zombie masters (@{const zombie_step}) and the system with
  the remote reader (@{const world_step}).
\<close>

subsection \<open>The key of a repository\<close>

typedecl project_id
typedecl repository_name

text \<open>
  @{text ProjectRepo}: the same repository name in two projects is two repositories (A5 for the
  project scope).
\<close>

datatype project_repo = Project_repo project_id repository_name

subsection \<open>The product\<close>

text \<open>Every repository starts in an initial state of its own system.\<close>

definition repositories_initial :: "('local \<Rightarrow> bool) \<Rightarrow> ('key \<Rightarrow> 'local) \<Rightarrow> bool"
  where "repositories_initial initial world \<longleftrightarrow> (\<forall>key. initial (world key))"

text \<open>A step of one repository's system; every other repository is unchanged.\<close>

inductive repositories_step :: "('local \<Rightarrow> 'local \<Rightarrow> bool) \<Rightarrow> ('key \<Rightarrow> 'local) \<Rightarrow> ('key \<Rightarrow> 'local) \<Rightarrow> bool"
  for step
  where
    repository_step:
      "\<lbrakk> step (world key) local'; world' = world(key := local') \<rbrakk> \<Longrightarrow>
       repositories_step step world world'"

inductive repositories_reachable :: "('local \<Rightarrow> bool) \<Rightarrow> ('local \<Rightarrow> 'local \<Rightarrow> bool) \<Rightarrow> ('key \<Rightarrow> 'local) \<Rightarrow> bool"
  for initial step
  where
    repositories_reachable_initial:
      "repositories_initial initial world \<Longrightarrow> repositories_reachable initial step world"
  | repositories_reachable_step:
      "\<lbrakk> repositories_reachable initial step world; repositories_step step world world' \<rbrakk> \<Longrightarrow>
       repositories_reachable initial step world'"

text \<open>The frame: a step of one repository leaves every other repository as it was.\<close>

lemma repositories_step_frame:
  assumes "repositories_step step world world'"
  shows "\<exists>key. step (world key) (world' key) \<and> (\<forall>other. other \<noteq> key \<longrightarrow> world' other = world other)"
  using assms by (cases rule: repositories_step.cases) auto

text \<open>
  The lifting lemma: every repository of a reachable world is in a state its own system reaches.
  Every invariant of the single-repository system therefore holds in every repository of every
  reachable world.
\<close>

theorem repositories_reachable_local:
  assumes "repositories_reachable initial step world"
  shows "transition_system.reachable initial step (world key)"
  using assms
proof (induction arbitrary: key rule: repositories_reachable.induct)
  case (repositories_reachable_initial world)
  then show ?case
    by (auto simp: repositories_initial_def intro: transition_system.reachable.intros)
next
  case (repositories_reachable_step world world')
  from repositories_step_frame[OF repositories_reachable_step.hyps(2)]
  obtain moved where moved: "step (world moved) (world' moved)"
    and others: "\<forall>other. other \<noteq> moved \<longrightarrow> world' other = world other" by blast
  show ?case
  proof (cases "key = moved")
    case True
    from repositories_reachable_step.IH[of moved] moved
    show ?thesis using True by (auto intro: transition_system.reachable.intros)
  next
    case False
    with others repositories_reachable_step.IH[of key]
    show ?thesis by simp
  qed
qed

subsection \<open>The joint step: the master change and the departure of a node\<close>

text \<open>
  A finite set of repositories move at once, each by a step of its own system, the others stay. The
  master takeover and the departure of a node, which the cluster performs for every repository, are
  of this shape.
\<close>

definition repositories_joint_step :: "('local \<Rightarrow> 'local \<Rightarrow> bool) \<Rightarrow> ('key \<Rightarrow> 'local) \<Rightarrow> ('key \<Rightarrow> 'local) \<Rightarrow> bool"
  where "repositories_joint_step step world world' \<longleftrightarrow>
    finite {key. world' key \<noteq> world key}
    \<and> (\<forall>key. world' key = world key \<or> step (world key) (world' key))"

lemma joint_step_set:
  assumes "finite moved"
    and "\<forall>key. key \<notin> moved \<longrightarrow> world' key = world key"
    and "\<forall>key. world' key = world key \<or> step (world key) (world' key)"
  shows "(repositories_step step)\<^sup>*\<^sup>* world world'"
  using assms
proof (induction moved arbitrary: world)
  case empty
  then have "world' = world" by auto
  then show ?case by simp
next
  case (insert key moved)
  let ?middle = "world(key := world' key)"
  have first: "(repositories_step step)\<^sup>*\<^sup>* world ?middle"
  proof (cases "world' key = world key")
    case True
    then have "?middle = world" by auto
    then show ?thesis by simp
  next
    case False
    with insert.prems(2)[rule_format, of key]
    have "step (world key) (world' key)" by blast
    then have "repositories_step step world ?middle"
      by (rule repositories_step.repository_step[OF _ refl])
    then show ?thesis by (rule rtranclp.rtrancl_into_rtrancl[OF rtranclp.rtrancl_refl, of _ world])
  qed
  have "(repositories_step step)\<^sup>*\<^sup>* ?middle world'"
  proof (rule insert.IH)
    show "\<forall>other. other \<notin> moved \<longrightarrow> world' other = ?middle other"
      using insert.prems(1) by auto
    show "\<forall>other. world' other = ?middle other \<or> step (?middle other) (world' other)"
      using insert.prems(2) by auto
  qed
  with first show ?case by (rule rtranclp_trans)
qed

lemma joint_step_rtranclp:
  assumes "repositories_joint_step step world world'"
  shows "(repositories_step step)\<^sup>*\<^sup>* world world'"
proof -
  from assms have fin: "finite {key. world' key \<noteq> world key}"
    and each: "\<forall>key. world' key = world key \<or> step (world key) (world' key)"
    unfolding repositories_joint_step_def by blast+
  show ?thesis by (rule joint_step_set[OF fin _ each]) auto
qed

text \<open>
  Every state the joint execution reaches is reached by the independent product, so every safety
  statement about the independent product holds when the cluster moves repositories together.
\<close>

inductive repositories_joint_reachable :: "('local \<Rightarrow> bool) \<Rightarrow> ('local \<Rightarrow> 'local \<Rightarrow> bool) \<Rightarrow> ('key \<Rightarrow> 'local) \<Rightarrow> bool"
  for initial step
  where
    joint_reachable_initial:
      "repositories_initial initial world \<Longrightarrow> repositories_joint_reachable initial step world"
  | joint_reachable_step:
      "\<lbrakk> repositories_joint_reachable initial step world; repositories_joint_step step world world' \<rbrakk> \<Longrightarrow>
       repositories_joint_reachable initial step world'"

lemma repositories_reachable_rtranclp:
  assumes "repositories_reachable initial step world" and "(repositories_step step)\<^sup>*\<^sup>* world world'"
  shows "repositories_reachable initial step world'"
  using assms(2,1) by (induction rule: rtranclp.induct) (auto intro: repositories_reachable_step)

theorem joint_reachable_independent:
  assumes "repositories_joint_reachable initial step world"
  shows "repositories_reachable initial step world"
  using assms
proof (induction rule: repositories_joint_reachable.induct)
  case (joint_reachable_initial world)
  then show ?case by (rule repositories_reachable_initial)
next
  case (joint_reachable_step world world')
  from repositories_reachable_rtranclp[OF joint_reachable_step.IH
      joint_step_rtranclp[OF joint_reachable_step.hyps(2)]]
  show ?case .
qed

subsection \<open>The physical store and the layout hypothesis (A7)\<close>

text \<open>
  Each repository's system owns its blob container, so the physical store of the cluster is the
  family of the containers, the blob at a key and a name. A step of one repository leaves the
  containers of the others as they are (BC-G1 for the product).

  What the family assumes about the real object store is the layout hypothesis A7: the container
  paths of two distinct keys are disjoint, that is, neither is a prefix of the other, so that no
  object belongs to two repositories. Two repositories that share a path or nest their paths break
  it, and are the case of two clusters writing one repository (A4).
\<close>

typedecl path_segment

definition physical_blob ::
  "(project_repo \<Rightarrow> system) \<Rightarrow> project_repo \<Rightarrow> blob_name \<Rightarrow> blob_content option"
  where "physical_blob world key = system_store (system_common (world key))"

lemma repositories_step_physical_other:
  assumes "repositories_step system_any_step world world'"
  shows "\<exists>key_moved. \<forall>key_other. key_other \<noteq> key_moved
           \<longrightarrow> physical_blob world' key_other = physical_blob world key_other"
proof -
  from repositories_step_frame[OF assms] obtain key_moved where
    "\<forall>other. other \<noteq> key_moved \<longrightarrow> world' other = world other" by blast
  then show ?thesis by (intro exI[of _ key_moved] allI impI) (simp add: physical_blob_def)
qed

definition container_paths_disjoint :: "(project_repo \<Rightarrow> path_segment list) \<Rightarrow> bool"
  where "container_paths_disjoint container_path \<longleftrightarrow>
    (\<forall>key_one key_two. key_one \<noteq> key_two \<longrightarrow>
       \<not> prefix (container_path key_one) (container_path key_two))"

text \<open>The address of a blob in the object store: its container path and its name.\<close>

definition physical_address ::
  "(project_repo \<Rightarrow> path_segment list) \<Rightarrow> project_repo \<Rightarrow> blob_name \<Rightarrow> path_segment list \<times> blob_name"
  where "physical_address container_path key blob_name = (container_path key, blob_name)"

lemma physical_address_injective:
  assumes "container_paths_disjoint container_path"
    and "physical_address container_path key_one blob_one
         = physical_address container_path key_two blob_two"
  shows "key_one = key_two \<and> blob_one = blob_two"
proof (rule conjI)
  from assms(2) have "container_path key_one = container_path key_two"
    by (simp add: physical_address_def)
  then have "prefix (container_path key_one) (container_path key_two)" by simp
  with assms(1) show "key_one = key_two" by (auto simp: container_paths_disjoint_def)
next
  from assms(2) show "blob_one = blob_two" by (simp add: physical_address_def)
qed

end
