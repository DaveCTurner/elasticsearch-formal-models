theory Retention_Leases
  imports Identifiers
begin

section \<open>Retention leases + SoftDeletesPolicy (M61)\<close>

text \<open>
  Abstract \<^verbatim>\<open>RetentionLease\<close> / \<^verbatim>\<open>RetentionLeases\<close> and
  \<^verbatim>\<open>SoftDeletesPolicy.getMinRetainedSeqNo\<close>: history retention window for
  peer recovery and changes APIs. When retention locks are held,
  \<open>min_retained_seq_no\<close> does not advance. With peer-recovery retention,
  the advance floor is the min of lease retaining seqnos, GCP-based
  retention ops, and safe-commit local checkpoint (+1); otherwise only
  \<open>1 + GCP\<close>. Advances are monotone in the stored min.
\<close>

typedecl retention_lease_id
typedecl retention_lease_source

record retention_lease =
  rl_id :: retention_lease_id
  rl_retaining_seq_no :: seq_no
  rl_timestamp :: nat
  rl_source :: retention_lease_source

record retention_leases =
  rls_leases :: "retention_lease_id \<rightharpoonup> retention_lease"

definition retention_leases_initial :: retention_leases where
  "retention_leases_initial = \<lparr>rls_leases = Map.empty\<rparr>"

definition retention_lease_ids :: "retention_leases \<Rightarrow> retention_lease_id set" where
  "retention_lease_ids leases = dom (rls_leases leases)"

definition retention_lease_set :: "retention_leases \<Rightarrow> retention_lease set" where
  "retention_lease_set leases = ran (rls_leases leases)"

definition add_retention_lease ::
  "retention_lease \<Rightarrow> retention_leases \<Rightarrow> retention_leases"
  where
  "add_retention_lease lease leases =
     leases\<lparr>rls_leases := (rls_leases leases)(rl_id lease \<mapsto> lease)\<rparr>"

definition renew_retention_lease ::
  "retention_lease_id \<Rightarrow> seq_no \<Rightarrow> nat \<Rightarrow> retention_leases \<Rightarrow> retention_leases option"
  where
  "renew_retention_lease lease_id retaining_seq_no timestamp leases =
     (case rls_leases leases lease_id of
        None \<Rightarrow> None
      | Some lease \<Rightarrow>
          if retaining_seq_no < rl_retaining_seq_no lease then None
          else Some (leases\<lparr>rls_leases :=
                        (rls_leases leases)
                          (lease_id \<mapsto>
                             lease\<lparr>
                               rl_retaining_seq_no := retaining_seq_no,
                               rl_timestamp := timestamp
                             \<rparr>)\<rparr>))"

definition remove_retention_lease ::
  "retention_lease_id \<Rightarrow> retention_leases \<Rightarrow> retention_leases"
  where
  "remove_retention_lease lease_id leases =
     leases\<lparr>rls_leases := (rls_leases leases)(lease_id := None)\<rparr>"

definition minimum_retaining_seq_no :: "retention_leases \<Rightarrow> seq_no option" where
  "minimum_retaining_seq_no leases =
     (if rls_leases leases = Map.empty then None
      else Some (Min (rl_retaining_seq_no ` ran (rls_leases leases))))"

record soft_deletes_policy =
  sdp_global_checkpoint :: seq_no
  sdp_local_checkpoint_of_safe_commit :: seq_no
  sdp_retention_operations :: nat
  sdp_min_retained_seq_no :: seq_no
  sdp_retention_lock_count :: nat
  sdp_retain_for_peer_recovery :: bool
  sdp_leases :: retention_leases

definition soft_deletes_policy_initial ::
  "seq_no \<Rightarrow> soft_deletes_policy"
  where
  "soft_deletes_policy_initial min_retained =
     \<lparr>
       sdp_global_checkpoint               = no_ops_performed,
       sdp_local_checkpoint_of_safe_commit = no_ops_performed,
       sdp_retention_operations            = 0,
       sdp_min_retained_seq_no             = min_retained,
       sdp_retention_lock_count            = 0,
       sdp_retain_for_peer_recovery        = True,
       sdp_leases                          = retention_leases_initial
     \<rparr>"

definition set_local_checkpoint_of_safe_commit ::
  "seq_no \<Rightarrow> soft_deletes_policy \<Rightarrow> soft_deletes_policy option"
  where
  "set_local_checkpoint_of_safe_commit new_checkpoint policy =
     (if new_checkpoint < sdp_local_checkpoint_of_safe_commit policy then None
      else Some (policy\<lparr>sdp_local_checkpoint_of_safe_commit := new_checkpoint\<rparr>))"

definition acquire_retention_lock :: "soft_deletes_policy \<Rightarrow> soft_deletes_policy" where
  "acquire_retention_lock policy =
     policy\<lparr>sdp_retention_lock_count := sdp_retention_lock_count policy + 1\<rparr>"

definition release_retention_lock ::
  "soft_deletes_policy \<Rightarrow> soft_deletes_policy option"
  where
  "release_retention_lock policy =
     (if sdp_retention_lock_count policy = 0 then None
      else Some (policy\<lparr>sdp_retention_lock_count :=
                          sdp_retention_lock_count policy - 1\<rparr>))"

definition compute_min_seq_no_to_retain :: "soft_deletes_policy \<Rightarrow> seq_no" where
  "compute_min_seq_no_to_retain policy =
     (if \<not> sdp_retain_for_peer_recovery policy then
        1 + sdp_global_checkpoint policy
      else
        (let lease_floor =
               (case minimum_retaining_seq_no (sdp_leases policy) of
                  None \<Rightarrow> 1 + sdp_global_checkpoint policy
                | Some lease_min \<Rightarrow> lease_min);
             query_floor =
               min (1 + sdp_global_checkpoint policy
                      - int (sdp_retention_operations policy))
                   lease_floor
         in min query_floor (1 + sdp_local_checkpoint_of_safe_commit policy)))"

text \<open>
  When there are no leases, Java uses \<^verbatim>\<open>Long.MAX_VALUE\<close> so the lease term
  drops out of the min. Here the empty-lease case uses the GCP query floor
  alone (equivalent for the outer min with safe-commit).
\<close>

definition get_min_retained_seq_no ::
  "soft_deletes_policy \<Rightarrow> seq_no \<times> soft_deletes_policy"
  where
  "get_min_retained_seq_no policy =
     (if sdp_retention_lock_count policy \<noteq> 0 then
        (sdp_min_retained_seq_no policy, policy)
      else
        (let advanced =
               max (sdp_min_retained_seq_no policy)
                   (compute_min_seq_no_to_retain policy)
         in (advanced, policy\<lparr>sdp_min_retained_seq_no := advanced\<rparr>)))"

lemma add_retention_lease_contains:
  "rls_leases (add_retention_lease lease leases) (rl_id lease) = Some lease"
  by (simp add: add_retention_lease_def)

lemma renew_requires_existing_and_monotone:
  assumes "rls_leases leases lease_id = Some lease"
    and "retaining_seq_no < rl_retaining_seq_no lease"
  shows "renew_retention_lease lease_id retaining_seq_no timestamp leases = None"
  using assms by (simp add: renew_retention_lease_def)

lemma renew_advances_retaining_seq_no:
  assumes "rls_leases leases lease_id = Some lease"
    and "retaining_seq_no \<ge> rl_retaining_seq_no lease"
    and "renew_retention_lease lease_id retaining_seq_no timestamp leases = Some leases'"
  shows "rl_retaining_seq_no (the (rls_leases leases' lease_id)) = retaining_seq_no"
  using assms by (auto simp: renew_retention_lease_def split: if_splits)

lemma set_safe_commit_lcp_rejects_backward:
  assumes "new_checkpoint < sdp_local_checkpoint_of_safe_commit policy"
  shows "set_local_checkpoint_of_safe_commit new_checkpoint policy = None"
  using assms by (simp add: set_local_checkpoint_of_safe_commit_def)

lemma retention_lock_blocks_advance:
  assumes "sdp_retention_lock_count policy > 0"
  shows "fst (get_min_retained_seq_no policy) = sdp_min_retained_seq_no policy"
    and "sdp_min_retained_seq_no (snd (get_min_retained_seq_no policy)) =
           sdp_min_retained_seq_no policy"
  using assms by (simp_all add: get_min_retained_seq_no_def)

lemma get_min_retained_monotone_when_unlocked:
  assumes "sdp_retention_lock_count policy = 0"
  shows "sdp_min_retained_seq_no policy
           \<le> fst (get_min_retained_seq_no policy)"
    and "sdp_min_retained_seq_no (snd (get_min_retained_seq_no policy)) =
           fst (get_min_retained_seq_no policy)"
  using assms by (simp_all add: get_min_retained_seq_no_def Let_def)

lemma no_peer_recovery_retention_uses_gcp:
  assumes "\<not> sdp_retain_for_peer_recovery policy"
  shows "compute_min_seq_no_to_retain policy = 1 + sdp_global_checkpoint policy"
  using assms by (simp add: compute_min_seq_no_to_retain_def)

lemma peer_recovery_retention_bounded_by_safe_commit:
  assumes "sdp_retain_for_peer_recovery policy"
  shows "compute_min_seq_no_to_retain policy
           \<le> 1 + sdp_local_checkpoint_of_safe_commit policy"
  using assms by (simp add: compute_min_seq_no_to_retain_def)

lemma acquire_increments_lock_count:
  "sdp_retention_lock_count (acquire_retention_lock policy) =
     sdp_retention_lock_count policy + 1"
  by (simp add: acquire_retention_lock_def)

lemma release_decrements_when_held:
  assumes "sdp_retention_lock_count policy > 0"
  shows "release_retention_lock policy =
           Some (policy\<lparr>sdp_retention_lock_count :=
                           sdp_retention_lock_count policy - 1\<rparr>)"
  using assms by (simp add: release_retention_lock_def)

end
