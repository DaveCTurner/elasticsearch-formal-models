theory Removal_Tails_Steps
  imports Removal_Tails_Rely
begin

section \<open>The removal rules keep the guarantee\<close>

text \<open>
  The local-step obligation of the framework, one lemma per rule. Each lemma assumes the guarantee
  before the step and proves it after. A step changes at most one record, and its effect on the
  store is only to take blobs out of it (a removal) or to read it (a listing), so the protected
  set can only shrink (@{text protected_blobs_shrink_on_removal}) and the present blobs of a
  container can only shrink. The record a step touches keeps its list and has no more work left than
  it could have found.
\<close>

context removal_tails
begin

lemma container_blobs_mono:
  "containers \<subseteq> containers' \<Longrightarrow>
    container_blobs repository_store containers \<subseteq> container_blobs repository_store containers'"
  by (auto simp: container_blobs_def blobs_in_containers_def)

text \<open>
  The effect of an abandonment in closed form: the record loses the abandoned blobs and containers
  and the store loses a subset of the blobs they name (BC-G1 and the partial outcome).
\<close>

lemma removal_abandon_effect:
  assumes "removal_abandon key blobs containers local shared local' shared'"
  obtains entry removed where "removal_records local key = Some entry"
    and "blobs \<subseteq> removal_blobs_left entry" and "containers \<subseteq> removal_containers_left entry"
    and "removed \<subseteq> blobs \<union> container_blobs (removal_store shared) containers"
    and "local' = local\<lparr>
                      removal_records := (removal_records local)
                        (key \<mapsto> entry\<lparr>
                          removal_blobs_left      := removal_blobs_left entry - blobs,
                          removal_containers_left := removal_containers_left entry - containers
                        \<rparr>)
                    \<rparr>"
    and "shared' = shared\<lparr>removal_store := delete_blobs_effect removed (removal_store shared)\<rparr>"
proof -
  from assms obtain entry response repository_store'
    where has_entry: "removal_records local key = Some entry"
    and "blobs \<subseteq> removal_blobs_left entry" and "containers \<subseteq> removal_containers_left entry"
    and deleted: "(response, repository_store') \<in>
                    delete_blobs_ignoring_if_not_exists
                        (blobs \<union> container_blobs (removal_store shared) containers)
                        (removal_store shared)"
    and "response = Blob_Container.Delete_failed"
    and "local' = local\<lparr>
                      removal_records := (removal_records local)
                        (key \<mapsto> entry\<lparr>
                          removal_blobs_left      := removal_blobs_left entry - blobs,
                          removal_containers_left := removal_containers_left entry - containers
                        \<rparr>)
                    \<rparr>"
    and "shared' = shared\<lparr>removal_store := repository_store'\<rparr>"
    by (auto simp: removal_abandon_def)
  from deleted \<open>response = Blob_Container.Delete_failed\<close> obtain removed
    where "removed \<subseteq> blobs \<union> container_blobs (removal_store shared) containers"
    and "repository_store' = delete_blobs_effect removed (removal_store shared)"
    by (auto elim: delete_blobs_cases)
  with that has_entry show ?thesis using \<open>blobs \<subseteq> _\<close> \<open>containers \<subseteq> _\<close> \<open>local' = _\<close> \<open>shared' = _\<close>
    by simp
qed

text \<open>
  A store that only lost blobs has no more present blobs in any set of containers, and its
  protected set is no larger.
\<close>

definition store_shrinks :: "'view removal_shared \<Rightarrow> 'view removal_shared \<Rightarrow> bool"
  where "store_shrinks shared shared' =
    (protected_blobs shared' \<subseteq> protected_blobs shared
     \<and> (\<forall>containers.
          container_blobs (removal_store shared') containers
            \<subseteq> container_blobs (removal_store shared) containers))"

lemma store_shrinks_removal:
  assumes "shared' = shared\<lparr>removal_store := delete_blobs_effect blob_names (removal_store shared)\<rparr>"
  shows "store_shrinks shared shared'"
  using assms protected_blobs_shrink_on_removal[where shared=shared and blob_names=blob_names]
  by (auto simp: store_shrinks_def container_blobs_def delete_blobs_effect_def split: if_splits)

text \<open>
  If the store shrinks, a record keeps nothing protected as long as its blobs left and its
  containers left do not grow beyond what it could already remove.
\<close>

lemma removal_unprotected_shrinks:
  assumes "removal_unprotected local shared" and "store_shrinks shared shared'"
  shows "removal_unprotected local shared'"
  unfolding removal_unprotected_def
proof (intro allI impI)
  fix key entry
  assume has_entry: "removal_records local key = Some entry"
  from assms(1) has_entry
  have "removal_blobs_left entry \<inter> protected_blobs shared = {}"
    and "container_blobs (removal_store shared) (removal_containers_left entry)
           \<inter> protected_blobs shared = {}"
    by (auto simp: removal_unprotected_def)
  moreover from assms(2)
  have "protected_blobs shared' \<subseteq> protected_blobs shared"
    and "container_blobs (removal_store shared') (removal_containers_left entry)
           \<subseteq> container_blobs (removal_store shared) (removal_containers_left entry)"
    by (simp_all add: store_shrinks_def)
  ultimately show "removal_blobs_left entry \<inter> protected_blobs shared' = {}
                   \<and> container_blobs (removal_store shared') (removal_containers_left entry)
                       \<inter> protected_blobs shared' = {}"
    by blast
qed

text \<open>Creating a record: the guard is the new record's clause, the others are unchanged.\<close>

lemma removal_create_record_guarantee:
  assumes "removal_guarantee local shared" and "removal_create_record
                                                    blobs
                                                    containers
                                                    local
                                                    shared
                                                    local'
                                                    shared'"
  shows "removal_guarantee local' shared'"
proof -
  from assms(2) obtain key where free: "removal_records local key = None"
    and blobs_ok: "blobs \<inter> protected_blobs shared = {}"
    and containers_ok: "container_blobs (removal_store shared) containers \<inter> protected_blobs shared = {}"
    and local': "local' = local\<lparr>
      removal_records  := (removal_records local)
         (key \<mapsto> \<lparr>
           removal_list_blobs      = blobs,
           removal_list_containers = containers,
           removal_blobs_left      = blobs,
           removal_containers_left = containers
         \<rparr>),
      removal_received := insert (blobs, containers) (removal_received local)
    \<rparr>"
    and shared': "shared' = shared"
    by (auto simp: removal_create_record_def)
  from assms(1) have within: "removal_records_within_lists local"
    and received: "removal_records_received local"
    and unprotected: "removal_unprotected local shared"
    by (simp_all add: removal_guarantee_def)
  have "removal_records_within_lists local'"
    using within local' by (auto simp: removal_records_within_lists_def removal_record_within_list_def)
  moreover have "removal_records_received local'"
    using received local' by (auto simp: removal_records_received_def)
  moreover have "removal_unprotected local' shared'"
    using unprotected blobs_ok containers_ok local' shared'
    by (auto simp: removal_unprotected_def)
  ultimately show ?thesis by (simp add: removal_guarantee_def)
qed

text \<open>
  Removing a blob: the record has one blob fewer left, nothing else changes in any record, and the
  store only loses a blob.
\<close>

lemma removal_remove_blob_guarantee:
  assumes "removal_guarantee local shared" and "removal_remove_blob
                                                    key
                                                    blob_name
                                                    local
                                                    shared
                                                    local'
                                                    shared'"
  shows "removal_guarantee local' shared'"
proof -
  from assms(2) obtain entry response repository_store'
    where has_entry: "removal_records local key = Some entry"
    and deleted: "(response, repository_store') \<in>
                    delete_blobs_ignoring_if_not_exists {blob_name} (removal_store shared)"
    and succeeded: "response = Blob_Container.Delete_succeeded"
    and local': "local' = local\<lparr>
                             removal_records := (removal_records local)
                               (key \<mapsto> entry\<lparr>removal_blobs_left := removal_blobs_left entry - {blob_name}\<rparr>)
                           \<rparr>"
    and shared': "shared' = shared\<lparr>removal_store := repository_store'\<rparr>"
    by (auto simp: removal_remove_blob_def)
  from deleted have "repository_store' = delete_blobs_effect {blob_name} (removal_store shared)"
    using delete_blobs_cases[OF deleted] succeeded by auto
  with shared' have "store_shrinks shared shared'" by (simp add: store_shrinks_removal)
  from assms(1) have within: "removal_records_within_lists local"
    and received: "removal_records_received local"
    and unprotected: "removal_unprotected local shared"
    by (simp_all add: removal_guarantee_def)
  have "removal_records_within_lists local'"
    using within local' has_entry
    by (auto simp: removal_records_within_lists_def removal_record_within_list_def)
  moreover have "removal_records_received local'"
    using received local' has_entry by (auto simp: removal_records_received_def)
  moreover have "removal_unprotected local' shared'"
  proof -
    from removal_unprotected_shrinks[OF unprotected \<open>store_shrinks shared shared'\<close>]
    have "removal_unprotected local shared'" .
    with local' has_entry show ?thesis by (auto simp: removal_unprotected_def)
  qed
  ultimately show ?thesis by (simp add: removal_guarantee_def)
qed

text \<open>
  Listing a container: the store is unchanged. The blobs found are present blobs of that container,
  which the record was already responsible for and which are not protected.
\<close>

lemma removal_list_container_guarantee:
  assumes "removal_guarantee local shared" and "removal_list_container
                                                    key
                                                    container
                                                    local
                                                    shared
                                                    local'
                                                    shared'"
  shows "removal_guarantee local' shared'"
proof -
  from assms(2) obtain entry found repository_store'
    where has_entry: "removal_records local key = Some entry"
    and pending: "container \<in> removal_containers_left entry"
    and listed: "(found, repository_store') \<in>
                   list_blobs_by_prefix
                       (\<lambda>blob_name index. blob_index blob_name = Some index)
                       container
                       (removal_store shared)"
    and local': "local' = local\<lparr>
                             removal_records := (removal_records local)
                               (key \<mapsto> entry\<lparr>
                                 removal_blobs_left      := removal_blobs_left entry \<union> found,
                                 removal_containers_left := removal_containers_left entry - {container}
                               \<rparr>)
                           \<rparr>"
    and shared': "shared' = shared\<lparr>removal_store := repository_store'\<rparr>"
    by (auto simp: removal_list_container_def)
  from listed have store: "repository_store' = removal_store shared"
    by (rule list_blobs_by_prefix_store)
  have found: "found = {blob_name. removal_store shared blob_name \<noteq> None
                        \<and> blob_index blob_name = Some container}"
    using listed by (auto simp: list_blobs_by_prefix_def)
  with pending have found_in: "found \<subseteq> container_blobs (removal_store shared) (removal_containers_left entry)"
    by (auto simp: container_blobs_def blobs_in_containers_def)
  have shared_same: "shared' = shared" using shared' store by simp
  from assms(1) have within: "removal_records_within_lists local"
    and received: "removal_records_received local"
    and unprotected: "removal_unprotected local shared"
    by (simp_all add: removal_guarantee_def)
  from within has_entry have within_entry: "removal_record_within_list entry"
    by (simp add: removal_records_within_lists_def)
  from found pending within_entry have "found \<subseteq> blobs_in_containers (removal_list_containers entry)"
    by (auto simp: removal_record_within_list_def blobs_in_containers_def)
  have "removal_records_within_lists local'"
    using within local' has_entry within_entry
      \<open>found \<subseteq> blobs_in_containers (removal_list_containers entry)\<close>
    by (auto simp: removal_records_within_lists_def removal_record_within_list_def)
  moreover have "removal_records_received local'"
    using received local' has_entry by (auto simp: removal_records_received_def)
  moreover have "removal_unprotected local' shared'"
  proof -
    from unprotected has_entry
    have "removal_blobs_left entry \<inter> protected_blobs shared = {}"
      and "container_blobs (removal_store shared) (removal_containers_left entry)
             \<inter> protected_blobs shared = {}"
      by (auto simp: removal_unprotected_def)
    with found_in have "found \<inter> protected_blobs shared = {}" by blast
    moreover have "container_blobs (removal_store shared) (removal_containers_left entry - {container})
                     \<subseteq> container_blobs (removal_store shared) (removal_containers_left entry)"
      by (rule container_blobs_mono) blast
    ultimately have entry_after:
      "(removal_blobs_left entry \<union> found) \<inter> protected_blobs shared = {}
       \<and> container_blobs (removal_store shared) (removal_containers_left entry - {container})
           \<inter> protected_blobs shared = {}"
      using \<open>removal_blobs_left entry \<inter> protected_blobs shared = {}\<close>
        \<open>container_blobs (removal_store shared) (removal_containers_left entry)
           \<inter> protected_blobs shared = {}\<close>
      by blast
    show ?thesis
      unfolding removal_unprotected_def
    proof (intro allI impI)
      fix other_key other_entry
      assume "removal_records local' other_key = Some other_entry"
      then show "removal_blobs_left other_entry \<inter> protected_blobs shared' = {}
                 \<and> container_blobs (removal_store shared') (removal_containers_left other_entry)
                     \<inter> protected_blobs shared' = {}"
      proof (cases "other_key = key")
        case True
        with \<open>removal_records local' other_key = Some other_entry\<close> local'
        have
          "other_entry = entry\<lparr>
            removal_blobs_left      := removal_blobs_left entry \<union> found,
            removal_containers_left := removal_containers_left entry - {container}
          \<rparr>"
          by simp
        with entry_after shared_same show ?thesis by simp
      next
        case False
        with \<open>removal_records local' other_key = Some other_entry\<close> local'
        have
          "removal_records local other_key = Some other_entry" by simp
        with unprotected shared_same show ?thesis by (auto simp: removal_unprotected_def)
      qed
    qed
  qed
  ultimately show ?thesis by (simp add: removal_guarantee_def)
qed

text \<open>
  Abandoning work after a failed bulk delete: the record has fewer blobs and containers left, the
  store only loses blobs (a subset of those the call was given), and no other record changes.
\<close>

lemma removal_abandon_guarantee:
  assumes "removal_guarantee local shared" and "removal_abandon
                                                    key
                                                    blobs
                                                    containers
                                                    local
                                                    shared
                                                    local'
                                                    shared'"
  shows "removal_guarantee local' shared'"
proof -
  from removal_abandon_effect[OF assms(2)] obtain entry removed
    where has_entry: "removal_records local key = Some entry"
    and local': "local' = local\<lparr>
                      removal_records := (removal_records local)
                        (key \<mapsto> entry\<lparr>
                          removal_blobs_left      := removal_blobs_left entry - blobs,
                          removal_containers_left := removal_containers_left entry - containers
                        \<rparr>)
                    \<rparr>"
    and shared': "shared' = shared\<lparr>removal_store := delete_blobs_effect removed (removal_store shared)\<rparr>"
    by blast
  from shared' have "store_shrinks shared shared'" by (simp add: store_shrinks_removal)
  from assms(1) have within: "removal_records_within_lists local"
    and received: "removal_records_received local"
    and unprotected: "removal_unprotected local shared"
    by (simp_all add: removal_guarantee_def)
  from within has_entry have within_entry: "removal_record_within_list entry"
    by (simp add: removal_records_within_lists_def)
  have "removal_records_within_lists local'"
    using within local' has_entry within_entry
    by (auto simp: removal_records_within_lists_def removal_record_within_list_def)
  moreover have "removal_records_received local'"
    using received local' has_entry by (auto simp: removal_records_received_def)
  moreover have "removal_unprotected local' shared'"
  proof -
    from removal_unprotected_shrinks[OF unprotected \<open>store_shrinks shared shared'\<close>]
    have unprotected': "removal_unprotected local shared'" .
    have mono: "container_blobs (removal_store shared') (removal_containers_left entry - containers)
                  \<subseteq> container_blobs (removal_store shared') (removal_containers_left entry)"
      by (rule container_blobs_mono) blast
    show ?thesis
      unfolding removal_unprotected_def
    proof (intro allI impI)
      fix other_key other_entry
      assume other: "removal_records local' other_key = Some other_entry"
      show "removal_blobs_left other_entry \<inter> protected_blobs shared' = {}
            \<and> container_blobs (removal_store shared') (removal_containers_left other_entry)
                \<inter> protected_blobs shared' = {}"
      proof (cases "other_key = key")
        case True
        with other local' have other_entry: "other_entry = entry\<lparr>
                          removal_blobs_left      := removal_blobs_left entry - blobs,
                          removal_containers_left := removal_containers_left entry - containers
                        \<rparr>" by simp
        from unprotected' has_entry
        have "removal_blobs_left entry \<inter> protected_blobs shared' = {}"
          and "container_blobs (removal_store shared') (removal_containers_left entry)
                 \<inter> protected_blobs shared' = {}"
          by (auto simp: removal_unprotected_def)
        with mono other_entry show ?thesis by auto
      next
        case False
        with other local' have "removal_records local other_key = Some other_entry" by simp
        with unprotected' show ?thesis by (auto simp: removal_unprotected_def)
      qed
    qed
  qed
  ultimately show ?thesis by (simp add: removal_guarantee_def)
qed

text \<open>Finishing a record drops it.\<close>

lemma removal_finish_record_guarantee:
  assumes "removal_guarantee local shared" and "removal_finish_record
                                                    key
                                                    local
                                                    shared
                                                    local'
                                                    shared'"
  shows "removal_guarantee local' shared'"
proof -
  from assms(2) obtain local': "local' = local\<lparr>removal_records := (removal_records local)(key := None)\<rparr>"
    and shared': "shared' = shared"
    by (auto simp: removal_finish_record_def)
  from assms(1) show ?thesis
    using local' shared'
    by (auto simp: removal_guarantee_def removal_records_within_lists_def removal_records_received_def
        removal_unprotected_def)
qed

text \<open>The local-step obligation: every step keeps the guarantee.\<close>

lemma removal_step_guarantee:
  assumes "removal_guarantee local shared" and "removal_step local shared event local' shared'"
  shows "removal_guarantee local' shared'"
proof -
  from assms(2) have "(\<exists>blobs. removal_create_record blobs {} local shared local' shared')
                      \<or> (\<exists>blobs containers. removal_create_record
                                                blobs
                                                containers
                                                local
                                                shared
                                                local'
                                                shared')
                      \<or> (\<exists>key blob_name. removal_remove_blob
                                             key
                                             blob_name
                                             local
                                             shared
                                             local'
                                             shared')
                      \<or> (\<exists>key container. removal_list_container
                                             key
                                             container
                                             local
                                             shared
                                             local'
                                             shared')
                      \<or> (\<exists>key blobs containers. removal_abandon
                                                     key
                                                     blobs
                                                     containers
                                                     local
                                                     shared
                                                     local'
                                                     shared')
                      \<or> (\<exists>key. removal_finish_record key local shared local' shared')"
    unfolding removal_step_def by blast
  then show ?thesis
    by (elim disjE exE)
      (use assms(1) in \<open>blast intro: removal_create_record_guarantee removal_remove_blob_guarantee
          removal_list_container_guarantee removal_abandon_guarantee removal_finish_record_guarantee\<close>)+
qed

end

end
