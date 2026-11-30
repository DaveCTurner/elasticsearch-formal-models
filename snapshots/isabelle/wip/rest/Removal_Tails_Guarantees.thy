theory Removal_Tails_Guarantees
  imports Removal_Tails_Steps
begin

section \<open>The removal tails' guarantees\<close>

text \<open>
  The three obligations of the framework, the guarantee in every reachable state, and the named
  guarantees of the contract as consequences of it:

  \<^item> DC-G1, local half: a removal step removes only a blob named by a record's list or inside a
    container a record names. The half that says no in-flight operation relied on the blob is DC-G2.
  \<^item> DC-G2: a removal step removes no blob of the protected set, the parameter of the component,
    given the rely.
  \<^item> DC-G3: a record exists only for a list that was received, and is created by the step that
    receives it. That the list was emitted after the operation's report is the emitter's (the
    finalizer's and the delete's list is emitted after their report), joined at the composition.
  \<^item> DC-G6, local half: overlapping records are independent. A removal changes the store only at its
    blob and no other record, removing an absent blob changes nothing, and removals of different
    records commute.
  \<^item> The list of a record is fixed when it is created: no step changes it, and the work left never
    exceeds what the list and its containers allow.

  DC-G7 (no retention window) is an argument about stale readers and zombies, and belongs to phase
  F. Not modelled: a failed removal (the Java logs and ignores it), a retried removal, and the tails
  running while a master changes.
\<close>

subsection \<open>The three obligations and the guarantee in every reachable state\<close>

context removal_tails
begin

lemma removal_guarantee_initial: "removal.guarantee_initial removal_guarantee"
  unfolding removal.guarantee_initial_def
  by (auto simp: removal_initial_def removal_guarantee_def removal_records_within_lists_def
      removal_records_received_def removal_unprotected_def)

lemma removal_guarantee_local_step: "removal.guarantee_local_step removal_guarantee"
  unfolding removal.guarantee_local_step_def removal.local_step_def
  using removal_step_guarantee by blast

lemma removal_guarantee_environment_step: "removal.guarantee_environment_step removal_guarantee"
  unfolding removal.guarantee_environment_step_def
  using removal_guarantee_after_rely by blast

text \<open>The guarantee holds in every reachable composite state of the removal tails.\<close>

theorem removal_guarantee_holds:
  "removal.reachable_state local shared \<Longrightarrow> removal_guarantee local shared"
  using removal.guarantee_holds[OF removal_guarantee_initial removal_guarantee_local_step
      removal_guarantee_environment_step] .

end

subsection \<open>The shape of a step\<close>

text \<open>The list that an event delivers.\<close>

fun removal_event_list :: "removal_event \<Rightarrow> blob_name set \<times> index_id set"
  where "removal_event_list (Finalize_list_received (Cleanup_list blobs)) = (blobs, {})"
  | "removal_event_list (Delete_list_received (Delete_cleanup_list blobs containers)) = (blobs, containers)"

context removal_tails
begin

text \<open>
  Every step is one of the four rules. The two receive rules differ only in their event, so the
  cases are: a record is created from the list of an event, a blob is removed, a container is
  listed, a record finishes.
\<close>

lemma removal_step_cases:
  assumes "removal_step local shared event local' shared'"
  obtains (create) blobs containers where
    "event = Some (Finalize_list_received (Cleanup_list blobs)) \<and> containers = {}
     \<or> event = Some (Delete_list_received (Delete_cleanup_list blobs containers))"
    "removal_create_record blobs containers local shared local' shared'"
  | (remove) key blob_name where "event = None"
    "removal_remove_blob key blob_name local shared local' shared'"
  | (list_container) key container where "event = None"
    "removal_list_container key container local shared local' shared'"
  | (abandon) key blobs containers where "event = None"
    "removal_abandon key blobs containers local shared local' shared'"
  | (finish) key where "event = None" "removal_finish_record key local shared local' shared'"
  using assms unfolding removal_step_def by blast



text \<open>
  The effect of a removal in closed form: the record loses the blob and the store loses the blob.
\<close>

lemma removal_remove_blob_effect:
  assumes "removal_remove_blob key blob_name local shared local' shared'"
  obtains entry where "removal_records local key = Some entry"
    and "blob_name \<in> removal_blobs_left entry"
    and "local' = local\<lparr>
                      removal_records := (removal_records local)
                        (key \<mapsto> entry\<lparr>removal_blobs_left := removal_blobs_left entry - {blob_name}\<rparr>)
                    \<rparr>"
    and "shared' = shared\<lparr>removal_store := (removal_store shared)(blob_name := None)\<rparr>"
proof -
  from assms obtain entry response repository_store'
    where has_entry: "removal_records local key = Some entry"
    and member: "blob_name \<in> removal_blobs_left entry"
    and deleted: "(response, repository_store') \<in>
                    delete_blobs_ignoring_if_not_exists {blob_name} (removal_store shared)"
    and succeeded: "response = Blob_Container.Delete_succeeded"
    and local': "local' = local\<lparr>
                             removal_records := (removal_records local)
                               (key \<mapsto> entry\<lparr>removal_blobs_left := removal_blobs_left entry - {blob_name}\<rparr>)
                           \<rparr>"
    and shared': "shared' = shared\<lparr>removal_store := repository_store'\<rparr>"
    by (auto simp: removal_remove_blob_def)
  have "repository_store' = (removal_store shared)(blob_name := None)"
    by (rule delete_blobs_single[OF deleted succeeded])
  with shared' have "shared' = shared\<lparr>removal_store := (removal_store shared)(blob_name := None)\<rparr>"
    by simp
  with has_entry member local' show ?thesis using that by blast
qed

subsection \<open>DC-G1, local half, and DC-G2\<close>

text \<open>
  DC-G1 (local half): a step that changes the store at a blob removed it, and the blob is named by the
  list of a record or is inside a container that a record names. No other step changes the store.
\<close>

lemma dc_g1_removal_names_listed:
  assumes "removal.reachable_state local shared"
    and "removal_step local shared event local' shared'"
    and "removal_store shared' blob_name \<noteq> removal_store shared blob_name"
  shows "removal_store shared' blob_name = None
         \<and> (\<exists>key record. removal_records local key = Some record
                         \<and> (blob_name \<in> removal_list_blobs record
                            \<or> blob_name \<in> blobs_in_containers (removal_list_containers record)))"
  using assms(2)
proof (cases rule: removal_step_cases)
  case (create blobs containers)
  with assms(3) show ?thesis by (auto simp: removal_create_record_def)
next
  case (remove key removed)
  from remove(2) obtain entry where has_entry: "removal_records local key = Some entry"
    and member: "removed \<in> removal_blobs_left entry"
    and shared': "shared' = shared\<lparr>removal_store := (removal_store shared)(removed := None)\<rparr>"
    by (rule removal_remove_blob_effect)
  with assms(3) have "blob_name = removed" by (auto split: if_splits)
  with shared' have none: "removal_store shared' blob_name = None" by simp
  from removal_guarantee_holds[OF assms(1)] has_entry
  have "removal_record_within_list entry"
    by (simp add: removal_guarantee_def removal_records_within_lists_def)
  with member have "removed \<in> removal_list_blobs entry
                    \<or> removed \<in> blobs_in_containers (removal_list_containers entry)"
    by (auto simp: removal_record_within_list_def)
  with none has_entry \<open>blob_name = removed\<close> show ?thesis by blast
next
  case (list_container key container)
  with assms(3) show ?thesis
    by (auto simp: removal_list_container_def dest: list_blobs_by_prefix_store)
next
  case (abandon key blobs containers)
  from removal_abandon_effect[OF abandon(2)] obtain entry removed
    where has_entry: "removal_records local key = Some entry"
    and blobs: "blobs \<subseteq> removal_blobs_left entry"
    and removed: "removed \<subseteq> blobs"
    and shared': "shared' = shared\<lparr>removal_store := delete_blobs_effect removed (removal_store shared)\<rparr>"
    by blast
  from assms(3) shared' have in_removed: "blob_name \<in> removed"
    by (auto simp: delete_blobs_effect_def split: if_splits)
  with shared' have none: "removal_store shared' blob_name = None"
    by (simp add: delete_blobs_effect_def)
  from removal_guarantee_holds[OF assms(1)] has_entry
  have within: "removal_record_within_list entry"
    by (simp add: removal_guarantee_def removal_records_within_lists_def)
  from in_removed removed blobs within have "blob_name \<in> removal_list_blobs entry
                                             \<or> blob_name \<in> blobs_in_containers (removal_list_containers entry)"
    by (auto simp: removal_record_within_list_def)
  with none has_entry show ?thesis by blast
next
  case (finish key)
  with assms(3) show ?thesis by (auto simp: removal_finish_record_def)
qed

text \<open>
  DC-G2: no step changes a protected blob in the store, so none removes one. This holds for the
  protected set of the parameter, given the rely (the rely is what keeps the blobs of a record out
  of that set, see the clause @{const removal_unprotected}).
\<close>

lemma dc_g2_removal_keeps_protected:
  assumes "removal.reachable_state local shared"
    and "removal_step local shared event local' shared'"
    and "blob_name \<in> protected_blobs shared"
  shows "removal_store shared' blob_name = removal_store shared blob_name"
proof (rule ccontr)
  assume changed: "removal_store shared' blob_name \<noteq> removal_store shared blob_name"
  from dc_g1_removal_names_listed[OF assms(1,2) changed]
  have "removal_store shared' blob_name = None" by blast
  from assms(2) show False
  proof (cases rule: removal_step_cases)
    case (create blobs containers)
    with changed show False by (auto simp: removal_create_record_def)
  next
    case (remove key removed)
    from remove(2) obtain entry
      where has_entry: "removal_records local key = Some entry"
      and member: "removed \<in> removal_blobs_left entry"
      and "shared' = shared\<lparr>removal_store := (removal_store shared)(removed := None)\<rparr>"
      by (rule removal_remove_blob_effect)
    with changed have "blob_name = removed" by (auto split: if_splits)
    from removal_guarantee_holds[OF assms(1)] has_entry member assms(3) \<open>blob_name = removed\<close>
    show False by (auto simp: removal_guarantee_def removal_unprotected_def)
  next
    case (list_container key container)
    with changed show False
      by (auto simp: removal_list_container_def dest: list_blobs_by_prefix_store)
  next
    case (abandon key blobs containers)
    from removal_abandon_effect[OF abandon(2)] obtain entry removed
      where has_entry: "removal_records local key = Some entry"
      and blobs: "blobs \<subseteq> removal_blobs_left entry"
      and removed: "removed \<subseteq> blobs"
      and shared': "shared' = shared\<lparr>removal_store := delete_blobs_effect removed (removal_store shared)\<rparr>"
      by blast
    from changed shared' have in_removed: "blob_name \<in> removed"
      by (auto simp: delete_blobs_effect_def split: if_splits)
    from removal_guarantee_holds[OF assms(1)] has_entry
    have "removal_blobs_left entry \<inter> protected_blobs shared = {}"
      by (auto simp: removal_guarantee_def removal_unprotected_def)
    with in_removed removed blobs assms(3) show False by blast
  next
    case (finish key)
    with changed show False by (auto simp: removal_finish_record_def)
  qed
qed

text \<open>
  The shared state after a step is the one before, or the one with a set of blobs of a record's
  work left removed, none of them protected: a removal of one blob, or the part of a failed bulk
  delete that took effect.
\<close>

lemma removal_step_shared_cases:
  assumes "removal_guarantee local shared" and "removal_step local shared event local' shared'"
  shows "shared' = shared
         \<or> (\<exists>removed key entry. removal_records local key = Some entry
                                \<and> removed \<subseteq> removal_blobs_left entry
                                \<and> removed \<inter> protected_blobs shared = {}
                                \<and> shared' = shared\<lparr>removal_store := delete_blobs_effect removed (removal_store shared)\<rparr>)"
  using assms(2)
proof (cases rule: removal_step_cases)
  case (create blobs containers)
  then show ?thesis by (auto simp: removal_create_record_def)
next
  case (remove key removed)
  from remove(2) obtain entry where
    has_entry: "removal_records local key = Some entry"
    and member: "removed \<in> removal_blobs_left entry"
    and shared': "shared' = shared\<lparr>removal_store := (removal_store shared)(removed := None)\<rparr>"
    by (rule removal_remove_blob_effect)
  have "{removed} \<inter> protected_blobs shared = {}"
    using assms(1) has_entry member
    by (auto simp: removal_guarantee_def removal_unprotected_def)
  moreover have "(removal_store shared)(removed := None) = delete_blobs_effect {removed} (removal_store shared)"
    by (auto simp: delete_blobs_effect_def fun_eq_iff)
  ultimately show ?thesis using has_entry member shared'
    by (intro disjI2 exI[of _ "{removed}"] exI[of _ key] exI[of _ entry]) auto
next
  case (list_container key container)
  then show ?thesis
    by (auto simp: removal_list_container_def dest: list_blobs_by_prefix_store)
next
  case (abandon key blobs containers)
  from removal_abandon_effect[OF abandon(2)] obtain entry removed
    where has_entry: "removal_records local key = Some entry"
    and blobs: "blobs \<subseteq> removal_blobs_left entry"
    and removed: "removed \<subseteq> blobs"
    and shared': "shared' = shared\<lparr>removal_store := delete_blobs_effect removed (removal_store shared)\<rparr>"
    by blast
  have "removal_blobs_left entry \<inter> protected_blobs shared = {}"
    using assms(1) has_entry by (auto simp: removal_guarantee_def removal_unprotected_def)
  with removed blobs have "removed \<inter> protected_blobs shared = {}" by blast
  with has_entry blobs removed shared' show ?thesis by blast
next
  case (finish key)
  then show ?thesis by (auto simp: removal_finish_record_def)
qed

text \<open>
  DC-G3 and DC-G4 for a failed removal: an abandoned bulk delete changes the store only at the blobs it
  was given, only by removing them, and never at a protected blob; every other blob stays as it was,
  with its content, and the record no longer names the abandoned blobs, so the blobs that stayed are
  orphans that no tail will remove.
\<close>

lemma dc_g3_abandon_leaves_orphans:
  assumes "removal.reachable_state local shared"
    and "removal_abandon key blobs containers local shared local' shared'"
  shows "removal_store shared' blob_name = removal_store shared blob_name
         \<or> (removal_store shared' blob_name = None
            \<and> blob_name \<in> blobs
            \<and> blob_name \<notin> protected_blobs shared)"
proof -
  from removal_abandon_effect[OF assms(2)] obtain entry removed
    where has_entry: "removal_records local key = Some entry"
    and blobs: "blobs \<subseteq> removal_blobs_left entry"
    and removed: "removed \<subseteq> blobs"
    and shared': "shared' = shared\<lparr>removal_store := delete_blobs_effect removed (removal_store shared)\<rparr>"
    by blast
  have "removal_blobs_left entry \<inter> protected_blobs shared = {}"
    using removal_guarantee_holds[OF assms(1)] has_entry
    by (auto simp: removal_guarantee_def removal_unprotected_def)
  with blobs removed shared' show ?thesis by (auto simp: delete_blobs_effect_def)
qed

text \<open>Hence a protected blob that is present is still present after any step.\<close>

lemma dc_g2_protected_blob_stays:
  assumes "removal.reachable_state local shared"
    and "removal_step local shared event local' shared'"
    and "blob_name \<in> protected_blobs shared"
    and "removal_store shared blob_name \<noteq> None"
  shows "removal_store shared' blob_name \<noteq> None"
  using dc_g2_removal_keeps_protected[OF assms(1,2,3)] assms(4) by simp

subsection \<open>DC-G3: a record exists only after its list was received\<close>

text \<open>
  Every record's list is among the lists received (the clause of the guarantee), and a record comes
  into being only in the step that receives its list, which carries the list as its event.
\<close>

lemma dc_g3_record_received:
  assumes "removal.reachable_state local shared"
    and "removal_records local key = Some record"
  shows "(removal_list_blobs record, removal_list_containers record) \<in> removal_received local"
  using removal_guarantee_holds[OF assms(1)] assms(2)
  by (auto simp: removal_guarantee_def removal_records_received_def)

lemma dc_g3_created_by_receive:
  assumes "removal_step local shared event local' shared'"
    and "removal_records local key = None"
    and "removal_records local' key = Some record"
  shows "\<exists>received_event. event = Some received_event
                          \<and> removal_event_list received_event = (removal_list_blobs record, removal_list_containers record)"
  using assms(1)
proof (cases rule: removal_step_cases)
  case (create blobs containers)
  from create(2) obtain new_key where "removal_records local new_key = None"
    and local': "local' = local\<lparr>
      removal_records  := (removal_records local)
         (new_key \<mapsto> \<lparr>
           removal_list_blobs      = blobs,
           removal_list_containers = containers,
           removal_blobs_left      = blobs,
           removal_containers_left = containers
         \<rparr>),
      removal_received := insert (blobs, containers) (removal_received local)
    \<rparr>"
    by (auto simp: removal_create_record_def)
  with assms(2,3) have "new_key = key"
    and "record = \<lparr>
      removal_list_blobs      = blobs,
      removal_list_containers = containers,
      removal_blobs_left      = blobs,
      removal_containers_left = containers
    \<rparr>"
    by (auto split: if_splits)
  with create(1) show ?thesis by auto
next
  case (remove removal_key blob_name)
  with assms(2,3) show ?thesis by (auto simp: removal_remove_blob_def split: if_splits)
next
  case (list_container removal_key container)
  with assms(2,3) show ?thesis by (auto simp: removal_list_container_def split: if_splits)
next
  case (abandon removal_key blobs containers)
  with assms(2,3) show ?thesis by (auto simp: removal_abandon_def split: if_splits)
next
  case (finish removal_key)
  with assms(2,3) show ?thesis by (auto simp: removal_finish_record_def split: if_splits)
qed

subsection \<open>The list is fixed\<close>

text \<open>
  A record's list never changes while it exists, and its work left never exceeds what it was given:
  the blobs left are among those it had left or those it finds in a container it still has to list,
  and the containers left only shrink. A record is replaced only when it is finished.
\<close>

lemma removal_record_fixed:
  assumes "removal_step local shared event local' shared'"
    and "removal_records local key = Some record"
    and "removal_records local' key = Some record'"
  shows "removal_list_blobs record' = removal_list_blobs record
         \<and> removal_list_containers record' = removal_list_containers record
         \<and> removal_blobs_left record'
             \<subseteq> removal_blobs_left record
               \<union> container_blobs (removal_store shared) (removal_containers_left record)
         \<and> removal_containers_left record' \<subseteq> removal_containers_left record"
  using assms(1)
proof (cases rule: removal_step_cases)
  case (create blobs containers)
  with assms(2,3) show ?thesis by (auto simp: removal_create_record_def split: if_splits)
next
  case (remove removal_key blob_name)
  with assms(2,3) show ?thesis by (auto simp: removal_remove_blob_def split: if_splits)
next
  case (list_container removal_key container)
  from list_container(2) obtain entry found repository_store'
    where has_entry: "removal_records local removal_key = Some entry"
    and pending: "container \<in> removal_containers_left entry"
    and listed: "(found, repository_store') \<in>
                   list_blobs_by_prefix
                       (\<lambda>blob_name index. blob_index blob_name = Some index)
                       container
                       (removal_store shared)"
    and local': "local' = local\<lparr>
                             removal_records := (removal_records local)
                               (removal_key \<mapsto> entry\<lparr>
                                 removal_blobs_left      := removal_blobs_left entry \<union> found,
                                 removal_containers_left := removal_containers_left entry - {container}
                               \<rparr>)
                           \<rparr>"
    by (auto simp: removal_list_container_def)
  from listed pending have "found \<subseteq> container_blobs (removal_store shared) (removal_containers_left entry)"
    by (auto simp: list_blobs_by_prefix_def container_blobs_def blobs_in_containers_def)
  with assms(2,3) has_entry local' show ?thesis by (auto split: if_splits)
next
  case (abandon removal_key blobs containers)
  from removal_abandon_effect[OF abandon(2)] obtain entry
    where "removal_records local removal_key = Some entry"
    and "local' = local\<lparr>
                      removal_records := (removal_records local)
                        (removal_key \<mapsto> entry\<lparr>
                          removal_blobs_left      := removal_blobs_left entry - blobs,
                          removal_containers_left := removal_containers_left entry - containers
                        \<rparr>)
                    \<rparr>"
    by blast
  with assms(2,3) show ?thesis by (auto split: if_splits)
next
  case (finish removal_key)
  with assms(2,3) show ?thesis by (auto simp: removal_finish_record_def split: if_splits)
qed

subsection \<open>DC-G6, local half: overlapping records are independent\<close>

text \<open>
  A removal step changes the store only at its blob, and changes no other record, the received lists
  or the view. Two records that name one blob keep their own copy of it, and whichever removes it
  first leaves the other with nothing to do to the store.
\<close>

lemma dc_g6_removal_frame:
  assumes "removal_remove_blob key blob_name local shared local' shared'"
  shows "other \<noteq> blob_name \<Longrightarrow> removal_store shared' other = removal_store shared other"
    and "other_key \<noteq> key \<Longrightarrow> removal_records local' other_key = removal_records local other_key"
    and "removal_received local' = removal_received local"
    and "removal_view shared' = removal_view shared"
proof -
  show "other \<noteq> blob_name \<Longrightarrow> removal_store shared' other = removal_store shared other"
    by (rule removal_remove_blob_effect[OF assms]) simp
  show "other_key \<noteq> key \<Longrightarrow> removal_records local' other_key = removal_records local other_key"
    by (rule removal_remove_blob_effect[OF assms]) simp
  show "removal_received local' = removal_received local"
    by (rule removal_remove_blob_effect[OF assms]) simp
  show "removal_view shared' = removal_view shared"
    by (rule removal_remove_blob_effect[OF assms]) simp
qed

text \<open>Removing a blob that is absent changes nothing in the store.\<close>

lemma dc_g6_remove_absent_blob:
  assumes "removal_remove_blob key blob_name local shared local' shared'"
    and "removal_store shared blob_name = None"
  shows "shared' = shared"
  using removal_remove_blob_effect[OF assms(1)] assms(2) by (auto simp: fun_upd_idem)

text \<open>
  Removing a blob that another record also names: after the removal, the other record still has the
  blob left, and removing it there is a step that leaves the shared state as it is.
\<close>

lemma dc_g6_shared_blob_second_removal:
  assumes "removal_remove_blob key blob_name local shared local' shared'"
    and "removal_records local other_key = Some other_entry"
    and "other_key \<noteq> key"
    and "blob_name \<in> removal_blobs_left other_entry"
  shows "removal_records local' other_key = Some other_entry"
    and "removal_store shared' blob_name = None"
    and "removal_remove_blob other_key blob_name local' shared' local'' shared'' \<Longrightarrow>
           shared'' = shared'"
proof -
  from dc_g6_removal_frame(2)[OF assms(1) assms(3)] assms(2)
  show "removal_records local' other_key = Some other_entry" by simp
next
  show "removal_store shared' blob_name = None"
    by (rule removal_remove_blob_effect[OF assms(1)]) simp
next
  assume second: "removal_remove_blob other_key blob_name local' shared' local'' shared''"
  have "removal_store shared' blob_name = None"
    by (rule removal_remove_blob_effect[OF assms(1)]) simp
  from dc_g6_remove_absent_blob[OF second this] show "shared'' = shared'" .
qed

lemma blob_removals_commute:
  "repository_store(blob_1 := None, blob_2 := None) = repository_store(blob_2 := None, blob_1 := None)"
  by (auto simp: fun_eq_iff)

text \<open>
  Removals of two different records commute: the same two blob removals, in the other order, are
  steps of the same records and reach the same state.
\<close>

lemma dc_g6_removals_commute:
  assumes first: "removal_remove_blob key_1 blob_1 local shared local_1 shared_1"
    and second: "removal_remove_blob key_2 blob_2 local_1 shared_1 local_12 shared_12"
    and "key_1 \<noteq> key_2"
  shows "\<exists>local_2 shared_2.
    removal_remove_blob key_2 blob_2 local shared local_2 shared_2
    \<and> removal_remove_blob key_1 blob_1 local_2 shared_2 local_12 shared_12"
proof -
  from removal_remove_blob_effect[OF first] obtain entry_1
    where entry_1: "removal_records local key_1 = Some entry_1"
    and member_1: "blob_1 \<in> removal_blobs_left entry_1"
    and local_1: "local_1 = local\<lparr>
                              removal_records := (removal_records local)
                                (key_1 \<mapsto> entry_1\<lparr>removal_blobs_left := removal_blobs_left entry_1 - {blob_1}\<rparr>)
                            \<rparr>"
    and shared_1: "shared_1 = shared\<lparr>removal_store := (removal_store shared)(blob_1 := None)\<rparr>" .
  from removal_remove_blob_effect[OF second] obtain entry_2
    where entry_2': "removal_records local_1 key_2 = Some entry_2"
    and member_2: "blob_2 \<in> removal_blobs_left entry_2"
    and local_12: "local_12 = local_1\<lparr>
                                removal_records := (removal_records local_1)
                                  (key_2 \<mapsto> entry_2\<lparr>removal_blobs_left := removal_blobs_left entry_2 - {blob_2}\<rparr>)
                              \<rparr>"
    and shared_12: "shared_12 = shared_1\<lparr>removal_store := (removal_store shared_1)(blob_2 := None)\<rparr>" .
  from entry_2' local_1 assms(3) have entry_2: "removal_records local key_2 = Some entry_2" by simp
  let ?local_2 = "local\<lparr>
                      removal_records := (removal_records local)
                        (key_2 \<mapsto> entry_2\<lparr>removal_blobs_left := removal_blobs_left entry_2 - {blob_2}\<rparr>)
                    \<rparr>"
  let ?shared_2 = "shared\<lparr>removal_store := (removal_store shared)(blob_2 := None)\<rparr>"
  have step_2: "removal_remove_blob key_2 blob_2 local shared ?local_2 ?shared_2"
    using entry_2 member_2
    by (auto simp: removal_remove_blob_def delete_blobs_ignoring_if_not_exists_def delete_blobs_effect_def
        fun_upd_def)
  have step_1: "removal_remove_blob key_1 blob_1 ?local_2 ?shared_2 local_12 shared_12"
  proof -
    from entry_1 assms(3) have "removal_records ?local_2 key_1 = Some entry_1" by simp
    moreover have "local_12 = ?local_2\<lparr>
                      removal_records := (removal_records ?local_2)
                        (key_1 \<mapsto> entry_1\<lparr>removal_blobs_left := removal_blobs_left entry_1 - {blob_1}\<rparr>)
                    \<rparr>"
      using local_12 local_1 assms(3) by (auto simp: fun_upd_twist)
    moreover have "shared_12 = ?shared_2\<lparr>removal_store := (removal_store ?shared_2)(blob_1 := None)\<rparr>"
      using shared_12 shared_1 by (simp add: blob_removals_commute)
    ultimately show ?thesis using member_1
      by (auto simp: removal_remove_blob_def delete_blobs_ignoring_if_not_exists_def delete_blobs_effect_def
          fun_upd_def)
  qed
  from step_2 step_1 show ?thesis by blast
qed

end

end
