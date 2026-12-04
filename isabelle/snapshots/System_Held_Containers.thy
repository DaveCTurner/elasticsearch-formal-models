theory System_Held_Containers
  imports System_Held_Generations
begin

text \<open>
  What the tails of the removal component add to their lists of blobs and containers, and the container side of the held generations: K2c, the container of a held generation is not one a removal is dropping, and K3c, the containers a delete is going to hand over are not those of a held generation. Also the generations a delete holds once it is done.
\<close>

section \<open>The shapes of the steps that move the tails\<close>

lemma removal_step_shape:
  assumes step: "system_step participants sys sys'"
  shows "system_removal sys' = system_removal sys
         \<or> (\<exists>rem_after shared_after.
              system_removal.removal_step
                  (system_removal sys)
                  (removal_shared_of sys)
                  None
                  rem_after
                  shared_after
              \<and> system_removal sys' = rem_after
              \<and> system_sip sys' = system_sip sys
              \<and> system_common sys' = removal_inject shared_after (system_common sys))
         \<or> (\<exists>request finalize_after rem_after.
              finalizer_step
                  (system_finalize sys)
                  (finalize_view (system_common sys))
                  (Some (Cleanup_emitted request))
                  finalize_after
                  (finalize_view (system_common sys))
              \<and> system_removal.removal_step
                    (system_removal sys)
                    (removal_shared_of sys)
                    (Some (Finalize_list_received request))
                    rem_after
                    (removal_shared_of sys)
              \<and> system_removal sys' = rem_after
              \<and> system_finalize sys' = finalize_after
              \<and> system_common sys' = system_common sys
              \<and> system_sip sys' = system_sip sys
              \<and> system_delete sys' = system_delete sys)
         \<or> (\<exists>request delete_after rem_after.
              delete_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  (Some (Removal_emitted request))
                  delete_after
                  (delete_view (system_common sys))
              \<and> system_removal.removal_step
                    (system_removal sys)
                    (removal_shared_of sys)
                    (Some (Delete_list_received request))
                    rem_after
                    (removal_shared_of sys)
              \<and> system_removal sys' = rem_after
              \<and> system_delete sys' = delete_after
              \<and> system_common sys' = system_common sys
              \<and> system_sip sys' = system_sip sys
              \<and> system_finalize sys' = system_finalize sys)
         \<or> (\<exists>old blobs containers rem_after.
              repository_cleanup_ready sys old
              \<and> repository_cleanup_removals
                    (system_store (system_common sys))
                    old
                    (safe_generation (system_sip sys))
                    (held_indices (system_sip sys))
                =
                 (blobs, containers)
              \<and> system_removal.removal_step
                    (system_removal sys)
                    (removal_shared_of sys)
                    (Some (Delete_list_received (Delete_cleanup_list blobs containers)))
                    rem_after
                    (removal_shared_of sys)
              \<and> system_removal sys' = rem_after
              \<and> system_common sys' = system_common sys
              \<and> system_sip sys' = system_sip sys
              \<and> system_finalize sys' = system_finalize sys
              \<and> system_delete sys' = system_delete sys)"
proof (cases "Removal_component \<in> participants")
  case False
  from system_step_frame_locals[OF step] False show ?thesis by simp
next
  case True
  from step True show ?thesis by (cases rule: system_step.cases) auto
qed


section \<open>What one step of a tail adds to its blobs\<close>

definition record_containers :: "removal_local \<Rightarrow> nat \<Rightarrow> index_id set"
  where "record_containers local key =
    (case removal_records local key of None \<Rightarrow> {} | Some entry \<Rightarrow> removal_containers_left entry)"

lemma removal_remove_blob_added:
  assumes "system_removal.removal_remove_blob key0 blob0 local shared local' shared'"
    and "removal_records local' key = Some entry" and "blob_name \<in> removal_blobs_left entry"
  shows "\<exists>entry0. removal_records local key = Some entry0 \<and> blob_name \<in> removal_blobs_left entry0"
  using assms unfolding system_removal.removal_remove_blob_def
  by (auto split: if_splits)

lemma removal_abandon_added:
  assumes "system_removal.removal_abandon key0 blobs0 containers0 local shared local' shared'"
    and "removal_records local' key = Some entry" and "blob_name \<in> removal_blobs_left entry"
  shows "\<exists>entry0. removal_records local key = Some entry0 \<and> blob_name \<in> removal_blobs_left entry0"
  using assms unfolding system_removal.removal_abandon_def
  by (auto split: if_splits)

lemma removal_finish_added:
  assumes "system_removal.removal_finish_record key0 local shared local' shared'"
    and "removal_records local' key = Some entry" and "blob_name \<in> removal_blobs_left entry"
  shows "\<exists>entry0. removal_records local key = Some entry0 \<and> blob_name \<in> removal_blobs_left entry0"
  using assms unfolding system_removal.removal_finish_record_def
  by (auto split: if_splits)

lemma removal_list_container_added:
  assumes "system_removal.removal_list_container key0 container local shared local' shared'"
    and "removal_records local' key = Some entry" and "blob_name \<in> removal_blobs_left entry"
  shows "(\<exists>entry0. removal_records local key = Some entry0 \<and> blob_name \<in> removal_blobs_left entry0)
         \<or> blob_name \<in> blobs_in_containers (record_containers local key)"
  using assms
  unfolding system_removal.removal_list_container_def record_containers_def
proof (elim exE conjE)
  fix found repository_store' old_record
  assume rec0: "removal_records local key0 = Some old_record"
    and container: "container \<in> removal_containers_left old_record"
    and listed: "(found, repository_store') \<in> list_blobs_by_prefix
                                                  (\<lambda>blob_name index. blob_index blob_name = Some index)
                                                  container
                                                  (removal_store shared)"
    and local': "local' = local\<lparr>removal_records := (removal_records local)
                    (key0 \<mapsto> old_record\<lparr>
                      removal_blobs_left      := removal_blobs_left old_record \<union> found,
                      removal_containers_left := removal_containers_left old_record - {container}
                    \<rparr>)\<rparr>"
    and entry: "removal_records local' key = Some entry"
    and member: "blob_name \<in> removal_blobs_left entry"
  show "(\<exists>entry0. removal_records local key = Some entry0 \<and> blob_name \<in> removal_blobs_left entry0)
        \<or> blob_name \<in> blobs_in_containers
              (case removal_records local key of None \<Rightarrow> {} | Some entry \<Rightarrow> removal_containers_left entry)"
  proof (cases "key = key0")
    case False
    with entry local' member show ?thesis by auto
  next
    case True
    with entry local' have "entry = old_record\<lparr>
      removal_blobs_left      := removal_blobs_left old_record \<union> found,
      removal_containers_left := removal_containers_left old_record - {container}
    \<rparr>"
      by simp
    with member have "blob_name \<in> removal_blobs_left old_record \<or> blob_name \<in> found" by simp
    then show ?thesis
    proof
      assume "blob_name \<in> removal_blobs_left old_record"
      with rec0 True show ?thesis by auto
    next
      assume "blob_name \<in> found"
      from list_blobs_by_prefix_response[OF listed] this
      have "blob_index blob_name = Some container" by simp
      with rec0 True container show ?thesis by (auto simp: blobs_in_containers_def)
    qed
  qed
qed

lemma removal_none_added:
  assumes "system_removal.removal_step local shared None local' shared'"
    and "removal_records local' key = Some entry" and "blob_name \<in> removal_blobs_left entry"
  shows "(\<exists>entry0. removal_records local key = Some entry0 \<and> blob_name \<in> removal_blobs_left entry0)
         \<or> blob_name \<in> blobs_in_containers (record_containers local key)"
  using assms(1)
  unfolding system_removal.removal_step_def
proof (elim disjE conjE exE)
  fix blobs assume "None = Some (Finalize_list_received (Cleanup_list blobs))" then show ?thesis by simp
next
  fix blobs containers assume "None = Some (Delete_list_received (Delete_cleanup_list blobs containers))"
  then show ?thesis by simp
next
  fix key1 blob1
  assume "system_removal.removal_remove_blob key1 blob1 local shared local' shared'"
  from removal_remove_blob_added[OF this assms(2,3)]
  show ?thesis by blast
next
  fix key1 container1
  assume "system_removal.removal_list_container key1 container1 local shared local' shared'"
  from removal_list_container_added[OF this assms(2,3)]
  show ?thesis by blast
next
  fix key1 blobs1 containers1
  assume "system_removal.removal_abandon key1 blobs1 containers1 local shared local' shared'"
  from removal_abandon_added[OF this assms(2,3)] show ?thesis by blast
next
  fix key1
  assume "system_removal.removal_finish_record key1 local shared local' shared'"
  from removal_finish_added[OF this assms(2,3)] show ?thesis by blast
qed


fun event_blobs :: "removal_event \<Rightarrow> blob_name set"
  where "event_blobs (Finalize_list_received (Cleanup_list blobs)) = blobs"
  | "event_blobs (Delete_list_received (Delete_cleanup_list blobs containers)) = blobs"

lemma removal_create_added:
  assumes "system_removal.removal_step local shared (Some event) local' shared'"
    and "removal_records local' key = Some entry" and "blob_name \<in> removal_blobs_left entry"
  shows "(\<exists>entry0. removal_records local key = Some entry0 \<and> blob_name \<in> removal_blobs_left entry0)
         \<or> blob_name \<in> event_blobs event"
  using assms(1)
  unfolding system_removal.removal_step_def system_removal.removal_create_record_def
proof (elim disjE conjE exE)
  fix blobs key1
  assume "Some event = Some (Finalize_list_received (Cleanup_list blobs))"
    and "local' = local\<lparr>
      removal_records  := (removal_records local)(key1 \<mapsto> \<lparr>
        removal_list_blobs      = blobs,
        removal_list_containers = {},
        removal_blobs_left      = blobs,
        removal_containers_left = {}
      \<rparr>),
      removal_received := insert (blobs, {}) (removal_received local)
    \<rparr>"
  with assms(2,3) show ?thesis by (cases "key = key1") auto
next
  fix blobs containers key1
  assume "Some event = Some (Delete_list_received (Delete_cleanup_list blobs containers))"
    and "local' = local\<lparr>
      removal_records  := (removal_records local)(key1 \<mapsto> \<lparr>
        removal_list_blobs      = blobs,
        removal_list_containers = containers,
        removal_blobs_left      = blobs,
        removal_containers_left = containers
      \<rparr>),
      removal_received := insert (blobs, containers) (removal_received local)
    \<rparr>"
  with assms(2,3) show ?thesis by (cases "key = key1") auto
next
  fix key1 blob1 assume "Some event = None" then show ?thesis by simp
next
  fix key1 container1 assume "Some event = None" then show ?thesis by simp
next
  fix key1 blobs1 containers1 assume "Some event = None" then show ?thesis by simp
next
  fix key1 assume "Some event = None" then show ?thesis by simp
qed

lemma generation_blobs_index:
  assumes "blob_name \<in> generation_blobs store index shard uuid"
  shows "blob_index blob_name = Some index"
  using assms
  by (auto simp: generation_blobs_def blob_children_def stored_data_blobs_def
      split: option.splits blob_content.splits)

section \<open>The containers and the pending lists\<close>

definition link_held_containers :: "system \<Rightarrow> bool"
  where "link_held_containers sys =
    (\<forall>key entry index shard uuid. removal_records (system_removal sys) key = Some entry
       \<longrightarrow> held_generation sys index shard uuid
       \<longrightarrow> index \<notin> removal_containers_left entry)"

definition pending_blobs :: "system \<Rightarrow> blob_name set"
  where "pending_blobs sys =
    (case system_finalize sys of
       Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list) \<Rightarrow> cleanup_list
     | _ \<Rightarrow> {})
    \<union> (case system_delete sys of
         Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> fst removals
       | _ \<Rightarrow> {})"

definition pending_containers :: "system \<Rightarrow> index_id set"
  where "pending_containers sys =
    (case system_delete sys of
       Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> snd removals
     | _ \<Rightarrow> {})"

definition link_held_pending :: "system \<Rightarrow> bool"
  where "link_held_pending sys =
    (\<forall>index shard uuid. held_generation sys index shard uuid
       \<longrightarrow> pending_blobs sys \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}
         \<and> index \<notin> pending_containers sys)"

lemma link_held_unlisted_step:
  assumes guarantee: "system_guarantee sys" and typed: "link_store_typed sys"
    and held_ok: "link_held_ok sys" and unlisted: "link_held_unlisted sys"
    and containers: "link_held_containers sys" and pending: "link_held_pending sys"
    and step: "system_step participants sys sys'"
  shows "link_held_unlisted sys'"
  using removal_step_shape[OF step]
proof (elim disjE exE conjE)
  assume same: "system_removal sys' = system_removal sys"
  show ?thesis
    by (rule link_held_unlisted_general[OF guarantee typed held_ok unlisted step, where added = "\<lambda>key. {}"])
       (use same in auto)
next
  fix rem_after shared_after
  assume rstep: "system_removal.removal_step
                     (system_removal sys)
                     (removal_shared_of sys)
                     None
                     rem_after
                     shared_after"
    and rem': "system_removal sys' = rem_after" and sip: "system_sip sys' = system_sip sys"
  show ?thesis
  proof (rule link_held_unlisted_general[OF guarantee typed held_ok unlisted step,
        where added = "\<lambda>key. blobs_in_containers (record_containers (system_removal sys) key)"])
    fix key entry blob_name
    assume "removal_records (system_removal sys') key = Some entry" "blob_name \<in> removal_blobs_left entry"
    from removal_none_added[OF rstep] this[unfolded rem']
    show "(\<exists>entry0. removal_records (system_removal sys) key = Some entry0
                    \<and> blob_name \<in> removal_blobs_left entry0)
          \<or> blob_name \<in> blobs_in_containers (record_containers (system_removal sys) key)" by blast
  next
    fix key index shard uuid
    assume held': "held_generation sys' index shard uuid"
    then have held: "held_generation sys index shard uuid" using sip by (simp add: held_generation_def)
    show "blobs_in_containers (record_containers (system_removal sys) key)
          \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}"
    proof (rule Int_emptyI)
      fix blob_name
      assume in_containers: "blob_name \<in> blobs_in_containers (record_containers (system_removal sys) key)"
        and member: "blob_name \<in> generation_blobs
                                     (system_store (system_common sys'))
                                     index
                                     shard
                                     uuid"
      from generation_blobs_index[OF member] in_containers
      have "index \<in> record_containers (system_removal sys) key" by (auto simp: blobs_in_containers_def)
      then obtain entry where entry: "removal_records (system_removal sys) key = Some entry"
        and "index \<in> removal_containers_left entry"
        by (auto simp: record_containers_def split: option.splits)
      with containers[unfolded link_held_containers_def, rule_format, OF entry held]
      show False by blast
    qed
  qed
next
  fix request finalize_after rem_after
  assume fstep: "finalizer_step
                     (system_finalize sys)
                     (finalize_view (system_common sys))
                     (Some (Cleanup_emitted request))
                     finalize_after
                     (finalize_view (system_common sys))"
    and rstep: "system_removal.removal_step
                    (system_removal sys)
                    (removal_shared_of sys)
                    (Some (Finalize_list_received request))
                    rem_after
                    (removal_shared_of sys)"
    and rem': "system_removal sys' = rem_after" and common: "system_common sys' = system_common sys"
    and sip: "system_sip sys' = system_sip sys"
  obtain blobs where request: "request = Cleanup_list blobs" by (cases request)
  from finalizer_step_cleanup_emitted[OF fstep[unfolded request]]
  obtain snapshot_id expected existing new_data published
    where position: "system_finalize sys = Some (Emit_cleanup_list
                                                     snapshot_id
                                                     expected
                                                     existing
                                                     new_data
                                                     published
                                                     blobs)"
    by blast
  show ?thesis
  proof (rule link_held_unlisted_general[OF guarantee typed held_ok unlisted step, where added = "\<lambda>key. blobs"])
    fix key entry blob_name
    assume "removal_records (system_removal sys') key = Some entry" "blob_name \<in> removal_blobs_left entry"
    from removal_create_added[OF rstep[unfolded request]] this[unfolded rem']
    show
      "(\<exists>entry0. removal_records (system_removal sys) key = Some entry0
                 \<and> blob_name \<in> removal_blobs_left entry0)
       \<or> blob_name \<in> blobs" by auto
  next
    fix key index shard uuid
    assume held': "held_generation sys' index shard uuid"
    then have held: "held_generation sys index shard uuid" using sip by (simp add: held_generation_def)
    from pending held have "pending_blobs sys \<inter> generation_blobs
                                                    (system_store (system_common sys))
                                                    index
                                                    shard
                                                    uuid
                            =
                             {}"
      by (simp add: link_held_pending_def)
    with position show "blobs \<inter> generation_blobs
                                    (system_store (system_common sys'))
                                    index
                                    shard
                                    uuid
                        =
                         {}"
      by (auto simp: pending_blobs_def common)
  qed
next
  fix request delete_after rem_after
  assume dstep: "delete_step
                     (system_delete sys)
                     (delete_view (system_common sys))
                     (Some (Removal_emitted request))
                     delete_after
                     (delete_view (system_common sys))"
    and rstep: "system_removal.removal_step
                    (system_removal sys)
                    (removal_shared_of sys)
                    (Some (Delete_list_received request))
                    rem_after
                    (removal_shared_of sys)"
    and rem': "system_removal sys' = rem_after" and common: "system_common sys' = system_common sys"
    and sip: "system_sip sys' = system_sip sys"
  obtain blobs containers where request: "request = Delete_cleanup_list blobs containers" by (cases request)
  from delete_step_removal_emitted[OF dstep[unfolded request]]
  obtain run rewrite_map new_data published
    where position: "system_delete sys = Some (Emit_removal_list
                                                   run
                                                   rewrite_map
                                                   new_data
                                                   published
                                                   (blobs, containers))"
    by blast
  show ?thesis
  proof (rule link_held_unlisted_general[OF guarantee typed held_ok unlisted step, where added = "\<lambda>key. blobs"])
    fix key entry blob_name
    assume "removal_records (system_removal sys') key = Some entry" "blob_name \<in> removal_blobs_left entry"
    from removal_create_added[OF rstep[unfolded request]] this[unfolded rem']
    show
      "(\<exists>entry0. removal_records (system_removal sys) key = Some entry0
                 \<and> blob_name \<in> removal_blobs_left entry0)
       \<or> blob_name \<in> blobs" by auto
  next
    fix key index shard uuid
    assume held': "held_generation sys' index shard uuid"
    then have held: "held_generation sys index shard uuid" using sip by (simp add: held_generation_def)
    from pending held have "pending_blobs sys \<inter> generation_blobs
                                                    (system_store (system_common sys))
                                                    index
                                                    shard
                                                    uuid
                            =
                             {}"
      by (simp add: link_held_pending_def)
    with position show "blobs \<inter> generation_blobs
                                    (system_store (system_common sys'))
                                    index
                                    shard
                                    uuid
                        =
                         {}"
      by (auto simp: pending_blobs_def common)
  qed
next
  fix old blobs containers rem_after
  assume ready: "repository_cleanup_ready sys old"
    and list: "repository_cleanup_removals
                   (system_store (system_common sys))
                   old
                   (safe_generation (system_sip sys))
                   (held_indices (system_sip sys))
               =
                (blobs, containers)"
    and rstep: "system_removal.removal_step
                    (system_removal sys)
                    (removal_shared_of sys)
                    (Some (Delete_list_received (Delete_cleanup_list blobs containers)))
                    rem_after
                    (removal_shared_of sys)"
    and rem': "system_removal sys' = rem_after" and common: "system_common sys' = system_common sys"
    and sip: "system_sip sys' = system_sip sys"
  show ?thesis
  proof (rule link_held_unlisted_general[OF guarantee typed held_ok unlisted step, where added = "\<lambda>key. blobs"])
    fix key entry blob_name
    assume "removal_records (system_removal sys') key = Some entry" "blob_name \<in> removal_blobs_left entry"
    from removal_create_added[OF rstep] this[unfolded rem']
    show
      "(\<exists>entry0. removal_records (system_removal sys) key = Some entry0
                 \<and> blob_name \<in> removal_blobs_left entry0)
       \<or> blob_name \<in> blobs" by auto
  next
    fix key index shard uuid
    assume "held_generation sys' index shard uuid"
    show "blobs \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}"
    proof (rule Int_emptyI)
      fix blob_name
      assume member: "blob_name \<in> blobs"
        and in_generation: "blob_name \<in> generation_blobs
                                            (system_store (system_common sys'))
                                            index
                                            shard
                                            uuid"
      from list member have "root_container_blob blob_name"
        by (auto simp: repository_cleanup_removals_def stale_root_blobs_def)
      with in_generation common show False
        by (cases blob_name) (auto simp: generation_blobs_def blob_children_def stored_data_blobs_def
            split: option.splits blob_content.splits)
    qed
  qed
qed


section \<open>The containers of the tails are not those of a held generation\<close>

fun event_containers :: "removal_event option \<Rightarrow> index_id set"
  where "event_containers (Some (Delete_list_received (Delete_cleanup_list blobs containers))) = containers"
  | "event_containers event = {}"

lemma removal_step_containers:
  assumes "system_removal.removal_step local shared event local' shared'"
    and "removal_records local' key = Some entry" and "index \<in> removal_containers_left entry"
  shows "(\<exists>entry0. removal_records local key = Some entry0 \<and> index \<in> removal_containers_left entry0)
         \<or> index \<in> event_containers event"
  using assms(1)
  unfolding system_removal.removal_step_def system_removal.removal_create_record_def
    system_removal.removal_remove_blob_def system_removal.removal_list_container_def
    system_removal.removal_abandon_def system_removal.removal_finish_record_def
proof (elim disjE conjE exE)
  fix blobs key1
  assume "event = Some (Finalize_list_received (Cleanup_list blobs))"
    and "local' = local\<lparr>
      removal_records  := (removal_records local)(key1 \<mapsto> \<lparr>
        removal_list_blobs      = blobs,
        removal_list_containers = {},
        removal_blobs_left      = blobs,
        removal_containers_left = {}
      \<rparr>),
      removal_received := insert (blobs, {}) (removal_received local)
    \<rparr>"
  with assms(2,3) show ?thesis by (cases "key = key1") auto
next
  fix blobs containers key1
  assume "event = Some (Delete_list_received (Delete_cleanup_list blobs containers))"
    and "local' = local\<lparr>
      removal_records  := (removal_records local)(key1 \<mapsto> \<lparr>
        removal_list_blobs      = blobs,
        removal_list_containers = containers,
        removal_blobs_left      = blobs,
        removal_containers_left = containers
      \<rparr>),
      removal_received := insert (blobs, containers) (removal_received local)
    \<rparr>"
  with assms(2,3) show ?thesis by (cases "key = key1") auto
next
  fix key1 blob1 old_record response store1
  assume "removal_records local key1 = Some old_record"
    and "local' = local\<lparr>removal_records := (removal_records local)
           (key1 \<mapsto> old_record\<lparr>removal_blobs_left := removal_blobs_left old_record - {blob1}\<rparr>)\<rparr>"
  with assms(2,3) show ?thesis by (cases "key = key1") auto
next
  fix key1 container1 old_record found store1
  assume "removal_records local key1 = Some old_record"
    and "local' = local\<lparr>removal_records := (removal_records local)
           (key1 \<mapsto> old_record\<lparr>
             removal_blobs_left      := removal_blobs_left old_record \<union> found,
             removal_containers_left := removal_containers_left old_record - {container1}
           \<rparr>)\<rparr>"
  with assms(2,3) show ?thesis by (cases "key = key1") auto
next
  fix key1 blobs1 containers1 old_record response store1
  assume "removal_records local key1 = Some old_record"
    and "local' = local\<lparr>removal_records := (removal_records local)
           (key1 \<mapsto> old_record\<lparr>
             removal_blobs_left      := removal_blobs_left old_record - blobs1,
             removal_containers_left := removal_containers_left old_record - containers1
           \<rparr>)\<rparr>"
  with assms(2,3) show ?thesis by (cases "key = key1") auto
next
  fix key1 old_record
  assume "removal_records local key1 = Some old_record"
    and "local' = local\<lparr>removal_records := (removal_records local)(key1 := None)\<rparr>"
  with assms(2,3) show ?thesis by (cases "key = key1") auto
qed

lemma link_held_containersD:
  assumes "link_held_containers sys" and "removal_records (system_removal sys) key = Some entry"
    and "held_generation sys index shard uuid"
  shows "index \<notin> removal_containers_left entry"
  using assms unfolding link_held_containers_def by blast

lemma link_held_containers_step:
  assumes guarantee: "system_guarantee sys" and containers: "link_held_containers sys"
    and pending: "link_held_pending sys" and dropping: "dropping_containers sys"
    and wellformed: "link_data_wellformed sys"
    and step: "system_step participants sys sys'"
  shows "link_held_containers sys'"
  unfolding link_held_containers_def
proof (intro allI impI)
  fix key entry index shard uuid
  assume entry': "removal_records (system_removal sys') key = Some entry"
    and held': "held_generation sys' index shard uuid"
  show "index \<notin> removal_containers_left entry"
  proof
    assume in': "index \<in> removal_containers_left entry"
    from removal_step_shape[OF step] show False
    proof (elim disjE exE conjE)
      assume same: "system_removal sys' = system_removal sys"
      from entry' same in' have entry: "removal_records (system_removal sys) key = Some entry" by simp
      have dropped: "index \<in> dropping sys"
        using entry in' by (auto simp: dropping_def removal_left_def ran_def)
      with dropping have not_live: "index \<notin> live_indices sys" by (simp add: dropping_containers_def)
      from held_step[OF step held'] show False
      proof (elim disjE exE conjE)
        assume "held_generation sys index shard uuid"
        with link_held_containersD[OF containers entry] in'
        show False by blast
      next
        fix snapshot_id history
        assume "system_shard sys (index, shard) = Some (Report_result
                                                            snapshot_id
                                                            index
                                                            shard
                                                            uuid
                                                            history)"
        then have "index \<in> shard_record_indices (system_shard sys)" by (auto simp: shard_record_indices_def)
        with not_live show False by (simp add: live_indices_def)
      next
        fix run rewrite_map new_data
        assume position: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                        run
                                                        rewrite_map
                                                        new_data)"
          and gen: "shard_generations new_data index shard = Some (Shard_generation uuid)"
          and "\<not> root_failing_operation (root_operation (system_root sys))"
        from wellformed position have "data_wellformed new_data"
          by (simp add: link_data_wellformed_def delete_data_wellformed_def)
        from data_wellformedD[OF this, of index shard] gen
        have "index \<in> data_indices new_data" by simp
        then have "index \<in> delete_indices (system_delete sys)" using position by (simp add: delete_indices_def)
        with not_live show False by (simp add: live_indices_def)
      qed
    next
      fix rem_after shared_after
      assume rstep: "system_removal.removal_step
                         (system_removal sys)
                         (removal_shared_of sys)
                         None
                         rem_after
                         shared_after"
        and rem': "system_removal sys' = rem_after" and sip: "system_sip sys' = system_sip sys"
      from entry' rem' have entry'': "removal_records rem_after key = Some entry" by simp
      from removal_step_containers[OF rstep entry'' in']
      obtain entry0 where
        "removal_records (system_removal sys) key = Some entry0" "index \<in> removal_containers_left entry0"
        by auto
      with held' sip have "held_generation sys index shard uuid" by (simp add: held_generation_def)
      with link_held_containersD[OF containers \<open>removal_records (system_removal sys) key = Some entry0\<close>]
        \<open>index \<in> removal_containers_left entry0\<close> show False by blast
    next
      fix request finalize_after rem_after
      assume rstep: "system_removal.removal_step
                         (system_removal sys)
                         (removal_shared_of sys)
                         (Some (Finalize_list_received request))
                         rem_after
                         (removal_shared_of sys)"
        and rem': "system_removal sys' = rem_after" and sip: "system_sip sys' = system_sip sys"
      from entry' rem' have entry'': "removal_records rem_after key = Some entry" by simp
      from removal_step_containers[OF rstep entry'' in']
      obtain entry0 where
        "removal_records (system_removal sys) key = Some entry0" "index \<in> removal_containers_left entry0"
        by (cases request) auto
      with held' sip have "held_generation sys index shard uuid" by (simp add: held_generation_def)
      with link_held_containersD[OF containers \<open>removal_records (system_removal sys) key = Some entry0\<close>]
        \<open>index \<in> removal_containers_left entry0\<close> show False by blast
    next
      fix request delete_after rem_after
      assume dstep: "delete_step
                         (system_delete sys)
                         (delete_view (system_common sys))
                         (Some (Removal_emitted request))
                         delete_after
                         (delete_view (system_common sys))"
        and rstep: "system_removal.removal_step
                        (system_removal sys)
                        (removal_shared_of sys)
                        (Some (Delete_list_received request))
                        rem_after
                        (removal_shared_of sys)"
        and rem': "system_removal sys' = rem_after" and sip: "system_sip sys' = system_sip sys"
      obtain blobs containers_list where request: "request = Delete_cleanup_list blobs containers_list"
        by (cases request)
      from delete_step_removal_emitted[OF dstep[unfolded request]]
      obtain run rewrite_map new_data published where
        position: "system_delete sys = Some (Emit_removal_list
                                                 run
                                                 rewrite_map
                                                 new_data
                                                 published
                                                 (blobs, containers_list))"
        by blast
      from held' sip have held: "held_generation sys index shard uuid" by (simp add: held_generation_def)
      from entry' rem' have entry'': "removal_records rem_after key = Some entry" by simp
      from removal_step_containers[OF rstep entry'' in']
      have "(\<exists>entry0. removal_records (system_removal sys) key = Some entry0
                      \<and> index \<in> removal_containers_left entry0)
            \<or> index \<in> containers_list"
        by (simp add: request)
      then show False
      proof
        assume "\<exists>entry0. removal_records (system_removal sys) key = Some entry0
                         \<and> index \<in> removal_containers_left entry0"
        then obtain entry0 where "removal_records (system_removal sys) key = Some entry0"
          "index \<in> removal_containers_left entry0" by blast
        with link_held_containersD[OF containers _ held]
        show False by blast
      next
        assume "index \<in> containers_list"
        with pending held position show False by (auto simp: link_held_pending_def pending_containers_def)
      qed
    next
      fix old blobs containers_list rem_after
      assume list: "repository_cleanup_removals
                        (system_store (system_common sys))
                        old
                        (safe_generation (system_sip sys))
                        (held_indices (system_sip sys))
                    =
                     (blobs, containers_list)"
        and rstep: "system_removal.removal_step
                        (system_removal sys)
                        (removal_shared_of sys)
                        (Some (Delete_list_received (Delete_cleanup_list blobs containers_list)))
                        rem_after
                        (removal_shared_of sys)"
        and rem': "system_removal sys' = rem_after" and sip: "system_sip sys' = system_sip sys"
      from held' sip have held: "held_generation sys index shard uuid" by (simp add: held_generation_def)
      from entry' rem' have entry'': "removal_records rem_after key = Some entry" by simp
      from removal_step_containers[OF rstep entry'' in']
      have "(\<exists>entry0. removal_records (system_removal sys) key = Some entry0
                      \<and> index \<in> removal_containers_left entry0)
            \<or> index \<in> containers_list"
        by simp
      then show False
      proof
        assume "\<exists>entry0. removal_records (system_removal sys) key = Some entry0
                         \<and> index \<in> removal_containers_left entry0"
        then obtain entry0 where "removal_records (system_removal sys) key = Some entry0"
          "index \<in> removal_containers_left entry0" by blast
        with link_held_containersD[OF containers _ held]
        show False by blast
      next
        assume "index \<in> containers_list"
        from cleanup_list_containers(2)[OF list this] held
        show False
          by (auto simp: held_generation_def held_indices_def)
      qed
    qed
  qed
qed


section \<open>After a delete is done, the master holds the generations of its new data only\<close>

lemma sip_delete_done_held:
  assumes step: "sip_step state (Some (Receive_delete_done reported)) state'"
    and queued: "executing_queued state" and held: "shard_held state' key some_generation"
  shows "repository_shard_generations state key = some_generation"
  using step
proof (cases rule: sip_step.cases)
  case (finish_delete_snapshots before deletion after)
  have executing: "executing_deletion (deletions state)"
    using finish_delete_snapshots by (auto simp: executing_deletion_def)
  with queued have all_queued: "\<forall>entry \<in> set (entries state). \<forall>key status.
      shards entry key = Some status \<longrightarrow> status = Shard_queued"
    unfolding executing_queued_def by blast
  have copy: "repository_shard_generations state' = repository_shard_generations state"
    using finish_delete_snapshots by (simp add: finish_delete_state_def fail_delete_state_def Let_def)
  have entries': "entries state' = start_queued_shards
                                       (inflight_generation (repository_shard_generations state) (entries state))
                                       {}
                                       (entries state)"
    using finish_delete_snapshots by (simp add: finish_delete_state_def fail_delete_state_def Let_def)
  from held_delete[OF entries' copy held]
  show ?thesis
  proof
    assume "shard_held state key some_generation"
    then show ?thesis using all_queued by (cases key) (fastforce simp: shard_held_def)
  qed simp
qed

text \<open>
  A delete that has committed and not yet reported has the master's copy of the shard generations
  equal to those of its new data: the commit set the copy, and nothing else writes it while the delete
  holds the write slot.
\<close>

definition link_report_copy :: "system \<Rightarrow> bool"
  where "link_report_copy sys =
    (\<forall>run rewrite_map new_data published removals.
       system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)
       \<longrightarrow> repository_shard_generations (system_sip sys) = delete_done_shard_generations new_data)"

lemma link_report_copy_initial:
  assumes "system_initial sys"
  shows "link_report_copy sys"
  using assms by (simp add: link_report_copy_def system_initial_def delete_initial_def)

lemma delete_step_report:
  assumes "delete_step local shared event local' shared'"
    and "local' = Some (Report_deleted run rewrite_map new_data published removals)"
  shows "local = Some (Report_deleted run rewrite_map new_data published removals)
         \<or> (local = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)
            \<and> (\<exists>preserved. event = Some (Delete_published (Published published) preserved)))"
  using assms
  by (auto simp: delete_step_def delete_report_done_def delete_list_root_blobs_def
      delete_read_old_data_def delete_list_index_containers_def delete_list_shard_def
      delete_read_shard_generation_def delete_write_shard_generation_def delete_start_def
      delete_send_write_index_gen_def delete_receive_published_def delete_emit_removal_list_def)

lemma system_step_report_origin:
  assumes "system_step participants sys sys'"
    and "system_delete sys' = Some (Report_deleted run rewrite_map new_data published removals)"
  shows "system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)
         \<or> (system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                          run
                                          rewrite_map
                                          new_data)
            \<and> sip_step
                  (system_sip sys)
                  (Some (Receive_delete_published published (delete_done_shard_generations new_data)))
                  (system_sip sys'))"
  using assms
proof (cases rule: system_step.cases)
  case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data
      delete_after publish_sip)
  from delete_step_report[OF root_publish_delete(4)] root_publish_delete(6) assms(2)
  show ?thesis using root_publish_delete by auto
qed (auto dest: delete_step_report delete_write_failed_not_some delete_fault_step_publish_failed)

lemma link_report_copy_step:
  assumes "system_guarantee sys" and "link_finalize_slot sys" and "link_delete_slot sys"
    and "link_report_copy sys" and "system_step participants sys sys'"
  shows "link_report_copy sys'"
  unfolding link_report_copy_def
proof (intro allI impI)
  fix run rewrite_map new_data published removals
  assume after: "system_delete sys' = Some (Report_deleted
                                                run
                                                rewrite_map
                                                new_data
                                                published
                                                removals)"
  from system_step_report_origin[OF assms(5) after]
  show
    "repository_shard_generations (system_sip sys') = delete_done_shard_generations new_data"
  proof
    assume before: "system_delete sys = Some (Report_deleted
                                                  run
                                                  rewrite_map
                                                  new_data
                                                  published
                                                  removals)"
    from assms(4)[unfolded link_report_copy_def, rule_format, OF before]
    have copy: "repository_shard_generations (system_sip sys) = delete_done_shard_generations new_data" .
    from system_step_copy_cases[OF assms(5)] show ?thesis
    proof (elim disjE exE conjE)
      assume "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
        "safe_generation (system_sip sys') = safe_generation (system_sip sys)"
      with copy show ?thesis by simp
    next
      fix snapshot_id reported expected existing new_data' finalize_after sip_after
      assume "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              new_data')"
      from slots_exclusive[OF assms(2,3) this _ before]
      show ?thesis by simp
    next
      fix reported run' rewrite_map' new_data' sip_after
      assume "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                            run'
                                            rewrite_map'
                                            new_data')"
      with before show ?thesis by simp
    next
      fix snapshot_id sip_after position
      assume pos: "system_finalize sys = Some position" and noemit: "\<not> finalize_position_emitting position"
      from slots_exclusive[OF assms(2,3) pos noemit before]
      show ?thesis by simp
    next
      fix candidate sip_after
      assume "sip_step (system_sip sys) (Some (Receive_root_resolved candidate)) sip_after"
        "system_sip sys' = sip_after"
      with sip_step_root_resolved copy show ?thesis by simp
    next
      assume "restarted sys sys'"
      with after show ?thesis by (simp add: restarted_def)
    qed
  next
    assume "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                          run
                                          rewrite_map
                                          new_data)
            \<and> sip_step
                  (system_sip sys)
                  (Some (Receive_delete_published published (delete_done_shard_generations new_data)))
                  (system_sip sys')"
    then show ?thesis using sip_step_delete_published_copy by blast
  qed
qed

lemma system_step_delete_report:
  assumes step: "system_step participants sys sys'"
    and before: "system_delete sys = Some (Report_deleted
                                               run
                                               rewrite_map
                                               new_data
                                               published
                                               removals)"
    and after: "system_delete sys' = Some (Emit_removal_list
                                               run
                                               rewrite_map
                                               new_data
                                               published
                                               removals)"
  shows "sip_step (system_sip sys) (Some (Receive_delete_done published)) (system_sip sys')
         \<and> system_common sys' = system_common sys"
  using step
proof (cases rule: system_step.cases)
  case (delete_report reported_generation reported_shards delete_after sip_after)
  have emit: "delete_after = Some (Emit_removal_list run rewrite_map new_data published removals)"
    using after delete_report(4) by simp
  from delete_step_emit[OF delete_report(2) emit] have gen: "reported_generation = published" by simp
  with delete_report(3,4) show ?thesis by simp
next
  case (delete_write_failed key delete_after shared_after sip_after)
  from dc_g3_failed_delete_ends[OF delete_write_failed(2)]
  have "delete_after = None" by simp
  with after delete_write_failed(4) show ?thesis by simp
next
  case (root_fail_answer_delete root_after run' rewrite_map' new_data' delete_after sip_after)
  from delete_fault_step_publish_failed[OF root_fail_answer_delete(4)]
  have "delete_after = None" by simp
  with after root_fail_answer_delete(6) show ?thesis by simp
next
  case master_takeover
  with after show ?thesis by (auto simp: system_takeover_def)
  next
  case full_cluster_restart
  with after show ?thesis by (auto simp: system_takeover_def)
qed (use before after in \<open>simp_all, (auto dest: delete_step_emit)+\<close>)


section \<open>The containers a delete is going to hand over are not those of a held generation\<close>

definition link_held_pending_containers :: "system \<Rightarrow> bool"
  where "link_held_pending_containers sys =
    (\<forall>index shard uuid. held_generation sys index shard uuid \<longrightarrow> index \<notin> pending_containers sys)"

lemma link_held_pending_containersD:
  "\<lbrakk> link_held_pending_containers sys; held_generation sys index shard uuid \<rbrakk>
   \<Longrightarrow> index \<notin> pending_containers sys"
  unfolding link_held_pending_containers_def by blast

lemma pending_containers_dropping: "pending_containers sys \<subseteq> dropping sys"
  by (auto simp: pending_containers_def dropping_def delete_dropped_def split: option.splits delete_position.splits)

lemma link_held_pending_containers_step:
  assumes guarantee: "system_guarantee sys" and pending: "link_held_pending_containers sys"
    and dropping: "dropping_containers sys" and wellformed: "link_data_wellformed sys"
    and report_copy: "link_report_copy sys"
    and step: "system_step participants sys sys'"
  shows "link_held_pending_containers sys'"
  unfolding link_held_pending_containers_def
proof (intro allI impI)
  fix index shard uuid
  assume held': "held_generation sys' index shard uuid"
  show "index \<notin> pending_containers sys'"
  proof (cases "\<exists>run rewrite_map new_data published removals.
      system_delete sys' = Some (Emit_removal_list run rewrite_map new_data published removals)")
  case False
    then have "pending_containers sys' = {}"
      by (auto simp: pending_containers_def split: option.splits delete_position.splits)
    then show ?thesis by simp
  next
    case True
    then obtain run rewrite_map new_data published removals where
      after: "system_delete sys' = Some (Emit_removal_list
                                             run
                                             rewrite_map
                                             new_data
                                             published
                                             removals)"
      by blast
    show ?thesis
    proof (cases "system_delete sys' = system_delete sys")
      case True
      with after have emit: "system_delete sys = Some (Emit_removal_list
                                                           run
                                                           rewrite_map
                                                           new_data
                                                           published
                                                           removals)"
        by simp
      from held_step[OF step held'] show ?thesis
      proof (elim disjE exE conjE)
        assume "held_generation sys index shard uuid"
        with link_held_pending_containersD[OF pending]
        show ?thesis
          using True by (simp add: pending_containers_def)
      next
        fix snapshot_id history
        assume "system_shard sys (index, shard) = Some (Report_result
                                                            snapshot_id
                                                            index
                                                            shard
                                                            uuid
                                                            history)"
        then have live: "index \<in> live_indices sys" by (auto simp: live_indices_def shard_record_indices_def)
        show ?thesis
        proof
          assume "index \<in> pending_containers sys'"
          then have "index \<in> pending_containers sys" using True by (simp add: pending_containers_def)
          with pending_containers_dropping dropping live
          show False
            by (auto simp: dropping_containers_def)
        qed
      next
        fix run1 rewrite_map1 new_data1
        assume "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run1
                                              rewrite_map1
                                              new_data1)"
          and "\<not> root_failing_operation (root_operation (system_root sys))"
        with emit show ?thesis by simp
      qed
    next
      case False
      have present: "system_delete sys' \<noteq> None" using after by simp
      from system_step_delete_move[OF step] False present
      obtain event shared' where
        dstep: "delete_step
                    (system_delete sys)
                    (delete_view (system_common sys))
                    event
                    (system_delete sys')
                    shared'"
        by blast
      from delete_step_emit[OF dstep after] have before:
        "system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)" by simp
      from system_step_delete_report[OF step before after]
      have sip: "sip_step (system_sip sys) (Some (Receive_delete_done published)) (system_sip sys')" by simp
      from guarantee have queued: "executing_queued (system_sip sys)"by (simp add: system_guarantee_def sip_guarantee_def)
      from held' have "shard_held (system_sip sys') (index, shard) (Shard_generation uuid)"by (simp add: held_generation_def)
      from sip_delete_done_held[OF sip queued this] report_copy[unfolded link_report_copy_def, rule_format, OF before]
      have "shard_generations new_data index shard = Some (Shard_generation uuid)"
        by (auto simp: delete_done_shard_generations_def split: option.splits)
      with wellformed before have in_data: "index \<in> data_indices new_data"using data_wellformedD[of new_data index shard]
        by (auto simp: link_data_wellformed_def delete_data_wellformed_def)
      from guarantee have dg: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"by (simp add: system_guarantee_def)
      from dg before have ok: "delete_position_ok (delete_view (system_common sys))
          (Report_deleted run rewrite_map new_data published removals)"unfolding delete_guarantee_def by blast
      then obtain preserved where "removals
                                   = delete_removals run rewrite_map new_data published preserved"by simp
                                                                                                         blast
                                                                                                         with
                                                                                                         in_data
                                                                                                         have "index \<notin> snd removals"
        by (auto simp: delete_removals_def removed_containers_def)
      with after show ?thesis by (simp add: pending_containers_def)
    qed
  qed
qed

section \<open>The initial state holds no generation (containers)\<close>

lemma link_held_containers_initial:
  assumes "system_initial sys"
  shows "link_held_containers sys"
  using held_generation_initial[OF assms] by (simp add: link_held_containers_def)

lemma link_held_pending_containers_initial:
  assumes "system_initial sys"
  shows "link_held_pending_containers sys"
  using held_generation_initial[OF assms] by (simp add: link_held_pending_containers_def)

end
