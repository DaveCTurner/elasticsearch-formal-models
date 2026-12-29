theory Dispatch_Safety
  imports ES_Handlers Netty_Contract.Decoder_Sound
begin

text \<open>
  Front door of ES_Model. The overview states @{text dispatch_safe}; the rest of the theory is its proof. Previous: ES_Handlers. Next: End_To_End.
\<close>

section \<open>Dispatch safety (C1')\<close>

text \<open>
  \<^bold>\<open>Overview.\<close> The headline is @{text dispatch_safe} (end of the theory). It combines
  \<^item> @{text decoder_sound_proved} (Netty_Contract): every complete decoded message is the profile's request at its position, for every segmentation and end flag, and the objects are well shaped;
  \<^item> the handler model @{text es_run} of ES_Handlers, which is a left-to-right fold of @{text es_step} over the decoder's objects;
  \<^item> an invariant @{text dispatch_invariant} over the fold: for the messages @{text ms} formed from the objects so far, the events say only what @{text dispatch_message_ok} allows for the message of their index
    (@{text dispatch_invariant_head}, @{text dispatch_invariant_content}, @{text dispatch_invariant_last}, @{text dispatch_invariant_stuck}; the fold is @{text dispatch_apply_handler_invariant}, @{text dispatch_run_invariant});
  \<^item> @{text msgs_count}: the decoder hands over at most one message more than the profile has requests (from the invariant of the decoder proof: the part of the output not yet closed is one message).
  Examples on small streams (GET, Content-Length POST, chunked, malformed, pipelined, incomplete, the shipped defect) are in ES_Handlers, as @{text es_summary} evaluations.
\<close>

subsection \<open>Grouping as a fold over the messages\<close>

definition dispatch_group_step :: \<open>decoded_message list \<Rightarrow> netty_http_object \<Rightarrow> decoded_message list\<close> where
  \<open>dispatch_group_step ms obj =
    (case obj of
       Netty_http_request_object h \<Rightarrow> ms @ [\<lparr> dm_head = h, dm_data = [], dm_trailers = [], dm_last = None \<rparr>]
     | Netty_http_content_object d \<Rightarrow>
         (if ms \<noteq> [] \<and> dm_last (last ms) = None then butlast ms @ [(last ms)\<lparr> dm_data := dm_data (last ms) @ d \<rparr>] else ms)
     | Netty_last_http_content_object d t res \<Rightarrow>
         (if ms \<noteq> [] \<and> dm_last (last ms) = None
          then butlast ms @ [(last ms)\<lparr> dm_data := dm_data (last ms) @ d, dm_trailers := t, dm_last := Some res \<rparr>] else ms))\<close>

lemma dispatch_group_step_request: \<open>dispatch_group_step ms (Netty_http_request_object h) = ms @ [\<lparr> dm_head = h, dm_data = [], dm_trailers = [], dm_last = None \<rparr>]\<close>
  by (simp add: dispatch_group_step_def)

lemma dispatch_group_step_content:
  \<open>dispatch_group_step ms (Netty_http_content_object d) =
    (if ms \<noteq> [] \<and> dm_last (last ms) = None then butlast ms @ [(last ms)\<lparr> dm_data := dm_data (last ms) @ d \<rparr>] else ms)\<close>
  by (simp add: dispatch_group_step_def)

lemma dispatch_group_step_last:
  \<open>dispatch_group_step ms (Netty_last_http_content_object d t res) =
    (if ms \<noteq> [] \<and> dm_last (last ms) = None
     then butlast ms @ [(last ms)\<lparr> dm_data := dm_data (last ms) @ d, dm_trailers := t, dm_last := Some res \<rparr>] else ms)\<close>
  by (simp add: dispatch_group_step_def)

lemma dispatch_group_step_group:
  \<open>foldl dispatch_group_step ms objs =
    (if ms \<noteq> [] \<and> dm_last (last ms) = None then butlast ms @ group_objects_from (Some (last ms)) objs else ms @ group_objects_from None objs)\<close>
proof (induction objs arbitrary: ms)
  case Nil
  then show ?case by (cases ms) simp_all
next
  case (Cons obj objs)
  show ?case
  proof (cases obj)
    case (Netty_http_request_object h)
    show ?thesis
      by (cases ms; cases \<open>dm_last (last ms)\<close>)
         (simp_all add: Netty_http_request_object dispatch_group_step_request Cons.IH)
  next
    case (Netty_http_content_object d)
    show ?thesis
      by (cases ms; cases \<open>dm_last (last ms)\<close>)
         (simp_all add: Netty_http_content_object dispatch_group_step_content Cons.IH)
  next
    case (Netty_last_http_content_object d t res)
    show ?thesis
      by (cases ms; cases \<open>dm_last (last ms)\<close>)
         (simp_all add: Netty_last_http_content_object dispatch_group_step_last Cons.IH)
  qed
qed

lemma group_objects_foldl: \<open>group_objects objs = foldl dispatch_group_step [] objs\<close>
  by (simp add: dispatch_group_step_group group_objects_def)

subsection \<open>Event bookkeeping\<close>

definition dispatch_indices :: \<open>es_event list \<Rightarrow> nat list\<close> where
  \<open>dispatch_indices evs = concat (map (\<lambda>e. case e of Es_dispatch i _ \<Rightarrow> [i] | _ \<Rightarrow> []) evs)\<close>

lemma dispatch_indices_append [simp]: \<open>dispatch_indices (a @ b) = dispatch_indices a @ dispatch_indices b\<close>
  by (simp add: dispatch_indices_def)

lemma es_data_append [simp]: \<open>es_data (a @ b) i = es_data a i @ es_data b i\<close>
  by (simp add: es_data_def)

lemma dispatch_indices_mem: \<open>i \<in> set (dispatch_indices evs) \<longleftrightarrow> (\<exists>h. Es_dispatch i h \<in> set evs)\<close>
  by (induction evs) (auto simp: dispatch_indices_def split: es_event.splits)

lemma es_data_Nil [simp]: \<open>es_data [] i = []\<close> by (simp add: es_data_def)

lemma es_data_single_dispatch [simp]: \<open>es_data [Es_dispatch j h] i = []\<close> by (simp add: es_data_def)
lemma es_data_cons: \<open>es_data (e # es) i = (case e of Es_body j d _ \<Rightarrow> (if j = i then d else []) | _ \<Rightarrow> []) @ es_data es i\<close>
  by (simp add: es_data_def)

lemma es_data_single_body: \<open>es_data [Es_body j d b] i = (if j = i then d else [])\<close> by (simp add: es_data_def)
lemma es_data_single_other [simp]:
  \<open>es_data [Es_bad_request j e] i = []\<close> \<open>es_data [Es_reject j] i = []\<close> \<open>es_data [Es_altered j] i = []\<close> \<open>es_data [Es_body_failed j e] i = []\<close>
  by (simp_all add: es_data_def)

subsection \<open>Header edits\<close>

lemma es_expect_not_te: \<open>\<not> es_is_expect netty_header_name_transfer_encoding\<close>
  unfolding es_is_expect_def es_name_expect_def by eval

lemma es_is_te_refl [simp]: \<open>es_is_te netty_header_name_transfer_encoding\<close>
  by (simp add: es_is_te_def netty_ascii_string_equals_ignore_case_def)

lemma es_edit_free_not_expect: \<open>es_edit_free nv \<Longrightarrow> \<not> es_is_expect (fst nv)\<close> by (simp add: es_edit_free_def)

lemma es_headers_remove_expect: \<open>netty_headers_remove hs es_name_expect = filter (\<lambda>nv. \<not> es_is_expect (fst nv)) hs\<close>
  by (simp add: netty_headers_remove_def es_is_expect_def)

lemma es_head_edit_no_expect:
  assumes \<open>\<forall>nv \<in> set (netty_req_headers r). \<not> es_is_expect (fst nv)\<close>
  shows \<open>es_head_edit r r\<close>
  using assms by (auto simp: es_head_edit_def)

lemma es_head_edit_remove_expect: \<open>es_head_edit r (r\<lparr> netty_req_headers := netty_headers_remove (netty_req_headers r) es_name_expect \<rparr>)\<close>
  unfolding es_head_edit_def es_headers_remove_expect
  by (auto simp: filter_filter es_edit_free_def intro: filter_cong)

lemma es_unchunk_filter:
  \<open>filter es_edit_free (es_empty_chunk_headers hs) = filter es_edit_free hs\<close>
proof -
  have f1: \<open>filter es_edit_free (filter (\<lambda>nv. \<not> es_is_te (fst nv)) hs) = filter es_edit_free hs\<close>
    by (induction hs) (auto simp: es_edit_free_def)
  have f2: \<open>filter es_edit_free (map (\<lambda>v. (netty_header_name_transfer_encoding, v)) vs) = []\<close> for vs
    by (induction vs) (simp_all add: es_edit_free_def)
  show ?thesis
    apply (simp add: es_empty_chunk_headers_def netty_headers_remove_def es_is_te_def[symmetric] f1 f2)
    by (induction hs) (auto simp: es_edit_free_def)
qed

lemma es_head_edit_trans_unchunk:
  assumes \<open>es_head_edit h0 r\<close>
  shows \<open>es_head_edit h0 (r\<lparr> netty_req_headers := es_empty_chunk_headers (netty_req_headers r) \<rparr>)\<close>
proof -
  let ?hs = \<open>netty_req_headers r\<close>
  have noexp: \<open>\<forall>nv \<in> set (es_empty_chunk_headers ?hs). \<not> es_is_expect (fst nv)\<close>
    using assms
    by (auto simp: es_head_edit_def es_empty_chunk_headers_def netty_headers_remove_def netty_headers_get_all_def es_is_te_def[symmetric] es_expect_not_te)
  have te: \<open>\<forall>nv \<in> set (es_empty_chunk_headers ?hs). es_is_te (fst nv) \<longrightarrow> (\<exists>n0. es_is_te n0 \<and> (n0, snd nv) \<in> set (netty_req_headers h0))\<close>
    using assms
    by (fastforce simp: es_head_edit_def es_empty_chunk_headers_def netty_headers_remove_def netty_headers_get_all_def es_is_te_def[symmetric])
  show ?thesis
    using assms es_unchunk_filter[of ?hs] noexp te by (simp add: es_head_edit_def)
qed

subsection \<open>The invariant\<close>

text \<open>
  @{text ms} is the ghost list of decoded messages (the fold @{const dispatch_group_step} over the objects consumed so far); message @{text i} is the one with index @{text i}, the number of heads before it.
  @{text dispatch_message_ok}: what the events of index @{text i} may say about the message @{text m}.
\<close>

definition dispatch_message_ok :: \<open>es_cfg \<Rightarrow> es_event list \<Rightarrow> nat \<Rightarrow> decoded_message \<Rightarrow> bool\<close> where
  \<open>dispatch_message_ok cfg evs i m \<longleftrightarrow>
    (\<forall>h. Es_dispatch i h \<in> set evs \<longrightarrow> netty_req_result (dm_head m) = Netty_decoder_success \<and> es_head_edit (dm_head m) h) \<and>
    (\<forall>e. Es_bad_request i e \<in> set evs \<longrightarrow> netty_req_result (dm_head m) = Netty_decoder_failure e) \<and>
    (Es_altered i \<in> set evs \<longrightarrow> netty_req_result (dm_head m) = Netty_decoder_success \<and> es_decoder_active (netty_req_headers (dm_head m))) \<and>
    ((\<exists>d b. Es_body i d b \<in> set evs) \<longrightarrow> (\<exists>h. Es_dispatch i h \<in> set evs)) \<and>
    (\<exists>r. dm_data m = es_data evs i @ r) \<and>
    (\<forall>d. Es_body i d True \<in> set evs \<longrightarrow> dm_last m \<noteq> None) \<and>
    (es_fix_failed_last cfg \<longrightarrow> (\<forall>d. Es_body i d True \<in> set evs \<longrightarrow> dm_complete m \<and> es_data evs i = dm_data m))\<close>

definition dispatch_invariant_core :: \<open>es_cfg \<Rightarrow> es_state \<Rightarrow> es_event list \<Rightarrow> decoded_message list \<Rightarrow> bool\<close> where
  \<open>dispatch_invariant_core cfg st evs ms \<longleftrightarrow>
    es_message_count st = length ms \<and> (\<forall>e \<in> set evs. es_event_index e < length ms) \<and> sorted_wrt (<) (dispatch_indices evs) \<and>
    (\<forall>i < length ms. dispatch_message_ok cfg evs i (ms ! i))\<close>

text \<open>
  The state of the pipeline for the last message (index @{text k}) while it is @{text alive}: not swallowed by the decompressor and not dropped by the content-size handler.
  Then its head succeeded, and either the empty-chunk handler still holds the (edited) head, and nothing has been delivered, or the head was dispatched, the body stream is open exactly while the message is open,
  and the delivered data is all of the message data (a closed message may have an undelivered failed last content).
\<close>

definition dispatch_live :: \<open>es_cfg \<Rightarrow> es_state \<Rightarrow> es_event list \<Rightarrow> decoded_message list \<Rightarrow> bool\<close> where
  \<open>dispatch_live cfg st evs ms \<longleftrightarrow>
    (\<not> es_decompressor_state st \<and> \<not> fst (es_content_size_state st) \<longrightarrow>
      netty_req_result (dm_head (last ms)) = Netty_decoder_success \<and>
      (\<exists>r. dm_data (last ms) = es_data evs (length ms - 1) @ r \<and> (dm_last (last ms) = None \<longrightarrow> r = [])) \<and>
      (case es_empty_chunk_state st of
         Some (j, r1) \<Rightarrow> j = length ms - 1 \<and> es_head_edit (dm_head (last ms)) r1 \<and> dm_last (last ms) = None \<and> dm_data (last ms) = [] \<and>
                         es_data evs (length ms - 1) = [] \<and> length ms - 1 \<notin> set (dispatch_indices evs)
       | None \<Rightarrow> length ms - 1 \<in> set (dispatch_indices evs) \<and> (es_pipelining_state st \<longleftrightarrow> dm_last (last ms) = None)))\<close>

definition dispatch_invariant :: \<open>es_cfg \<Rightarrow> es_state \<Rightarrow> es_event list \<Rightarrow> decoded_message list \<Rightarrow> bool\<close> where
  \<open>dispatch_invariant cfg st evs ms \<longleftrightarrow> dispatch_invariant_core cfg st evs ms \<and> (ms \<noteq> [] \<longrightarrow> dispatch_live cfg st evs ms)\<close>

lemma dispatch_invariant_init: \<open>dispatch_invariant cfg es_init [] []\<close>
  by (simp add: dispatch_invariant_def dispatch_invariant_core_def es_init_def dispatch_indices_def)

lemma dispatch_message_ok_fresh:
  assumes \<open>\<forall>e \<in> set evs. es_event_index e \<noteq> i\<close>
  shows \<open>dispatch_message_ok cfg (evs @ new) i m \<longleftrightarrow> dispatch_message_ok cfg new i m\<close>
proof -
  have d0: \<open>es_data evs i = []\<close>
    using assms by (induction evs) (auto simp: es_data_def split: es_event.splits)
  have a: \<open>\<And>h. Es_dispatch i h \<notin> set evs\<close> \<open>\<And>e. Es_bad_request i e \<notin> set evs\<close> \<open>Es_altered i \<notin> set evs\<close>
    \<open>\<And>d b. Es_body i d b \<notin> set evs\<close>
    using assms by force+
  show ?thesis unfolding dispatch_message_ok_def by (simp add: a d0)
qed

lemma dispatch_message_ok_old:
  assumes \<open>dispatch_message_ok cfg evs i m\<close> \<open>\<forall>e \<in> set new. es_event_index e \<noteq> i\<close>
  shows \<open>dispatch_message_ok cfg (evs @ new) i m\<close>
proof -
  have \<open>es_data new i = []\<close>
    using assms(2) by (induction new) (auto simp: es_data_def split: es_event.splits)
  with assms show ?thesis unfolding dispatch_message_ok_def by auto
qed

subsection \<open>Stage lemmas\<close>

abbreviation dispatch_request_object :: \<open>netty_http_request \<Rightarrow> netty_http_object\<close> where \<open>dispatch_request_object \<equiv> Netty_http_request_object\<close>

abbreviation dispatch_head_ok :: \<open>netty_http_request \<Rightarrow> bool\<close> where \<open>dispatch_head_ok r \<equiv> (netty_req_result r = Netty_decoder_success)\<close>

lemma es_decompressor_step_req:
  assumes \<open>es_decompressor_step a (n, dispatch_request_object r) = (a', o1, e1)\<close>
  shows \<open>(dispatch_head_ok r \<and> es_decoder_active (netty_req_headers r) \<and> a' \<and> o1 = None \<and> e1 = [Es_altered n]) \<or>
         (\<not> (dispatch_head_ok r \<and> es_decoder_active (netty_req_headers r)) \<and> \<not> a' \<and> o1 = Some (n, dispatch_request_object r) \<and> e1 = [])\<close>
  using assms by (auto simp: es_decompressor_step_def split: if_splits)

lemma es_decompressor_step_oth:
  assumes \<open>\<forall>r. obj \<noteq> dispatch_request_object r\<close> \<open>es_decompressor_step a (n, obj) = (a', o1, e1)\<close>
  shows \<open>a' = a \<and> e1 = [] \<and> o1 = (if a then None else Some (n, obj))\<close>
  using assms by (cases obj) (auto simp: es_decompressor_step_def)

lemma es_expect_none: \<open>es_expect_value hs = None \<Longrightarrow> \<forall>nv \<in> set hs. \<not> es_is_expect (fst nv)\<close>
  unfolding es_expect_value_def netty_headers_get_all_def es_is_expect_def
  by (auto split: list.splits simp: filter_empty_conv)

lemma es_head_edit_if_none: \<open>es_expect_value (netty_req_headers r) = None \<Longrightarrow> es_head_edit r r\<close>
  by (rule es_head_edit_no_expect[OF es_expect_none])

lemma es_content_size_step_req:
  assumes \<open>es_content_size_step cfg stt (n, dispatch_request_object r) = (st', o2, e2)\<close>
  shows \<open>(\<not> dispatch_head_ok r \<and> st' = (True, snd stt) \<and> o2 = Some (n, dispatch_request_object r) \<and> e2 = []) \<or>
         (dispatch_head_ok r \<and> fst st' \<and> o2 = None \<and> e2 = [Es_reject n]) \<or>
         (dispatch_head_ok r \<and> st' = (False, 0) \<and> e2 = [] \<and> (\<exists>r'. o2 = Some (n, dispatch_request_object r') \<and> es_head_edit r r'))\<close>
  using assms
  by (cases stt)
     (auto simp: es_content_size_step_def es_content_size_head_def es_head_edit_if_none es_head_edit_remove_expect split: if_splits option.splits)

lemma es_content_size_step_oth:
  assumes \<open>\<forall>r. obj \<noteq> dispatch_request_object r\<close> \<open>es_content_size_step cfg stt (n, obj) = (st', o2, e2)\<close>
  shows \<open>(fst stt \<and> st' = stt \<and> o2 = None \<and> e2 = []) \<or>
         (\<not> fst stt \<and> fst st' \<and> o2 = None \<and> e2 = [Es_reject n]) \<or>
         (\<not> fst stt \<and> \<not> fst st' \<and> o2 = Some (n, obj) \<and> e2 = [])\<close>
  using assms by (cases stt; cases obj) (auto simp: es_content_size_step_def split: if_splits)

lemma es_empty_chunk_step_req:
  assumes \<open>es_empty_chunk_step held (n, dispatch_request_object r) = (ec', o3)\<close>
  shows \<open>(dispatch_head_ok r \<and> netty_is_transfer_encoding_chunked (netty_req_headers r) \<and> ec' = Some (n, r) \<and> o3 = []) \<or>
         (ec' = None \<and> o3 = [(n, dispatch_request_object r)])\<close>
  using assms by (auto simp: es_empty_chunk_step_def split: if_splits)

subsection \<open>Head step\<close>

definition dispatch_new_message :: \<open>netty_http_request \<Rightarrow> decoded_message\<close> where
  \<open>dispatch_new_message r = \<lparr> dm_head = r, dm_data = [], dm_trailers = [], dm_last = None \<rparr>\<close>

lemma dispatch_invariant_head_finish:
  assumes g: \<open>dispatch_invariant_core cfg st evs ms\<close>
    and new: \<open>\<forall>e \<in> set new. es_event_index e = length ms\<close> \<open>length (dispatch_indices new) \<le> 1\<close> \<open>\<forall>i \<in> set (dispatch_indices new). i = length ms\<close>
    and ok: \<open>dispatch_message_ok cfg new (length ms) (dispatch_new_message r)\<close>
    and n': \<open>es_message_count st' = Suc (length ms)\<close>
    and live: \<open>dispatch_live cfg st' (evs @ new) (ms @ [dispatch_new_message r])\<close>
  shows \<open>dispatch_invariant cfg st' (evs @ new) (ms @ [dispatch_new_message r])\<close>
proof -
  have g1: \<open>\<forall>e \<in> set evs. es_event_index e < length ms\<close> using g by (simp add: dispatch_invariant_core_def)
  have g2: \<open>sorted_wrt (<) (dispatch_indices evs)\<close> using g by (simp add: dispatch_invariant_core_def)
  have sb: \<open>sorted_wrt (<) (dispatch_indices new)\<close>
    using new(2) by (cases \<open>dispatch_indices new\<close>) auto
  have lt: \<open>\<forall>x \<in> set (dispatch_indices evs). \<forall>y \<in> set (dispatch_indices new). x < y\<close>
  proof (intro ballI)
    fix x y assume x: \<open>x \<in> set (dispatch_indices evs)\<close> and y: \<open>y \<in> set (dispatch_indices new)\<close>
    from x obtain h where \<open>Es_dispatch x h \<in> set evs\<close> by (auto simp: dispatch_indices_mem)
    with g1 have \<open>x < length ms\<close> by force
    with y new(3) show \<open>x < y\<close> by simp
  qed
  have mk: \<open>\<forall>i < length ms + 1. dispatch_message_ok cfg (evs @ new) i ((ms @ [dispatch_new_message r]) ! i)\<close>
  proof (intro allI impI)
    fix i assume i: \<open>i < length ms + 1\<close>
    show \<open>dispatch_message_ok cfg (evs @ new) i ((ms @ [dispatch_new_message r]) ! i)\<close>
    proof (cases \<open>i < length ms\<close>)
      case True
      with g have \<open>dispatch_message_ok cfg evs i (ms ! i)\<close> by (simp add: dispatch_invariant_core_def)
      moreover have \<open>\<forall>e \<in> set new. es_event_index e \<noteq> i\<close> using new(1) True by auto
      ultimately show ?thesis using True by (simp add: nth_append dispatch_message_ok_old)
    next
      case False
      with i have \<open>i = length ms\<close> by simp
      have fr: \<open>\<forall>e \<in> set evs. es_event_index e \<noteq> length ms\<close> using g1 by force
      from iffD2[OF dispatch_message_ok_fresh[OF fr] ok]
      show ?thesis using \<open>i = length ms\<close> by (simp add: nth_append)
    qed
  qed
  show ?thesis
    using g1 g2 sb lt mk new(1) n' live by (auto simp: dispatch_invariant_def dispatch_invariant_core_def sorted_wrt_append)
qed

lemma dispatch_invariant_head:
  assumes g: \<open>dispatch_invariant_core cfg st evs ms\<close> and s: \<open>es_step cfg st (dispatch_request_object r) = (st', new)\<close>
  shows \<open>dispatch_invariant cfg st' (evs @ new) (ms @ [dispatch_new_message r])\<close>
proof -
  let ?n = \<open>length ms\<close>
  have n: \<open>es_message_count st = ?n\<close> using g by (simp add: dispatch_invariant_core_def)
  have g1: \<open>\<forall>e \<in> set evs. es_event_index e < ?n\<close> using g by (simp add: dispatch_invariant_core_def)
  have d0: \<open>es_data evs ?n = []\<close>
    using g1 by (induction evs) (auto simp: es_data_def split: es_event.splits)
  have nd: \<open>?n \<notin> set (dispatch_indices evs)\<close> using g1 by (auto simp: dispatch_indices_mem)
  obtain dc' o1 e1 where dc: \<open>es_decompressor_step (es_decompressor_state st) (?n, dispatch_request_object r) = (dc', o1, e1)\<close> by (cases \<open>es_decompressor_step (es_decompressor_state st) (?n, dispatch_request_object r)\<close>) auto
  obtain cs' o2 e2 where cs: \<open>(case o1 of None \<Rightarrow> (es_content_size_state st, None, []) | Some x \<Rightarrow> es_content_size_step cfg (es_content_size_state st) x) = (cs', o2, e2)\<close>
    by (cases \<open>case o1 of None \<Rightarrow> (es_content_size_state st, None, []) | Some x \<Rightarrow> es_content_size_step cfg (es_content_size_state st) x\<close>) auto
  obtain ec' o3 where ec: \<open>(case o2 of None \<Rightarrow> (es_empty_chunk_state st, []) | Some x \<Rightarrow> es_empty_chunk_step (es_empty_chunk_state st) x) = (ec', o3)\<close>
    by (cases \<open>case o2 of None \<Rightarrow> (es_empty_chunk_state st, []) | Some x \<Rightarrow> es_empty_chunk_step (es_empty_chunk_state st) x\<close>) auto
  obtain pl' e3 where pl: \<open>es_apply_handler (es_pipelining_step cfg) (es_pipelining_state st) o3 = (pl', e3)\<close> by (cases \<open>es_apply_handler (es_pipelining_step cfg) (es_pipelining_state st) o3\<close>) auto
  have st': \<open>st' = \<lparr> es_message_count = Suc ?n, es_decompressor_state = dc', es_content_size_state = cs', es_empty_chunk_state = ec', es_pipelining_state = pl' \<rparr>\<close> and ne: \<open>new = e1 @ e2 @ e3\<close>
    using s n by (simp_all add: es_step_def es_tag_events_def dc cs ec pl)
  have nn: \<open>es_message_count st' = Suc ?n\<close> by (simp add: st')
  consider
      (alt) \<open>dispatch_head_ok r\<close> \<open>es_decoder_active (netty_req_headers r)\<close> \<open>dc'\<close> \<open>o1 = None\<close> \<open>e1 = [Es_altered ?n]\<close>
    | (pass) \<open>\<not> dc'\<close> \<open>o1 = Some (?n, dispatch_request_object r)\<close> \<open>e1 = []\<close>
    using es_decompressor_step_req[OF dc] by blast
  then show ?thesis
  proof cases
    case alt
    from cs alt(4) have o2: \<open>o2 = None\<close> \<open>e2 = []\<close> and cs'1: \<open>cs' = es_content_size_state st\<close> by simp_all
    from ec o2 have \<open>o3 = []\<close> and ec'1: \<open>ec' = es_empty_chunk_state st\<close> by simp_all
    with pl have e3: \<open>e3 = []\<close> by simp
    have new1: \<open>new = [Es_altered ?n]\<close> using ne alt(5) o2 e3 by simp
    show ?thesis
      apply (rule dispatch_invariant_head_finish[OF g _ _ _ _ nn])
      using new1 alt by (simp_all add: dispatch_message_ok_def dispatch_new_message_def dispatch_indices_def dispatch_live_def st')
  next
    case pass
    from cs pass(2) have cs0: \<open>es_content_size_step cfg (es_content_size_state st) (?n, dispatch_request_object r) = (cs', o2, e2)\<close> by simp
    from es_content_size_step_req[OF cs0] show ?thesis
    proof (elim disjE conjE exE)
      assume f: \<open>\<not> dispatch_head_ok r\<close> \<open>cs' = (True, snd (es_content_size_state st))\<close> \<open>o2 = Some (?n, dispatch_request_object r)\<close> \<open>e2 = []\<close>
      from f(1) obtain e where re: \<open>netty_req_result r = Netty_decoder_failure e\<close> by (cases \<open>netty_req_result r\<close>) auto
      from ec f(3) have \<open>es_empty_chunk_step (es_empty_chunk_state st) (?n, dispatch_request_object r) = (ec', o3)\<close> by simp
      from es_empty_chunk_step_req[OF this] f(1) have o3: \<open>o3 = [(?n, dispatch_request_object r)]\<close> by auto
      with pl re have e3: \<open>e3 = [Es_bad_request ?n e]\<close> by (simp add: es_pipelining_step_def)
      have new1: \<open>new = [Es_bad_request ?n e]\<close> using ne pass(3) f(4) e3 by simp
      show ?thesis
        apply (rule dispatch_invariant_head_finish[OF g _ _ _ _ nn])
        using new1 re f(2) by (simp_all add: dispatch_message_ok_def dispatch_new_message_def dispatch_indices_def dispatch_live_def st')
    next
      assume f: \<open>dispatch_head_ok r\<close> \<open>fst cs'\<close> \<open>o2 = None\<close> \<open>e2 = [Es_reject ?n]\<close>
      from ec f(3) have \<open>o3 = []\<close> by simp
      with pl have e3: \<open>e3 = []\<close> by simp
      have new1: \<open>new = [Es_reject ?n]\<close> using ne pass(3) f(4) e3 by simp
      show ?thesis
        apply (rule dispatch_invariant_head_finish[OF g _ _ _ _ nn])
        using new1 f(2) by (simp_all add: dispatch_message_ok_def dispatch_new_message_def dispatch_indices_def dispatch_live_def st')
    next
      fix r'
      assume f: \<open>dispatch_head_ok r\<close> \<open>cs' = (False, 0)\<close> \<open>e2 = []\<close> \<open>o2 = Some (?n, dispatch_request_object r')\<close> \<open>es_head_edit r r'\<close>
      from f(5) have hr': \<open>dispatch_head_ok r'\<close> by (simp add: es_head_edit_def f(1))
      from ec f(4) have ece: \<open>es_empty_chunk_step (es_empty_chunk_state st) (?n, dispatch_request_object r') = (ec', o3)\<close> by simp
      from es_empty_chunk_step_req[OF ece] show ?thesis
      proof (elim disjE conjE)
        assume c: \<open>dispatch_head_ok r'\<close> \<open>netty_is_transfer_encoding_chunked (netty_req_headers r')\<close> \<open>ec' = Some (?n, r')\<close> \<open>o3 = []\<close>
        with pl have e3: \<open>e3 = []\<close> by simp
        have new1: \<open>new = []\<close> using ne pass(3) f(3) e3 by simp
        show ?thesis
          apply (rule dispatch_invariant_head_finish[OF g _ _ _ _ nn])
          using new1 f c d0 nd by (simp_all add: dispatch_message_ok_def dispatch_new_message_def dispatch_indices_def dispatch_live_def st')
      next
        assume c: \<open>ec' = None\<close> \<open>o3 = [(?n, dispatch_request_object r')]\<close>
        with pl hr' have e3: \<open>e3 = [Es_dispatch ?n r']\<close> and pl1: \<open>pl' = True\<close> by (simp_all add: es_pipelining_step_def)
        have new1: \<open>new = [Es_dispatch ?n r']\<close> using ne pass(3) f(3) e3 by simp
        show ?thesis
          apply (rule dispatch_invariant_head_finish[OF g _ _ _ _ nn])
          using new1 f c pl1 d0 nd by (simp_all add: dispatch_message_ok_def dispatch_new_message_def dispatch_indices_def dispatch_live_def st' hr')
      qed
    qed
  qed
qed

subsection \<open>Content step: helpers\<close>

definition dispatch_message_extends :: \<open>decoded_message \<Rightarrow> decoded_message \<Rightarrow> bool\<close> where
  \<open>dispatch_message_extends m m' \<longleftrightarrow> dm_head m' = dm_head m \<and> (\<exists>d. dm_data m' = dm_data m @ d) \<and> (dm_last m \<noteq> None \<longrightarrow> m' = m)\<close>

lemma dispatch_group_step_content_msg:
  assumes \<open>ms \<noteq> []\<close>
  shows \<open>dispatch_group_step ms (Netty_http_content_object d) =
     butlast ms @ [if dm_last (last ms) = None then (last ms)\<lparr> dm_data := dm_data (last ms) @ d \<rparr> else last ms]\<close>
  using assms by (simp add: dispatch_group_step_content)

lemma dispatch_group_step_last_msg:
  assumes \<open>ms \<noteq> []\<close>
  shows \<open>dispatch_group_step ms (Netty_last_http_content_object d t res) =
     butlast ms @ [if dm_last (last ms) = None then (last ms)\<lparr> dm_data := dm_data (last ms) @ d, dm_trailers := t, dm_last := Some res \<rparr> else last ms]\<close>
  using assms by (simp add: dispatch_group_step_last)

lemma dispatch_message_ok_upd:
  assumes ok: \<open>dispatch_message_ok cfg evs k m\<close> and st: \<open>dispatch_message_extends m m'\<close>
    and a: \<open>\<forall>h. Es_dispatch k h \<in> set new \<longrightarrow> netty_req_result (dm_head m) = Netty_decoder_success \<and> es_head_edit (dm_head m) h\<close>
    and b: \<open>\<forall>e. Es_bad_request k e \<notin> set new\<close> \<open>Es_altered k \<notin> set new\<close>
    and c: \<open>(\<exists>d b. Es_body k d b \<in> set new) \<longrightarrow> (\<exists>h. Es_dispatch k h \<in> set (evs @ new))\<close>
    and d: \<open>\<exists>r. dm_data m' = es_data evs k @ es_data new k @ r\<close>
    and e: \<open>\<forall>d. Es_body k d True \<in> set new \<longrightarrow> dm_last m' \<noteq> None\<close>
    and f: \<open>es_fix_failed_last cfg \<longrightarrow> (\<forall>d. Es_body k d True \<in> set new \<longrightarrow> dm_complete m' \<and> es_data evs k @ es_data new k = dm_data m')\<close>
    and h: \<open>dm_last m \<noteq> None \<longrightarrow> es_data new k = []\<close>
  shows \<open>dispatch_message_ok cfg (evs @ new) k m'\<close>
proof -
  from st have hd: \<open>dm_head m' = dm_head m\<close> and cl: \<open>dm_last m \<noteq> None \<Longrightarrow> m' = m\<close> by (simp_all add: dispatch_message_extends_def)
  from ok have o1: \<open>\<And>h. Es_dispatch k h \<in> set evs \<Longrightarrow> netty_req_result (dm_head m) = Netty_decoder_success \<and> es_head_edit (dm_head m) h\<close>
    and o2: \<open>\<And>e. Es_bad_request k e \<in> set evs \<Longrightarrow> netty_req_result (dm_head m) = Netty_decoder_failure e\<close>
    and o3: \<open>Es_altered k \<in> set evs \<Longrightarrow> netty_req_result (dm_head m) = Netty_decoder_success \<and> es_decoder_active (netty_req_headers (dm_head m))\<close>
    and o4: \<open>(\<exists>d b. Es_body k d b \<in> set evs) \<Longrightarrow> (\<exists>h. Es_dispatch k h \<in> set evs)\<close>
    and o6: \<open>\<And>d. Es_body k d True \<in> set evs \<Longrightarrow> dm_last m \<noteq> None\<close>
    and o7: \<open>es_fix_failed_last cfg \<Longrightarrow> Es_body k d True \<in> set evs \<Longrightarrow> dm_complete m \<and> es_data evs k = dm_data m\<close> for d
    by (auto simp: dispatch_message_ok_def)
  have p1: \<open>\<forall>h. Es_dispatch k h \<in> set (evs @ new) \<longrightarrow> netty_req_result (dm_head m') = Netty_decoder_success \<and> es_head_edit (dm_head m') h\<close>
    using o1 a by (auto simp: hd)
  have p2: \<open>\<forall>x. Es_bad_request k x \<in> set (evs @ new) \<longrightarrow> netty_req_result (dm_head m') = Netty_decoder_failure x\<close>
    using o2 b(1) by (auto simp: hd)
  have p3: \<open>Es_altered k \<in> set (evs @ new) \<longrightarrow> netty_req_result (dm_head m') = Netty_decoder_success \<and> es_decoder_active (netty_req_headers (dm_head m'))\<close>
    using o3 b(2) by (auto simp: hd)
  have p4: \<open>(\<exists>d b. Es_body k d b \<in> set (evs @ new)) \<longrightarrow> (\<exists>h. Es_dispatch k h \<in> set (evs @ new))\<close>
    using o4 c by auto
  have p5: \<open>\<exists>r. dm_data m' = es_data (evs @ new) k @ r\<close> using d by auto
  have p6: \<open>\<forall>x. Es_body k x True \<in> set (evs @ new) \<longrightarrow> dm_last m' \<noteq> None\<close>
    using o6 e cl by auto
  have p7: \<open>es_fix_failed_last cfg \<longrightarrow> (\<forall>x. Es_body k x True \<in> set (evs @ new) \<longrightarrow> dm_complete m' \<and> es_data (evs @ new) k = dm_data m')\<close>
  proof (intro impI allI)
    fix x assume fx: \<open>es_fix_failed_last cfg\<close> and \<open>Es_body k x True \<in> set (evs @ new)\<close>
    then consider \<open>Es_body k x True \<in> set evs\<close> | \<open>Es_body k x True \<in> set new\<close> by auto
    then show \<open>dm_complete m' \<and> es_data (evs @ new) k = dm_data m'\<close>
    proof cases
      case 1
      with o6 o7[OF fx 1] h cl show ?thesis by simp
    next
      case 2
      from mp[OF f fx] have \<open>\<forall>d. Es_body k d True \<in> set new \<longrightarrow> dm_complete m' \<and> es_data evs k @ es_data new k = dm_data m'\<close> .
      from this[rule_format, OF 2] show ?thesis by (simp add: es_data_append)
    qed
  qed
  show ?thesis unfolding dispatch_message_ok_def by (intro conjI, (rule p1 | rule p2 | rule p3 | rule p4 | rule p5 | rule p6 | rule p7)+)
qed

lemma dispatch_invariant_content_finish:
  assumes g: \<open>dispatch_invariant_core cfg st evs ms\<close> and ne: \<open>ms \<noteq> []\<close> and ms': \<open>ms' = butlast ms @ [m']\<close>
    and new: \<open>\<forall>e \<in> set new. es_event_index e = length ms - 1\<close> \<open>sorted_wrt (<) (dispatch_indices new)\<close>
      \<open>\<forall>x \<in> set (dispatch_indices new). \<forall>y \<in> set (dispatch_indices evs). y < x\<close>
    and ok: \<open>dispatch_message_ok cfg (evs @ new) (length ms - 1) m'\<close>
    and n': \<open>es_message_count st' = length ms\<close>
    and live: \<open>dispatch_live cfg st' (evs @ new) ms'\<close>
  shows \<open>dispatch_invariant cfg st' (evs @ new) ms'\<close>
proof -
  have g1: \<open>\<forall>e \<in> set evs. es_event_index e < length ms\<close> using g by (simp add: dispatch_invariant_core_def)
  have g2: \<open>sorted_wrt (<) (dispatch_indices evs)\<close> using g by (simp add: dispatch_invariant_core_def)
  have len: \<open>length ms' = length ms\<close> using ms' ne by simp
  have mk: \<open>\<forall>i < length ms. dispatch_message_ok cfg (evs @ new) i (ms' ! i)\<close>
  proof (intro allI impI)
    fix i assume i: \<open>i < length ms\<close>
    show \<open>dispatch_message_ok cfg (evs @ new) i (ms' ! i)\<close>
    proof (cases \<open>i < length ms - 1\<close>)
      case True
      with g have \<open>dispatch_message_ok cfg evs i (ms ! i)\<close> by (simp add: dispatch_invariant_core_def)
      moreover have \<open>ms' ! i = ms ! i\<close> using True ms' by (simp add: nth_append nth_butlast)
      moreover have \<open>\<forall>e \<in> set new. es_event_index e \<noteq> i\<close> using new(1) True by auto
      ultimately show ?thesis by (simp add: dispatch_message_ok_old)
    next
      case False
      with i have \<open>i = length ms - 1\<close> by simp
      with ok ms' ne show ?thesis by (simp add: nth_append)
    qed
  qed
  have \<open>sorted_wrt (<) (dispatch_indices (evs @ new))\<close>
    using g2 new(2,3) by (simp add: sorted_wrt_append)
  moreover have \<open>\<forall>e \<in> set (evs @ new). es_event_index e < length ms\<close> using g1 new(1) ne by (auto; fastforce)
  ultimately show ?thesis using mk n' live len by (auto simp: dispatch_invariant_def dispatch_invariant_core_def)
qed

subsection \<open>Content and last-content steps\<close>

lemma es_step_oth:
  assumes nr: \<open>\<forall>r. obj \<noteq> dispatch_request_object r\<close> and s: \<open>es_step cfg st obj = (st', new)\<close> and n: \<open>es_message_count st = Suc k\<close>
  shows \<open>((new = [] \<or> new = [Es_reject k]) \<and> (es_decompressor_state st' \<or> fst (es_content_size_state st')) \<and> es_message_count st' = Suc k) \<or>
         (\<not> es_decompressor_state st \<and> \<not> fst (es_content_size_state st) \<and> \<not> es_decompressor_state st' \<and> \<not> fst (es_content_size_state st') \<and> es_message_count st' = Suc k \<and>
          es_empty_chunk_step (es_empty_chunk_state st) (k, obj) = (es_empty_chunk_state st', snd (es_empty_chunk_step (es_empty_chunk_state st) (k, obj))) \<and>
          es_apply_handler (es_pipelining_step cfg) (es_pipelining_state st) (snd (es_empty_chunk_step (es_empty_chunk_state st) (k, obj))) = (es_pipelining_state st', new))\<close>
proof -
  have tag: \<open>es_tag_events (Suc k) obj = (Suc k, (k, obj))\<close> using nr by (cases obj) (simp_all add: es_tag_events_def)
  obtain dc' o1 e1 where dc: \<open>es_decompressor_step (es_decompressor_state st) (k, obj) = (dc', o1, e1)\<close> by (cases \<open>es_decompressor_step (es_decompressor_state st) (k, obj)\<close>) auto
  obtain cs' o2 e2 where cs: \<open>(case o1 of None \<Rightarrow> (es_content_size_state st, None, []) | Some x \<Rightarrow> es_content_size_step cfg (es_content_size_state st) x) = (cs', o2, e2)\<close>
    by (cases \<open>case o1 of None \<Rightarrow> (es_content_size_state st, None, []) | Some x \<Rightarrow> es_content_size_step cfg (es_content_size_state st) x\<close>) auto
  obtain ec' o3 where ec: \<open>(case o2 of None \<Rightarrow> (es_empty_chunk_state st, []) | Some x \<Rightarrow> es_empty_chunk_step (es_empty_chunk_state st) x) = (ec', o3)\<close>
    by (cases \<open>case o2 of None \<Rightarrow> (es_empty_chunk_state st, []) | Some x \<Rightarrow> es_empty_chunk_step (es_empty_chunk_state st) x\<close>) auto
  obtain pl' e3 where pl: \<open>es_apply_handler (es_pipelining_step cfg) (es_pipelining_state st) o3 = (pl', e3)\<close> by (cases \<open>es_apply_handler (es_pipelining_step cfg) (es_pipelining_state st) o3\<close>) auto
  have st': \<open>st' = \<lparr> es_message_count = Suc (Suc k) - 1, es_decompressor_state = dc', es_content_size_state = cs', es_empty_chunk_state = ec', es_pipelining_state = pl' \<rparr>\<close> and ne: \<open>new = e1 @ e2 @ e3\<close>
    using s n tag by (simp_all add: es_step_def dc cs ec pl)
  from es_decompressor_step_oth[OF nr dc] have d1: \<open>dc' = es_decompressor_state st\<close> \<open>e1 = []\<close> \<open>o1 = (if es_decompressor_state st then None else Some (k, obj))\<close> by simp_all
  show ?thesis
  proof (cases \<open>es_decompressor_state st\<close>)
    case True
    with d1 cs have \<open>o2 = None\<close> \<open>e2 = []\<close> by simp_all
    with ec have \<open>o3 = []\<close> by simp
    with pl have \<open>e3 = []\<close> by simp
    with ne d1 \<open>e2 = []\<close> have \<open>new = []\<close> by simp
    then show ?thesis using True d1 st' by simp
  next
    case False
    with d1 have o1: \<open>o1 = Some (k, obj)\<close> by simp
    with cs have cs0: \<open>es_content_size_step cfg (es_content_size_state st) (k, obj) = (cs', o2, e2)\<close> by simp
    from es_content_size_step_oth[OF nr cs0] show ?thesis
    proof (elim disjE conjE)
      assume \<open>fst (es_content_size_state st)\<close> \<open>cs' = es_content_size_state st\<close> \<open>o2 = None\<close> \<open>e2 = []\<close>
      with ec have \<open>o3 = []\<close> by simp
      with pl have \<open>e3 = []\<close> by simp
      with ne d1 \<open>e2 = []\<close> have \<open>new = []\<close> by simp
      then show ?thesis using st' \<open>fst (es_content_size_state st)\<close> \<open>cs' = es_content_size_state st\<close> by simp
    next
      assume \<open>\<not> fst (es_content_size_state st)\<close> \<open>fst cs'\<close> \<open>o2 = None\<close> \<open>e2 = [Es_reject k]\<close>
      with ec have \<open>o3 = []\<close> by simp
      with pl have \<open>e3 = []\<close> by simp
      with ne d1 \<open>e2 = [Es_reject k]\<close> have \<open>new = [Es_reject k]\<close> by simp
      then show ?thesis using st' \<open>fst cs'\<close> by simp
    next
      assume a: \<open>\<not> fst (es_content_size_state st)\<close> \<open>\<not> fst cs'\<close> \<open>o2 = Some (k, obj)\<close> \<open>e2 = []\<close>
      from ec a(3) have ece: \<open>es_empty_chunk_step (es_empty_chunk_state st) (k, obj) = (ec', o3)\<close> by simp
      show ?thesis
        using False a st' ne d1 ece pl by simp
    qed
  qed
qed

lemma dispatch_invariant_stuck:
  assumes g: \<open>dispatch_invariant_core cfg st evs ms\<close> and ne: \<open>ms \<noteq> []\<close> and ms': \<open>ms' = butlast ms @ [m']\<close> and stp: \<open>dispatch_message_extends (last ms) m'\<close>
    and new: \<open>new = [] \<or> new = [Es_reject (length ms - 1)]\<close> and dead: \<open>es_decompressor_state st' \<or> fst (es_content_size_state st')\<close> and n': \<open>es_message_count st' = length ms\<close>
  shows \<open>dispatch_invariant cfg st' (evs @ new) ms'\<close>
proof -
  let ?k = \<open>length ms - 1\<close>
  have ok: \<open>dispatch_message_ok cfg evs ?k (last ms)\<close> using g ne by (auto simp: dispatch_invariant_core_def last_conv_nth)
  have okk: \<open>dispatch_message_ok cfg (evs @ new) ?k m'\<close>
  proof (rule dispatch_message_ok_upd[OF ok stp])
    from stp obtain d where \<open>dm_data m' = dm_data (last ms) @ d\<close> by (auto simp: dispatch_message_extends_def)
    moreover from ok obtain r where \<open>dm_data (last ms) = es_data evs ?k @ r\<close> by (auto simp: dispatch_message_ok_def)
    ultimately show \<open>\<exists>r. dm_data m' = es_data evs ?k @ es_data new ?k @ r\<close> using new by (auto simp: es_data_def)
  qed (use new in \<open>auto simp: es_data_def\<close>)
  show ?thesis
    apply (rule dispatch_invariant_content_finish[OF g ne ms' _ _ _ okk n'])
    using new dead by (auto simp: dispatch_live_def dispatch_indices_def)
qed

lemma es_pipelining_step_req_ok: \<open>dispatch_head_ok r \<Longrightarrow> es_pipelining_step cfg pending_objs (k, dispatch_request_object r) = (True, [Es_dispatch k r])\<close>
  by (simp add: es_pipelining_step_def)

lemma es_pipelining_step_content: \<open>es_pipelining_step cfg pending_objs (k, Netty_http_content_object d) = (pending_objs, if pending_objs then [Es_body k d False] else [])\<close>
  by (simp add: es_pipelining_step_def)

lemma es_pipelining_step_last_closed: \<open>es_pipelining_step cfg False (k, Netty_last_http_content_object d t res) = (False, [])\<close>
  by (simp add: es_pipelining_step_def)

lemma es_pipelining_step_last_open:
  \<open>(es_pipelining_step cfg True (k, Netty_last_http_content_object d t res) = (False, [Es_body k d True]) \<and> (es_fix_failed_last cfg \<longrightarrow> res = Netty_decoder_success)) \<or>
   (\<exists>e. es_pipelining_step cfg True (k, Netty_last_http_content_object d t res) = (False, [Es_body_failed k e]) \<and> es_fix_failed_last cfg \<and> res = Netty_decoder_failure e)\<close>
  by (cases res; cases \<open>es_fix_failed_last cfg\<close>) (simp_all add: es_pipelining_step_def)

lemma es_head_edit_ok: \<open>es_head_edit h0 h \<Longrightarrow> dispatch_head_ok h \<longleftrightarrow> dispatch_head_ok h0\<close>
  by (simp add: es_head_edit_def)

lemma dispatch_invariant_content:
  assumes g: \<open>dispatch_invariant_core cfg st evs ms\<close> and ne: \<open>ms \<noteq> []\<close> and lv: \<open>dispatch_live cfg st evs ms\<close>
    and s: \<open>es_step cfg st (Netty_http_content_object d) = (st', new)\<close>
  shows \<open>dispatch_invariant cfg st' (evs @ new) (dispatch_group_step ms (Netty_http_content_object d))\<close>
proof -
  let ?k = \<open>length ms - 1\<close>
  let ?l = \<open>last ms\<close>
  have lm: \<open>Suc ?k = length ms\<close> using ne by (cases ms) auto
  have nk: \<open>es_message_count st = Suc ?k\<close> using g lm by (simp add: dispatch_invariant_core_def)
  have nr: \<open>\<forall>r. Netty_http_content_object d \<noteq> dispatch_request_object r\<close> by simp
  have ok: \<open>dispatch_message_ok cfg evs ?k ?l\<close> using g ne by (auto simp: dispatch_invariant_core_def last_conv_nth)
  have g1: \<open>\<forall>e \<in> set evs. es_event_index e < length ms\<close> using g by (simp add: dispatch_invariant_core_def)
  define m' where \<open>m' = (if dm_last ?l = None then ?l\<lparr> dm_data := dm_data ?l @ d \<rparr> else ?l)\<close>
  have ms': \<open>dispatch_group_step ms (Netty_http_content_object d) = butlast ms @ [m']\<close> unfolding m'_def by (rule dispatch_group_step_content_msg[OF ne])
  have stp: \<open>dispatch_message_extends ?l m'\<close> by (auto simp: dispatch_message_extends_def m'_def)
  from es_step_oth[OF nr s nk] show ?thesis
  proof (rule disjE)
    assume A: \<open>(new = [] \<or> new = [Es_reject ?k]) \<and> (es_decompressor_state st' \<or> fst (es_content_size_state st')) \<and> es_message_count st' = Suc ?k\<close>
    have \<open>es_message_count st' = length ms\<close> using A lm by simp
    then have \<open>dispatch_invariant cfg st' (evs @ new) (butlast ms @ [m'])\<close>
      by (rule dispatch_invariant_stuck[OF g ne refl stp A[THEN conjunct1] A[THEN conjunct2, THEN conjunct1]])
    then show ?thesis by (simp only: ms')
  next
    assume B: \<open>\<not> es_decompressor_state st \<and> \<not> fst (es_content_size_state st) \<and> \<not> es_decompressor_state st' \<and> \<not> fst (es_content_size_state st') \<and> es_message_count st' = Suc ?k \<and>
      es_empty_chunk_step (es_empty_chunk_state st) (?k, Netty_http_content_object d) = (es_empty_chunk_state st', snd (es_empty_chunk_step (es_empty_chunk_state st) (?k, Netty_http_content_object d))) \<and>
      es_apply_handler (es_pipelining_step cfg) (es_pipelining_state st) (snd (es_empty_chunk_step (es_empty_chunk_state st) (?k, Netty_http_content_object d))) = (es_pipelining_state st', new)\<close>
    from B show ?thesis
    proof (elim conjE)
    assume al: \<open>\<not> es_decompressor_state st\<close> \<open>\<not> fst (es_content_size_state st)\<close> \<open>\<not> es_decompressor_state st'\<close> \<open>\<not> fst (es_content_size_state st')\<close> \<open>es_message_count st' = Suc ?k\<close>
      and ece: \<open>es_empty_chunk_step (es_empty_chunk_state st) (?k, Netty_http_content_object d) = (es_empty_chunk_state st', snd (es_empty_chunk_step (es_empty_chunk_state st) (?k, Netty_http_content_object d)))\<close>
      and stg: \<open>es_apply_handler (es_pipelining_step cfg) (es_pipelining_state st) (snd (es_empty_chunk_step (es_empty_chunk_state st) (?k, Netty_http_content_object d))) = (es_pipelining_state st', new)\<close>
    from lv al(1,2) have lv': \<open>netty_req_result (dm_head ?l) = Netty_decoder_success\<close>
      \<open>\<exists>r. dm_data ?l = es_data evs ?k @ r \<and> (dm_last ?l = None \<longrightarrow> r = [])\<close>
      \<open>case es_empty_chunk_state st of
         Some (j, r1) \<Rightarrow> j = ?k \<and> es_head_edit (dm_head ?l) r1 \<and> dm_last ?l = None \<and> dm_data ?l = [] \<and>
                         es_data evs ?k = [] \<and> ?k \<notin> set (dispatch_indices evs)
       | None \<Rightarrow> ?k \<in> set (dispatch_indices evs) \<and> (es_pipelining_state st \<longleftrightarrow> dm_last ?l = None)\<close>
      by (simp_all add: dispatch_live_def)
    obtain r0 where r0': \<open>dm_data ?l = es_data evs ?k @ r0 \<and> (dm_last ?l = None \<longrightarrow> r0 = [])\<close> by (rule exE[OF lv'(2)])
    then have r0: \<open>dm_data ?l = es_data evs ?k @ r0\<close> \<open>dm_last ?l = None \<longrightarrow> r0 = []\<close> by simp_all
    have fin: \<open>\<And>nw. \<lbrakk> new = nw; \<forall>e \<in> set nw. es_event_index e = ?k; sorted_wrt (<) (dispatch_indices nw);
        \<forall>x \<in> set (dispatch_indices nw). \<forall>y \<in> set (dispatch_indices evs). y < x;
        dispatch_message_ok cfg (evs @ nw) ?k m'; dispatch_live cfg st' (evs @ nw) (butlast ms @ [m']) \<rbrakk> \<Longrightarrow> dispatch_invariant cfg st' (evs @ new) (dispatch_group_step ms (Netty_http_content_object d))\<close>
      using dispatch_invariant_content_finish[OF g ne ms'] ms' lm al(5) by simp
    show ?thesis
    proof (cases \<open>es_empty_chunk_state st\<close>)
      case None
      with lv'(3) have kd: \<open>?k \<in> set (dispatch_indices evs)\<close> and pl: \<open>es_pipelining_state st \<longleftrightarrow> dm_last ?l = None\<close> by simp_all
      from kd obtain h where dh: \<open>Es_dispatch ?k h \<in> set evs\<close> by (auto simp: dispatch_indices_mem)
      from ece stg None have e1: \<open>es_empty_chunk_state st' = None\<close> and e2: \<open>es_apply_handler (es_pipelining_step cfg) (es_pipelining_state st) [(?k, Netty_http_content_object d)] = (es_pipelining_state st', new)\<close>
        by (simp_all add: es_empty_chunk_step_def)
      from e2 have both: \<open>es_pipelining_state st = es_pipelining_state st' \<and> new = (if es_pipelining_state st then [Es_body ?k d False] else [])\<close>
        by (auto simp: es_pipelining_step_content)
      from both have pl': \<open>es_pipelining_state st' = es_pipelining_state st\<close> and nw: \<open>new = (if es_pipelining_state st then [Es_body ?k d False] else [])\<close> by simp_all
      show ?thesis
      proof (cases \<open>dm_last ?l = None\<close>)
        case True
        with pl have p: \<open>es_pipelining_state st\<close> by simp
        with nw have nw': \<open>new = [Es_body ?k d False]\<close> by simp
        have mm: \<open>m' = ?l\<lparr> dm_data := dm_data ?l @ d \<rparr>\<close> using True by (simp add: m'_def)
        show ?thesis
        proof (rule fin[OF nw'])
          show \<open>\<forall>e \<in> set [Es_body ?k d False]. es_event_index e = ?k\<close> by simp
          show \<open>sorted_wrt (<) (dispatch_indices [Es_body ?k d False])\<close> by (simp add: dispatch_indices_def)
          show \<open>\<forall>x \<in> set (dispatch_indices [Es_body ?k d False]). \<forall>y \<in> set (dispatch_indices evs). y < x\<close> by (simp add: dispatch_indices_def)
          have \<open>\<exists>r. dm_data m' = es_data evs ?k @ es_data [Es_body ?k d False] ?k @ r\<close>
            using mm r0 True by (auto simp: es_data_def)
          show \<open>dispatch_message_ok cfg (evs @ [Es_body ?k d False]) ?k m'\<close>
            apply (rule dispatch_message_ok_upd[OF ok stp])
            using mm r0 True dh by (auto simp: es_data_def)
          show \<open>dispatch_live cfg st' (evs @ [Es_body ?k d False]) (butlast ms @ [m'])\<close>
            using lv'(1) mm r0 True dh e1 pl' p by (auto simp: dispatch_live_def dispatch_indices_def es_data_def)
        qed
      next
        case False
        with pl have p: \<open>\<not> es_pipelining_state st\<close> by simp
        with nw have nw': \<open>new = []\<close> by simp
        have mm: \<open>m' = ?l\<close> unfolding m'_def using False by (rule if_not_P)
        show ?thesis
        proof (rule fin[OF nw'])
          show \<open>dispatch_message_ok cfg (evs @ []) ?k m'\<close> using ok mm by simp
          show \<open>dispatch_live cfg st' (evs @ []) (butlast ms @ [m'])\<close>
            using lv' mm e1 pl' p kd False ne by (auto simp: dispatch_live_def)
        qed (simp_all add: dispatch_indices_def)
      qed
    next
      case (Some jr)
      then obtain j r1 where jr: \<open>es_empty_chunk_state st = Some (j, r1)\<close> by (cases jr) auto
      from lv'(3) jr have jk: \<open>j = ?k\<close> and he: \<open>es_head_edit (dm_head ?l) r1\<close> and cl: \<open>dm_last ?l = None\<close>
        and d0: \<open>dm_data ?l = []\<close> and e0: \<open>es_data evs ?k = []\<close> and nd: \<open>?k \<notin> set (dispatch_indices evs)\<close> by simp_all
      have hr1: \<open>dispatch_head_ok r1\<close> using he lv'(1) by (simp add: es_head_edit_def)
      from ece stg jr jk have e1: \<open>es_empty_chunk_state st' = None\<close> and
        e2: \<open>es_apply_handler (es_pipelining_step cfg) (es_pipelining_state st) [(?k, dispatch_request_object r1), (?k, Netty_http_content_object d)] = (es_pipelining_state st', new)\<close>
        by (simp_all add: es_empty_chunk_step_def)
      from e2 hr1 have pl': \<open>es_pipelining_state st'\<close> and nw': \<open>new = [Es_dispatch ?k r1, Es_body ?k d False]\<close>
        by (simp_all add: es_pipelining_step_req_ok es_pipelining_step_content)
      have mm: \<open>m' = ?l\<lparr> dm_data := d \<rparr>\<close> using cl d0 by (simp add: m'_def)
      have dn: \<open>es_data [Es_dispatch ?k r1, Es_body ?k d False] ?k = d\<close> by (simp add: es_data_def)
      show ?thesis
      proof (rule fin[OF nw'])
        show \<open>\<forall>e \<in> set [Es_dispatch ?k r1, Es_body ?k d False]. es_event_index e = ?k\<close> by simp
        show \<open>sorted_wrt (<) (dispatch_indices [Es_dispatch ?k r1, Es_body ?k d False])\<close> by (simp add: dispatch_indices_def)
        show \<open>\<forall>x \<in> set (dispatch_indices [Es_dispatch ?k r1, Es_body ?k d False]). \<forall>y \<in> set (dispatch_indices evs). y < x\<close>
        proof (intro ballI)
          fix x y assume x: \<open>x \<in> set (dispatch_indices [Es_dispatch ?k r1, Es_body ?k d False])\<close> and y: \<open>y \<in> set (dispatch_indices evs)\<close>
          from x have xk: \<open>x = ?k\<close> by (simp add: dispatch_indices_def)
          from y obtain h where \<open>Es_dispatch y h \<in> set evs\<close> by (auto simp: dispatch_indices_mem)
          with g1 lm have \<open>y < Suc ?k\<close> by force
          moreover from y nd have \<open>y \<noteq> ?k\<close> by auto
          ultimately show \<open>y < x\<close> using xk by simp
        qed
        show \<open>dispatch_message_ok cfg (evs @ [Es_dispatch ?k r1, Es_body ?k d False]) ?k m'\<close>
          apply (rule dispatch_message_ok_upd[OF ok stp])
          using mm r0 cl he e0 lv'(1) dn by auto
        show \<open>dispatch_live cfg st' (evs @ [Es_dispatch ?k r1, Es_body ?k d False]) (butlast ms @ [m'])\<close>
          using lv'(1) mm cl e1 pl' e0 by (auto simp: dispatch_live_def dispatch_indices_def es_data_def)
      qed
    qed
    qed
  qed
qed

lemma es_pipelining_step_last_ev:
  \<open>\<exists>ev. es_pipelining_step cfg True (k, Netty_last_http_content_object d t res) = (False, ev) \<and>
     ((ev = [Es_body k d True] \<and> (es_fix_failed_last cfg \<longrightarrow> res = Netty_decoder_success)) \<or>
      (\<exists>e. ev = [Es_body_failed k e] \<and> es_fix_failed_last cfg \<and> res = Netty_decoder_failure e))\<close>
  using es_pipelining_step_last_open[of cfg k d t res] by blast

lemma es_last_ok:
  assumes ok: \<open>dispatch_message_ok cfg E k l\<close> and ml: \<open>m' = l\<lparr> dm_data := dm_data l @ d, dm_trailers := t, dm_last := Some res \<rparr>\<close>
    and cl: \<open>dm_last l = None\<close> and hs: \<open>dispatch_head_ok (dm_head l)\<close> and dd: \<open>dm_data l = es_data E k\<close> and dh: \<open>\<exists>h. Es_dispatch k h \<in> set E\<close>
    and ev: \<open>(ev = [Es_body k d True] \<and> (es_fix_failed_last cfg \<longrightarrow> res = Netty_decoder_success)) \<or>
      (\<exists>e. ev = [Es_body_failed k e] \<and> es_fix_failed_last cfg \<and> res = Netty_decoder_failure e)\<close>
  shows \<open>dispatch_message_ok cfg (E @ ev) k m'\<close>
proof -
  have stp: \<open>dispatch_message_extends l m'\<close> using ml cl by (auto simp: dispatch_message_extends_def)
  have dm: \<open>dm_data m' = dm_data l @ d\<close> using ml by simp
  from ev show ?thesis
  proof (elim disjE conjE exE)
    assume e: \<open>ev = [Es_body k d True]\<close> and fx: \<open>es_fix_failed_last cfg \<longrightarrow> res = Netty_decoder_success\<close>
    have ed: \<open>es_data [Es_body k d True] k = d\<close> by (simp add: es_data_single_body)
    show ?thesis
      apply (rule dispatch_message_ok_upd[OF ok stp])
      using e fx dh ml dd cl hs dm ed by (auto simp: dm_complete_def)
  next
    fix e assume e: \<open>ev = [Es_body_failed k e]\<close> and fx: \<open>es_fix_failed_last cfg\<close> \<open>res = Netty_decoder_failure e\<close>
    have ed: \<open>es_data [Es_body_failed k e] k = []\<close> by simp
    show ?thesis
      apply (rule dispatch_message_ok_upd[OF ok stp])
      using e fx dh ml dd cl hs dm ed by (auto simp: dm_complete_def)
  qed
qed

lemma dispatch_invariant_last:
  assumes g: \<open>dispatch_invariant_core cfg st evs ms\<close> and ne: \<open>ms \<noteq> []\<close> and lv: \<open>dispatch_live cfg st evs ms\<close>
    and s: \<open>es_step cfg st (Netty_last_http_content_object d t res) = (st', new)\<close>
  shows \<open>dispatch_invariant cfg st' (evs @ new) (dispatch_group_step ms (Netty_last_http_content_object d t res))\<close>
proof -
  let ?k = \<open>length ms - 1\<close>
  let ?l = \<open>last ms\<close>
  let ?L = \<open>Netty_last_http_content_object d t res\<close>
  have lm: \<open>Suc ?k = length ms\<close> using ne by (cases ms) auto
  have nk: \<open>es_message_count st = Suc ?k\<close> using g lm by (simp add: dispatch_invariant_core_def)
  have nr: \<open>\<forall>r. ?L \<noteq> dispatch_request_object r\<close> by simp
  have ok: \<open>dispatch_message_ok cfg evs ?k ?l\<close> using g ne by (auto simp: dispatch_invariant_core_def last_conv_nth)
  have g1: \<open>\<forall>e \<in> set evs. es_event_index e < length ms\<close> using g by (simp add: dispatch_invariant_core_def)
  define m' where \<open>m' = (if dm_last ?l = None then ?l\<lparr> dm_data := dm_data ?l @ d, dm_trailers := t, dm_last := Some res \<rparr> else ?l)\<close>
  have ms': \<open>dispatch_group_step ms ?L = butlast ms @ [m']\<close> unfolding m'_def by (rule dispatch_group_step_last_msg[OF ne])
  have stp: \<open>dispatch_message_extends ?l m'\<close> by (auto simp: dispatch_message_extends_def m'_def)
  from es_step_oth[OF nr s nk] show ?thesis
  proof (rule disjE)
    assume A: \<open>(new = [] \<or> new = [Es_reject ?k]) \<and> (es_decompressor_state st' \<or> fst (es_content_size_state st')) \<and> es_message_count st' = Suc ?k\<close>
    have \<open>es_message_count st' = length ms\<close> using A lm by simp
    then have \<open>dispatch_invariant cfg st' (evs @ new) (butlast ms @ [m'])\<close>
      by (rule dispatch_invariant_stuck[OF g ne refl stp A[THEN conjunct1] A[THEN conjunct2, THEN conjunct1]])
    then show ?thesis by (simp only: ms')
  next
    assume B: \<open>\<not> es_decompressor_state st \<and> \<not> fst (es_content_size_state st) \<and> \<not> es_decompressor_state st' \<and> \<not> fst (es_content_size_state st') \<and> es_message_count st' = Suc ?k \<and>
      es_empty_chunk_step (es_empty_chunk_state st) (?k, ?L) = (es_empty_chunk_state st', snd (es_empty_chunk_step (es_empty_chunk_state st) (?k, ?L))) \<and>
      es_apply_handler (es_pipelining_step cfg) (es_pipelining_state st) (snd (es_empty_chunk_step (es_empty_chunk_state st) (?k, ?L))) = (es_pipelining_state st', new)\<close>
    from B show ?thesis
    proof (elim conjE)
      assume al: \<open>\<not> es_decompressor_state st\<close> \<open>\<not> fst (es_content_size_state st)\<close> \<open>\<not> es_decompressor_state st'\<close> \<open>\<not> fst (es_content_size_state st')\<close> \<open>es_message_count st' = Suc ?k\<close>
        and ece: \<open>es_empty_chunk_step (es_empty_chunk_state st) (?k, ?L) = (es_empty_chunk_state st', snd (es_empty_chunk_step (es_empty_chunk_state st) (?k, ?L)))\<close>
        and stg: \<open>es_apply_handler (es_pipelining_step cfg) (es_pipelining_state st) (snd (es_empty_chunk_step (es_empty_chunk_state st) (?k, ?L))) = (es_pipelining_state st', new)\<close>
      from lv al(1,2) have lv': \<open>netty_req_result (dm_head ?l) = Netty_decoder_success\<close>
        \<open>\<exists>r. dm_data ?l = es_data evs ?k @ r \<and> (dm_last ?l = None \<longrightarrow> r = [])\<close>
        \<open>case es_empty_chunk_state st of
           Some (j, r1) \<Rightarrow> j = ?k \<and> es_head_edit (dm_head ?l) r1 \<and> dm_last ?l = None \<and> dm_data ?l = [] \<and>
                           es_data evs ?k = [] \<and> ?k \<notin> set (dispatch_indices evs)
         | None \<Rightarrow> ?k \<in> set (dispatch_indices evs) \<and> (es_pipelining_state st \<longleftrightarrow> dm_last ?l = None)\<close>
        by (simp_all add: dispatch_live_def)
      obtain r0 where r0': \<open>dm_data ?l = es_data evs ?k @ r0 \<and> (dm_last ?l = None \<longrightarrow> r0 = [])\<close> by (rule exE[OF lv'(2)])
    then have r0: \<open>dm_data ?l = es_data evs ?k @ r0\<close> \<open>dm_last ?l = None \<longrightarrow> r0 = []\<close> by simp_all
      have fin: \<open>\<And>nw. \<lbrakk> new = nw; \<forall>e \<in> set nw. es_event_index e = ?k; sorted_wrt (<) (dispatch_indices nw);
          \<forall>x \<in> set (dispatch_indices nw). \<forall>y \<in> set (dispatch_indices evs). y < x;
          dispatch_message_ok cfg (evs @ nw) ?k m'; dispatch_live cfg st' (evs @ nw) (butlast ms @ [m']) \<rbrakk> \<Longrightarrow> dispatch_invariant cfg st' (evs @ new) (dispatch_group_step ms ?L)\<close>
        using dispatch_invariant_content_finish[OF g ne ms'] ms' lm al(5) by simp
      show ?thesis
      proof (cases \<open>es_empty_chunk_state st\<close>)
        case None
        with lv'(3) have kd: \<open>?k \<in> set (dispatch_indices evs)\<close> and pl: \<open>es_pipelining_state st \<longleftrightarrow> dm_last ?l = None\<close> by simp_all
        from kd obtain h where dh: \<open>Es_dispatch ?k h \<in> set evs\<close> by (auto simp: dispatch_indices_mem)
        from ece stg None have e1: \<open>es_empty_chunk_state st' = None\<close> and e2: \<open>es_apply_handler (es_pipelining_step cfg) (es_pipelining_state st) [(?k, ?L)] = (es_pipelining_state st', new)\<close>
          by (simp_all add: es_empty_chunk_step_def)
        show ?thesis
        proof (cases \<open>dm_last ?l = None\<close>)
          case True
          with pl have p: \<open>es_pipelining_state st\<close> by simp
          from es_pipelining_step_last_ev[of cfg ?k d t res]
          obtain ev where evp: \<open>es_pipelining_step cfg True (?k, ?L) = (False, ev)\<close>
            and evc: \<open>(ev = [Es_body ?k d True] \<and> (es_fix_failed_last cfg \<longrightarrow> res = Netty_decoder_success)) \<or>
              (\<exists>e. ev = [Es_body_failed ?k e] \<and> es_fix_failed_last cfg \<and> res = Netty_decoder_failure e)\<close> by blast
          from e2 p evp have pl': \<open>es_pipelining_state st' = False\<close> and nw: \<open>new = ev\<close> by simp_all
          have mm: \<open>m' = ?l\<lparr> dm_data := dm_data ?l @ d, dm_trailers := t, dm_last := Some res \<rparr>\<close> using True by (simp add: m'_def)
          have dd: \<open>dm_data ?l = es_data evs ?k\<close> using r0 True by simp
          show ?thesis
          proof (rule fin[OF nw])
            from evc show \<open>\<forall>e \<in> set ev. es_event_index e = ?k\<close> by auto
            from evc show \<open>sorted_wrt (<) (dispatch_indices ev)\<close> by (auto simp: dispatch_indices_def)
            from evc show \<open>\<forall>x \<in> set (dispatch_indices ev). \<forall>y \<in> set (dispatch_indices evs). y < x\<close> by (auto simp: dispatch_indices_def)
            show \<open>dispatch_message_ok cfg (evs @ ev) ?k m'\<close>
              by (rule es_last_ok[OF ok mm True lv'(1) dd _ evc]) (use dh in blast)
            show \<open>dispatch_live cfg st' (evs @ ev) (butlast ms @ [m'])\<close>
              using lv'(1) mm e1 pl' dh evc r0 True by (auto simp: dispatch_live_def dispatch_indices_def es_data_cons)
          qed
        next
          case False
          with pl have p: \<open>\<not> es_pipelining_state st\<close> by simp
          from e2 p have pl': \<open>es_pipelining_state st' = False\<close> and nw': \<open>new = []\<close> by (simp_all add: es_pipelining_step_def)
          have mm: \<open>m' = ?l\<close> unfolding m'_def using False by (rule if_not_P)
          show ?thesis
          proof (rule fin[OF nw'])
            show \<open>dispatch_message_ok cfg (evs @ []) ?k m'\<close> using ok mm by simp
            show \<open>dispatch_live cfg st' (evs @ []) (butlast ms @ [m'])\<close>
              using lv' mm e1 pl' p kd False ne by (auto simp: dispatch_live_def)
          qed (simp_all add: dispatch_indices_def)
        qed
      next
        case (Some jr)
        then obtain j r1 where jr: \<open>es_empty_chunk_state st = Some (j, r1)\<close> by (cases jr) auto
        from lv'(3) jr have jk: \<open>j = ?k\<close> and he: \<open>es_head_edit (dm_head ?l) r1\<close> and cl: \<open>dm_last ?l = None\<close>
          and d0: \<open>dm_data ?l = []\<close> and e0: \<open>es_data evs ?k = []\<close> and nd: \<open>?k \<notin> set (dispatch_indices evs)\<close> by simp_all
        define r1' where \<open>r1' = (if d = [] then r1\<lparr> netty_req_headers := es_empty_chunk_headers (netty_req_headers r1) \<rparr> else r1)\<close>
        have he': \<open>es_head_edit (dm_head ?l) r1'\<close> unfolding r1'_def using he es_head_edit_trans_unchunk by auto
        have hr1: \<open>dispatch_head_ok r1'\<close> using he' lv'(1) by (simp add: es_head_edit_def)
        from ece stg jr jk have e1: \<open>es_empty_chunk_state st' = None\<close> and
          e2: \<open>es_apply_handler (es_pipelining_step cfg) (es_pipelining_state st) [(?k, dispatch_request_object r1'), (?k, ?L)] = (es_pipelining_state st', new)\<close>
          by (simp_all add: es_empty_chunk_step_def r1'_def)
        from es_pipelining_step_last_ev[of cfg ?k d t res]
        obtain ev where evp: \<open>es_pipelining_step cfg True (?k, ?L) = (False, ev)\<close>
          and evc: \<open>(ev = [Es_body ?k d True] \<and> (es_fix_failed_last cfg \<longrightarrow> res = Netty_decoder_success)) \<or>
            (\<exists>e. ev = [Es_body_failed ?k e] \<and> es_fix_failed_last cfg \<and> res = Netty_decoder_failure e)\<close> by blast
        from e2 hr1 evp have pl': \<open>es_pipelining_state st' = False\<close> and nw': \<open>new = Es_dispatch ?k r1' # ev\<close>
          by (simp_all add: es_pipelining_step_req_ok)
        have mm: \<open>m' = ?l\<lparr> dm_data := dm_data ?l @ d, dm_trailers := t, dm_last := Some res \<rparr>\<close> using cl by (simp add: m'_def)
        have okd: \<open>dispatch_message_ok cfg (evs @ [Es_dispatch ?k r1']) ?k ?l\<close>
          apply (rule dispatch_message_ok_upd[OF ok _ _ _ _ _ _ _ _])
          using he' d0 e0 cl lv'(1) by (auto simp: dispatch_message_extends_def)
        have dd: \<open>dm_data ?l = es_data (evs @ [Es_dispatch ?k r1']) ?k\<close> using d0 e0 by (simp add: es_data_def)
        show ?thesis
        proof (rule fin[OF nw'])
          from evc show \<open>\<forall>e \<in> set (Es_dispatch ?k r1' # ev). es_event_index e = ?k\<close> by auto
          from evc show \<open>sorted_wrt (<) (dispatch_indices (Es_dispatch ?k r1' # ev))\<close> by (auto simp: dispatch_indices_def)
          show \<open>\<forall>x \<in> set (dispatch_indices (Es_dispatch ?k r1' # ev)). \<forall>y \<in> set (dispatch_indices evs). y < x\<close>
          proof (intro ballI)
            fix x y assume x: \<open>x \<in> set (dispatch_indices (Es_dispatch ?k r1' # ev))\<close> and y: \<open>y \<in> set (dispatch_indices evs)\<close>
            from x evc have xk: \<open>x = ?k\<close> by (auto simp: dispatch_indices_def)
            from y obtain h where \<open>Es_dispatch y h \<in> set evs\<close> by (auto simp: dispatch_indices_mem)
            with g1 lm have \<open>y < Suc ?k\<close> by force
            moreover from y nd have \<open>y \<noteq> ?k\<close> by auto
            ultimately show \<open>y < x\<close> using xk by simp
          qed
          have \<open>dispatch_message_ok cfg ((evs @ [Es_dispatch ?k r1']) @ ev) ?k m'\<close>
            by (rule es_last_ok[OF okd mm cl lv'(1) dd _ evc]) (rule exI[of _ r1'], simp)
          then show \<open>dispatch_message_ok cfg (evs @ Es_dispatch ?k r1' # ev) ?k m'\<close> by simp
          show \<open>dispatch_live cfg st' (evs @ Es_dispatch ?k r1' # ev) (butlast ms @ [m'])\<close>
            using lv'(1) mm cl e1 pl' evc d0 e0 by (auto simp: dispatch_live_def dispatch_indices_def es_data_cons es_data_single_body)
        qed
      qed
    qed
  qed
qed

subsection \<open>The whole run\<close>

lemma dispatch_apply_handler_invariant:
  assumes \<open>dispatch_invariant cfg st evs ms\<close> and \<open>ms \<noteq> [] \<or> objs = [] \<or> (\<exists>r. hd objs = dispatch_request_object r)\<close> and \<open>es_apply_handler (es_step cfg) st objs = (st', new)\<close>
  shows \<open>dispatch_invariant cfg st' (evs @ new) (foldl dispatch_group_step ms objs)\<close>
  using assms
proof (induction objs arbitrary: st evs ms new st')
  case Nil
  then show ?case by simp
next
  case (Cons obj rest)
  obtain st1 o1 where s1: \<open>es_step cfg st obj = (st1, o1)\<close> by (cases \<open>es_step cfg st obj\<close>)
  obtain st2 o2 where s2: \<open>es_apply_handler (es_step cfg) st1 rest = (st2, o2)\<close> by (cases \<open>es_apply_handler (es_step cfg) st1 rest\<close>)
  from Cons.prems(3) s1 s2 have nw: \<open>new = o1 @ o2\<close> \<open>st' = st2\<close> by simp_all
  from Cons.prems(1) have g: \<open>dispatch_invariant_core cfg st evs ms\<close> by (simp add: dispatch_invariant_def)
  have step: \<open>dispatch_invariant cfg st1 (evs @ o1) (dispatch_group_step ms obj) \<and> dispatch_group_step ms obj \<noteq> []\<close>
  proof (cases obj)
    case (Netty_http_request_object r)
    with s1 have \<open>es_step cfg st (dispatch_request_object r) = (st1, o1)\<close> by simp
    note e = dispatch_invariant_head[OF g this]
    show ?thesis unfolding Netty_http_request_object by (simp add: dispatch_group_step_request dispatch_new_message_def e[unfolded dispatch_new_message_def])
  next
    case (Netty_http_content_object d)
    with Cons.prems(2) have ne: \<open>ms \<noteq> []\<close> by auto
    from Cons.prems(1) ne have lv: \<open>dispatch_live cfg st evs ms\<close> by (simp add: dispatch_invariant_def)
    from s1 Netty_http_content_object have s1': \<open>es_step cfg st (Netty_http_content_object d) = (st1, o1)\<close> by simp
    note e = dispatch_invariant_content[OF g ne lv s1']
    have ne': \<open>dispatch_group_step ms (Netty_http_content_object d) \<noteq> []\<close> using ne by (simp add: dispatch_group_step_content)
    show ?thesis unfolding Netty_http_content_object by (rule conjI[OF e ne'])
  next
    case (Netty_last_http_content_object d t res)
    with Cons.prems(2) have ne: \<open>ms \<noteq> []\<close> by auto
    from Cons.prems(1) ne have lv: \<open>dispatch_live cfg st evs ms\<close> by (simp add: dispatch_invariant_def)
    from s1 Netty_last_http_content_object have s1': \<open>es_step cfg st (Netty_last_http_content_object d t res) = (st1, o1)\<close> by simp
    note e = dispatch_invariant_last[OF g ne lv s1']
    have ne': \<open>dispatch_group_step ms (Netty_last_http_content_object d t res) \<noteq> []\<close> using ne by (simp add: dispatch_group_step_last)
    show ?thesis unfolding Netty_last_http_content_object by (rule conjI[OF e ne'])
  qed
  from Cons.IH[OF conjunct1[OF step] _ s2] step show ?case using nw by (simp add: ac_simps)
qed

lemma dispatch_run_invariant:
  assumes \<open>objects_well_shaped objs\<close>
  shows \<open>\<exists>st. dispatch_invariant cfg st (es_run cfg objs) (group_objects objs)\<close>
proof -
  from assms have ws: \<open>[] \<noteq> [] \<or> objs = [] \<or> (\<exists>r. hd objs = dispatch_request_object r)\<close>
    by (cases objs) (auto simp: objects_well_shaped_def split: netty_http_object.splits)
  obtain st' new where r: \<open>es_apply_handler (es_step cfg) es_init objs = (st', new)\<close> by (cases \<open>es_apply_handler (es_step cfg) es_init objs\<close>)
  from dispatch_apply_handler_invariant[OF dispatch_invariant_init ws r] r
  show ?thesis by (auto simp: es_run_def group_objects_foldl)
qed

section \<open>The decoder's output has at most one message beyond the profile's requests\<close>

text \<open>
  Netty_Contract proves that every @{emph \<open>complete\<close>} decoded message is the profile's request at its position (@{text decoder_sound_proved}), and its invariant @{const soundness_invariant} also records, in @{const soundness_pending_invariant},
  that the unfinished part of the output is the objects of one message. That gives the count below, which says that after the messages that the profile reads, the decoder has handed over at most one
  more message (the one in progress, a failed one, or the failed head of the end of the input).
\<close>

lemma soundness_pending_invariant_at_most_one_message: \<open>soundness_pending_invariant st pending pending_objs \<Longrightarrow> length (group_objects pending_objs) \<le> 1\<close>
proof -
  assume p: \<open>soundness_pending_invariant st pending pending_objs\<close>
  have base: \<open>pending_objs = [] \<or> (\<exists>mf ds. pending_objs = soundness_body_outputs mf ds) \<or> soundness_failed_shape pending_objs\<close>
  proof (cases \<open>netty_ds_state st\<close>)
    case Netty_bad_message
    with p show ?thesis by (simp add: soundness_pending_invariant_def)
  qed (use p in \<open>auto simp: soundness_pending_invariant_def soundness_pending_initial_def soundness_pending_header_def soundness_pending_fixed_def soundness_pending_chunk_size_def soundness_pending_chunk_data_def soundness_pending_footer_def\<close>)
  then show ?thesis
  proof (elim disjE exE)
    assume \<open>pending_objs = []\<close> then show ?thesis by (simp add: group_objects_def)
  next
    fix mf ds assume \<open>pending_objs = soundness_body_outputs mf ds\<close> then show ?thesis by (simp add: group_body_outs)
  next
    assume \<open>soundness_failed_shape pending_objs\<close> then show ?thesis unfolding soundness_failed_shape_def
    proof (elim disjE exE)
      assume \<open>pending_objs = []\<close> then show ?thesis by (simp add: group_objects_def)
    next
      fix m e assume \<open>pending_objs = [Netty_http_request_object (m\<lparr> netty_req_result := Netty_decoder_failure e \<rparr>)]\<close>
      then show ?thesis by (simp add: group_objects_foldl dispatch_group_step_request)
    next
      fix mf ds e assume \<open>pending_objs = soundness_body_outputs mf ds @ [Netty_last_http_content_object [] [] (Netty_decoder_failure e)]\<close>
      then show ?thesis by (simp add: group_body_outs_last)
    qed
  qed
qed

lemma soundness_invariant_count:
  assumes \<open>soundness_invariant raw st outs\<close> \<open>profile_stream raw = (reqs, t)\<close>
  shows \<open>length (group_objects outs) \<le> length reqs + 1\<close>
proof -
  from assms(1) obtain closed_messages reqs0 pending unconsumed closed_objs pending_objs where h: \<open>raw = concat closed_messages @ pending @ unconsumed\<close> \<open>list_all2 soundness_closed_message closed_messages reqs0\<close> \<open>outs = closed_objs @ pending_objs\<close> \<open>soundness_closed_outputs closed_objs\<close> \<open>soundness_head_ok closed_objs\<close>
    \<open>list_all2 message_matches (group_objects closed_objs) reqs0\<close> \<open>soundness_pending_invariant st pending pending_objs\<close> unfolding soundness_invariant_def by blast
  from profile_stream_closed[OF h(2), of \<open>pending @ unconsumed\<close>] h(1) assms(2)
  obtain rs where reqs: \<open>reqs = reqs0 @ rs\<close> by auto
  have g: \<open>group_objects outs = group_objects closed_objs @ group_objects pending_objs\<close>
    using group_objects_append_closed[of closed_objs pending_objs] h(3,4) by (auto simp: soundness_closed_outputs_def soundness_is_last_object_def)
  have \<open>length (group_objects closed_objs) = length reqs0\<close> by (rule list_all2_lengthD[OF h(6)])
  with g reqs soundness_pending_invariant_at_most_one_message[OF h(7)]
  show ?thesis by simp
qed

lemma soundness_invariant_count_closed:
  assumes \<open>soundness_step_ok fixes config\<close> \<open>soundness_invariant raw st1 o1\<close> \<open>netty_channel_input_closed fixes config st1 = (st2, o2)\<close> \<open>profile_stream raw = (reqs, t)\<close>
  shows \<open>length (group_objects (o1 @ o2)) \<le> length reqs + 1\<close>
proof -
  obtain st1' o1' where c: \<open>netty_call_decode fixes config st1 = (st1', o1')\<close> by (cases \<open>netty_call_decode fixes config st1\<close>)
  obtain st2' o2' where l: \<open>netty_decode_last fixes config st1' = (st2', o2')\<close> by (cases \<open>netty_decode_last fixes config st1'\<close>)
  from assms(3) c l have out: \<open>o2 = o1' @ o2'\<close> by (simp add: netty_channel_input_closed_def)
  from c have i1: \<open>soundness_invariant raw st1' (o1 @ o1')\<close> unfolding netty_call_decode_def by (rule soundness_invariant_call_decode_loop[OF assms(1) assms(2)])
  obtain st3 o3 where d: \<open>(if netty_ds_buffer st1' = [] then (st1', []) else netty_decode fixes config st1') = (st3, o3)\<close> by fastforce
  have i3: \<open>soundness_invariant raw st3 ((o1 @ o1') @ o3)\<close>
  proof (cases \<open>netty_ds_buffer st1' = []\<close>)
    case True
    with d have \<open>st3 = st1'\<close> \<open>o3 = []\<close> by simp_all
    with i1 show ?thesis by simp
  next
    case False
    with d have \<open>netty_decode fixes config st1' = (st3, o3)\<close> by simp
    from soundness_invariant_decode[OF assms(1) i1 this]
    show ?thesis .
  qed
  obtain st4 o4 where b: \<open>netty_decode_last_by_state st3 = (st4, o4)\<close> by (cases \<open>netty_decode_last_by_state st3\<close>)
  from l d b have \<open>o2' = o3 @ o4\<close> by (simp add: netty_decode_last_def)
  with out have all: \<open>o1 @ o2 = ((o1 @ o1') @ o3) @ o4\<close> by simp
  from i3 obtain closed_messages reqs0 pending unconsumed closed_objs pending_objs where h: \<open>raw = concat closed_messages @ pending @ unconsumed\<close> \<open>list_all2 soundness_closed_message closed_messages reqs0\<close> \<open>(o1 @ o1') @ o3 = closed_objs @ pending_objs\<close> \<open>soundness_closed_outputs closed_objs\<close> \<open>soundness_head_ok closed_objs\<close>
    \<open>list_all2 message_matches (group_objects closed_objs) reqs0\<close> \<open>soundness_pending_invariant st3 pending pending_objs\<close> unfolding soundness_invariant_def by blast
  from profile_stream_closed[OF h(2), of \<open>pending @ unconsumed\<close>] h(1) assms(4)
  obtain rs where reqs: \<open>reqs = reqs0 @ rs\<close> by auto
  have lo: \<open>length (group_objects closed_objs) = length reqs0\<close> by (rule list_all2_lengthD[OF h(6)])
  have g: \<open>group_objects (closed_objs @ pending_objs @ o4) = group_objects closed_objs @ group_objects (pending_objs @ o4)\<close>
    using group_objects_append_closed[of closed_objs \<open>pending_objs @ o4\<close>] h(4) by (auto simp: soundness_closed_outputs_def soundness_is_last_object_def)
  show ?thesis
  proof (cases \<open>netty_ds_state st3 = Netty_read_header\<close>)
    case True
    with h(7) have pending_objs: \<open>pending_objs = []\<close> by (simp add: soundness_pending_invariant_def soundness_pending_header_def)
    from b True obtain m where \<open>o4 = [Netty_http_request_object m]\<close>
      by (auto simp: netty_decode_last_by_state_def netty_invalid_message_def Let_def split: prod.splits)
    then have \<open>length (group_objects o4) \<le> 1\<close> by (simp add: group_objects_foldl dispatch_group_step_request)
    have eq: \<open>o1 @ o2 = closed_objs @ pending_objs @ o4\<close> using all h(3) by simp
    show ?thesis unfolding eq g using \<open>length (group_objects o4) \<le> 1\<close> pending_objs lo reqs by simp
  next
    case False
    have o4: \<open>o4 = []\<close> using b False h(7)
      by (cases \<open>netty_ds_state st3\<close>) (auto simp: netty_decode_last_by_state_def soundness_pending_invariant_def split: if_splits)
    from soundness_invariant_count[OF i3 assms(4)] all o4
    show ?thesis by simp
  qed
qed

lemma msgs_count:
  assumes \<open>is_segmentation segs raw\<close> \<open>profile_stream raw = (reqs, t)\<close>
  shows \<open>length (msgs_of segs input_closed) \<le> length reqs + 1\<close>
proof -
  note ok = soundness_step_ok_contract
  obtain st1 o1 where r: \<open>netty_channel_read_all contract_fixes es_decoder_config segs (netty_initial_decoder_state contract_fixes es_decoder_config) = (st1, o1)\<close>
    by (cases \<open>netty_channel_read_all contract_fixes es_decoder_config segs (netty_initial_decoder_state contract_fixes es_decoder_config)\<close>)
  from soundness_invariant_channel_read_all[OF ok soundness_invariant_initial r] assms(1)
  have i1: \<open>soundness_invariant raw st1 o1\<close> by (simp add: is_segmentation_def)
  show ?thesis
  proof (cases input_closed)
    case True
    obtain st2 o2 where c: \<open>netty_channel_input_closed contract_fixes es_decoder_config st1 = (st2, o2)\<close>
      by (cases \<open>netty_channel_input_closed contract_fixes es_decoder_config st1\<close>)
    from soundness_invariant_count_closed[OF ok i1 c assms(2)] True r c
    show ?thesis by (simp add: msgs_of_def decode_reads_def netty_decode_segments_def)
  next
    case False
    from soundness_invariant_count[OF i1 assms(2)] False r
    show ?thesis by (simp add: msgs_of_def decode_reads_def netty_decode_segments_def)
  qed
qed

section \<open>Dispatch safety\<close>

text \<open>
  @{text dispatch_safe} is the statement C1' (DESIGN.md, section 5), for every segmentation of every stream within the limits. Let @{text ms} be the messages the decoder hands over,
  @{text reqs} the profile's strict parse of the stream and @{text evs} the events the ES handlers produce.
  \<^enum> (order) message indices of dispatches strictly increase: requests reach the REST layer in stream order, each at most once.
  \<^enum> (head) a dispatched head is message @{text i}'s head, edited only as in @{const es_head_edit} (Expect removed, @{text chunked} Transfer-Encoding entries re-set), and it was a decoder success;
    if the message is complete it is the profile's request @{text i}. Every index is at most @{text "length reqs"}: past the profile's requests there is at most the one message in progress or failed.
  \<^enum> (bad) a bad-request event is for a failed head, at index at most @{text "length reqs"}; it is not a dispatch.
  \<^enum> (body) the data delivered for message @{text i} is a prefix of its decoded data, preceded by a dispatch of it. A body is delivered as complete only for a message whose last object was seen
    (as shipped), and, with the fix ES-AF1, only for a message that is complete and equals the profile's request @{text i}, with exactly its body delivered.
  \<^enum> (altered) a request the decompressor would alter has a supported Content-Encoding: excluded by P0 (@{const es_decoder_active}).
\<close>

theorem dispatch_safe:
  assumes lim: \<open>within_limits raw\<close> and soundness_segment: \<open>is_segmentation segs raw\<close> and ps: \<open>profile_stream raw = (reqs, term)\<close>
  shows \<open>sorted_wrt (<) (dispatch_indices (es_events cfg segs input_closed))\<close>
    and \<open>Es_dispatch i h \<in> set (es_events cfg segs input_closed) \<Longrightarrow>
        i < length (msgs_of segs input_closed) \<and> i \<le> length reqs \<and> netty_req_result (dm_head (msgs_of segs input_closed ! i)) = Netty_decoder_success \<and>
        es_head_edit (dm_head (msgs_of segs input_closed ! i)) h \<and>
        (dm_complete (msgs_of segs input_closed ! i) \<longrightarrow> i < length reqs \<and> message_matches (msgs_of segs input_closed ! i) (reqs ! i))\<close>
    and \<open>Es_bad_request i e \<in> set (es_events cfg segs input_closed) \<Longrightarrow>
        i \<le> length reqs \<and> netty_req_result (dm_head (msgs_of segs input_closed ! i)) = Netty_decoder_failure e\<close>
    and \<open>Es_body i d b \<in> set (es_events cfg segs input_closed) \<Longrightarrow>
        i \<le> length reqs \<and> (\<exists>h. Es_dispatch i h \<in> set (es_events cfg segs input_closed)) \<and>
        (\<exists>r. dm_data (msgs_of segs input_closed ! i) = es_data (es_events cfg segs input_closed) i @ r)\<close>
    and \<open>Es_body i d True \<in> set (es_events cfg segs input_closed) \<Longrightarrow> dm_last (msgs_of segs input_closed ! i) \<noteq> None\<close>
    and \<open>es_fix_failed_last cfg \<Longrightarrow> Es_body i d True \<in> set (es_events cfg segs input_closed) \<Longrightarrow>
        i < length reqs \<and> message_matches (msgs_of segs input_closed ! i) (reqs ! i) \<and> es_data (es_events cfg segs input_closed) i = dm_data (msgs_of segs input_closed ! i)\<close>
    and \<open>Es_altered i \<in> set (es_events cfg segs input_closed) \<Longrightarrow> es_decoder_active (netty_req_headers (dm_head (msgs_of segs input_closed ! i)))\<close>
    and \<open>ev \<in> set (es_events cfg segs input_closed) \<Longrightarrow> es_event_index ev \<le> length reqs\<close>
proof -
  let ?objs = \<open>decode_reads es_decoder_config segs input_closed\<close>
  let ?evs = \<open>es_events cfg segs input_closed\<close>
  let ?ms = \<open>msgs_of segs input_closed\<close>
  from decoder_sound_proved lim soundness_segment have ds: \<open>decoder_sound segs input_closed raw\<close> by (simp add: decoder_sound_contract_def)
  then have ws: \<open>objects_well_shaped ?objs\<close> and comp: \<open>\<forall>i < length ?ms. dm_complete (?ms ! i) \<longrightarrow> i < length reqs \<and> message_matches (?ms ! i) (reqs ! i)\<close>
    by (simp_all add: decoder_sound_def ps)
  have ex: \<open>\<exists>st. dispatch_invariant cfg st ?evs ?ms\<close> using dispatch_run_invariant[OF ws, of cfg] by (simp add: es_events_def msgs_of_def)
  obtain st where inv: \<open>dispatch_invariant cfg st ?evs ?ms\<close> by (rule exE[OF ex])
  then have g: \<open>dispatch_invariant_core cfg st ?evs ?ms\<close> by (simp add: dispatch_invariant_def)
  have cnt: \<open>length ?ms \<le> length reqs + 1\<close> by (rule msgs_count[OF soundness_segment ps])
  have idx: \<open>\<And>ev. ev \<in> set ?evs \<Longrightarrow> es_event_index ev < length ?ms\<close> using g by (simp add: dispatch_invariant_core_def)
  have ok: \<open>\<And>i. i < length ?ms \<Longrightarrow> dispatch_message_ok cfg ?evs i (?ms ! i)\<close> using g by (simp add: dispatch_invariant_core_def)
  show \<open>sorted_wrt (<) (dispatch_indices ?evs)\<close> using g by (simp add: dispatch_invariant_core_def)
  show \<open>ev \<in> set ?evs \<Longrightarrow> es_event_index ev \<le> length reqs\<close> for ev using idx[of ev] cnt by simp
  show \<open>Es_dispatch i h \<in> set ?evs \<Longrightarrow> i < length ?ms \<and> i \<le> length reqs \<and> netty_req_result (dm_head (?ms ! i)) = Netty_decoder_success \<and>
      es_head_edit (dm_head (?ms ! i)) h \<and> (dm_complete (?ms ! i) \<longrightarrow> i < length reqs \<and> message_matches (?ms ! i) (reqs ! i))\<close> for i h
  proof -
    assume d: \<open>Es_dispatch i h \<in> set ?evs\<close>
    from idx[OF d] have i: \<open>i < length ?ms\<close> by simp
    from ok[OF i] d show ?thesis using i cnt comp unfolding dispatch_message_ok_def by auto
  qed
  show \<open>Es_bad_request i e \<in> set ?evs \<Longrightarrow> i \<le> length reqs \<and> netty_req_result (dm_head (?ms ! i)) = Netty_decoder_failure e\<close> for i e
  proof -
    assume d: \<open>Es_bad_request i e \<in> set ?evs\<close>
    from idx[OF d] have i: \<open>i < length ?ms\<close> by simp
    from ok[OF i] d show ?thesis using i cnt unfolding dispatch_message_ok_def by auto
  qed
  show \<open>Es_body i d b \<in> set ?evs \<Longrightarrow> i \<le> length reqs \<and> (\<exists>h. Es_dispatch i h \<in> set ?evs) \<and> (\<exists>r. dm_data (?ms ! i) = es_data ?evs i @ r)\<close> for i d b
  proof -
    assume d: \<open>Es_body i d b \<in> set ?evs\<close>
    from idx[OF d] have i: \<open>i < length ?ms\<close> by simp
    from ok[OF i] d show ?thesis using i cnt unfolding dispatch_message_ok_def by auto
  qed
  show \<open>Es_body i d True \<in> set ?evs \<Longrightarrow> dm_last (?ms ! i) \<noteq> None\<close> for i d
  proof -
    assume d: \<open>Es_body i d True \<in> set ?evs\<close>
    from idx[OF d] have i: \<open>i < length ?ms\<close> by simp
    from ok[OF i] d show ?thesis unfolding dispatch_message_ok_def by auto
  qed
  show \<open>es_fix_failed_last cfg \<Longrightarrow> Es_body i d True \<in> set ?evs \<Longrightarrow> i < length reqs \<and> message_matches (?ms ! i) (reqs ! i) \<and> es_data ?evs i = dm_data (?ms ! i)\<close> for i d
  proof -
    assume f: \<open>es_fix_failed_last cfg\<close> and d: \<open>Es_body i d True \<in> set ?evs\<close>
    from idx[OF d] have i: \<open>i < length ?ms\<close> by simp
    from ok[OF i] f d have \<open>dm_complete (?ms ! i)\<close> \<open>es_data ?evs i = dm_data (?ms ! i)\<close> unfolding dispatch_message_ok_def by auto
    with comp i show ?thesis by auto
  qed
  show \<open>Es_altered i \<in> set ?evs \<Longrightarrow> es_decoder_active (netty_req_headers (dm_head (?ms ! i)))\<close> for i
  proof -
    assume d: \<open>Es_altered i \<in> set ?evs\<close>
    from idx[OF d] have i: \<open>i < length ?ms\<close> by simp
    from ok[OF i] d show ?thesis unfolding dispatch_message_ok_def by auto
  qed
qed

end
