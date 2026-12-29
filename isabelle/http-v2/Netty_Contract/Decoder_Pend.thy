theory Decoder_Pend
  imports Decoder_Outputs Frame_Facts Initial_Cases Body_Lines
begin

section \<open>Overview\<close>

text \<open>
  The soundness invariant of the decoder, the part about the message that is in progress. Where the decoder is, in state @{text st}, the octets of the current message that it
  has consumed are @{text P} (the pending octets) and the objects it has emitted for it are @{text op}; the octets it has not consumed are @{text Bf} (the buffer).
  @{text \<open>pend_inv st P op\<close>} says, state by state, what @{text P} and @{text op} look like and what the state remembers (section 1):
  \<^item> leading lines / waiting for the request line: nothing emitted, @{text P} only CR LF pairs;
  \<^item> reading the head: the request line and the field lines so far, as the profile cuts them;
  \<^item> a Content-Length body: the head, the data so far; the state counts what is missing;
  \<^item> a chunked body: the head, the chunks so far, and the position inside the chunk that is being read (size line, data, delimiter, trailer section);
  \<^item> after a failure: @{text P} is whatever was consumed, the objects end with exactly one failure.
  A decoding step is described by @{text post} (section 2): the step consumes @{text Cons} from the buffer and either the message goes on (the invariant holds for the
  new state and @{text \<open>P @ Cons\<close>}), or it is finished: the octets @{text \<open>P @ Cons\<close>} are one closed profile message @{text req}, the emitted objects group into a single message
  that matches @{text req}, and the decoder is back at the start. Section 3 assembles the invariant over the whole input (@{text INV}) and shows that one step preserves it.
\<close>

section \<open>1. The invariant per state\<close>

definition nt_none :: \<open>netty_decoder_state \<Rightarrow> bool\<close> where
  \<open>nt_none st \<longleftrightarrow> netty_ds_name st = None \<and> netty_ds_trailer st = None\<close>

definition pi_initial :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>pi_initial st P op \<longleftrightarrow>
    netty_ds_message st = None \<and> nt_none st \<and> op = [] \<and> (\<exists>k. P = crlf_rep k) \<and>
    (netty_ds_state st = Netty_read_initial \<longrightarrow> (\<exists>c R. netty_ds_buffer st = c # R \<and> ri_first_ok c))\<close>

definition pi_header :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>pi_header st P op \<longleftrightarrow>
    netty_ds_trailer st = None \<and> op = [] \<and>
    (\<exists>m0 k l w0 w1 w2 Ls0. netty_ds_message st = Some m0 \<and> netty_req_result m0 = Netty_decoder_success \<and> rline_ok l w0 w1 w2 \<and>
       rl_ok (netty_req_line m0) w0 w1 w2 \<and> ts_lines_ok Ls0 \<and> P = crlf_rep k @ l @ crlf_s @ lines_crlf Ls0 \<and> hs_inv st (foldl fold_step [] Ls0))\<close>

definition hctx_te :: \<open>octet list \<Rightarrow> netty_http_request \<Rightarrow> int \<Rightarrow> bool \<Rightarrow> bool\<close> where
  \<open>hctx_te hr mf c chunked \<longleftrightarrow> head_ctx hr mf c \<and> ((netty_headers_get_all (netty_req_headers mf) netty_header_name_transfer_encoding \<noteq> []) = chunked)\<close>

definition pi_fixed :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>pi_fixed st P op \<longleftrightarrow>
    (\<exists>hr mf c Bd ds. hctx_te hr mf c False \<and> 0 < c \<and> P = hr @ Bd \<and> op = body_outs mf ds \<and> concat ds = Bd \<and>
       netty_ds_chunk_size st = c - int (length Bd) \<and> 0 < netty_ds_chunk_size st \<and> nt_none st)\<close>

definition pi_chunk_size :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>pi_chunk_size st P op \<longleftrightarrow>
    (\<exists>hr mf c C ds. hctx_te hr mf c True \<and> list_all valid_chunk C \<and> P = hr @ chunks_enc C \<and> op = body_outs mf ds \<and> concat ds = chunks_data C \<and> nt_none st)\<close>

text \<open>Inside a chunk: size digits @{text dg}, extension @{text ext}, and the data @{text Dp} read so far (fewer octets than the size while reading data, all of them while waiting for the delimiter).\<close>

definition pi_chunk_data :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool \<Rightarrow> bool\<close> where
  \<open>pi_chunk_data st P op complete \<longleftrightarrow>
    (\<exists>hr mf c C ds dg ext Dp. hctx_te hr mf c True \<and> list_all valid_chunk C \<and> dg \<in> lang chunk_size \<and> ext \<in> lang chunk_ext \<and>
       0 < hex_value dg \<and> hex_value dg \<le> 2 ^ 31 - 1 \<and> (if complete then length Dp = hex_value dg else length Dp < hex_value dg) \<and>
       P = hr @ chunks_enc C @ dg @ ext @ crlf_s @ Dp \<and> op = body_outs mf ds \<and> concat ds = chunks_data C @ Dp \<and>
       netty_ds_chunk_size st = int (hex_value dg - length Dp) \<and> nt_none st)\<close>

definition pi_footer :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>pi_footer st P op \<longleftrightarrow>
    (\<exists>hr mf c C ds zdg ext Ls. hctx_te hr mf c True \<and> list_all valid_chunk C \<and> zdg \<in> lang chunk_size \<and> hex_value zdg = 0 \<and> ext \<in> lang chunk_ext \<and>
       P = hr @ chunks_enc C @ zdg @ ext @ crlf_s @ lines_crlf Ls \<and> op = body_outs mf ds \<and> concat ds = chunks_data C \<and> ts_lines_ok Ls \<and> ti_inv st Ls)\<close>

definition bad_shape :: \<open>netty_http_object list \<Rightarrow> bool\<close> where
  \<open>bad_shape op \<longleftrightarrow>
    op = [] \<or> (\<exists>m e. op = [Netty_http_request_object (m\<lparr> netty_req_result := Netty_decoder_failure e \<rparr>)]) \<or>
    (\<exists>mf ds e. op = body_outs mf ds @ [Netty_last_http_content_object [] [] (Netty_decoder_failure e)])\<close>

definition pend_inv :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>pend_inv st P op =
    (case netty_ds_state st of
       Netty_skip_initial_line_chars \<Rightarrow> pi_initial st P op
     | Netty_read_initial \<Rightarrow> pi_initial st P op
     | Netty_read_header \<Rightarrow> pi_header st P op
     | Netty_read_fixed_length_content \<Rightarrow> pi_fixed st P op
     | Netty_read_chunk_size \<Rightarrow> pi_chunk_size st P op
     | Netty_read_chunked_content \<Rightarrow> pi_chunk_data st P op False
     | Netty_read_chunk_delimiter \<Rightarrow> pi_chunk_data st P op True
     | Netty_read_chunk_footer \<Rightarrow> pi_footer st P op
     | Netty_bad_message \<Rightarrow> bad_shape op
     | Netty_read_variable_length_content \<Rightarrow> False
     | Netty_skip_control_chars \<Rightarrow> False)\<close>

lemma pend_inv_shape: \<open>pend_inv st P op \<Longrightarrow> no_complete op \<and> head_ok op\<close>
proof (cases \<open>netty_ds_state st\<close>)
  case Netty_bad_message
  assume \<open>pend_inv st P op\<close>
  with Netty_bad_message have b: \<open>bad_shape op\<close> by (simp add: pend_inv_def)
  then show ?thesis
    by (auto simp: bad_shape_def no_complete_failed_head no_complete_body_outs_failed head_ok_Req head_ok_body_outs_app)
qed (auto simp: pend_inv_def pi_initial_def pi_header_def pi_fixed_def pi_chunk_size_def pi_chunk_data_def pi_footer_def no_complete_body_outs)

lemma pend_inv_append_buffer: \<open>pend_inv st P op \<Longrightarrow> pend_inv (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ b \<rparr>) P op\<close>
  by (cases \<open>netty_ds_state st\<close>)
     (auto simp: pend_inv_def pi_initial_def pi_header_def pi_fixed_def pi_chunk_size_def pi_chunk_data_def pi_footer_def nt_none_def hs_inv_def ti_inv_def
        netty_ds_headers_def)

section \<open>2. A decoding step\<close>

text \<open>
  @{text \<open>fall st P op Bf st' out\<close>}: the step consumed a prefix of the buffer @{text Bf}, the message goes on, and the invariant holds for the new state.
  @{text \<open>post\<close>}: either that, or the step finished the message.
\<close>

definition fall :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> octet list \<Rightarrow> netty_decoder_state \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>fall st P op Bf st' out \<longleftrightarrow>
    (\<exists>Cons Bf'. Bf = Cons @ Bf' \<and> netty_ds_buffer st' = map netty_byte_of_octet Bf' \<and> pend_inv st' (P @ Cons) (op @ out))\<close>

definition finished :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> octet list \<Rightarrow> netty_decoder_state \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>finished st P op Bf st' out \<longleftrightarrow>
    (\<exists>Cons Bf' req. Bf = Cons @ Bf' \<and> netty_ds_buffer st' = map netty_byte_of_octet Bf' \<and> closed_msg (P @ Cons) req \<and> closed_outs (op @ out) \<and>
       head_ok (op @ out) \<and> list_all2 message_matches (group_objects (op @ out)) [req] \<and> pend_inv st' [] [])\<close>

definition post :: \<open>netty_decoder_state \<Rightarrow> octet list \<Rightarrow> netty_http_object list \<Rightarrow> octet list \<Rightarrow> netty_decoder_state \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>post st P op Bf st' out \<longleftrightarrow> fall st P op Bf st' out \<or> finished st P op Bf st' out\<close>

text \<open>Two steps in a row: the first goes on, the second is described for the state the first reached.\<close>

lemma post_after_fall:
  assumes \<open>fall st P op Bf st1 o1\<close>
    \<open>\<And>P1 op1 Bf1. pend_inv st1 P1 op1 \<Longrightarrow> netty_ds_buffer st1 = map netty_byte_of_octet Bf1 \<Longrightarrow> post st1 P1 op1 Bf1 st2 o2\<close>
  shows \<open>post st P op Bf st2 (o1 @ o2)\<close>
proof -
  from assms(1) obtain C1 B1 where b: \<open>Bf = C1 @ B1\<close> \<open>netty_ds_buffer st1 = map netty_byte_of_octet B1\<close> \<open>pend_inv st1 (P @ C1) (op @ o1)\<close>
    unfolding fall_def by blast
  from assms(2)[OF b(3,2)] have d: \<open>fall st1 (P @ C1) (op @ o1) B1 st2 o2 \<or> finished st1 (P @ C1) (op @ o1) B1 st2 o2\<close> by (simp add: post_def)
  from d show ?thesis
  proof (elim disjE)
    assume \<open>fall st1 (P @ C1) (op @ o1) B1 st2 o2\<close>
    then obtain C2 B2 where \<open>B1 = C2 @ B2\<close> \<open>netty_ds_buffer st2 = map netty_byte_of_octet B2\<close> \<open>pend_inv st2 (P @ C1 @ C2) (op @ o1 @ o2)\<close>
      unfolding fall_def by auto
    then show ?thesis using b(1) unfolding post_def fall_def by (intro disjI1 exI[of _ \<open>C1 @ C2\<close>] exI[of _ B2]) simp
  next
    assume \<open>finished st1 (P @ C1) (op @ o1) B1 st2 o2\<close>
    then obtain C2 B2 req where \<open>B1 = C2 @ B2\<close> \<open>netty_ds_buffer st2 = map netty_byte_of_octet B2\<close> \<open>closed_msg (P @ C1 @ C2) req\<close>
      \<open>closed_outs (op @ o1 @ o2)\<close> \<open>head_ok (op @ o1 @ o2)\<close> \<open>list_all2 message_matches (group_objects (op @ o1 @ o2)) [req]\<close> \<open>pend_inv st2 [] []\<close>
      unfolding finished_def by auto
    then show ?thesis using b(1) unfolding post_def finished_def by (intro disjI2 exI[of _ \<open>C1 @ C2\<close>] exI[of _ B2] exI[of _ req]) simp
  qed
qed

section \<open>3. The invariant over the whole input\<close>

text \<open>
  @{text \<open>INV raw st outs\<close>}: @{text raw} is the input received so far; the first messages are closed profile messages, in the order of the requests @{text reqs} that the
  profile reads from them, the objects of those messages match them; then the message in progress (section 1), then the buffer.
\<close>

definition INV :: \<open>octet list \<Rightarrow> netty_decoder_state \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>INV raw st outs \<longleftrightarrow>
    (\<exists>Ms reqs P Bf oc op. raw = concat Ms @ P @ Bf \<and> netty_ds_buffer st = map netty_byte_of_octet Bf \<and> list_all2 closed_msg Ms reqs \<and> outs = oc @ op \<and>
       closed_outs oc \<and> head_ok oc \<and> list_all2 message_matches (group_objects oc) reqs \<and> pend_inv st P op)\<close>

lemma INV_invc: \<open>INV raw st outs \<Longrightarrow> invc raw outs\<close>
  unfolding INV_def invc_def using pend_inv_shape by blast

lemma INV_append_input:
  assumes \<open>INV raw st outs\<close>
  shows \<open>INV (raw @ s) (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string s \<rparr>) outs\<close>
proof -
  from assms obtain Ms reqs P Bf oc op where h: \<open>raw = concat Ms @ P @ Bf\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet Bf\<close>
    \<open>list_all2 closed_msg Ms reqs\<close> \<open>outs = oc @ op\<close> \<open>closed_outs oc\<close> \<open>head_ok oc\<close> \<open>list_all2 message_matches (group_objects oc) reqs\<close> \<open>pend_inv st P op\<close>
    unfolding INV_def by blast
  show ?thesis unfolding INV_def
    by (intro exI[of _ Ms] exI[of _ reqs] exI[of _ P] exI[of _ \<open>Bf @ s\<close>] exI[of _ oc] exI[of _ op])
       (use h pend_inv_append_buffer[OF h(8)] in \<open>simp add: netty_bytes_of_string_def\<close>)
qed

lemma closed_outs_append: \<open>closed_outs oc \<Longrightarrow> closed_outs x \<Longrightarrow> closed_outs (oc @ x)\<close>
  by (cases \<open>x = []\<close>) (simp_all add: closed_outs_def)

lemma head_ok_append: \<open>head_ok oc \<Longrightarrow> head_ok x \<Longrightarrow> head_ok (oc @ x)\<close>
  by (cases oc) (simp_all add: head_ok_def)

lemma INV_step:
  assumes \<open>INV raw st outs\<close>
    \<open>\<And>P Bf op. pend_inv st P op \<Longrightarrow> netty_ds_buffer st = map netty_byte_of_octet Bf \<Longrightarrow> post st P op Bf st' out\<close>
  shows \<open>INV raw st' (outs @ out)\<close>
proof -
  from assms(1) obtain Ms reqs P Bf oc op where h: \<open>raw = concat Ms @ P @ Bf\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet Bf\<close>
    \<open>list_all2 closed_msg Ms reqs\<close> \<open>outs = oc @ op\<close> \<open>closed_outs oc\<close> \<open>head_ok oc\<close> \<open>list_all2 message_matches (group_objects oc) reqs\<close> \<open>pend_inv st P op\<close>
    unfolding INV_def by blast
  from assms(2)[OF h(8,2)] show ?thesis unfolding post_def
  proof
    assume \<open>fall st P op Bf st' out\<close>
    then obtain C B where \<open>Bf = C @ B\<close> \<open>netty_ds_buffer st' = map netty_byte_of_octet B\<close> \<open>pend_inv st' (P @ C) (op @ out)\<close> unfolding fall_def by blast
    then show ?thesis unfolding INV_def using h
      by (intro exI[of _ Ms] exI[of _ reqs] exI[of _ \<open>P @ C\<close>] exI[of _ B] exI[of _ oc] exI[of _ \<open>op @ out\<close>]) simp
  next
    assume \<open>finished st P op Bf st' out\<close>
    then obtain C B req where f: \<open>Bf = C @ B\<close> \<open>netty_ds_buffer st' = map netty_byte_of_octet B\<close> \<open>closed_msg (P @ C) req\<close> \<open>closed_outs (op @ out)\<close>
      \<open>head_ok (op @ out)\<close> \<open>list_all2 message_matches (group_objects (op @ out)) [req]\<close> \<open>pend_inv st' [] []\<close> unfolding finished_def by blast
    have g: \<open>group_objects (oc @ (op @ out)) = group_objects oc @ group_objects (op @ out)\<close>
      using group_objects_append_closed[of oc \<open>op @ out\<close>] h(5) by (auto simp: closed_outs_def is_last_obj_def)
    show ?thesis unfolding INV_def
      by (intro exI[of _ \<open>Ms @ [P @ C]\<close>] exI[of _ \<open>reqs @ [req]\<close>] exI[of _ \<open>[]\<close>] exI[of _ B] exI[of _ \<open>oc @ op @ out\<close>] exI[of _ \<open>[]\<close>])
         (use h f g closed_outs_append head_ok_append in \<open>auto intro: list_all2_appendI\<close>)
  qed
qed

end
