theory Step_Chunk
  imports Step_Initial Body_Lines Line_Parser
begin

section \<open>Overview\<close>

text \<open>
  The steps of the decoder that read a chunked body (RFC 9112 section 7.1; HttpObjectDecoder.java L488-540). Each is a lemma that the step is described by
  @{const soundness_step_result} (Decoder_Pend), or, where the Java @{verbatim \<open>switch\<close>} falls through into the next case, by @{const soundness_step_continues} for the first part.
  Top-down:
  \<^enum> Section 1: @{text READ_CHUNK_DELIMITER}: exactly CR LF ends a chunk (L528-540), anything else is an invalid chunk.
  \<^enum> Section 2: @{text READ_CHUNKED_CONTENT}: the data of a chunk, in pieces (L507-527).
  \<^enum> Section 3: @{text READ_CHUNK_SIZE}: the size line (L488-506); size 0 starts the footer.
  \<^enum> Section 4: the three cases together as @{const netty_decode} runs them (fall-through).
\<close>

section \<open>1. The delimiter after a chunk\<close>

lemma soundness_pending_invariant_bad_message:
  assumes \<open>netty_ds_state st' = Netty_bad_message\<close> \<open>soundness_failed_shape op'\<close>
  shows \<open>soundness_pending_invariant st' pending op'\<close>
  using assms by (simp add: soundness_pending_invariant_def)

lemma step_chunk_delimiter:
  assumes \<open>soundness_pending_invariant st pending pending_objs\<close> \<open>netty_ds_state st = Netty_read_chunk_delimiter\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet unconsumed\<close>
    \<open>netty_decode_read_chunk_delimiter st = (st', out)\<close>
  shows \<open>soundness_step_result st pending pending_objs unconsumed st' out\<close>
proof -
  from assms(1,2) obtain hr mf c C ds dg ext Dp where h: \<open>soundness_head_context_te hr mf c True\<close> \<open>list_all soundness_valid_chunk C\<close> \<open>dg \<in> lang chunk_size\<close> \<open>ext \<in> lang chunk_ext\<close>
    \<open>0 < hex_value dg\<close> \<open>hex_value dg \<le> 2 ^ 31 - 1\<close> \<open>length Dp = hex_value dg\<close> \<open>pending = hr @ soundness_chunks_encoding C @ dg @ ext @ crlf_s @ Dp\<close>
    \<open>pending_objs = soundness_body_outputs mf ds\<close> \<open>concat ds = soundness_chunks_data C @ Dp\<close> \<open>soundness_no_name_or_trailer st\<close>
    by (auto simp: soundness_pending_invariant_def soundness_pending_chunk_data_def)
  show ?thesis
  proof (cases \<open>length unconsumed \<ge> 2\<close>)
    case False
    with assms(3,4) have \<open>st' = st\<close> \<open>out = []\<close> by (simp_all add: netty_decode_read_chunk_delimiter_def)
    with assms(1,3) show ?thesis unfolding soundness_step_result_def soundness_step_continues_def by (intro disjI1 exI[of _ \<open>[]\<close>] exI[of _ unconsumed]) simp
  next
    case True
    then obtain a b R where bf: \<open>unconsumed = a # b # R\<close> by (cases unconsumed; cases \<open>tl unconsumed\<close>) auto
    show ?thesis
    proof (cases \<open>netty_byte_of_octet a = 13 \<and> netty_byte_of_octet b = 10\<close>)
      case True
      then have ab: \<open>a = cr_octet\<close> \<open>b = lf_octet\<close> using byte_eq_cr_iff byte_eq_lf_iff by blast+
      from assms(3,4) True bf have st': \<open>st' = st\<lparr> netty_ds_buffer := map netty_byte_of_octet R, netty_ds_state := Netty_read_chunk_size \<rparr>\<close> \<open>out = []\<close>
        by (simp_all add: netty_decode_read_chunk_delimiter_def)
      have v: \<open>soundness_valid_chunk (dg, ext, Dp)\<close> using h by (cases Dp) auto
      have \<open>soundness_pending_chunk_size st' (pending @ [a, b]) (pending_objs @ out)\<close> unfolding soundness_pending_chunk_size_def
        by (rule exI[of _ hr], rule exI[of _ mf], rule exI[of _ c], rule exI[of _ \<open>C @ [(dg, ext, Dp)]\<close>], rule exI[of _ ds])
           (use h v ab in \<open>simp add: st' soundness_no_name_or_trailer_def\<close>)
      then show ?thesis using st' bf unfolding soundness_step_result_def soundness_step_continues_def
        by (intro disjI1 exI[of _ \<open>[a, b]\<close>] exI[of _ R]) (simp add: soundness_pending_invariant_def)
    next
      case False
      with assms(3,4) bf have st': \<open>st' = fst (netty_invalid_chunk st Invalid_chunk_termination_exception)\<close> and
        out: \<open>out = snd (netty_invalid_chunk st Invalid_chunk_termination_exception)\<close>
        by (simp_all add: netty_decode_read_chunk_delimiter_def)
      have o: \<open>out = [Netty_last_http_content_object [] [] (Netty_decoder_failure Invalid_chunk_termination_exception)]\<close> using out by (simp add: netty_invalid_chunk_def)
      have s: \<open>netty_ds_state st' = Netty_bad_message\<close> \<open>netty_ds_buffer st' = []\<close> using st' by (simp_all add: netty_invalid_chunk_def)
      have \<open>soundness_failed_shape (pending_objs @ out)\<close> unfolding soundness_failed_shape_def o using h(9)
        by (intro disjI2 exI[of _ mf] exI[of _ ds] exI[of _ Invalid_chunk_termination_exception]) (simp add: soundness_body_outputs_def)
      then show ?thesis using s bf unfolding soundness_step_result_def soundness_step_continues_def
        by (intro disjI1 exI[of _ unconsumed] exI[of _ \<open>[]\<close>]) (simp add: soundness_pending_invariant_bad_message)
    qed
  qed
qed

section \<open>2. The data of a chunk\<close>

text \<open>
  Java (L507-527): @{verbatim \<open>toRead = Math.min((int) chunkSize, maxChunkSize); ... toRead = Math.min(toRead, buffer.readableBytes()); if (toRead == 0) return;\<close>}
  then one @{verbatim \<open>DefaultHttpContent\<close>} is emitted and @{verbatim \<open>chunkSize -= toRead\<close>}; at zero the state becomes @{text READ_CHUNK_DELIMITER} and the case falls through.
  Whatever the configuration, the data read extends the data of the chunk (at most what is missing), so the step always goes on with the same message.
\<close>

lemma step_chunked_content:
  assumes \<open>soundness_pending_invariant st pending pending_objs\<close> \<open>netty_ds_state st = Netty_read_chunked_content\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet unconsumed\<close>
  shows \<open>(netty_decode_read_chunked_content config st = Netty_decode_done st' out \<longrightarrow> soundness_step_continues st pending pending_objs unconsumed st' out) \<and>
         (netty_decode_read_chunked_content config st = Netty_decode_falls_through st' out \<longrightarrow>
            soundness_step_continues st pending pending_objs unconsumed st' out \<and> netty_ds_state st' = Netty_read_chunk_delimiter)\<close>
proof -
  from assms(1,2) obtain hr mf c C ds dg ext Dp where h: \<open>soundness_head_context_te hr mf c True\<close> \<open>list_all soundness_valid_chunk C\<close> \<open>dg \<in> lang chunk_size\<close> \<open>ext \<in> lang chunk_ext\<close>
    \<open>0 < hex_value dg\<close> \<open>hex_value dg \<le> 2 ^ 31 - 1\<close> \<open>length Dp < hex_value dg\<close> \<open>pending = hr @ soundness_chunks_encoding C @ dg @ ext @ crlf_s @ Dp\<close>
    \<open>pending_objs = soundness_body_outputs mf ds\<close> \<open>concat ds = soundness_chunks_data C @ Dp\<close> \<open>netty_ds_chunk_size st = int (hex_value dg - length Dp)\<close> \<open>soundness_no_name_or_trailer st\<close>
    by (auto simp: soundness_pending_invariant_def soundness_pending_chunk_data_def)
  define cs where \<open>cs = netty_ds_chunk_size st\<close>
  define tr0 where \<open>tr0 = min (nat cs) (netty_config_max_chunk_size config)\<close>
  define n where \<open>n = min tr0 (length unconsumed)\<close>
  have cs_pos: \<open>cs = int (hex_value dg - length Dp)\<close> \<open>0 < cs\<close> using h(11,7) unfolding cs_def by simp_all
  have n_le: \<open>n \<le> hex_value dg - length Dp\<close> \<open>n \<le> length unconsumed\<close> using cs_pos unfolding n_def tr0_def by auto
  have natpos: \<open>0 < nat cs\<close> using cs_pos by simp
  have idle: \<open>(\<not> netty_config_allow_partial_chunks config \<and> length unconsumed < tr0) \<or> n = 0 \<Longrightarrow> netty_decode_read_chunked_content config st = Netty_decode_done st []\<close>
    using assms(3) natpos by (auto simp: netty_decode_read_chunked_content_def Let_def cs_def tr0_def n_def min_def split: if_splits)
  have soundness_step_continues_nil: \<open>soundness_step_continues st pending pending_objs unconsumed st []\<close> using assms(1,3) unfolding soundness_step_continues_def by (intro exI[of _ \<open>[]\<close>] exI[of _ unconsumed]) simp
  show ?thesis
  proof (cases \<open>(\<not> netty_config_allow_partial_chunks config \<and> length unconsumed < tr0) \<or> n = 0\<close>)
    case True
    from idle[OF True] soundness_step_continues_nil
    show ?thesis by auto
  next
    case False
    let ?x = \<open>take n unconsumed\<close>
    define st1 where \<open>st1 = st\<lparr> netty_ds_buffer := drop n (netty_ds_buffer st), netty_ds_chunk_size := cs - int n \<rparr>\<close>
    have b1: \<open>netty_ds_buffer st1 = map netty_byte_of_octet (drop n unconsumed)\<close> using assms(3) by (simp add: st1_def drop_map)
    have len: \<open>length ?x = n\<close> using n_le by simp
    have bf: \<open>unconsumed = ?x @ drop n unconsumed\<close> by simp
    have res: \<open>netty_decode_read_chunked_content config st =
        (if cs - int n \<noteq> 0 then Netty_decode_done st1 [Netty_http_content_object ?x]
         else Netty_decode_falls_through (st1\<lparr> netty_ds_state := Netty_read_chunk_delimiter \<rparr>) [Netty_http_content_object ?x])\<close>
      using False assms(3) by (simp add: netty_decode_read_chunked_content_def Let_def cs_def tr0_def n_def st1_def take_map)
    have npos: \<open>0 < n\<close> using False by simp
    have dl: \<open>length (Dp @ ?x) \<le> hex_value dg\<close> using n_le len h(7) by simp
    have common: \<open>concat (ds @ [?x]) = soundness_chunks_data C @ Dp @ ?x\<close> using h(10) by simp
    have op1: \<open>pending_objs @ [Netty_http_content_object ?x] = soundness_body_outputs mf (ds @ [?x])\<close> using h(9) by (simp add: soundness_body_outputs_def)
    have P1: \<open>pending @ ?x = hr @ soundness_chunks_encoding C @ dg @ ext @ crlf_s @ Dp @ ?x\<close> using h(8) by simp
    show ?thesis
    proof (cases \<open>cs - int n = 0\<close>)
      case True
      then have dlen: \<open>length (Dp @ ?x) = hex_value dg\<close> using cs_pos n_le len by simp
      have \<open>soundness_pending_chunk_data (st1\<lparr> netty_ds_state := Netty_read_chunk_delimiter \<rparr>) (pending @ ?x) (pending_objs @ [Netty_http_content_object ?x]) True\<close>
        unfolding soundness_pending_chunk_data_def
        by (rule exI[of _ hr], rule exI[of _ mf], rule exI[of _ c], rule exI[of _ C], rule exI[of _ \<open>ds @ [?x]\<close>], rule exI[of _ dg], rule exI[of _ ext], rule exI[of _ \<open>Dp @ ?x\<close>])
           (use h dlen common op1 P1 True in \<open>simp add: st1_def soundness_no_name_or_trailer_def\<close>)
      then have F: \<open>soundness_step_continues st pending pending_objs unconsumed (st1\<lparr> netty_ds_state := Netty_read_chunk_delimiter \<rparr>) [Netty_http_content_object ?x]\<close> using b1 unfolding soundness_step_continues_def
        by (rule_tac exI[of _ ?x], rule_tac exI[of _ \<open>drop n unconsumed\<close>]) (simp add: st1_def soundness_pending_invariant_def assms(2) assms(3) drop_map)
      show ?thesis using res True F by (auto simp: st1_def)
    next
      case False
      then have lt: \<open>length (Dp @ ?x) < hex_value dg\<close> using cs_pos n_le len dl by simp
      have cs1: \<open>cs - int n = int (hex_value dg - length (Dp @ ?x))\<close> using cs_pos n_le len by simp
      have \<open>soundness_pending_chunk_data st1 (pending @ ?x) (pending_objs @ [Netty_http_content_object ?x]) False\<close>
        unfolding soundness_pending_chunk_data_def
        by (rule exI[of _ hr], rule exI[of _ mf], rule exI[of _ c], rule exI[of _ C], rule exI[of _ \<open>ds @ [?x]\<close>], rule exI[of _ dg], rule exI[of _ ext], rule exI[of _ \<open>Dp @ ?x\<close>])
           (use h lt common op1 P1 cs1 in \<open>simp add: st1_def soundness_no_name_or_trailer_def\<close>)
      then have F: \<open>soundness_step_continues st pending pending_objs unconsumed st1 [Netty_http_content_object ?x]\<close> using b1 unfolding soundness_step_continues_def
        by (rule_tac exI[of _ ?x], rule_tac exI[of _ \<open>drop n unconsumed\<close>]) (simp add: st1_def soundness_pending_invariant_def assms(2) assms(3) drop_map)
      show ?thesis using res False F by (auto simp: st1_def)
    qed
  qed
qed

section \<open>3. The chunk-size line\<close>

text \<open>
  Java (L488-506): the line is read by @{verbatim \<open>lineParser.parse(buffer)\<close>} (not skipping), checked by @{verbatim \<open>checkChunkExtensions\<close>} (AF-08) and read by
  @{verbatim \<open>getChunkSize\<close>} (AF-29: at most 2^31-1); any failure is an invalid chunk. Size 0 starts the footer.
\<close>

lemma line_parse_not_skipping:
  assumes \<open>p = netty_lpr_parse (netty_line_parser_parse parser False B (Some x))\<close>
  shows \<open>(netty_pr_outcome p = Netty_parse_incomplete \<longrightarrow> netty_pr_remaining p = B) \<and>
         (\<forall>l. netty_pr_outcome p = Netty_parse_line l \<longrightarrow> B = l @ [13, 10] @ netty_pr_remaining p)\<close>
proof (cases \<open>B = []\<close>)
  case True
  then show ?thesis using assms by (simp add: netty_line_parser_parse_def)
next
  case False
  then have p: \<open>p = netty_header_parser_parse netty_line_parser_new_exception (netty_header_parser_reset parser) B (Some x)\<close>
    using assms by (simp add: netty_line_parser_parse_def)
  show ?thesis
  proof (intro conjI allI impI)
    assume \<open>netty_pr_outcome p = Netty_parse_incomplete\<close>
    with p show \<open>netty_pr_remaining p = B\<close> using header_parser_parse_incomplete_remaining by blast
  next
    fix l assume \<open>netty_pr_outcome p = Netty_parse_line l\<close>
    with p show \<open>B = l @ [13, 10] @ netty_pr_remaining p\<close> using header_parser_parse_line_sound by blast
  qed
qed

lemma soundness_step_continues_invalid_chunk:
  assumes \<open>\<exists>mf ds. pending_objs = soundness_body_outputs mf ds\<close>
  shows \<open>soundness_step_continues st pending pending_objs unconsumed (fst (netty_invalid_chunk s1 e)) (snd (netty_invalid_chunk s1 e))\<close>
proof -
  from assms obtain mf ds where o: \<open>pending_objs = soundness_body_outputs mf ds\<close> by blast
  have \<open>soundness_failed_shape (pending_objs @ [Netty_last_http_content_object [] [] (Netty_decoder_failure e)])\<close> unfolding soundness_failed_shape_def
    by (intro disjI2 exI[of _ mf] exI[of _ ds] exI[of _ e]) (simp add: o soundness_body_outputs_def)
  then show ?thesis unfolding soundness_step_continues_def
    by (intro exI[of _ unconsumed] exI[of _ \<open>[]\<close>]) (simp add: netty_invalid_chunk_def soundness_pending_invariant_def)
qed

lemma soundness_pending_chunk_size_cong:
  assumes \<open>netty_ds_name st2 = netty_ds_name st\<close> \<open>netty_ds_trailer st2 = netty_ds_trailer st\<close>
  shows \<open>soundness_pending_chunk_size st2 pending pending_objs = soundness_pending_chunk_size st pending pending_objs\<close>
  unfolding soundness_pending_chunk_size_def soundness_no_name_or_trailer_def using assms by simp

lemma step_chunk_size_line:
  assumes \<open>soundness_pending_invariant st pending pending_objs\<close> \<open>netty_ds_state st = Netty_read_chunk_size\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet unconsumed\<close>
    \<open>netty_fix_chunk_extension fixes\<close>
  shows \<open>(netty_decode_read_chunk_size fixes config st = Netty_decode_done st' out \<longrightarrow> soundness_step_continues st pending pending_objs unconsumed st' out) \<and>
         (netty_decode_read_chunk_size fixes config st = Netty_decode_falls_through st' out \<longrightarrow>
            soundness_step_continues st pending pending_objs unconsumed st' out \<and> netty_ds_state st' = Netty_read_chunked_content \<and> out = [])\<close>
proof -
  from assms(1,2) obtain hr mf c C ds where h: \<open>soundness_head_context_te hr mf c True\<close> \<open>list_all soundness_valid_chunk C\<close> \<open>pending = hr @ soundness_chunks_encoding C\<close> \<open>pending_objs = soundness_body_outputs mf ds\<close>
    \<open>concat ds = soundness_chunks_data C\<close> \<open>soundness_no_name_or_trailer st\<close> by (auto simp: soundness_pending_invariant_def soundness_pending_chunk_size_def)
  have bad: \<open>\<exists>mf ds. pending_objs = soundness_body_outputs mf ds\<close> using h(4) by blast
  obtain p where p: \<open>p = netty_lpr_parse (netty_line_parser_parse (netty_ds_line_parser st) False (netty_ds_buffer st) (Some Invalid_chunk_extension_exception))\<close> by blast
  note lp = line_parse_not_skipping[OF p]
  define st1 where \<open>st1 = st\<lparr> netty_ds_buffer := netty_pr_remaining p, netty_ds_line_parser := netty_pr_parser p \<rparr>\<close>
  have fb: \<open>\<And>e. soundness_step_continues st pending pending_objs unconsumed (fst (netty_invalid_chunk st1 e)) (snd (netty_invalid_chunk st1 e))\<close> using soundness_step_continues_invalid_chunk[OF bad] .
  show ?thesis
  proof (cases \<open>netty_pr_outcome p\<close>)
    case Netty_parse_incomplete
    with lp have \<open>netty_pr_remaining p = netty_ds_buffer st\<close> by simp
    then have b1: \<open>netty_ds_buffer st1 = map netty_byte_of_octet unconsumed\<close> using assms(3) by (simp add: st1_def)
    have pi: \<open>soundness_pending_chunk_size st pending pending_objs\<close> using assms(1,2) by (simp add: soundness_pending_invariant_def)
    have s1: \<open>netty_ds_state st1 = Netty_read_chunk_size\<close> by (simp add: st1_def assms(2))
    have \<open>soundness_pending_chunk_size st1 pending pending_objs\<close> by (subst soundness_pending_chunk_size_cong[of st1 st]) (simp_all add: st1_def pi)
    then have \<open>soundness_step_continues st pending pending_objs unconsumed st1 []\<close> using b1 unfolding soundness_step_continues_def
      by (intro exI[of _ \<open>[]\<close>] exI[of _ unconsumed]) (simp add: soundness_pending_invariant_def s1)
    moreover have \<open>netty_decode_read_chunk_size fixes config st = Netty_decode_done st1 []\<close>
      using Netty_parse_incomplete by (simp add: netty_decode_read_chunk_size_def Let_def p[symmetric] st1_def)
    ultimately show ?thesis by auto
  next
    case (Netty_parse_throws e)
    moreover have \<open>netty_decode_read_chunk_size fixes config st = netty_decode_failed (netty_invalid_chunk st1 e)\<close>
      using Netty_parse_throws by (simp add: netty_decode_read_chunk_size_def Let_def p[symmetric] st1_def)
    ultimately show ?thesis using fb by (auto simp: netty_decode_failed_def)
  next
    case (Netty_parse_line line)
    with lp have lb: \<open>netty_ds_buffer st = line @ [13, 10] @ netty_pr_remaining p\<close> by simp
    with assms(3) have e: \<open>map netty_byte_of_octet unconsumed = line @ 13 # 10 # netty_pr_remaining p\<close> by simp
    define L where \<open>L = take (length line) unconsumed\<close>
    define V where \<open>V = drop (length line) unconsumed\<close>
    have bl: \<open>unconsumed = L @ V\<close> \<open>map netty_byte_of_octet L = line\<close> \<open>map netty_byte_of_octet V = 13 # 10 # netty_pr_remaining p\<close>
      using e unfolding L_def V_def by (simp_all add: take_map[symmetric] drop_map[symmetric])
    from bl(3) obtain a b R where V: \<open>V = a # b # R\<close> \<open>netty_byte_of_octet a = 13\<close> \<open>netty_byte_of_octet b = 10\<close> \<open>map netty_byte_of_octet R = netty_pr_remaining p\<close>
      by (auto simp: map_eq_Cons_conv)
    then have ab: \<open>a = cr_octet\<close> \<open>b = lf_octet\<close> using byte_eq_cr_iff byte_eq_lf_iff by blast+
    have line: \<open>line = netty_bytes_of_string L\<close> using bl(2) by (simp add: netty_bytes_of_string_def)
    have b1: \<open>netty_ds_buffer st1 = map netty_byte_of_octet R\<close> using V(4) by (simp add: st1_def)
    have bf: \<open>unconsumed = (L @ [a, b]) @ R\<close> using bl(1) V(1) by simp
    have nm: \<open>netty_ds_name st1 = netty_ds_name st\<close> \<open>netty_ds_trailer st1 = netty_ds_trailer st\<close> by (simp_all add: st1_def)
    show ?thesis
    proof (cases \<open>netty_check_chunk_extensions_in fixes line\<close>)
      case (Netty_throws e)
      moreover have \<open>netty_decode_read_chunk_size fixes config st = netty_decode_failed (netty_invalid_chunk st1 e)\<close>
        using Netty_parse_line Netty_throws by (simp add: netty_decode_read_chunk_size_def Let_def p[symmetric] st1_def)
      ultimately show ?thesis using fb by (auto simp: netty_decode_failed_def)
    next
      case (Netty_returns u)
      note cu = Netty_returns
      then have chk: \<open>netty_check_chunk_extensions_in fixes (netty_bytes_of_string L) = Netty_returns ()\<close> using line by simp
      show ?thesis
      proof (cases \<open>netty_get_chunk_size line\<close>)
        case (Netty_throws e)
        moreover have \<open>netty_decode_read_chunk_size fixes config st = netty_decode_failed (netty_invalid_chunk st1 e)\<close>
          using Netty_parse_line Netty_returns Netty_throws by (simp add: netty_decode_read_chunk_size_def Let_def p[symmetric] st1_def)
        ultimately show ?thesis using fb by (auto simp: netty_decode_failed_def)
      next
        case (Netty_returns n)
        note cn = Netty_returns
        then have gs: \<open>netty_get_chunk_size (netty_bytes_of_string L) = Netty_returns n\<close> using line by simp
        from chunk_line_sound[OF assms(4) chk gs] obtain dg ext where d: \<open>L = dg @ ext\<close> \<open>dg \<in> lang chunk_size\<close> \<open>ext \<in> lang chunk_ext\<close>
          \<open>n = int (hex_value dg)\<close> \<open>n \<le> soundness_chunk_line_chunk_size_max\<close> by blast
        have mx: \<open>hex_value dg \<le> 2 ^ 31 - 1\<close> using d(4,5) by (simp add: soundness_chunk_line_chunk_size_max_def)
        have P1: \<open>pending @ (L @ [a, b]) = hr @ soundness_chunks_encoding C @ dg @ ext @ crlf_s\<close> using h(3) d(1) ab by simp
        show ?thesis
        proof (cases \<open>n = 0\<close>)
          case True
          then have z: \<open>hex_value dg = 0\<close> using d(4) by simp
          have \<open>soundness_pending_footer (st1\<lparr> netty_ds_chunk_size := n, netty_ds_state := Netty_read_chunk_footer \<rparr>) (pending @ (L @ [a, b])) (pending_objs @ [])\<close> unfolding soundness_pending_footer_def
            by (rule exI[of _ hr], rule exI[of _ mf], rule exI[of _ c], rule exI[of _ C], rule exI[of _ ds], rule exI[of _ dg], rule exI[of _ ext], rule exI[of _ \<open>[]\<close>])
               (use h d P1 z in \<open>simp add: soundness_trailer_lines_ok_def soundness_trailer_invariant_def soundness_no_name_or_trailer_def st1_def\<close>)
          then have Fo: \<open>soundness_step_continues st pending pending_objs unconsumed (st1\<lparr> netty_ds_chunk_size := n, netty_ds_state := Netty_read_chunk_footer \<rparr>) []\<close> using bf b1 unfolding soundness_step_continues_def
            by (intro exI[of _ \<open>L @ [a, b]\<close>] exI[of _ R]) (simp add: soundness_pending_invariant_def)
          have res: \<open>netty_decode_read_chunk_size fixes config st = Netty_decode_done (st1\<lparr> netty_ds_chunk_size := n, netty_ds_state := Netty_read_chunk_footer \<rparr>) []\<close>
            using Netty_parse_line cu cn True by (simp add: netty_decode_read_chunk_size_def Let_def p[symmetric] st1_def)
          then show ?thesis using res Fo by auto
        next
          case False
          then have pos: \<open>0 < hex_value dg\<close> using d(4) by simp
          have \<open>soundness_pending_chunk_data (st1\<lparr> netty_ds_chunk_size := n, netty_ds_state := Netty_read_chunked_content \<rparr>) (pending @ (L @ [a, b])) (pending_objs @ []) False\<close>
            unfolding soundness_pending_chunk_data_def
            by (rule exI[of _ hr], rule exI[of _ mf], rule exI[of _ c], rule exI[of _ C], rule exI[of _ ds], rule exI[of _ dg], rule exI[of _ ext], rule exI[of _ \<open>[]\<close>])
               (use h d P1 pos mx in \<open>simp add: soundness_no_name_or_trailer_def st1_def\<close>)
          then have F: \<open>soundness_step_continues st pending pending_objs unconsumed (st1\<lparr> netty_ds_chunk_size := n, netty_ds_state := Netty_read_chunked_content \<rparr>) []\<close> using bf b1 unfolding soundness_step_continues_def
            by (intro exI[of _ \<open>L @ [a, b]\<close>] exI[of _ R]) (simp add: soundness_pending_invariant_def)
          have res: \<open>netty_decode_read_chunk_size fixes config st = Netty_decode_falls_through (st1\<lparr> netty_ds_chunk_size := n, netty_ds_state := Netty_read_chunked_content \<rparr>) []\<close>
            using Netty_parse_line cu cn False by (simp add: netty_decode_read_chunk_size_def Let_def p[symmetric] st1_def)
          show ?thesis using res F by (auto simp: st1_def)
        qed
      qed
    qed
  qed
qed

section \<open>4. The cases as @{const netty_decode} runs them\<close>

text \<open>
  In @{const netty_decode} the state @{text READ_CHUNKED_CONTENT} runs the content case and, when the chunk is complete, falls through into the delimiter;
  @{text READ_CHUNK_SIZE} runs the size line and then falls through into both.
\<close>

lemma step_content_then_delimiter:
  assumes \<open>soundness_pending_invariant st pending pending_objs\<close> \<open>netty_ds_state st = Netty_read_chunked_content\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet unconsumed\<close>
    \<open>netty_decode_then (netty_decode_read_chunked_content config st) netty_decode_read_chunk_delimiter = (st', out)\<close>
  shows \<open>soundness_step_result st pending pending_objs unconsumed st' out\<close>
proof (cases \<open>netty_decode_read_chunked_content config st\<close>)
  case (Netty_decode_done s o1)
  with assms(4) have \<open>st' = s\<close> \<open>out = o1\<close> by (simp_all add: netty_decode_then_def)
  moreover from step_chunked_content[OF assms(1-3), of config s o1] Netty_decode_done have \<open>soundness_step_continues st pending pending_objs unconsumed s o1\<close> by simp
  ultimately show ?thesis by (simp add: soundness_step_result_def)
next
  case (Netty_decode_falls_through s o1)
  from step_chunked_content[OF assms(1-3), of config s o1] Netty_decode_falls_through
  have f: \<open>soundness_step_continues st pending pending_objs unconsumed s o1\<close> and s: \<open>netty_ds_state s = Netty_read_chunk_delimiter\<close> by simp_all
  obtain s2 o2 where d: \<open>netty_decode_read_chunk_delimiter s = (s2, o2)\<close> by (cases \<open>netty_decode_read_chunk_delimiter s\<close>)
  with assms(4) Netty_decode_falls_through have r: \<open>st' = s2\<close> \<open>out = o1 @ o2\<close> by (simp_all add: netty_decode_then_def)
  have \<open>soundness_step_result st pending pending_objs unconsumed s2 (o1 @ o2)\<close>
    by (rule soundness_step_result_after_fall[OF f]) (rule step_chunk_delimiter[OF _ s _ d])
  then show ?thesis using r by simp
qed

lemma step_chunk_size_then_content:
  assumes \<open>soundness_pending_invariant st pending pending_objs\<close> \<open>netty_ds_state st = Netty_read_chunk_size\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet unconsumed\<close> \<open>netty_fix_chunk_extension fixes\<close>
    \<open>netty_decode_then (netty_decode_read_chunk_size fixes config st)
       (\<lambda>st1. netty_decode_then (netty_decode_read_chunked_content config st1) netty_decode_read_chunk_delimiter) = (st', out)\<close>
  shows \<open>soundness_step_result st pending pending_objs unconsumed st' out\<close>
proof (cases \<open>netty_decode_read_chunk_size fixes config st\<close>)
  case (Netty_decode_done s o1)
  with assms(5) have \<open>st' = s\<close> \<open>out = o1\<close> by (simp_all add: netty_decode_then_def)
  moreover from step_chunk_size_line[OF assms(1-4), of config s o1] Netty_decode_done have \<open>soundness_step_continues st pending pending_objs unconsumed s o1\<close> by simp
  ultimately show ?thesis by (simp add: soundness_step_result_def)
next
  case (Netty_decode_falls_through s o1)
  have x: \<open>soundness_step_continues st pending pending_objs unconsumed s o1 \<and> netty_ds_state s = Netty_read_chunked_content \<and> o1 = []\<close>
    by (rule mp[OF conjunct2[OF step_chunk_size_line[OF assms(1-4), of config s o1]] Netty_decode_falls_through])
  then have f: \<open>soundness_step_continues st pending pending_objs unconsumed s o1\<close> and s: \<open>netty_ds_state s = Netty_read_chunked_content\<close> by blast+
  obtain s2 o2 where d: \<open>netty_decode_then (netty_decode_read_chunked_content config s) netty_decode_read_chunk_delimiter = (s2, o2)\<close>
    by (cases \<open>netty_decode_then (netty_decode_read_chunked_content config s) netty_decode_read_chunk_delimiter\<close>)
  with assms(5) Netty_decode_falls_through have r: \<open>st' = s2\<close> \<open>out = o1 @ o2\<close> by (simp_all add: netty_decode_then_def)
  have \<open>soundness_step_result st pending pending_objs unconsumed s2 (o1 @ o2)\<close>
    by (rule soundness_step_result_after_fall[OF f]) (rule step_content_then_delimiter[OF _ s _ d])
  then show ?thesis using r by simp
qed

end
