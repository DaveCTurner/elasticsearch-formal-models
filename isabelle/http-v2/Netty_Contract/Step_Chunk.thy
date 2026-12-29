theory Step_Chunk
  imports Step_Initial Body_Lines Line_Parser
begin

section \<open>Overview\<close>

text \<open>
  The steps of the decoder that read a chunked body (RFC 9112 section 7.1; HttpObjectDecoder.java L488-540). Each is a lemma that the step is described by
  @{const post} (Decoder_Pend), or, where the Java @{verbatim \<open>switch\<close>} falls through into the next case, by @{const fall} for the first part.
  Top-down:
  \<^enum> Section 1: @{text READ_CHUNK_DELIMITER}: exactly CR LF ends a chunk (L528-540), anything else is an invalid chunk.
  \<^enum> Section 2: @{text READ_CHUNKED_CONTENT}: the data of a chunk, in pieces (L507-527).
  \<^enum> Section 3: @{text READ_CHUNK_SIZE}: the size line (L488-506); size 0 starts the footer.
  \<^enum> Section 4: the three cases together as @{const netty_decode} runs them (fall-through).
\<close>

section \<open>1. The delimiter after a chunk\<close>

lemma pend_inv_bad_message:
  assumes \<open>netty_ds_state st' = Netty_bad_message\<close> \<open>bad_shape op'\<close>
  shows \<open>pend_inv st' P op'\<close>
  using assms by (simp add: pend_inv_def)

lemma step_chunk_delimiter:
  assumes \<open>pend_inv st P op\<close> \<open>netty_ds_state st = Netty_read_chunk_delimiter\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet Bf\<close>
    \<open>netty_decode_read_chunk_delimiter st = (st', out)\<close>
  shows \<open>post st P op Bf st' out\<close>
proof -
  from assms(1,2) obtain hr mf c C ds dg ext Dp where h: \<open>hctx_te hr mf c True\<close> \<open>list_all valid_chunk C\<close> \<open>dg \<in> lang chunk_size\<close> \<open>ext \<in> lang chunk_ext\<close>
    \<open>0 < hex_value dg\<close> \<open>hex_value dg \<le> 2 ^ 31 - 1\<close> \<open>length Dp = hex_value dg\<close> \<open>P = hr @ chunks_enc C @ dg @ ext @ crlf_s @ Dp\<close>
    \<open>op = body_outs mf ds\<close> \<open>concat ds = chunks_data C @ Dp\<close> \<open>nt_none st\<close>
    by (auto simp: pend_inv_def pi_chunk_data_def)
  show ?thesis
  proof (cases \<open>length Bf \<ge> 2\<close>)
    case False
    with assms(3,4) have \<open>st' = st\<close> \<open>out = []\<close> by (simp_all add: netty_decode_read_chunk_delimiter_def)
    with assms(1,3) show ?thesis unfolding post_def fall_def by (intro disjI1 exI[of _ \<open>[]\<close>] exI[of _ Bf]) simp
  next
    case True
    then obtain a b R where bf: \<open>Bf = a # b # R\<close> by (cases Bf; cases \<open>tl Bf\<close>) auto
    show ?thesis
    proof (cases \<open>netty_byte_of_octet a = 13 \<and> netty_byte_of_octet b = 10\<close>)
      case True
      then have ab: \<open>a = cr_octet\<close> \<open>b = lf_octet\<close> using byte_is_13_iff byte_is_10_iff by blast+
      from assms(3,4) True bf have st': \<open>st' = st\<lparr> netty_ds_buffer := map netty_byte_of_octet R, netty_ds_state := Netty_read_chunk_size \<rparr>\<close> \<open>out = []\<close>
        by (simp_all add: netty_decode_read_chunk_delimiter_def)
      have v: \<open>valid_chunk (dg, ext, Dp)\<close> using h by (cases Dp) auto
      have \<open>pi_chunk_size st' (P @ [a, b]) (op @ out)\<close> unfolding pi_chunk_size_def
        by (rule exI[of _ hr], rule exI[of _ mf], rule exI[of _ c], rule exI[of _ \<open>C @ [(dg, ext, Dp)]\<close>], rule exI[of _ ds])
           (use h v ab in \<open>simp add: st' nt_none_def\<close>)
      then show ?thesis using st' bf unfolding post_def fall_def
        by (intro disjI1 exI[of _ \<open>[a, b]\<close>] exI[of _ R]) (simp add: pend_inv_def)
    next
      case False
      with assms(3,4) bf have st': \<open>st' = fst (netty_invalid_chunk st Invalid_chunk_termination_exception)\<close> and
        out: \<open>out = snd (netty_invalid_chunk st Invalid_chunk_termination_exception)\<close>
        by (simp_all add: netty_decode_read_chunk_delimiter_def)
      have o: \<open>out = [Netty_last_http_content_object [] [] (Netty_decoder_failure Invalid_chunk_termination_exception)]\<close> using out by (simp add: netty_invalid_chunk_def)
      have s: \<open>netty_ds_state st' = Netty_bad_message\<close> \<open>netty_ds_buffer st' = []\<close> using st' by (simp_all add: netty_invalid_chunk_def)
      have \<open>bad_shape (op @ out)\<close> unfolding bad_shape_def o using h(9)
        by (intro disjI2 exI[of _ mf] exI[of _ ds] exI[of _ Invalid_chunk_termination_exception]) (simp add: body_outs_def)
      then show ?thesis using s bf unfolding post_def fall_def
        by (intro disjI1 exI[of _ Bf] exI[of _ \<open>[]\<close>]) (simp add: pend_inv_bad_message)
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
  assumes \<open>pend_inv st P op\<close> \<open>netty_ds_state st = Netty_read_chunked_content\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet Bf\<close>
  shows \<open>(netty_decode_read_chunked_content config st = Netty_decode_done st' out \<longrightarrow> fall st P op Bf st' out) \<and>
         (netty_decode_read_chunked_content config st = Netty_decode_falls_through st' out \<longrightarrow>
            fall st P op Bf st' out \<and> netty_ds_state st' = Netty_read_chunk_delimiter)\<close>
proof -
  from assms(1,2) obtain hr mf c C ds dg ext Dp where h: \<open>hctx_te hr mf c True\<close> \<open>list_all valid_chunk C\<close> \<open>dg \<in> lang chunk_size\<close> \<open>ext \<in> lang chunk_ext\<close>
    \<open>0 < hex_value dg\<close> \<open>hex_value dg \<le> 2 ^ 31 - 1\<close> \<open>length Dp < hex_value dg\<close> \<open>P = hr @ chunks_enc C @ dg @ ext @ crlf_s @ Dp\<close>
    \<open>op = body_outs mf ds\<close> \<open>concat ds = chunks_data C @ Dp\<close> \<open>netty_ds_chunk_size st = int (hex_value dg - length Dp)\<close> \<open>nt_none st\<close>
    by (auto simp: pend_inv_def pi_chunk_data_def)
  define cs where \<open>cs = netty_ds_chunk_size st\<close>
  define tr0 where \<open>tr0 = min (nat cs) (netty_config_max_chunk_size config)\<close>
  define n where \<open>n = min tr0 (length Bf)\<close>
  have cs_pos: \<open>cs = int (hex_value dg - length Dp)\<close> \<open>0 < cs\<close> using h(11,7) unfolding cs_def by simp_all
  have n_le: \<open>n \<le> hex_value dg - length Dp\<close> \<open>n \<le> length Bf\<close> using cs_pos unfolding n_def tr0_def by auto
  have natpos: \<open>0 < nat cs\<close> using cs_pos by simp
  have idle: \<open>(\<not> netty_config_allow_partial_chunks config \<and> length Bf < tr0) \<or> n = 0 \<Longrightarrow> netty_decode_read_chunked_content config st = Netty_decode_done st []\<close>
    using assms(3) natpos by (auto simp: netty_decode_read_chunked_content_def Let_def cs_def tr0_def n_def min_def split: if_splits)
  have fall_nil: \<open>fall st P op Bf st []\<close> using assms(1,3) unfolding fall_def by (intro exI[of _ \<open>[]\<close>] exI[of _ Bf]) simp
  show ?thesis
  proof (cases \<open>(\<not> netty_config_allow_partial_chunks config \<and> length Bf < tr0) \<or> n = 0\<close>)
    case True
    from idle[OF True] fall_nil show ?thesis by auto
  next
    case False
    let ?x = \<open>take n Bf\<close>
    define st1 where \<open>st1 = st\<lparr> netty_ds_buffer := drop n (netty_ds_buffer st), netty_ds_chunk_size := cs - int n \<rparr>\<close>
    have b1: \<open>netty_ds_buffer st1 = map netty_byte_of_octet (drop n Bf)\<close> using assms(3) by (simp add: st1_def drop_map)
    have len: \<open>length ?x = n\<close> using n_le by simp
    have bf: \<open>Bf = ?x @ drop n Bf\<close> by simp
    have res: \<open>netty_decode_read_chunked_content config st =
        (if cs - int n \<noteq> 0 then Netty_decode_done st1 [Netty_http_content_object ?x]
         else Netty_decode_falls_through (st1\<lparr> netty_ds_state := Netty_read_chunk_delimiter \<rparr>) [Netty_http_content_object ?x])\<close>
      using False assms(3) by (simp add: netty_decode_read_chunked_content_def Let_def cs_def tr0_def n_def st1_def take_map)
    have npos: \<open>0 < n\<close> using False by simp
    have dl: \<open>length (Dp @ ?x) \<le> hex_value dg\<close> using n_le len h(7) by simp
    have common: \<open>concat (ds @ [?x]) = chunks_data C @ Dp @ ?x\<close> using h(10) by simp
    have op1: \<open>op @ [Netty_http_content_object ?x] = body_outs mf (ds @ [?x])\<close> using h(9) by (simp add: body_outs_def)
    have P1: \<open>P @ ?x = hr @ chunks_enc C @ dg @ ext @ crlf_s @ Dp @ ?x\<close> using h(8) by simp
    show ?thesis
    proof (cases \<open>cs - int n = 0\<close>)
      case True
      then have dlen: \<open>length (Dp @ ?x) = hex_value dg\<close> using cs_pos n_le len by simp
      have \<open>pi_chunk_data (st1\<lparr> netty_ds_state := Netty_read_chunk_delimiter \<rparr>) (P @ ?x) (op @ [Netty_http_content_object ?x]) True\<close>
        unfolding pi_chunk_data_def
        by (rule exI[of _ hr], rule exI[of _ mf], rule exI[of _ c], rule exI[of _ C], rule exI[of _ \<open>ds @ [?x]\<close>], rule exI[of _ dg], rule exI[of _ ext], rule exI[of _ \<open>Dp @ ?x\<close>])
           (use h dlen common op1 P1 True in \<open>simp add: st1_def nt_none_def\<close>)
      then have F: \<open>fall st P op Bf (st1\<lparr> netty_ds_state := Netty_read_chunk_delimiter \<rparr>) [Netty_http_content_object ?x]\<close> using b1 unfolding fall_def
        by (rule_tac exI[of _ ?x], rule_tac exI[of _ \<open>drop n Bf\<close>]) (simp add: st1_def pend_inv_def assms(2) assms(3) drop_map)
      show ?thesis using res True F by (auto simp: st1_def)
    next
      case False
      then have lt: \<open>length (Dp @ ?x) < hex_value dg\<close> using cs_pos n_le len dl by simp
      have cs1: \<open>cs - int n = int (hex_value dg - length (Dp @ ?x))\<close> using cs_pos n_le len by simp
      have \<open>pi_chunk_data st1 (P @ ?x) (op @ [Netty_http_content_object ?x]) False\<close>
        unfolding pi_chunk_data_def
        by (rule exI[of _ hr], rule exI[of _ mf], rule exI[of _ c], rule exI[of _ C], rule exI[of _ \<open>ds @ [?x]\<close>], rule exI[of _ dg], rule exI[of _ ext], rule exI[of _ \<open>Dp @ ?x\<close>])
           (use h lt common op1 P1 cs1 in \<open>simp add: st1_def nt_none_def\<close>)
      then have F: \<open>fall st P op Bf st1 [Netty_http_content_object ?x]\<close> using b1 unfolding fall_def
        by (rule_tac exI[of _ ?x], rule_tac exI[of _ \<open>drop n Bf\<close>]) (simp add: st1_def pend_inv_def assms(2) assms(3) drop_map)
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

lemma fall_invalid_chunk:
  assumes \<open>\<exists>mf ds. op = body_outs mf ds\<close>
  shows \<open>fall st P op Bf (fst (netty_invalid_chunk s1 e)) (snd (netty_invalid_chunk s1 e))\<close>
proof -
  from assms obtain mf ds where o: \<open>op = body_outs mf ds\<close> by blast
  have \<open>bad_shape (op @ [Netty_last_http_content_object [] [] (Netty_decoder_failure e)])\<close> unfolding bad_shape_def
    by (intro disjI2 exI[of _ mf] exI[of _ ds] exI[of _ e]) (simp add: o body_outs_def)
  then show ?thesis unfolding fall_def
    by (intro exI[of _ Bf] exI[of _ \<open>[]\<close>]) (simp add: netty_invalid_chunk_def pend_inv_def)
qed

lemma pi_chunk_size_cong:
  assumes \<open>netty_ds_name st2 = netty_ds_name st\<close> \<open>netty_ds_trailer st2 = netty_ds_trailer st\<close>
  shows \<open>pi_chunk_size st2 P op = pi_chunk_size st P op\<close>
  unfolding pi_chunk_size_def nt_none_def using assms by simp

lemma step_chunk_size_line:
  assumes \<open>pend_inv st P op\<close> \<open>netty_ds_state st = Netty_read_chunk_size\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet Bf\<close>
    \<open>netty_fix_chunk_extension fixes\<close>
  shows \<open>(netty_decode_read_chunk_size fixes config st = Netty_decode_done st' out \<longrightarrow> fall st P op Bf st' out) \<and>
         (netty_decode_read_chunk_size fixes config st = Netty_decode_falls_through st' out \<longrightarrow>
            fall st P op Bf st' out \<and> netty_ds_state st' = Netty_read_chunked_content \<and> out = [])\<close>
proof -
  from assms(1,2) obtain hr mf c C ds where h: \<open>hctx_te hr mf c True\<close> \<open>list_all valid_chunk C\<close> \<open>P = hr @ chunks_enc C\<close> \<open>op = body_outs mf ds\<close>
    \<open>concat ds = chunks_data C\<close> \<open>nt_none st\<close> by (auto simp: pend_inv_def pi_chunk_size_def)
  have bad: \<open>\<exists>mf ds. op = body_outs mf ds\<close> using h(4) by blast
  obtain p where p: \<open>p = netty_lpr_parse (netty_line_parser_parse (netty_ds_line_parser st) False (netty_ds_buffer st) (Some Invalid_chunk_extension_exception))\<close> by blast
  note lp = line_parse_not_skipping[OF p]
  define st1 where \<open>st1 = st\<lparr> netty_ds_buffer := netty_pr_remaining p, netty_ds_line_parser := netty_pr_parser p \<rparr>\<close>
  have fb: \<open>\<And>e. fall st P op Bf (fst (netty_invalid_chunk st1 e)) (snd (netty_invalid_chunk st1 e))\<close> using fall_invalid_chunk[OF bad] .
  show ?thesis
  proof (cases \<open>netty_pr_outcome p\<close>)
    case Netty_parse_incomplete
    with lp have \<open>netty_pr_remaining p = netty_ds_buffer st\<close> by simp
    then have b1: \<open>netty_ds_buffer st1 = map netty_byte_of_octet Bf\<close> using assms(3) by (simp add: st1_def)
    have pi: \<open>pi_chunk_size st P op\<close> using assms(1,2) by (simp add: pend_inv_def)
    have s1: \<open>netty_ds_state st1 = Netty_read_chunk_size\<close> by (simp add: st1_def assms(2))
    have \<open>pi_chunk_size st1 P op\<close> by (subst pi_chunk_size_cong[of st1 st]) (simp_all add: st1_def pi)
    then have \<open>fall st P op Bf st1 []\<close> using b1 unfolding fall_def
      by (intro exI[of _ \<open>[]\<close>] exI[of _ Bf]) (simp add: pend_inv_def s1)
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
    with assms(3) have e: \<open>map netty_byte_of_octet Bf = line @ 13 # 10 # netty_pr_remaining p\<close> by simp
    define L where \<open>L = take (length line) Bf\<close>
    define V where \<open>V = drop (length line) Bf\<close>
    have bl: \<open>Bf = L @ V\<close> \<open>map netty_byte_of_octet L = line\<close> \<open>map netty_byte_of_octet V = 13 # 10 # netty_pr_remaining p\<close>
      using e unfolding L_def V_def by (simp_all add: take_map[symmetric] drop_map[symmetric])
    from bl(3) obtain a b R where V: \<open>V = a # b # R\<close> \<open>netty_byte_of_octet a = 13\<close> \<open>netty_byte_of_octet b = 10\<close> \<open>map netty_byte_of_octet R = netty_pr_remaining p\<close>
      by (auto simp: map_eq_Cons_conv)
    then have ab: \<open>a = cr_octet\<close> \<open>b = lf_octet\<close> using byte_is_13_iff byte_is_10_iff by blast+
    have line: \<open>line = netty_bytes_of_string L\<close> using bl(2) by (simp add: netty_bytes_of_string_def)
    have b1: \<open>netty_ds_buffer st1 = map netty_byte_of_octet R\<close> using V(4) by (simp add: st1_def)
    have bf: \<open>Bf = (L @ [a, b]) @ R\<close> using bl(1) V(1) by simp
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
          \<open>n = int (hex_value dg)\<close> \<open>n \<le> es_chunk_size_max\<close> by blast
        have mx: \<open>hex_value dg \<le> 2 ^ 31 - 1\<close> using d(4,5) by (simp add: es_chunk_size_max_def)
        have P1: \<open>P @ (L @ [a, b]) = hr @ chunks_enc C @ dg @ ext @ crlf_s\<close> using h(3) d(1) ab by simp
        show ?thesis
        proof (cases \<open>n = 0\<close>)
          case True
          then have z: \<open>hex_value dg = 0\<close> using d(4) by simp
          have \<open>pi_footer (st1\<lparr> netty_ds_chunk_size := n, netty_ds_state := Netty_read_chunk_footer \<rparr>) (P @ (L @ [a, b])) (op @ [])\<close> unfolding pi_footer_def
            by (rule exI[of _ hr], rule exI[of _ mf], rule exI[of _ c], rule exI[of _ C], rule exI[of _ ds], rule exI[of _ dg], rule exI[of _ ext], rule exI[of _ \<open>[]\<close>])
               (use h d P1 z in \<open>simp add: ts_lines_ok_def ti_inv_def nt_none_def st1_def\<close>)
          then have Fo: \<open>fall st P op Bf (st1\<lparr> netty_ds_chunk_size := n, netty_ds_state := Netty_read_chunk_footer \<rparr>) []\<close> using bf b1 unfolding fall_def
            by (intro exI[of _ \<open>L @ [a, b]\<close>] exI[of _ R]) (simp add: pend_inv_def)
          have res: \<open>netty_decode_read_chunk_size fixes config st = Netty_decode_done (st1\<lparr> netty_ds_chunk_size := n, netty_ds_state := Netty_read_chunk_footer \<rparr>) []\<close>
            using Netty_parse_line cu cn True by (simp add: netty_decode_read_chunk_size_def Let_def p[symmetric] st1_def)
          then show ?thesis using res Fo by auto
        next
          case False
          then have pos: \<open>0 < hex_value dg\<close> using d(4) by simp
          have \<open>pi_chunk_data (st1\<lparr> netty_ds_chunk_size := n, netty_ds_state := Netty_read_chunked_content \<rparr>) (P @ (L @ [a, b])) (op @ []) False\<close>
            unfolding pi_chunk_data_def
            by (rule exI[of _ hr], rule exI[of _ mf], rule exI[of _ c], rule exI[of _ C], rule exI[of _ ds], rule exI[of _ dg], rule exI[of _ ext], rule exI[of _ \<open>[]\<close>])
               (use h d P1 pos mx in \<open>simp add: nt_none_def st1_def\<close>)
          then have F: \<open>fall st P op Bf (st1\<lparr> netty_ds_chunk_size := n, netty_ds_state := Netty_read_chunked_content \<rparr>) []\<close> using bf b1 unfolding fall_def
            by (intro exI[of _ \<open>L @ [a, b]\<close>] exI[of _ R]) (simp add: pend_inv_def)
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
  assumes \<open>pend_inv st P op\<close> \<open>netty_ds_state st = Netty_read_chunked_content\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet Bf\<close>
    \<open>netty_decode_then (netty_decode_read_chunked_content config st) netty_decode_read_chunk_delimiter = (st', out)\<close>
  shows \<open>post st P op Bf st' out\<close>
proof (cases \<open>netty_decode_read_chunked_content config st\<close>)
  case (Netty_decode_done s o1)
  with assms(4) have \<open>st' = s\<close> \<open>out = o1\<close> by (simp_all add: netty_decode_then_def)
  moreover from step_chunked_content[OF assms(1-3), of config s o1] Netty_decode_done have \<open>fall st P op Bf s o1\<close> by simp
  ultimately show ?thesis by (simp add: post_def)
next
  case (Netty_decode_falls_through s o1)
  from step_chunked_content[OF assms(1-3), of config s o1] Netty_decode_falls_through
  have f: \<open>fall st P op Bf s o1\<close> and s: \<open>netty_ds_state s = Netty_read_chunk_delimiter\<close> by simp_all
  obtain s2 o2 where d: \<open>netty_decode_read_chunk_delimiter s = (s2, o2)\<close> by (cases \<open>netty_decode_read_chunk_delimiter s\<close>)
  with assms(4) Netty_decode_falls_through have r: \<open>st' = s2\<close> \<open>out = o1 @ o2\<close> by (simp_all add: netty_decode_then_def)
  have \<open>post st P op Bf s2 (o1 @ o2)\<close>
    by (rule post_after_fall[OF f]) (rule step_chunk_delimiter[OF _ s _ d])
  then show ?thesis using r by simp
qed

lemma step_chunk_size_then_content:
  assumes \<open>pend_inv st P op\<close> \<open>netty_ds_state st = Netty_read_chunk_size\<close> \<open>netty_ds_buffer st = map netty_byte_of_octet Bf\<close> \<open>netty_fix_chunk_extension fixes\<close>
    \<open>netty_decode_then (netty_decode_read_chunk_size fixes config st)
       (\<lambda>st1. netty_decode_then (netty_decode_read_chunked_content config st1) netty_decode_read_chunk_delimiter) = (st', out)\<close>
  shows \<open>post st P op Bf st' out\<close>
proof (cases \<open>netty_decode_read_chunk_size fixes config st\<close>)
  case (Netty_decode_done s o1)
  with assms(5) have \<open>st' = s\<close> \<open>out = o1\<close> by (simp_all add: netty_decode_then_def)
  moreover from step_chunk_size_line[OF assms(1-4), of config s o1] Netty_decode_done have \<open>fall st P op Bf s o1\<close> by simp
  ultimately show ?thesis by (simp add: post_def)
next
  case (Netty_decode_falls_through s o1)
  have x: \<open>fall st P op Bf s o1 \<and> netty_ds_state s = Netty_read_chunked_content \<and> o1 = []\<close>
    by (rule mp[OF conjunct2[OF step_chunk_size_line[OF assms(1-4), of config s o1]] Netty_decode_falls_through])
  then have f: \<open>fall st P op Bf s o1\<close> and s: \<open>netty_ds_state s = Netty_read_chunked_content\<close> by blast+
  obtain s2 o2 where d: \<open>netty_decode_then (netty_decode_read_chunked_content config s) netty_decode_read_chunk_delimiter = (s2, o2)\<close>
    by (cases \<open>netty_decode_then (netty_decode_read_chunked_content config s) netty_decode_read_chunk_delimiter\<close>)
  with assms(5) Netty_decode_falls_through have r: \<open>st' = s2\<close> \<open>out = o1 @ o2\<close> by (simp_all add: netty_decode_then_def)
  have \<open>post st P op Bf s2 (o1 @ o2)\<close>
    by (rule post_after_fall[OF f]) (rule step_content_then_delimiter[OF _ s _ d])
  then show ?thesis using r by simp
qed

end
