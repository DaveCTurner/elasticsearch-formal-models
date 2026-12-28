theory Elasticsearch_Http_Chunked_Doom
  imports Elasticsearch_Http_Chunked_Acceptance
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>A defective chunked body, decoder level, for all segmentations.\<close> The converse of @{text Elasticsearch_Http_Chunked_Acceptance}: a chunked body whose chunk-size line is invalid (the extension check or
  the size parse throws, @{text es_bad_size_line}) is read by the decoder without a failure up to that line however the reads cut the wire, and the first read that completes the line makes the
  decoder fail: it emits the plain contents of the chunks before the line and then the last content with a failed decoder result (@{const netty_invalid_chunk}), in state @{text Netty_bad_message}
  with an empty buffer. What follows the line is arbitrary (@{text after}).

  \<^bold>\<open>The doom invariant.\<close> As @{const es_inv}, but the wire is the chunks, then the bad line, CRLF and anything (@{text es_doom_wire}); there is no footer phase.

  \<^bold>\<open>Layers.\<close> One lemma per decoder case (delimiter, data, size line), then @{const netty_decode}, the decode loop, one read.

  \<^bold>\<open>Not covered.\<close> A chunk-size line that is too long (the parser throws before the line is complete; the line is required to fit), a bad chunk terminator (the two bytes after the data are not CRLF), a bad
  trailer, and the first chunk-size line when the request is still held by the pipeline (see @{text Elasticsearch_Http_Chunked_Defect_Machine}). The Content-Length body has no syntax defects: its
  bytes are opaque to the decoder.
\<close>

section \<open>1. The wire and the invariant\<close>

definition es_bad_size_line :: \<open>netty_decoder_variant \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_bad_size_line variant line =
    ((\<exists>e. netty_check_chunk_extensions_in variant line = Netty_throws e) \<or> (\<exists>e. netty_get_chunk_size line = Netty_throws e))\<close>

definition es_bad_last_line :: \<open>netty_decoder_variant \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_bad_last_line variant max_length cr_flag line =
    (10 \<notin> set line \<and> es_line_fits max_length cr_flag line \<and> es_bad_size_line variant line)\<close>

definition es_doom_wire :: \<open>es_chunk list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list\<close> where
  \<open>es_doom_wire cs bad_line after = concat (map es_chunk_bytes cs) @ bad_line @ es_crlf @ after\<close>

definition es_doom_pos_wire :: \<open>es_position \<Rightarrow> int list \<Rightarrow> int list\<close> where
  \<open>es_doom_pos_wire p after =
    (case es_pos_phase p of
       Es_at_size \<Rightarrow> es_doom_wire (es_pos_chunks p) (es_pos_last p) after
     | Es_in_data \<Rightarrow> es_pos_data p @ es_crlf @ es_doom_wire (es_pos_chunks p) (es_pos_last p) after
     | Es_at_delimiter \<Rightarrow> es_crlf @ es_doom_wire (es_pos_chunks p) (es_pos_last p) after
     | Es_at_footer \<Rightarrow> [])\<close>

definition es_doom_lines :: \<open>netty_decoder_variant \<Rightarrow> netty_header_parser \<Rightarrow> es_position \<Rightarrow> bool\<close> where
  \<open>es_doom_lines variant lp p =
    ((\<forall>c \<in> set (es_pos_chunks p). es_chunk_ok variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) c) \<and>
     es_bad_last_line variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) (es_pos_last p))\<close>

definition es_doom_inv :: \<open>netty_decoder_variant \<Rightarrow> netty_decoder_state \<Rightarrow> es_position \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_doom_inv variant st p after rest =
    (es_pos_state st p \<and> es_pos_phase p \<noteq> Es_at_footer \<and> netty_ds_buffer st @ rest = es_doom_pos_wire p after \<and>
     es_doom_lines variant (netty_ds_line_parser st) p)\<close>

definition es_doom_progress ::
  \<open>netty_decoder_variant \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> es_position \<Rightarrow> nat \<Rightarrow> netty_decoder_state \<Rightarrow> netty_http_object list \<Rightarrow> es_position \<Rightarrow> bool\<close> where
  \<open>es_doom_progress variant rest after p buffer_length st1 out p1 =
    (es_doom_inv variant st1 p1 after rest \<and> es_plain_objects out \<and> es_objects_size out + es_pos_payload p1 = es_pos_payload p \<and>
     length (netty_ds_buffer st1) \<le> buffer_length \<and> (rest = [] \<longrightarrow> length (netty_ds_buffer st1) < buffer_length))\<close>

definition es_doom_failed :: \<open>netty_decoder_state \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>es_doom_failed st out =
    ((\<exists>e. out = [Netty_last_http_content_object [] [] (Netty_decoder_failure e)]) \<and> netty_ds_buffer st = [] \<and> netty_ds_state st = Netty_bad_message)\<close>

lemma es_doom_pos_wire_not_empty: \<open>es_pos_phase p \<noteq> Es_at_footer \<Longrightarrow> es_doom_pos_wire p after \<noteq> []\<close>
  by (cases \<open>es_pos_phase p\<close>) (simp_all add: es_doom_pos_wire_def es_doom_wire_def es_crlf_def)

lemma es_doom_inv_buffer_empty_future: \<open>es_doom_inv variant st p after [] \<Longrightarrow> netty_ds_buffer st \<noteq> []\<close>
  using es_doom_pos_wire_not_empty[of p after] by (simp add: es_doom_inv_def)

lemma es_doom_progress_trans:
  assumes \<open>es_doom_progress variant rest after p buffer_length st1 out1 p1\<close> \<open>es_doom_progress variant rest after p1 (length (netty_ds_buffer st1)) st2 out2 p2\<close>
  shows \<open>es_doom_progress variant rest after p buffer_length st2 (out1 @ out2) p2\<close>
  using assms by (auto simp: es_doom_progress_def es_plain_objects_def es_objects_size_def)

section \<open>2. The delimiter: CR LF after the data\<close>

lemma es_doom_delimiter_stage:
  assumes \<open>es_doom_inv variant st p after rest\<close> \<open>es_pos_phase p = Es_at_delimiter\<close>
  shows \<open>\<exists>st1 p1. netty_decode_read_chunk_delimiter st = (st1, []) \<and> es_doom_progress variant rest after p (length (netty_ds_buffer st)) st1 [] p1\<close>
proof -
  define cs where \<open>cs = es_pos_chunks p\<close>
  define la where \<open>la = es_pos_last p\<close>
  from assms have wire: \<open>netty_ds_buffer st @ rest = es_crlf @ es_doom_wire cs la after\<close>
    and lines: \<open>es_doom_lines variant (netty_ds_line_parser st) p\<close>
    by (simp_all add: es_doom_inv_def es_doom_pos_wire_def cs_def la_def)
  define b where \<open>b = netty_ds_buffer st\<close>
  show ?thesis
  proof (cases \<open>length b < 2\<close>)
    case True
    have step: \<open>netty_decode_read_chunk_delimiter st = (st, [])\<close> using True by (simp add: netty_decode_read_chunk_delimiter_def b_def)
    have \<open>rest \<noteq> []\<close>
    proof
      assume r: \<open>rest = []\<close>
      with wire have \<open>b = es_crlf @ es_doom_wire cs la after\<close> by (simp add: b_def)
      with True show False by (simp add: es_crlf_def)
    qed
    then show ?thesis
      using step assms(1) by (intro exI[of _ st] exI[of _ p]) (simp add: es_doom_progress_def es_plain_objects_def es_objects_size_def b_def)
  next
    case False
    then obtain x y b1 where b: \<open>b = x # y # b1\<close> by (cases b; cases \<open>tl b\<close>) auto
    from wire b have xy: \<open>x = 13\<close> \<open>y = 10\<close> and rest: \<open>b1 @ rest = es_doom_wire cs la after\<close> by (simp_all add: b_def es_crlf_def)
    let ?p1 = \<open>p\<lparr> es_pos_phase := Es_at_size \<rparr>\<close>
    let ?st1 = \<open>st\<lparr> netty_ds_buffer := b1, netty_ds_state := Netty_read_chunk_size \<rparr>\<close>
    have step: \<open>netty_decode_read_chunk_delimiter st = (?st1, [])\<close>
      using b xy by (simp add: netty_decode_read_chunk_delimiter_def b_def)
    have inv1: \<open>es_doom_inv variant ?st1 ?p1 after rest\<close>
      using assms(1) rest lines assms(2) by (simp add: es_doom_inv_def es_pos_state_def es_doom_pos_wire_def es_doom_lines_def cs_def la_def)
    have payload: \<open>es_pos_payload ?p1 = es_pos_payload p\<close> using assms(2) by (simp add: es_pos_payload_def)
    have shrink: \<open>length b1 < length (netty_ds_buffer st)\<close> by (simp add: b_def[symmetric] b)
    show ?thesis
      using step inv1 payload shrink
      by (intro exI[of _ ?st1] exI[of _ ?p1]) (simp add: es_doom_progress_def es_plain_objects_def es_objects_size_def)
  qed
qed

section \<open>3. The data of a chunk\<close>

text \<open>
  As @{text es_content_stage}; the data and what follows it are read the same way whatever follows the doomed line.
\<close>

lemma es_doom_content_stage:
  assumes \<open>es_doom_inv variant st p after rest\<close> \<open>es_pos_phase p = Es_in_data\<close> \<open>0 < netty_config_max_chunk_size config\<close> \<open>netty_config_allow_partial_chunks config\<close>
  shows \<open>(\<exists>st1 out p1. netty_decode_read_chunked_content config st = Netty_decode_done st1 out \<and> es_doom_progress variant rest after p (length (netty_ds_buffer st)) st1 out p1) \<or>
    (\<exists>st1 out p1. netty_decode_read_chunked_content config st = Netty_decode_falls_through st1 out \<and> es_doom_progress variant rest after p (length (netty_ds_buffer st)) st1 out p1 \<and>
      es_pos_phase p1 = Es_at_delimiter)\<close>
proof -
  define d where \<open>d = es_pos_data p\<close>
  define cs where \<open>cs = es_pos_chunks p\<close>
  define la where \<open>la = es_pos_last p\<close>
  define b where \<open>b = netty_ds_buffer st\<close>
  have state: \<open>netty_ds_state st = Netty_read_chunked_content\<close> \<open>netty_ds_chunk_size st = int (length d)\<close> \<open>d \<noteq> []\<close>
    using assms(1,2) by (simp_all add: es_doom_inv_def es_pos_state_def d_def)
  have wire: \<open>b @ rest = d @ es_crlf @ es_doom_wire cs la after\<close>
    using assms(1,2) by (simp add: es_doom_inv_def es_doom_pos_wire_def b_def d_def cs_def la_def)
  have payload: \<open>es_pos_payload p = length d + es_payload cs\<close> using assms(2) by (simp add: es_pos_payload_def d_def cs_def)
  show ?thesis
  proof (cases \<open>b = []\<close>)
    case True
    have step: \<open>netty_decode_read_chunked_content config st = Netty_decode_done st []\<close>
      using True assms(4) by (simp add: netty_decode_read_chunked_content_def Let_def b_def)
    have \<open>rest \<noteq> []\<close> using wire True state(3) by auto
    then show ?thesis
      using step assms(1) by (intro disjI1 exI[of _ st] exI[of _ \<open>[]\<close>] exI[of _ p]) (simp add: es_doom_progress_def es_plain_objects_def es_objects_size_def b_def)
  next
    case False
    define m where \<open>m = min (min (length d) (netty_config_max_chunk_size config)) (length b)\<close>
    have m_pos: \<open>0 < m\<close> using False state(3) assms(3) by (simp add: m_def)
    have m_d: \<open>m \<le> length d\<close> and m_b: \<open>m \<le> length b\<close> by (simp_all add: m_def)
    have take_eq: \<open>take m b = take m d\<close>
    proof -
      have \<open>take m (b @ rest) = take m b\<close> using m_b by simp
      moreover have \<open>take m (d @ es_crlf @ es_doom_wire cs la after) = take m d\<close> using m_d by simp
      ultimately show ?thesis using wire by metis
    qed
    have drop_eq: \<open>drop m b @ rest = drop m d @ es_crlf @ es_doom_wire cs la after\<close>
    proof -
      have \<open>drop m (b @ rest) = drop m b @ rest\<close> using m_b by simp
      moreover have \<open>drop m (d @ es_crlf @ es_doom_wire cs la after) = drop m d @ es_crlf @ es_doom_wire cs la after\<close> using m_d by simp
      ultimately show ?thesis using wire by metis
    qed
    have unfold: \<open>netty_decode_read_chunked_content config st =
      (let st1 = st\<lparr> netty_ds_buffer := drop m b, netty_ds_chunk_size := int (length d) - int m \<rparr>
       in if netty_ds_chunk_size st1 \<noteq> 0
          then Netty_decode_done st1 [Netty_http_content_object (map netty_octet_of_byte (take m b))]
          else Netty_decode_falls_through (st1\<lparr> netty_ds_state := Netty_read_chunk_delimiter \<rparr>) [Netty_http_content_object (map netty_octet_of_byte (take m b))])\<close>
      using m_pos assms(4) state(2) by (simp add: netty_decode_read_chunked_content_def Let_def m_def b_def)
    have out_size: \<open>es_objects_size [Netty_http_content_object (map netty_octet_of_byte (take m b))] = m\<close>
      using m_b by (simp add: es_objects_size_def es_content_readable_bytes_def)
    have plain: \<open>es_plain_objects [Netty_http_content_object (map netty_octet_of_byte (take m b))]\<close>
      by (simp add: es_plain_objects_def es_plain_content_def)
    have shrink: \<open>length (drop m b) < length b\<close> using m_pos m_b by simp
    have lines: \<open>es_doom_lines variant (netty_ds_line_parser st) p\<close> using assms(1) by (simp add: es_doom_inv_def)
    show ?thesis
    proof (cases \<open>m < length d\<close>)
      case True
      let ?p1 = \<open>p\<lparr> es_pos_data := drop m d \<rparr>\<close>
      let ?st1 = \<open>st\<lparr> netty_ds_buffer := drop m b, netty_ds_chunk_size := int (length d) - int m \<rparr>\<close>
      have step: \<open>netty_decode_read_chunked_content config st =
        Netty_decode_done ?st1 [Netty_http_content_object (map netty_octet_of_byte (take m b))]\<close>
        using unfold True by simp
      have size1: \<open>int (length d) - int m = int (length (drop m d))\<close> using m_d by simp
      have inv1: \<open>es_doom_inv variant ?st1 ?p1 after rest\<close>
        using drop_eq True lines assms(2) state(1) size1
        by (simp add: es_doom_inv_def es_pos_state_def es_doom_pos_wire_def es_doom_lines_def d_def cs_def la_def)
      have pay1: \<open>es_pos_payload ?p1 = length (drop m d) + es_payload cs\<close> using assms(2) by (simp add: es_pos_payload_def cs_def)
      show ?thesis
        using step inv1 out_size plain shrink payload pay1 m_d
        by (intro disjI1 exI[of _ ?st1] exI[of _ \<open>[Netty_http_content_object (map netty_octet_of_byte (take m b))]\<close>] exI[of _ ?p1])
           (simp add: es_doom_progress_def b_def)
    next
      case False
      with m_d have md: \<open>m = length d\<close> by simp
      let ?p1 = \<open>p\<lparr> es_pos_phase := Es_at_delimiter \<rparr>\<close>
      let ?st1 = \<open>st\<lparr> netty_ds_buffer := drop m b, netty_ds_chunk_size := int (length d) - int m, netty_ds_state := Netty_read_chunk_delimiter \<rparr>\<close>
      have step: \<open>netty_decode_read_chunked_content config st =
        Netty_decode_falls_through ?st1 [Netty_http_content_object (map netty_octet_of_byte (take m b))]\<close>
        using unfold md by simp
      have rest1: \<open>drop m b @ rest = es_crlf @ es_doom_wire cs la after\<close> using drop_eq md by simp
      have inv1: \<open>es_doom_inv variant ?st1 ?p1 after rest\<close>
        using rest1 lines assms(2)
        by (simp add: es_doom_inv_def es_pos_state_def es_doom_pos_wire_def es_doom_lines_def cs_def la_def)
      have pay1: \<open>es_pos_payload ?p1 = es_payload cs\<close> by (simp add: es_pos_payload_def cs_def)
      show ?thesis
        using step inv1 out_size plain shrink payload pay1 md
        by (intro disjI2 exI[of _ ?st1] exI[of _ \<open>[Netty_http_content_object (map netty_octet_of_byte (take m b))]\<close>] exI[of _ ?p1])
           (simp add: es_doom_progress_def b_def)
    qed
  qed
qed


section \<open>4. The chunk-size line\<close>

text \<open>
  The first chunk of the position is well formed: the decoder reads its size line and moves on, as in @{text es_size_stage}. With no chunk left the line is the bad one: either it has not yet
  arrived completely (the decoder waits) or the decoder fails.
\<close>

lemma es_doom_size_stage:
  assumes \<open>es_doom_inv variant st p after rest\<close> \<open>es_pos_phase p = Es_at_size\<close>
  shows \<open>(\<exists>st1 p1. netty_decode_read_chunk_size variant config st = Netty_decode_done st1 [] \<and> es_doom_progress variant rest after p (length (netty_ds_buffer st)) st1 [] p1) \<or>
    (\<exists>st1 p1. netty_decode_read_chunk_size variant config st = Netty_decode_falls_through st1 [] \<and> es_doom_progress variant rest after p (length (netty_ds_buffer st)) st1 [] p1 \<and>
      es_pos_phase p1 = Es_in_data) \<or>
    (\<exists>st1 out. netty_decode_read_chunk_size variant config st = Netty_decode_done st1 out \<and> es_doom_failed st1 out \<and> es_pos_chunks p = [] \<and> es_pos_payload p = 0)\<close>
proof -
  define lp where \<open>lp = netty_ds_line_parser st\<close>
  have state: \<open>netty_ds_state st = Netty_read_chunk_size\<close> using assms by (simp add: es_doom_inv_def es_pos_state_def)
  have wire: \<open>netty_ds_buffer st @ rest = es_doom_wire (es_pos_chunks p) (es_pos_last p) after\<close> using assms by (simp add: es_doom_inv_def es_doom_pos_wire_def)
  have lines: \<open>(\<forall>c \<in> set (es_pos_chunks p). es_chunk_ok variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) c) \<and>
      es_bad_last_line variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) (es_pos_last p)\<close>
    using assms by (simp add: es_doom_inv_def es_doom_lines_def lp_def)
  show ?thesis
  proof (cases \<open>es_pos_chunks p\<close>)
    case Nil
    define la where \<open>la = es_pos_last p\<close>
    from lines Nil have bad_line: \<open>es_bad_last_line variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) la\<close> by (simp add: la_def)
    then have nolf: \<open>10 \<notin> set la\<close> and fits: \<open>es_line_fits (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) la\<close> and bad: \<open>es_bad_size_line variant la\<close>
      by (simp_all add: es_bad_last_line_def)
    have wire': \<open>netty_ds_buffer st @ rest = la @ 13 # 10 # after\<close> using wire Nil by (simp add: es_doom_wire_def es_crlf_def la_def)
    let ?reset = \<open>netty_header_parser_reset (netty_ds_line_parser st)\<close>
    have size0: \<open>netty_hp_size ?reset = 0\<close> \<open>netty_hp_max_length ?reset = netty_hp_max_length (netty_ds_line_parser st)\<close>
      \<open>netty_hp_cr_at_limit_waits ?reset = netty_hp_cr_at_limit_waits (netty_ds_line_parser st)\<close> by (simp_all add: netty_header_parser_reset_def)
    have fit: \<open>netty_hp_size ?reset + length la + (if netty_hp_cr_at_limit_waits ?reset then 0 else 1) \<le> netty_hp_max_length ?reset\<close>
      using fits size0 by (simp add: es_line_fits_def lp_def)
    note prefix = es_header_parser_parse_on_prefix[OF wire' nolf fit, of netty_line_parser_new_exception \<open>Some Invalid_chunk_extension_exception\<close>]
    from prefix show ?thesis
    proof
      assume inc: \<open>netty_pr_outcome (netty_header_parser_parse netty_line_parser_new_exception ?reset (netty_ds_buffer st) (Some Invalid_chunk_extension_exception)) = Netty_parse_incomplete \<and>
        netty_pr_remaining (netty_header_parser_parse netty_line_parser_new_exception ?reset (netty_ds_buffer st) (Some Invalid_chunk_extension_exception)) = netty_ds_buffer st \<and>
        netty_pr_parser (netty_header_parser_parse netty_line_parser_new_exception ?reset (netty_ds_buffer st) (Some Invalid_chunk_extension_exception)) = ?reset \<and> 10 \<notin> set (netty_ds_buffer st)\<close>
      have step: \<open>netty_decode_read_chunk_size variant config st = Netty_decode_done (st\<lparr> netty_ds_line_parser := ?reset \<rparr>) []\<close>
        using inc by (simp add: netty_decode_read_chunk_size_def Let_def es_line_parser_without_skipping)
      have rest_ne: \<open>rest \<noteq> []\<close>
      proof
        assume \<open>rest = []\<close>
        with wire' inc show False by simp
      qed
      have inv1: \<open>es_doom_inv variant (st\<lparr> netty_ds_line_parser := ?reset \<rparr>) p after rest\<close>
        using assms(1,2) size0 by (simp add: es_doom_inv_def es_pos_state_def es_doom_pos_wire_def es_doom_lines_def lp_def)
      show ?thesis
        using step inv1 rest_ne
        by (intro disjI1 exI[of _ \<open>st\<lparr> netty_ds_line_parser := ?reset \<rparr>\<close>] exI[of _ p])
           (simp add: es_doom_progress_def es_plain_objects_def es_objects_size_def)
    next
      assume \<open>\<exists>buffer_rest. netty_ds_buffer st = la @ 13 # 10 # buffer_rest \<and> buffer_rest @ rest = after \<and>
        netty_pr_outcome (netty_header_parser_parse netty_line_parser_new_exception ?reset (netty_ds_buffer st) (Some Invalid_chunk_extension_exception)) = Netty_parse_line la \<and>
        netty_pr_remaining (netty_header_parser_parse netty_line_parser_new_exception ?reset (netty_ds_buffer st) (Some Invalid_chunk_extension_exception)) = buffer_rest\<close>
      then obtain buffer_rest where out: \<open>netty_pr_outcome (netty_header_parser_parse netty_line_parser_new_exception ?reset (netty_ds_buffer st) (Some Invalid_chunk_extension_exception)) = Netty_parse_line la\<close>
        by blast
      have \<open>\<exists>e. netty_check_chunk_extensions_in variant la = Netty_throws e \<or>
        (netty_check_chunk_extensions_in variant la = Netty_returns () \<and> netty_get_chunk_size la = Netty_throws e)\<close>
      proof (cases \<open>netty_check_chunk_extensions_in variant la\<close>)
        case (Netty_returns u)
        with bad show ?thesis by (cases u) (auto simp: es_bad_size_line_def)
      next
        case (Netty_throws e)
        then show ?thesis by blast
      qed
      then obtain e where e: \<open>netty_check_chunk_extensions_in variant la = Netty_throws e \<or>
        (netty_check_chunk_extensions_in variant la = Netty_returns () \<and> netty_get_chunk_size la = Netty_throws e)\<close> by blast
      have fail: \<open>\<exists>st1 out. netty_decode_read_chunk_size variant config st = Netty_decode_done st1 out \<and> es_doom_failed st1 out\<close>
        using e out by (auto simp: netty_decode_read_chunk_size_def Let_def es_line_parser_without_skipping netty_decode_failed_def netty_invalid_chunk_def es_doom_failed_def)
      then show ?thesis using Nil by (auto simp: es_pos_payload_def es_payload_def assms(2))
    qed
  next
    case (Cons c cs')
    define d where \<open>d = snd c\<close>
    define la where \<open>la = es_pos_last p\<close>
    from lines Cons have ok: \<open>es_chunk_ok variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) c\<close>
      and others: \<open>\<forall>c' \<in> set cs'. es_chunk_ok variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) c'\<close>
      and last_ok: \<open>es_bad_last_line variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) la\<close> by (simp_all add: la_def)
    from ok have nolf: \<open>10 \<notin> set (fst c)\<close> and fits: \<open>es_line_fits (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) (fst c)\<close>
      and ext: \<open>netty_check_chunk_extensions_in variant (fst c) = Netty_returns ()\<close> and size: \<open>netty_get_chunk_size (fst c) = Netty_returns (int (length d))\<close>
      and d_ne: \<open>d \<noteq> []\<close> by (simp_all add: es_chunk_ok_def d_def)
    have wire': \<open>netty_ds_buffer st @ rest = fst c @ 13 # 10 # (d @ es_crlf @ es_doom_wire cs' la after)\<close>
      using wire Cons by (simp add: es_doom_wire_def es_chunk_bytes_def es_crlf_def d_def la_def)
    note stage = es_size_line_stage[OF state wire' nolf _ ext size, of config]
    have fit: \<open>length (fst c) + (if netty_hp_cr_at_limit_waits (netty_ds_line_parser st) then 0 else 1) \<le> netty_hp_max_length (netty_ds_line_parser st)\<close>
      using fits by (simp add: es_line_fits_def lp_def)
    from stage[OF fit] show ?thesis
    proof
      assume inc: \<open>netty_decode_read_chunk_size variant config st = Netty_decode_done (st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>) [] \<and>
        10 \<notin> set (netty_ds_buffer st)\<close>
      have rest_ne: \<open>rest \<noteq> []\<close>
      proof
        assume \<open>rest = []\<close>
        with wire' inc show False by simp
      qed
      have inv1: \<open>es_doom_inv variant (st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>) p after rest\<close>
        using assms(1,2) by (simp add: es_doom_inv_def es_pos_state_def es_doom_pos_wire_def es_doom_lines_def netty_header_parser_reset_def)
      show ?thesis
        using inc inv1 rest_ne
        by (intro disjI1 exI[of _ \<open>st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>\<close>] exI[of _ p])
           (simp add: es_doom_progress_def es_plain_objects_def es_objects_size_def)
    next
      assume \<open>\<exists>buffer_rest line_parser. netty_ds_buffer st = fst c @ 13 # 10 # buffer_rest \<and> buffer_rest @ rest = d @ es_crlf @ es_doom_wire cs' la after \<and>
        netty_hp_max_length line_parser = netty_hp_max_length (netty_ds_line_parser st) \<and>
        netty_hp_cr_at_limit_waits line_parser = netty_hp_cr_at_limit_waits (netty_ds_line_parser st) \<and>
        (let st2 = st\<lparr> netty_ds_buffer := buffer_rest, netty_ds_line_parser := line_parser, netty_ds_chunk_size := int (length d) \<rparr>
         in netty_decode_read_chunk_size variant config st =
            (if int (length d) = 0 then Netty_decode_done (st2\<lparr> netty_ds_state := Netty_read_chunk_footer \<rparr>) []
             else Netty_decode_falls_through (st2\<lparr> netty_ds_state := Netty_read_chunked_content \<rparr>) []))\<close>
      then obtain br lp' where br: \<open>netty_ds_buffer st = fst c @ 13 # 10 # br\<close> \<open>br @ rest = d @ es_crlf @ es_doom_wire cs' la after\<close>
        and lim: \<open>netty_hp_max_length lp' = netty_hp_max_length lp\<close> \<open>netty_hp_cr_at_limit_waits lp' = netty_hp_cr_at_limit_waits lp\<close>
        and step: \<open>netty_decode_read_chunk_size variant config st =
          Netty_decode_falls_through (st\<lparr> netty_ds_buffer := br, netty_ds_line_parser := lp', netty_ds_chunk_size := int (length d), netty_ds_state := Netty_read_chunked_content \<rparr>) []\<close>
        using d_ne by (auto simp: Let_def lp_def)
      let ?p1 = \<open>p\<lparr> es_pos_phase := Es_in_data, es_pos_data := d, es_pos_chunks := cs' \<rparr>\<close>
      let ?st1 = \<open>st\<lparr> netty_ds_buffer := br, netty_ds_line_parser := lp', netty_ds_chunk_size := int (length d), netty_ds_state := Netty_read_chunked_content \<rparr>\<close>
      have inv1: \<open>es_doom_inv variant ?st1 ?p1 after rest\<close>
        using br(2) others last_ok d_ne lim
        by (simp add: es_doom_inv_def es_pos_state_def es_doom_pos_wire_def es_doom_lines_def la_def)
      have pay: \<open>es_pos_payload ?p1 = es_pos_payload p\<close> using Cons d_ne by (simp add: es_pos_payload_def es_payload_def assms(2) d_def)
      have shrink: \<open>length br < length (netty_ds_buffer st)\<close> using br(1) by simp
      show ?thesis
        using step inv1 pay shrink
        by (intro disjI2 disjI1 exI[of _ ?st1] exI[of _ ?p1]) (simp add: es_doom_progress_def es_plain_objects_def es_objects_size_def)
    qed
  qed
qed


section \<open>5. One decode call\<close>

lemma es_doom_content_then_delimiter:
  assumes \<open>es_doom_inv variant st p after rest\<close> \<open>es_pos_phase p = Es_in_data\<close> \<open>0 < netty_config_max_chunk_size config\<close> \<open>netty_config_allow_partial_chunks config\<close>
  shows \<open>\<exists>st2 out p2. netty_decode_then (netty_decode_read_chunked_content config st) netty_decode_read_chunk_delimiter = (st2, out) \<and>
    es_doom_progress variant rest after p (length (netty_ds_buffer st)) st2 out p2\<close>
  using es_doom_content_stage[OF assms]
proof
  assume \<open>\<exists>st1 out p1. netty_decode_read_chunked_content config st = Netty_decode_done st1 out \<and> es_doom_progress variant rest after p (length (netty_ds_buffer st)) st1 out p1\<close>
  then show ?thesis by (auto simp: netty_decode_then_def)
next
  assume \<open>\<exists>st1 out p1. netty_decode_read_chunked_content config st = Netty_decode_falls_through st1 out \<and>
    es_doom_progress variant rest after p (length (netty_ds_buffer st)) st1 out p1 \<and> es_pos_phase p1 = Es_at_delimiter\<close>
  then obtain st1 out p1 where step: \<open>netty_decode_read_chunked_content config st = Netty_decode_falls_through st1 out\<close>
    and prog: \<open>es_doom_progress variant rest after p (length (netty_ds_buffer st)) st1 out p1\<close> and phase: \<open>es_pos_phase p1 = Es_at_delimiter\<close> by blast
  from prog have inv: \<open>es_doom_inv variant st1 p1 after rest\<close> by (simp add: es_doom_progress_def)
  from es_doom_delimiter_stage[OF inv phase] obtain st2 p2 where step2: \<open>netty_decode_read_chunk_delimiter st1 = (st2, [])\<close>
    and prog2: \<open>es_doom_progress variant rest after p1 (length (netty_ds_buffer st1)) st2 [] p2\<close> by blast
  from es_doom_progress_trans[OF prog prog2] step step2
  show ?thesis by (auto simp: netty_decode_then_def)
qed

lemma es_doom_decode:
  assumes \<open>es_doom_inv variant st p after rest\<close> \<open>0 < netty_config_max_chunk_size config\<close> \<open>netty_config_allow_partial_chunks config\<close>
  shows \<open>\<exists>st1 out. netty_decode variant config st = (st1, out) \<and>
    ((\<exists>p1. es_doom_progress variant rest after p (length (netty_ds_buffer st)) st1 out p1) \<or> (es_doom_failed st1 out \<and> es_pos_payload p = 0))\<close>
proof (cases \<open>es_pos_phase p\<close>)
  case Es_at_size
  have state: \<open>netty_ds_state st = Netty_read_chunk_size\<close> using assms(1) Es_at_size by (simp add: es_doom_inv_def es_pos_state_def)
  from es_doom_size_stage[OF assms(1) Es_at_size, of config]
  show ?thesis
  proof (elim disjE)
    assume \<open>\<exists>st1 p1. netty_decode_read_chunk_size variant config st = Netty_decode_done st1 [] \<and> es_doom_progress variant rest after p (length (netty_ds_buffer st)) st1 [] p1\<close>
    then show ?thesis using state by (auto simp: netty_decode_def netty_decode_then_def)
  next
    assume \<open>\<exists>st1 p1. netty_decode_read_chunk_size variant config st = Netty_decode_falls_through st1 [] \<and> es_doom_progress variant rest after p (length (netty_ds_buffer st)) st1 [] p1 \<and>
      es_pos_phase p1 = Es_in_data\<close>
    then obtain st1 p1 where step: \<open>netty_decode_read_chunk_size variant config st = Netty_decode_falls_through st1 []\<close>
      and prog: \<open>es_doom_progress variant rest after p (length (netty_ds_buffer st)) st1 [] p1\<close> and phase: \<open>es_pos_phase p1 = Es_in_data\<close> by blast
    from prog have inv1: \<open>es_doom_inv variant st1 p1 after rest\<close> by (simp add: es_doom_progress_def)
    from es_doom_content_then_delimiter[OF inv1 phase assms(2,3)]
    obtain st2 out p2 where step2: \<open>netty_decode_then (netty_decode_read_chunked_content config st1) netty_decode_read_chunk_delimiter = (st2, out)\<close>
      and prog2: \<open>es_doom_progress variant rest after p1 (length (netty_ds_buffer st1)) st2 out p2\<close> by blast
    from es_doom_progress_trans[OF prog prog2] step step2 state
    show ?thesis by (auto simp: netty_decode_def netty_decode_then_def)
  next
    assume \<open>\<exists>st1 out. netty_decode_read_chunk_size variant config st = Netty_decode_done st1 out \<and> es_doom_failed st1 out \<and> es_pos_chunks p = [] \<and> es_pos_payload p = 0\<close>
    then show ?thesis using state by (auto simp: netty_decode_def netty_decode_then_def)
  qed
next
  case Es_in_data
  have state: \<open>netty_ds_state st = Netty_read_chunked_content\<close> using assms(1) Es_in_data by (simp add: es_doom_inv_def es_pos_state_def)
  from es_doom_content_then_delimiter[OF assms(1) Es_in_data assms(2,3)] state
  show ?thesis by (auto simp: netty_decode_def)
next
  case Es_at_delimiter
  have state: \<open>netty_ds_state st = Netty_read_chunk_delimiter\<close> using assms(1) Es_at_delimiter by (simp add: es_doom_inv_def es_pos_state_def)
  from es_doom_delimiter_stage[OF assms(1) Es_at_delimiter] state
  show ?thesis by (auto simp: netty_decode_def)
next
  case Es_at_footer
  with assms(1) show ?thesis by (simp add: es_doom_inv_def)
qed

section \<open>6. The decode loop and one read\<close>

text \<open>
  Either the loop continues (the wire has more bytes to come, @{text \<open>rest \<noteq> []\<close>}: the decoder is at a position of the doomed wire with only plain contents emitted) or the decoder has failed: the objects
  are plain contents with all the payload of the position, then the failed last content.
\<close>

definition es_doom_outcome ::
  \<open>netty_decoder_variant \<Rightarrow> es_position \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> netty_decoder_state \<Rightarrow> netty_http_object list \<Rightarrow> bool\<close> where
  \<open>es_doom_outcome variant p after rest st1 outs =
    ((rest \<noteq> [] \<and> (\<exists>p1. es_doom_inv variant st1 p1 after rest \<and> es_plain_objects outs \<and> es_objects_size outs + es_pos_payload p1 = es_pos_payload p)) \<or>
     (\<exists>plain failed. outs = plain @ failed \<and> es_plain_objects plain \<and> es_objects_size plain = es_pos_payload p \<and> es_doom_failed st1 failed))\<close>

lemma es_doom_loop:
  assumes \<open>es_doom_inv variant st p after rest\<close> \<open>0 < netty_config_max_chunk_size config\<close> \<open>netty_config_allow_partial_chunks config\<close> \<open>length (netty_ds_buffer st) < fuel\<close>
  shows \<open>\<exists>st1 outs. netty_call_decode_loop variant config fuel st = (st1, outs) \<and> es_doom_outcome variant p after rest st1 outs\<close>
  using assms
proof (induction fuel arbitrary: st p)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases \<open>netty_ds_buffer st = []\<close>)
    case True
    have \<open>rest \<noteq> []\<close>
    proof
      assume \<open>rest = []\<close>
      with Suc.prems(1) have \<open>es_doom_inv variant st p after []\<close> by simp
      from es_doom_inv_buffer_empty_future[OF this] True
      show False by blast
    qed
    then show ?thesis using True Suc.prems(1) by (auto simp: es_doom_outcome_def es_plain_objects_def es_objects_size_def)
  next
    case nonempty: False
    from es_doom_decode[OF Suc.prems(1,2,3)]
    obtain st1 out where step: \<open>netty_decode variant config st = (st1, out)\<close>
      and res: \<open>(\<exists>p1. es_doom_progress variant rest after p (length (netty_ds_buffer st)) st1 out p1) \<or> (es_doom_failed st1 out \<and> es_pos_payload p = 0)\<close> by blast
    from res show ?thesis
    proof
      assume \<open>\<exists>p1. es_doom_progress variant rest after p (length (netty_ds_buffer st)) st1 out p1\<close>
      then obtain p1 where prog: \<open>es_doom_progress variant rest after p (length (netty_ds_buffer st)) st1 out p1\<close> by blast
      from prog have inv1: \<open>es_doom_inv variant st1 p1 after rest\<close> and plain: \<open>es_plain_objects out\<close> and size: \<open>es_objects_size out + es_pos_payload p1 = es_pos_payload p\<close>
        and le: \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close> and strict: \<open>rest = [] \<longrightarrow> length (netty_ds_buffer st1) < length (netty_ds_buffer st)\<close>
        by (simp_all add: es_doom_progress_def)
      show ?thesis
      proof (cases \<open>length (netty_ds_buffer st1) = length (netty_ds_buffer st)\<close>)
        case same: True
        with strict have rest: \<open>rest \<noteq> []\<close> by auto
        have loop_eq: \<open>netty_call_decode_loop variant config (Suc fuel) st = (st1, out)\<close> using nonempty step same by simp
        show ?thesis using loop_eq rest inv1 plain size by (auto simp: es_doom_outcome_def)
      next
        case differs: False
        with le have shrink: \<open>length (netty_ds_buffer st1) < length (netty_ds_buffer st)\<close> by simp
        have fuel1: \<open>length (netty_ds_buffer st1) < fuel\<close> using shrink Suc.prems(4) by simp
        from Suc.IH[OF inv1 Suc.prems(2,3) fuel1] obtain st2 out2 where loop: \<open>netty_call_decode_loop variant config fuel st1 = (st2, out2)\<close>
          and out2: \<open>es_doom_outcome variant p1 after rest st2 out2\<close> by blast
        have loop_eq: \<open>netty_call_decode_loop variant config (Suc fuel) st = (st2, out @ out2)\<close> using nonempty step differs loop by simp
        from out2 consider
          (continues) p2 where \<open>rest \<noteq> []\<close> \<open>es_doom_inv variant st2 p2 after rest\<close> \<open>es_plain_objects out2\<close> \<open>es_objects_size out2 + es_pos_payload p2 = es_pos_payload p1\<close>
        | (failed) plain2 failed where \<open>out2 = plain2 @ failed\<close> \<open>es_plain_objects plain2\<close> \<open>es_objects_size plain2 = es_pos_payload p1\<close> \<open>es_doom_failed st2 failed\<close>
          unfolding es_doom_outcome_def by blast
        then show ?thesis
        proof cases
          case continues
          then show ?thesis using loop_eq plain size
            by (intro exI[of _ st2] exI[of _ \<open>out @ out2\<close>]) (auto simp: es_doom_outcome_def es_plain_objects_append es_objects_size_append intro!: exI[of _ p2])
        next
          case failed
          have pl: \<open>es_plain_objects (out @ plain2)\<close> using plain failed(2) by (simp add: es_plain_objects_append)
          have sz: \<open>es_objects_size (out @ plain2) = es_pos_payload p\<close> using size failed(3) by (simp add: es_objects_size_append)
          have \<open>es_doom_outcome variant p after rest st2 (out @ out2)\<close>
            unfolding es_doom_outcome_def failed(1) append_assoc
            by (intro disjI2 exI[of _ \<open>out @ plain2\<close>] exI[of _ failed] conjI) (use pl sz failed(4) in simp_all)
          then show ?thesis using loop_eq by blast
        qed
      qed
    next
      assume fail: \<open>es_doom_failed st1 out \<and> es_pos_payload p = 0\<close>
      then have empty: \<open>netty_ds_buffer st1 = []\<close> by (simp add: es_doom_failed_def)
      have loop_eq: \<open>netty_call_decode_loop variant config (Suc fuel) st = (st1, out)\<close>
        using nonempty step empty es_loop_empty_buffer[OF empty, of variant config fuel] by simp
      have oc: \<open>es_doom_outcome variant p after rest st1 out\<close>
        unfolding es_doom_outcome_def
        by (intro disjI2 exI[of _ \<open>[]\<close>] exI[of _ out] conjI) (use fail in \<open>simp_all add: es_plain_objects_def es_objects_size_def\<close>)
      show ?thesis using loop_eq oc by blast
    qed
  qed
qed

lemma es_doom_channel_read:
  assumes \<open>es_doom_inv variant st p after (netty_bytes_of_string read_bytes @ rest)\<close> \<open>0 < netty_config_max_chunk_size config\<close> \<open>netty_config_allow_partial_chunks config\<close>
  shows \<open>\<exists>st1 outs. netty_channel_read variant config st read_bytes = (st1, outs) \<and> es_doom_outcome variant p after rest st1 outs\<close>
proof -
  have inv: \<open>es_doom_inv variant (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string read_bytes \<rparr>) p after rest\<close>
    using assms(1) by (simp add: es_doom_inv_def es_pos_state_buffer_update)
  have fuel: \<open>length (netty_ds_buffer (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string read_bytes \<rparr>)) < Suc (length (netty_ds_buffer st @ netty_bytes_of_string read_bytes))\<close>
    by simp
  from es_doom_loop[OF inv assms(2,3) fuel]
  show ?thesis unfolding netty_channel_read_def netty_call_decode_def by simp
qed

end
