theory Elasticsearch_Http_Chunked_Acceptance
  imports Elasticsearch_Http_Body_Acceptance Elasticsearch_Http_Chunk_Extension_Agreement
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>The chunked body, decoder level, for all segmentations.\<close> The converse of the body-phase rejection theorems: a chunked body that is well formed is read by the decoder without a failure,
  however the reads cut it, and the decoder emits exactly the successful contents, then the last content with no trailers.

  \<^bold>\<open>The wire.\<close> The body is @{text \<open>(line CRLF data CRLF)* last-line CRLF CRLF\<close>} (@{text es_wire}): each @{text line} is a chunk-size line (digits and an optional extension) that the decoder
  accepts for the size of the data that follows (@{text es_chunk_ok}); @{text \<open>last-line\<close>} accepts for size 0; the trailer section is empty. Trailer fields are not covered (see the end of the overview).

  \<^bold>\<open>The invariant.\<close> A position in the wire (@{text es_position}) is one of four phases, one for each state of the decoder: at the start of a chunk-size line, in the data of a chunk, at the CRLF
  that ends the data, or at the CRLF that ends the last chunk. @{text es_inv} says that the decoder is in the state of the position, that the decoder's buffer followed by the bytes that have not
  yet arrived (@{text rest}) is what the position still has to read, and that the line parsers have the limits that the lines were checked against.

  \<^bold>\<open>The layers.\<close>
  \<^enum> Section 1: definitions.
  \<^enum> Sections 2-6, one lemma per decoder case: the delimiter (@{text es_delimiter_stage}), the chunk data (@{text es_content_stage}), the chunk-size line (@{text es_size_stage}) and the footer
    (@{text es_footer_stage}), each on a buffer that is any prefix of what the position reads.
  \<^enum> Section 6: one call of @{const netty_decode} (the fall-through of the Java @{verbatim \<open>switch\<close>} composes the cases) and the decode loop, by induction on the fuel.
  \<^enum> Section 7: one read and every segmentation.

  \<^bold>\<open>What is not covered.\<close> Trailer fields (only the empty trailer section is read); bytes after the body in the same read (the next request); a chunk-size line that contains LF in its extension is
  excluded by the premise @{text \<open>10 \<notin> set line\<close>} of @{text es_chunk_ok}, which the grammar implies but is not derived here.
\<close>

section \<open>1. The wire, the position and the invariant\<close>

definition es_crlf :: \<open>int list\<close> where
  \<open>es_crlf = [13, 10]\<close>

text \<open>
  A chunk is its chunk-size line (as bytes, without the CRLF) and its data.
\<close>

type_synonym es_chunk = \<open>int list \<times> int list\<close>

definition es_chunk_bytes :: \<open>es_chunk \<Rightarrow> int list\<close> where
  \<open>es_chunk_bytes c = fst c @ es_crlf @ snd c @ es_crlf\<close>

definition es_wire :: \<open>es_chunk list \<Rightarrow> int list \<Rightarrow> int list\<close> where
  \<open>es_wire cs last_line = concat (map es_chunk_bytes cs) @ last_line @ es_crlf @ es_crlf\<close>

definition es_payload :: \<open>es_chunk list \<Rightarrow> nat\<close> where
  \<open>es_payload cs = sum_list (map (\<lambda>c. length (snd c)) cs)\<close>

definition es_line_fits :: \<open>nat \<Rightarrow> bool \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_line_fits max_length cr_flag line = (length line + (if cr_flag then 0 else 1) \<le> max_length)\<close>

text \<open>
  The decoder accepts the chunk-size line for a chunk of that size: no LF in the line, it fits the line parser (with the AF-18 slack), the extension check
  (@{const netty_check_chunk_extensions_in}) passes and the size (@{const netty_get_chunk_size}) is the length of the data, which is not empty.
\<close>

definition es_chunk_ok :: \<open>netty_decoder_variant \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> es_chunk \<Rightarrow> bool\<close> where
  \<open>es_chunk_ok variant max_length cr_flag c =
    (10 \<notin> set (fst c) \<and> es_line_fits max_length cr_flag (fst c) \<and> netty_check_chunk_extensions_in variant (fst c) = Netty_returns () \<and>
     netty_get_chunk_size (fst c) = Netty_returns (int (length (snd c))) \<and> snd c \<noteq> [])\<close>

definition es_last_line_ok :: \<open>netty_decoder_variant \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_last_line_ok variant max_length cr_flag line =
    (10 \<notin> set line \<and> es_line_fits max_length cr_flag line \<and> netty_check_chunk_extensions_in variant line = Netty_returns () \<and>
     netty_get_chunk_size line = Netty_returns 0)\<close>

datatype es_phase = Es_at_size | Es_in_data | Es_at_delimiter | Es_at_footer

record es_position =
  es_pos_phase :: es_phase
  es_pos_data :: \<open>int list\<close>
  es_pos_chunks :: \<open>es_chunk list\<close>
  es_pos_last :: \<open>int list\<close>

definition es_pos_wire :: \<open>es_position \<Rightarrow> int list\<close> where
  \<open>es_pos_wire p =
    (case es_pos_phase p of
       Es_at_size \<Rightarrow> es_wire (es_pos_chunks p) (es_pos_last p)
     | Es_in_data \<Rightarrow> es_pos_data p @ es_crlf @ es_wire (es_pos_chunks p) (es_pos_last p)
     | Es_at_delimiter \<Rightarrow> es_crlf @ es_wire (es_pos_chunks p) (es_pos_last p)
     | Es_at_footer \<Rightarrow> es_crlf)\<close>

definition es_pos_payload :: \<open>es_position \<Rightarrow> nat\<close> where
  \<open>es_pos_payload p =
    (case es_pos_phase p of
       Es_at_size \<Rightarrow> es_payload (es_pos_chunks p)
     | Es_in_data \<Rightarrow> length (es_pos_data p) + es_payload (es_pos_chunks p)
     | Es_at_delimiter \<Rightarrow> es_payload (es_pos_chunks p)
     | Es_at_footer \<Rightarrow> 0)\<close>

definition es_pos_state :: \<open>netty_decoder_state \<Rightarrow> es_position \<Rightarrow> bool\<close> where
  \<open>es_pos_state st p =
    (case es_pos_phase p of
       Es_at_size \<Rightarrow> netty_ds_state st = Netty_read_chunk_size
     | Es_in_data \<Rightarrow> netty_ds_state st = Netty_read_chunked_content \<and> netty_ds_chunk_size st = int (length (es_pos_data p)) \<and> es_pos_data p \<noteq> []
     | Es_at_delimiter \<Rightarrow> netty_ds_state st = Netty_read_chunk_delimiter
     | Es_at_footer \<Rightarrow> netty_ds_state st = Netty_read_chunk_footer)\<close>

definition es_pos_lines_ok :: \<open>netty_decoder_variant \<Rightarrow> netty_header_parser \<Rightarrow> es_position \<Rightarrow> bool\<close> where
  \<open>es_pos_lines_ok variant lp p =
    (es_pos_phase p = Es_at_footer \<or>
     ((\<forall>c \<in> set (es_pos_chunks p). es_chunk_ok variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) c) \<and>
      es_last_line_ok variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) (es_pos_last p)))\<close>

text \<open>
  The footer reads the empty line with the header parser, which has already counted the header block: the CR at the end of an incomplete read must not make it throw.
\<close>

definition es_footer_parser_ok :: \<open>netty_header_parser \<Rightarrow> bool\<close> where
  \<open>es_footer_parser_ok hp = (netty_hp_size hp + (if netty_hp_cr_at_limit_waits hp then 0 else 1) \<le> netty_hp_max_length hp)\<close>

definition es_inv :: \<open>netty_decoder_variant \<Rightarrow> netty_decoder_state \<Rightarrow> es_position \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_inv variant st p rest =
    (es_pos_state st p \<and> netty_ds_buffer st @ rest = es_pos_wire p \<and> netty_ds_trailer st = None \<and>
     es_pos_lines_ok variant (netty_ds_line_parser st) p \<and> es_footer_parser_ok (netty_ds_header_parser st))\<close>

definition es_plain_objects :: \<open>netty_http_object list \<Rightarrow> bool\<close> where
  \<open>es_plain_objects outs = (\<forall>obj \<in> set outs. es_plain_content obj)\<close>

definition es_objects_size :: \<open>netty_http_object list \<Rightarrow> nat\<close> where
  \<open>es_objects_size outs = sum_list (map es_content_readable_bytes outs)\<close>

text \<open>
  The result of one decode case that has not finished the request: the decoder is at a position again, the objects are plain contents whose bytes are those that the position has left behind,
  and the buffer has not grown (and has shrunk if everything has arrived).
\<close>

definition es_progress ::
  \<open>netty_decoder_variant \<Rightarrow> int list \<Rightarrow> es_position \<Rightarrow> nat \<Rightarrow> netty_decoder_state \<Rightarrow> netty_http_object list \<Rightarrow> es_position \<Rightarrow> bool\<close> where
  \<open>es_progress variant rest p buffer_length st1 out p1 =
    (es_inv variant st1 p1 rest \<and> es_plain_objects out \<and> es_objects_size out + es_pos_payload p1 = es_pos_payload p \<and>
     length (netty_ds_buffer st1) \<le> buffer_length \<and> (rest = [] \<longrightarrow> length (netty_ds_buffer st1) < buffer_length))\<close>

lemma es_pos_wire_not_empty: \<open>es_pos_wire p \<noteq> []\<close>
  by (cases \<open>es_pos_phase p\<close>) (simp_all add: es_pos_wire_def es_wire_def es_crlf_def)

lemma es_inv_buffer_empty_future: \<open>es_inv variant st p [] \<Longrightarrow> netty_ds_buffer st \<noteq> []\<close>
  using es_pos_wire_not_empty[of p] by (simp add: es_inv_def)

section \<open>2. The delimiter: CR LF after the data\<close>

text \<open>
  [HttpObjectDecoder.java:528-540] as transcribed in @{const netty_decode_read_chunk_delimiter}. With fewer than two bytes the decoder waits; with two, they are CR LF.
\<close>

lemma es_delimiter_stage:
  assumes \<open>es_inv variant st p rest\<close> \<open>es_pos_phase p = Es_at_delimiter\<close>
  shows \<open>\<exists>st1 p1. netty_decode_read_chunk_delimiter st = (st1, []) \<and> es_progress variant rest p (length (netty_ds_buffer st)) st1 [] p1\<close>
proof -
  define cs where \<open>cs = es_pos_chunks p\<close>
  define la where \<open>la = es_pos_last p\<close>
  from assms have wire: \<open>netty_ds_buffer st @ rest = es_crlf @ es_wire cs la\<close>
    and lines: \<open>es_pos_lines_ok variant (netty_ds_line_parser st) p\<close>
    by (simp_all add: es_inv_def es_pos_wire_def cs_def la_def)
  define b where \<open>b = netty_ds_buffer st\<close>
  show ?thesis
  proof (cases \<open>length b < 2\<close>)
    case True
    have step: \<open>netty_decode_read_chunk_delimiter st = (st, [])\<close> using True by (simp add: netty_decode_read_chunk_delimiter_def b_def)
    have \<open>rest \<noteq> []\<close>
    proof
      assume r: \<open>rest = []\<close>
      with wire have \<open>b = es_crlf @ es_wire cs la\<close> by (simp add: b_def)
      with True show False by (simp add: es_crlf_def)
    qed
    then show ?thesis
      using step assms(1) by (intro exI[of _ st] exI[of _ p]) (simp add: es_progress_def es_plain_objects_def es_objects_size_def b_def)
  next
    case False
    then obtain x y b1 where b: \<open>b = x # y # b1\<close> by (cases b; cases \<open>tl b\<close>) auto
    from wire b have xy: \<open>x = 13\<close> \<open>y = 10\<close> and rest: \<open>b1 @ rest = es_wire cs la\<close> by (simp_all add: b_def es_crlf_def)
    let ?p1 = \<open>p\<lparr> es_pos_phase := Es_at_size \<rparr>\<close>
    let ?st1 = \<open>st\<lparr> netty_ds_buffer := b1, netty_ds_state := Netty_read_chunk_size \<rparr>\<close>
    have step: \<open>netty_decode_read_chunk_delimiter st = (?st1, [])\<close>
      using b xy by (simp add: netty_decode_read_chunk_delimiter_def b_def)
    have inv1: \<open>es_inv variant ?st1 ?p1 rest\<close>
      using assms(1) rest lines assms(2) by (simp add: es_inv_def es_pos_state_def es_pos_wire_def es_pos_lines_ok_def cs_def la_def)
    have payload: \<open>es_pos_payload ?p1 = es_pos_payload p\<close> using assms(2) by (simp add: es_pos_payload_def)
    have shrink: \<open>length b1 < length (netty_ds_buffer st)\<close> by (simp add: b_def[symmetric] b)
    show ?thesis
      using step inv1 payload shrink
      by (intro exI[of _ ?st1] exI[of _ ?p1]) (simp add: es_progress_def es_plain_objects_def es_objects_size_def)
  qed
qed

section \<open>3. The data of a chunk\<close>

text \<open>
  [HttpObjectDecoder.java:507-527] as transcribed in @{const netty_decode_read_chunked_content}. With partial chunks allowed (the configuration of Elasticsearch) the decoder emits what is
  buffered, at most the rest of the chunk and @{verbatim \<open>maxChunkSize\<close>}; when the chunk is complete the case falls through into the delimiter.
\<close>

lemma es_content_stage:
  assumes \<open>es_inv variant st p rest\<close> \<open>es_pos_phase p = Es_in_data\<close> \<open>0 < netty_config_max_chunk_size config\<close> \<open>netty_config_allow_partial_chunks config\<close>
  shows \<open>(\<exists>st1 out p1. netty_decode_read_chunked_content config st = Netty_decode_done st1 out \<and> es_progress variant rest p (length (netty_ds_buffer st)) st1 out p1) \<or>
    (\<exists>st1 out p1. netty_decode_read_chunked_content config st = Netty_decode_falls_through st1 out \<and> es_progress variant rest p (length (netty_ds_buffer st)) st1 out p1 \<and>
      es_pos_phase p1 = Es_at_delimiter)\<close>
proof -
  define d where \<open>d = es_pos_data p\<close>
  define cs where \<open>cs = es_pos_chunks p\<close>
  define la where \<open>la = es_pos_last p\<close>
  define b where \<open>b = netty_ds_buffer st\<close>
  have state: \<open>netty_ds_state st = Netty_read_chunked_content\<close> \<open>netty_ds_chunk_size st = int (length d)\<close> \<open>d \<noteq> []\<close>
    using assms(1,2) by (simp_all add: es_inv_def es_pos_state_def d_def)
  have wire: \<open>b @ rest = d @ es_crlf @ es_wire cs la\<close>
    using assms(1,2) by (simp add: es_inv_def es_pos_wire_def b_def d_def cs_def la_def)
  have payload: \<open>es_pos_payload p = length d + es_payload cs\<close> using assms(2) by (simp add: es_pos_payload_def d_def cs_def)
  show ?thesis
  proof (cases \<open>b = []\<close>)
    case True
    have step: \<open>netty_decode_read_chunked_content config st = Netty_decode_done st []\<close>
      using True assms(4) by (simp add: netty_decode_read_chunked_content_def Let_def b_def)
    have \<open>rest \<noteq> []\<close> using wire True state(3) by auto
    then show ?thesis
      using step assms(1) by (intro disjI1 exI[of _ st] exI[of _ \<open>[]\<close>] exI[of _ p]) (simp add: es_progress_def es_plain_objects_def es_objects_size_def b_def)
  next
    case False
    define m where \<open>m = min (min (length d) (netty_config_max_chunk_size config)) (length b)\<close>
    have m_pos: \<open>0 < m\<close> using False state(3) assms(3) by (simp add: m_def)
    have m_d: \<open>m \<le> length d\<close> and m_b: \<open>m \<le> length b\<close> by (simp_all add: m_def)
    have take_eq: \<open>take m b = take m d\<close>
    proof -
      have \<open>take m (b @ rest) = take m b\<close> using m_b by simp
      moreover have \<open>take m (d @ es_crlf @ es_wire cs la) = take m d\<close> using m_d by simp
      ultimately show ?thesis using wire by metis
    qed
    have drop_eq: \<open>drop m b @ rest = drop m d @ es_crlf @ es_wire cs la\<close>
    proof -
      have \<open>drop m (b @ rest) = drop m b @ rest\<close> using m_b by simp
      moreover have \<open>drop m (d @ es_crlf @ es_wire cs la) = drop m d @ es_crlf @ es_wire cs la\<close> using m_d by simp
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
    have lines: \<open>es_pos_lines_ok variant (netty_ds_line_parser st) p\<close> and trailer: \<open>netty_ds_trailer st = None\<close>
      and footer: \<open>es_footer_parser_ok (netty_ds_header_parser st)\<close> using assms(1) by (simp_all add: es_inv_def)
    show ?thesis
    proof (cases \<open>m < length d\<close>)
      case True
      let ?p1 = \<open>p\<lparr> es_pos_data := drop m d \<rparr>\<close>
      let ?st1 = \<open>st\<lparr> netty_ds_buffer := drop m b, netty_ds_chunk_size := int (length d) - int m \<rparr>\<close>
      have step: \<open>netty_decode_read_chunked_content config st =
        Netty_decode_done ?st1 [Netty_http_content_object (map netty_octet_of_byte (take m b))]\<close>
        using unfold True by simp
      have size1: \<open>int (length d) - int m = int (length (drop m d))\<close> using m_d by simp
      have inv1: \<open>es_inv variant ?st1 ?p1 rest\<close>
        using drop_eq True lines trailer footer assms(2) state(1) size1
        by (simp add: es_inv_def es_pos_state_def es_pos_wire_def es_pos_lines_ok_def d_def cs_def la_def)
      have pay1: \<open>es_pos_payload ?p1 = length (drop m d) + es_payload cs\<close> using assms(2) by (simp add: es_pos_payload_def cs_def)
      show ?thesis
        using step inv1 out_size plain shrink payload pay1 m_d
        by (intro disjI1 exI[of _ ?st1] exI[of _ \<open>[Netty_http_content_object (map netty_octet_of_byte (take m b))]\<close>] exI[of _ ?p1])
           (simp add: es_progress_def b_def)
    next
      case False
      with m_d have md: \<open>m = length d\<close> by simp
      let ?p1 = \<open>p\<lparr> es_pos_phase := Es_at_delimiter \<rparr>\<close>
      let ?st1 = \<open>st\<lparr> netty_ds_buffer := drop m b, netty_ds_chunk_size := int (length d) - int m, netty_ds_state := Netty_read_chunk_delimiter \<rparr>\<close>
      have step: \<open>netty_decode_read_chunked_content config st =
        Netty_decode_falls_through ?st1 [Netty_http_content_object (map netty_octet_of_byte (take m b))]\<close>
        using unfold md by simp
      have rest1: \<open>drop m b @ rest = es_crlf @ es_wire cs la\<close> using drop_eq md by simp
      have inv1: \<open>es_inv variant ?st1 ?p1 rest\<close>
        using rest1 lines trailer footer assms(2)
        by (simp add: es_inv_def es_pos_state_def es_pos_wire_def es_pos_lines_ok_def cs_def la_def)
      have pay1: \<open>es_pos_payload ?p1 = es_payload cs\<close> by (simp add: es_pos_payload_def cs_def)
      show ?thesis
        using step inv1 out_size plain shrink payload pay1 md
        by (intro disjI2 exI[of _ ?st1] exI[of _ \<open>[Netty_http_content_object (map netty_octet_of_byte (take m b))]\<close>] exI[of _ ?p1])
           (simp add: es_progress_def b_def)
    qed
  qed
qed

section \<open>4. A line parser on a prefix of a line\<close>

text \<open>
  The chunk-size line and the empty line of the footer are read by a header parser (the line parser without skipping, the header parser) from a buffer that is a prefix of the wire. This is
  @{thm es_request_line_parser_on_prefix} without the request-line conditions on the first byte, and for the empty line.
\<close>

lemma es_header_parser_parse_on_prefix:
  assumes \<open>buffer @ future = line @ 13 # 10 # rest\<close> \<open>10 \<notin> set line\<close>
    \<open>netty_hp_size parser + length line + (if netty_hp_cr_at_limit_waits parser then 0 else 1) \<le> netty_hp_max_length parser\<close>
  shows \<open>(netty_pr_outcome (netty_header_parser_parse new_exception parser buffer strict) = Netty_parse_incomplete \<and>
      netty_pr_remaining (netty_header_parser_parse new_exception parser buffer strict) = buffer \<and>
      netty_pr_parser (netty_header_parser_parse new_exception parser buffer strict) = parser \<and> 10 \<notin> set buffer) \<or>
    (\<exists>buffer_rest. buffer = line @ 13 # 10 # buffer_rest \<and> buffer_rest @ future = rest \<and>
      netty_pr_outcome (netty_header_parser_parse new_exception parser buffer strict) = Netty_parse_line line \<and>
      netty_pr_remaining (netty_header_parser_parse new_exception parser buffer strict) = buffer_rest)\<close>
proof -
  from es_prefix_of_line[OF assms(2,1)] show ?thesis
  proof (elim disjE)
    assume no_lf: \<open>10 \<notin> set buffer\<close>
    have len: \<open>length buffer \<le> length line + 1\<close> by (rule es_lf_free_prefix_length[OF assms(1) no_lf])
    have cond: \<open>length buffer \<le> netty_hp_max_length parser - netty_hp_size parser \<or>
      (netty_hp_cr_at_limit_waits parser \<and> length buffer = netty_hp_max_length parser - netty_hp_size parser + 1 \<and> last buffer = 13)\<close>
    proof (cases \<open>length buffer \<le> netty_hp_max_length parser - netty_hp_size parser\<close>)
      case True
      then show ?thesis by simp
    next
      case False
      with len assms(3) have flag: \<open>netty_hp_cr_at_limit_waits parser\<close> by (cases \<open>netty_hp_cr_at_limit_waits parser\<close>) auto
      with False len assms(3) have lens: \<open>length buffer = length line + 1\<close> \<open>netty_hp_size parser + length line = netty_hp_max_length parser\<close> by auto
      have \<open>buffer = take (length line + 1) (buffer @ future)\<close> using lens(1) by simp
      also have \<open>\<dots> = line @ [13]\<close> using assms(1) by simp
      finally have buf: \<open>buffer = line @ [13]\<close> .
      have \<open>length line = netty_hp_max_length parser - netty_hp_size parser\<close> using lens(2) by arith
      then show ?thesis using flag lens(1) buf by simp
    qed
    from es_header_parser_parse_waits[OF no_lf cond, of new_exception strict] no_lf
    show ?thesis by blast
  next
    assume \<open>\<exists>prefix_rest. buffer = line @ 13 # 10 # prefix_rest \<and> prefix_rest @ future = rest\<close>
    then obtain buffer_rest where buffer: \<open>buffer = line @ 13 # 10 # buffer_rest\<close> and rest: \<open>buffer_rest @ future = rest\<close> by blast
    have fits: \<open>length line \<le> netty_hp_max_length parser - netty_hp_size parser\<close> using assms(3) by simp
    from es_header_parser_parse_crlf_line_exact[OF assms(2) fits, of new_exception buffer_rest strict]
      es_header_parser_parse_crlf_line[OF assms(2), of new_exception parser buffer_rest strict]
    show ?thesis unfolding buffer using rest by (intro disjI2 exI[of _ buffer_rest]) auto
  qed
qed

lemma es_header_parser_parse_empty_line:
  \<open>netty_header_parser_parse new_exception parser (13 # 10 # rest) strict =
    \<lparr> netty_pr_outcome = Netty_parse_line [], netty_pr_remaining = rest, netty_pr_parser = parser \<rparr>\<close>
  using es_buffer_index_of_line_feed[of \<open>[]\<close> rest \<open>min (netty_hp_max_length parser - netty_hp_size parser + 2) (length (13 # 10 # rest))\<close>]
  by (cases \<open>netty_hp_max_length parser - netty_hp_size parser\<close>) (simp_all add: netty_header_parser_parse_def Let_def)

section \<open>5. The chunk-size line\<close>

text \<open>
  [HttpObjectDecoder.java:487-506] as transcribed in @{const netty_decode_read_chunk_size}: the line parser reads the line without skipping, so it is the header parser started again from size 0.
\<close>

lemma es_line_parser_without_skipping:
  \<open>netty_lpr_parse (netty_line_parser_parse lp False buffer ex) = netty_header_parser_parse netty_line_parser_new_exception (netty_header_parser_reset lp) buffer ex\<close>
  by (cases buffer) (simp_all add: netty_line_parser_parse_def Let_def netty_header_parser_parse_def netty_buffer_index_of_def netty_first_index_def)

text \<open>
  The chunk-size line, on a buffer that is a prefix of line, CRLF and the rest, when the decoder accepts the line (extension check and size). Either the line has not arrived (the decoder waits with
  the buffer unchanged) or it is consumed and the decoder moves to the data of the chunk (size not 0, falls through) or to the footer (size 0, ends the call).
\<close>

lemma es_size_line_stage:
  assumes \<open>netty_ds_state st = Netty_read_chunk_size\<close> \<open>netty_ds_buffer st @ future = line @ 13 # 10 # rest\<close> \<open>10 \<notin> set line\<close>
    \<open>length line + (if netty_hp_cr_at_limit_waits (netty_ds_line_parser st) then 0 else 1) \<le> netty_hp_max_length (netty_ds_line_parser st)\<close>
    \<open>netty_check_chunk_extensions_in variant line = Netty_returns ()\<close> \<open>netty_get_chunk_size line = Netty_returns n\<close>
  shows \<open>(netty_decode_read_chunk_size variant config st = Netty_decode_done (st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>) [] \<and>
      10 \<notin> set (netty_ds_buffer st)) \<or>
    (\<exists>buffer_rest line_parser. netty_ds_buffer st = line @ 13 # 10 # buffer_rest \<and> buffer_rest @ future = rest \<and>
      netty_hp_max_length line_parser = netty_hp_max_length (netty_ds_line_parser st) \<and>
      netty_hp_cr_at_limit_waits line_parser = netty_hp_cr_at_limit_waits (netty_ds_line_parser st) \<and>
      (let st2 = st\<lparr> netty_ds_buffer := buffer_rest, netty_ds_line_parser := line_parser, netty_ds_chunk_size := n \<rparr>
       in netty_decode_read_chunk_size variant config st =
          (if n = 0 then Netty_decode_done (st2\<lparr> netty_ds_state := Netty_read_chunk_footer \<rparr>) []
           else Netty_decode_falls_through (st2\<lparr> netty_ds_state := Netty_read_chunked_content \<rparr>) [])))\<close>
proof -
  let ?reset = \<open>netty_header_parser_reset (netty_ds_line_parser st)\<close>
  have size0: \<open>netty_hp_size ?reset = 0\<close> \<open>netty_hp_max_length ?reset = netty_hp_max_length (netty_ds_line_parser st)\<close>
    \<open>netty_hp_cr_at_limit_waits ?reset = netty_hp_cr_at_limit_waits (netty_ds_line_parser st)\<close> by (simp_all add: netty_header_parser_reset_def)
  have fit: \<open>netty_hp_size ?reset + length line + (if netty_hp_cr_at_limit_waits ?reset then 0 else 1) \<le> netty_hp_max_length ?reset\<close> using assms(4) size0 by simp
  note prefix = es_header_parser_parse_on_prefix[OF assms(2,3) fit, of netty_line_parser_new_exception \<open>Some Invalid_chunk_extension_exception\<close>]
  note keeps = es_header_parser_parse_keeps_limits[of netty_line_parser_new_exception ?reset \<open>netty_ds_buffer st\<close> \<open>Some Invalid_chunk_extension_exception\<close>]
  from prefix show ?thesis
  proof
    assume \<open>netty_pr_outcome (netty_header_parser_parse netty_line_parser_new_exception ?reset (netty_ds_buffer st) (Some Invalid_chunk_extension_exception)) = Netty_parse_incomplete \<and>
      netty_pr_remaining (netty_header_parser_parse netty_line_parser_new_exception ?reset (netty_ds_buffer st) (Some Invalid_chunk_extension_exception)) = netty_ds_buffer st \<and>
      netty_pr_parser (netty_header_parser_parse netty_line_parser_new_exception ?reset (netty_ds_buffer st) (Some Invalid_chunk_extension_exception)) = ?reset \<and> 10 \<notin> set (netty_ds_buffer st)\<close>
    then show ?thesis by (intro disjI1) (simp add: netty_decode_read_chunk_size_def Let_def es_line_parser_without_skipping)
  next
    assume \<open>\<exists>buffer_rest. netty_ds_buffer st = line @ 13 # 10 # buffer_rest \<and> buffer_rest @ future = rest \<and>
      netty_pr_outcome (netty_header_parser_parse netty_line_parser_new_exception ?reset (netty_ds_buffer st) (Some Invalid_chunk_extension_exception)) = Netty_parse_line line \<and>
      netty_pr_remaining (netty_header_parser_parse netty_line_parser_new_exception ?reset (netty_ds_buffer st) (Some Invalid_chunk_extension_exception)) = buffer_rest\<close>
    then obtain buffer_rest where br: \<open>netty_ds_buffer st = line @ 13 # 10 # buffer_rest\<close> \<open>buffer_rest @ future = rest\<close>
      and out: \<open>netty_pr_outcome (netty_header_parser_parse netty_line_parser_new_exception ?reset (netty_ds_buffer st) (Some Invalid_chunk_extension_exception)) = Netty_parse_line line\<close>
      and rem: \<open>netty_pr_remaining (netty_header_parser_parse netty_line_parser_new_exception ?reset (netty_ds_buffer st) (Some Invalid_chunk_extension_exception)) = buffer_rest\<close> by blast
    show ?thesis
      using br keeps size0 out rem assms(5,6)
      by (intro disjI2 exI[of _ buffer_rest] exI[of _ \<open>netty_pr_parser (netty_header_parser_parse netty_line_parser_new_exception ?reset (netty_ds_buffer st) (Some Invalid_chunk_extension_exception))\<close>])
         (simp add: netty_decode_read_chunk_size_def Let_def es_line_parser_without_skipping)
  qed
qed

lemma es_progress_trans:
  assumes \<open>es_progress variant rest p buffer_length st1 out1 p1\<close> \<open>es_progress variant rest p1 (length (netty_ds_buffer st1)) st2 out2 p2\<close>
  shows \<open>es_progress variant rest p buffer_length st2 (out1 @ out2) p2\<close>
  using assms by (auto simp: es_progress_def es_plain_objects_def es_objects_size_def)

lemma es_size_stage:
  assumes \<open>es_inv variant st p rest\<close> \<open>es_pos_phase p = Es_at_size\<close>
  shows \<open>(\<exists>st1 p1. netty_decode_read_chunk_size variant config st = Netty_decode_done st1 [] \<and> es_progress variant rest p (length (netty_ds_buffer st)) st1 [] p1) \<or>
    (\<exists>st1 p1. netty_decode_read_chunk_size variant config st = Netty_decode_falls_through st1 [] \<and> es_progress variant rest p (length (netty_ds_buffer st)) st1 [] p1 \<and>
      es_pos_phase p1 = Es_in_data)\<close>
proof -
  define lp where \<open>lp = netty_ds_line_parser st\<close>
  have state: \<open>netty_ds_state st = Netty_read_chunk_size\<close> using assms by (simp add: es_inv_def es_pos_state_def)
  have wire: \<open>netty_ds_buffer st @ rest = es_wire (es_pos_chunks p) (es_pos_last p)\<close> using assms by (simp add: es_inv_def es_pos_wire_def)
  have trailer: \<open>netty_ds_trailer st = None\<close> and footer: \<open>es_footer_parser_ok (netty_ds_header_parser st)\<close>
    and lines: \<open>(\<forall>c \<in> set (es_pos_chunks p). es_chunk_ok variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) c) \<and>
      es_last_line_ok variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) (es_pos_last p)\<close>
    using assms by (simp_all add: es_inv_def es_pos_lines_ok_def lp_def)
  show ?thesis
  proof (cases \<open>es_pos_chunks p\<close>)
    case Nil
    define la where \<open>la = es_pos_last p\<close>
    from lines Nil have ok: \<open>es_last_line_ok variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) la\<close> by (simp add: la_def)
    then have nolf: \<open>10 \<notin> set la\<close> and fits: \<open>es_line_fits (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) la\<close>
      and ext: \<open>netty_check_chunk_extensions_in variant la = Netty_returns ()\<close> and size0: \<open>netty_get_chunk_size la = Netty_returns 0\<close>
      by (simp_all add: es_last_line_ok_def)
    have wire': \<open>netty_ds_buffer st @ rest = la @ 13 # 10 # es_crlf\<close> using wire Nil by (simp add: es_wire_def es_crlf_def la_def)
    note stage = es_size_line_stage[OF state wire' nolf _ ext size0, of config]
    have fit: \<open>length la + (if netty_hp_cr_at_limit_waits (netty_ds_line_parser st) then 0 else 1) \<le> netty_hp_max_length (netty_ds_line_parser st)\<close>
      using fits by (simp add: es_line_fits_def lp_def)
    from stage[OF fit] show ?thesis
    proof
      assume inc: \<open>netty_decode_read_chunk_size variant config st = Netty_decode_done (st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>) [] \<and>
        10 \<notin> set (netty_ds_buffer st)\<close>
      have rest_ne: \<open>rest \<noteq> []\<close>
      proof
        assume \<open>rest = []\<close>
        with wire' inc show False by (simp add: es_crlf_def)
      qed
      have inv1: \<open>es_inv variant (st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>) p rest\<close>
        using assms(1,2) by (simp add: es_inv_def es_pos_state_def es_pos_wire_def es_pos_lines_ok_def netty_header_parser_reset_def)
      show ?thesis
        using inc inv1 rest_ne
        by (intro disjI1 exI[of _ \<open>st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>\<close>] exI[of _ p])
           (simp add: es_progress_def es_plain_objects_def es_objects_size_def)
    next
      assume \<open>\<exists>buffer_rest line_parser. netty_ds_buffer st = la @ 13 # 10 # buffer_rest \<and> buffer_rest @ rest = es_crlf \<and>
        netty_hp_max_length line_parser = netty_hp_max_length (netty_ds_line_parser st) \<and>
        netty_hp_cr_at_limit_waits line_parser = netty_hp_cr_at_limit_waits (netty_ds_line_parser st) \<and>
        (let st2 = st\<lparr> netty_ds_buffer := buffer_rest, netty_ds_line_parser := line_parser, netty_ds_chunk_size := 0 \<rparr>
         in netty_decode_read_chunk_size variant config st =
            (if (0::int) = 0 then Netty_decode_done (st2\<lparr> netty_ds_state := Netty_read_chunk_footer \<rparr>) [] else Netty_decode_falls_through (st2\<lparr> netty_ds_state := Netty_read_chunked_content \<rparr>) []))\<close>
      then obtain br lp' where br: \<open>netty_ds_buffer st = la @ 13 # 10 # br\<close> \<open>br @ rest = es_crlf\<close>
        and step: \<open>netty_decode_read_chunk_size variant config st =
          Netty_decode_done (st\<lparr> netty_ds_buffer := br, netty_ds_line_parser := lp', netty_ds_chunk_size := 0, netty_ds_state := Netty_read_chunk_footer \<rparr>) []\<close> by (auto simp: Let_def)
      let ?p1 = \<open>p\<lparr> es_pos_phase := Es_at_footer \<rparr>\<close>
      let ?st1 = \<open>st\<lparr> netty_ds_buffer := br, netty_ds_line_parser := lp', netty_ds_chunk_size := 0, netty_ds_state := Netty_read_chunk_footer \<rparr>\<close>
      have inv1: \<open>es_inv variant ?st1 ?p1 rest\<close> using br(2) trailer footer by (simp add: es_inv_def es_pos_state_def es_pos_wire_def es_pos_lines_ok_def)
      have pay: \<open>es_pos_payload p = 0\<close> \<open>es_pos_payload ?p1 = 0\<close> using Nil by (simp_all add: es_pos_payload_def es_payload_def assms(2))
      have shrink: \<open>length br < length (netty_ds_buffer st)\<close> using br(1) by simp
      show ?thesis
        using step inv1 pay shrink
        by (intro disjI1 exI[of _ ?st1] exI[of _ ?p1]) (simp add: es_progress_def es_plain_objects_def es_objects_size_def)
    qed
  next
    case (Cons c cs')
    define d where \<open>d = snd c\<close>
    define la where \<open>la = es_pos_last p\<close>
    from lines Cons have ok: \<open>es_chunk_ok variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) c\<close>
      and others: \<open>\<forall>c' \<in> set cs'. es_chunk_ok variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) c'\<close>
      and last_ok: \<open>es_last_line_ok variant (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) la\<close> by (simp_all add: la_def)
    from ok have nolf: \<open>10 \<notin> set (fst c)\<close> and fits: \<open>es_line_fits (netty_hp_max_length lp) (netty_hp_cr_at_limit_waits lp) (fst c)\<close>
      and ext: \<open>netty_check_chunk_extensions_in variant (fst c) = Netty_returns ()\<close> and size: \<open>netty_get_chunk_size (fst c) = Netty_returns (int (length d))\<close>
      and d_ne: \<open>d \<noteq> []\<close> by (simp_all add: es_chunk_ok_def d_def)
    have wire': \<open>netty_ds_buffer st @ rest = fst c @ 13 # 10 # (d @ es_crlf @ es_wire cs' la)\<close>
      using wire Cons by (simp add: es_wire_def es_chunk_bytes_def es_crlf_def d_def la_def)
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
      have inv1: \<open>es_inv variant (st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>) p rest\<close>
        using assms(1,2) by (simp add: es_inv_def es_pos_state_def es_pos_wire_def es_pos_lines_ok_def netty_header_parser_reset_def)
      show ?thesis
        using inc inv1 rest_ne
        by (intro disjI1 exI[of _ \<open>st\<lparr> netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st) \<rparr>\<close>] exI[of _ p])
           (simp add: es_progress_def es_plain_objects_def es_objects_size_def)
    next
      assume \<open>\<exists>buffer_rest line_parser. netty_ds_buffer st = fst c @ 13 # 10 # buffer_rest \<and> buffer_rest @ rest = d @ es_crlf @ es_wire cs' la \<and>
        netty_hp_max_length line_parser = netty_hp_max_length (netty_ds_line_parser st) \<and>
        netty_hp_cr_at_limit_waits line_parser = netty_hp_cr_at_limit_waits (netty_ds_line_parser st) \<and>
        (let st2 = st\<lparr> netty_ds_buffer := buffer_rest, netty_ds_line_parser := line_parser, netty_ds_chunk_size := int (length d) \<rparr>
         in netty_decode_read_chunk_size variant config st =
            (if int (length d) = 0 then Netty_decode_done (st2\<lparr> netty_ds_state := Netty_read_chunk_footer \<rparr>) []
             else Netty_decode_falls_through (st2\<lparr> netty_ds_state := Netty_read_chunked_content \<rparr>) []))\<close>
      then obtain br lp' where br: \<open>netty_ds_buffer st = fst c @ 13 # 10 # br\<close> \<open>br @ rest = d @ es_crlf @ es_wire cs' la\<close>
        and lim: \<open>netty_hp_max_length lp' = netty_hp_max_length lp\<close> \<open>netty_hp_cr_at_limit_waits lp' = netty_hp_cr_at_limit_waits lp\<close>
        and step: \<open>netty_decode_read_chunk_size variant config st =
          Netty_decode_falls_through (st\<lparr> netty_ds_buffer := br, netty_ds_line_parser := lp', netty_ds_chunk_size := int (length d), netty_ds_state := Netty_read_chunked_content \<rparr>) []\<close>
        using d_ne by (auto simp: Let_def lp_def)
      let ?p1 = \<open>p\<lparr> es_pos_phase := Es_in_data, es_pos_data := d, es_pos_chunks := cs' \<rparr>\<close>
      let ?st1 = \<open>st\<lparr> netty_ds_buffer := br, netty_ds_line_parser := lp', netty_ds_chunk_size := int (length d), netty_ds_state := Netty_read_chunked_content \<rparr>\<close>
      have inv1: \<open>es_inv variant ?st1 ?p1 rest\<close>
        using br(2) trailer footer others last_ok d_ne lim
        by (simp add: es_inv_def es_pos_state_def es_pos_wire_def es_pos_lines_ok_def la_def)
      have pay: \<open>es_pos_payload ?p1 = es_pos_payload p\<close> using Cons d_ne by (simp add: es_pos_payload_def es_payload_def assms(2) d_def)
      have shrink: \<open>length br < length (netty_ds_buffer st)\<close> using br(1) by simp
      show ?thesis
        using step inv1 pay shrink
        by (intro disjI2 exI[of _ ?st1] exI[of _ ?p1]) (simp add: es_progress_def es_plain_objects_def es_objects_size_def)
    qed
  qed
qed

section \<open>6. The footer\<close>

text \<open>
  [HttpObjectDecoder.java:541-552] as transcribed in @{const netty_decode_read_chunk_footer}: the empty line that ends the last chunk is read by the header parser. Until both bytes have arrived the
  decoder waits (the CR must not make the parser throw: @{const es_footer_parser_ok}); with both it emits the last content and resets.
\<close>

lemma es_footer_stage:
  assumes \<open>es_inv variant st p rest\<close> \<open>es_pos_phase p = Es_at_footer\<close>
  shows \<open>rest \<noteq> [] \<Longrightarrow> \<exists>st1 p1. netty_decode_read_chunk_footer variant config st = (st1, []) \<and> es_progress variant rest p (length (netty_ds_buffer st)) st1 [] p1\<close>
    \<open>rest = [] \<Longrightarrow> netty_decode_read_chunk_footer variant config st =
      (netty_reset_now (st\<lparr> netty_ds_buffer := [] \<rparr>), [Netty_last_http_content_object [] [] Netty_decoder_success])\<close>
proof -
  have wire: \<open>netty_ds_buffer st @ rest = [13, 10]\<close> using assms by (simp add: es_inv_def es_pos_wire_def es_crlf_def)
  have trailer: \<open>netty_ds_trailer st = None\<close> and footer: \<open>es_footer_parser_ok (netty_ds_header_parser st)\<close> using assms(1) by (simp_all add: es_inv_def)
  show \<open>rest \<noteq> [] \<Longrightarrow> \<exists>st1 p1. netty_decode_read_chunk_footer variant config st = (st1, []) \<and> es_progress variant rest p (length (netty_ds_buffer st)) st1 [] p1\<close>
  proof -
    assume ne: \<open>rest \<noteq> []\<close>
    have short: \<open>10 \<notin> set (netty_ds_buffer st)\<close>
    proof -
      have \<open>length (netty_ds_buffer st) + length rest = 2\<close> using arg_cong[where f = length, OF wire] by simp
      with ne have \<open>length (netty_ds_buffer st) \<le> 1\<close> by (cases rest) simp_all
      then have \<open>netty_ds_buffer st = [] \<or> (\<exists>x. netty_ds_buffer st = [x])\<close> by (cases \<open>netty_ds_buffer st\<close>) auto
      then show ?thesis using wire by auto
    qed
    have fit: \<open>netty_hp_size (netty_ds_header_parser st) + length ([] :: int list) + (if netty_hp_cr_at_limit_waits (netty_ds_header_parser st) then 0 else 1) \<le> netty_hp_max_length (netty_ds_header_parser st)\<close>
      using footer by (simp add: es_footer_parser_ok_def)
    have \<open>netty_header_parser_step config st = (st, Netty_parse_incomplete)\<close>
      by (rule es_header_parser_step_waits_on_prefix[OF _ short fit, where future = rest and rest = \<open>[]\<close> and config = config]) (use wire in simp)
    then show \<open>\<exists>st1 p1. netty_decode_read_chunk_footer variant config st = (st1, []) \<and> es_progress variant rest p (length (netty_ds_buffer st)) st1 [] p1\<close>
      using assms(1) ne
      by (intro exI[of _ st] exI[of _ p]) (simp add: netty_decode_read_chunk_footer_def netty_read_trailing_headers_def es_progress_def es_plain_objects_def es_objects_size_def)
  qed
  show \<open>rest = [] \<Longrightarrow> netty_decode_read_chunk_footer variant config st = (netty_reset_now (st\<lparr> netty_ds_buffer := [] \<rparr>), [Netty_last_http_content_object [] [] Netty_decoder_success])\<close>
  proof -
    assume \<open>rest = []\<close>
    with wire have buf: \<open>netty_ds_buffer st = 13 # 10 # []\<close> by simp
    show ?thesis
      using trailer
      by (simp add: netty_decode_read_chunk_footer_def netty_read_trailing_headers_def netty_header_parser_step_def buf es_header_parser_parse_empty_line)
  qed
qed

section \<open>7. One call of decode\<close>

text \<open>
  [HttpObjectDecoder.java:370-557] as transcribed in @{const netty_decode}. The cases of the chunked states compose by fall-through: a size line is followed by the data of the chunk, and the data by the
  delimiter. Every call, except the call that reads the end of the last chunk from a complete wire, moves the decoder to the next position and emits plain contents.
\<close>

lemma es_content_then_delimiter:
  assumes \<open>es_inv variant st p rest\<close> \<open>es_pos_phase p = Es_in_data\<close> \<open>0 < netty_config_max_chunk_size config\<close> \<open>netty_config_allow_partial_chunks config\<close>
  shows \<open>\<exists>st2 out p2. netty_decode_then (netty_decode_read_chunked_content config st) netty_decode_read_chunk_delimiter = (st2, out) \<and>
    es_progress variant rest p (length (netty_ds_buffer st)) st2 out p2\<close>
  using es_content_stage[OF assms]
proof
  assume \<open>\<exists>st1 out p1. netty_decode_read_chunked_content config st = Netty_decode_done st1 out \<and> es_progress variant rest p (length (netty_ds_buffer st)) st1 out p1\<close>
  then show ?thesis by (auto simp: netty_decode_then_def)
next
  assume \<open>\<exists>st1 out p1. netty_decode_read_chunked_content config st = Netty_decode_falls_through st1 out \<and>
    es_progress variant rest p (length (netty_ds_buffer st)) st1 out p1 \<and> es_pos_phase p1 = Es_at_delimiter\<close>
  then obtain st1 out p1 where step: \<open>netty_decode_read_chunked_content config st = Netty_decode_falls_through st1 out\<close>
    and prog: \<open>es_progress variant rest p (length (netty_ds_buffer st)) st1 out p1\<close> and phase: \<open>es_pos_phase p1 = Es_at_delimiter\<close> by blast
  from prog have inv: \<open>es_inv variant st1 p1 rest\<close> by (simp add: es_progress_def)
  from es_delimiter_stage[OF inv phase] obtain st2 p2 where step2: \<open>netty_decode_read_chunk_delimiter st1 = (st2, [])\<close>
    and prog2: \<open>es_progress variant rest p1 (length (netty_ds_buffer st1)) st2 [] p2\<close> by blast
  from es_progress_trans[OF prog prog2] step step2
  show ?thesis by (auto simp: netty_decode_then_def)
qed

lemma es_decode_progress:
  assumes \<open>es_inv variant st p rest\<close> \<open>es_pos_phase p = Es_at_footer \<longrightarrow> rest \<noteq> []\<close> \<open>0 < netty_config_max_chunk_size config\<close> \<open>netty_config_allow_partial_chunks config\<close>
  shows \<open>\<exists>st1 out p1. netty_decode variant config st = (st1, out) \<and> es_progress variant rest p (length (netty_ds_buffer st)) st1 out p1\<close>
proof (cases \<open>es_pos_phase p\<close>)
  case Es_at_size
  have state: \<open>netty_ds_state st = Netty_read_chunk_size\<close> using assms(1) Es_at_size by (simp add: es_inv_def es_pos_state_def)
  from es_size_stage[OF assms(1) Es_at_size, of config]
  show ?thesis
  proof
    assume \<open>\<exists>st1 p1. netty_decode_read_chunk_size variant config st = Netty_decode_done st1 [] \<and> es_progress variant rest p (length (netty_ds_buffer st)) st1 [] p1\<close>
    then show ?thesis using state by (auto simp: netty_decode_def netty_decode_then_def)
  next
    assume \<open>\<exists>st1 p1. netty_decode_read_chunk_size variant config st = Netty_decode_falls_through st1 [] \<and> es_progress variant rest p (length (netty_ds_buffer st)) st1 [] p1 \<and>
      es_pos_phase p1 = Es_in_data\<close>
    then obtain st1 p1 where step: \<open>netty_decode_read_chunk_size variant config st = Netty_decode_falls_through st1 []\<close>
      and prog: \<open>es_progress variant rest p (length (netty_ds_buffer st)) st1 [] p1\<close> and phase: \<open>es_pos_phase p1 = Es_in_data\<close> by blast
    from prog have inv1: \<open>es_inv variant st1 p1 rest\<close> by (simp add: es_progress_def)
    from es_content_then_delimiter[OF inv1 phase assms(3,4)]
    obtain st2 out p2 where step2: \<open>netty_decode_then (netty_decode_read_chunked_content config st1) netty_decode_read_chunk_delimiter = (st2, out)\<close>
      and prog2: \<open>es_progress variant rest p1 (length (netty_ds_buffer st1)) st2 out p2\<close> by blast
    from es_progress_trans[OF prog prog2] step step2 state
    show ?thesis by (auto simp: netty_decode_def netty_decode_then_def)
  qed
next
  case Es_in_data
  have state: \<open>netty_ds_state st = Netty_read_chunked_content\<close> using assms(1) Es_in_data by (simp add: es_inv_def es_pos_state_def)
  from es_content_then_delimiter[OF assms(1) Es_in_data assms(3,4)] state
  show ?thesis by (auto simp: netty_decode_def)
next
  case Es_at_delimiter
  have state: \<open>netty_ds_state st = Netty_read_chunk_delimiter\<close> using assms(1) Es_at_delimiter by (simp add: es_inv_def es_pos_state_def)
  from es_delimiter_stage[OF assms(1) Es_at_delimiter] state
  show ?thesis by (auto simp: netty_decode_def)
next
  case Es_at_footer
  have state: \<open>netty_ds_state st = Netty_read_chunk_footer\<close> using assms(1) Es_at_footer by (simp add: es_inv_def es_pos_state_def)
  from assms(2) Es_at_footer have \<open>rest \<noteq> []\<close> by simp
  from es_footer_stage(1)[OF assms(1) Es_at_footer this, of config] state
  show ?thesis by (auto simp: netty_decode_def)
qed

section \<open>8. The decode loop\<close>

text \<open>
  [ByteToMessageDecoder.java:430-470] as transcribed in @{const netty_call_decode_loop}: @{const netty_decode} is called until the buffer is empty or a call consumes nothing. The fuel is the
  Java loop's termination: every call that continues has consumed bytes, so fuel above the buffer length suffices.

  Two cases. If bytes of the body are still to come (@{text \<open>rest \<noteq> []\<close>}), the decoder ends at a position with only plain contents emitted. If the buffer holds the rest of the body, the
  last content is emitted, the decoder is reset and the buffer is empty.
\<close>

lemma es_objects_size_append: \<open>es_objects_size (a @ b) = es_objects_size a + es_objects_size b\<close>
  by (simp add: es_objects_size_def)

lemma es_plain_objects_append: \<open>es_plain_objects (a @ b) = (es_plain_objects a \<and> es_plain_objects b)\<close>
  by (auto simp: es_plain_objects_def)

lemma es_chunk_loop:
  assumes \<open>es_inv variant st p rest\<close> \<open>0 < netty_config_max_chunk_size config\<close> \<open>netty_config_allow_partial_chunks config\<close> \<open>length (netty_ds_buffer st) < fuel\<close>
  shows \<open>\<exists>st1 outs. netty_call_decode_loop variant config fuel st = (st1, outs) \<and>
    (rest \<noteq> [] \<longrightarrow> (\<exists>p1. es_inv variant st1 p1 rest \<and> es_plain_objects outs \<and> es_objects_size outs + es_pos_payload p1 = es_pos_payload p)) \<and>
    (rest = [] \<longrightarrow> netty_ds_state st1 = Netty_skip_initial_line_chars \<and> netty_ds_buffer st1 = [] \<and> es_fixed_finished_outputs outs \<and> es_objects_size outs = es_pos_payload p)\<close>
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
      with Suc.prems(1) have \<open>es_inv variant st p []\<close> by simp
      from es_inv_buffer_empty_future[OF this] True
      show False by blast
    qed
    then show ?thesis using True Suc.prems(1) by (auto simp: es_plain_objects_def es_objects_size_def)
  next
    case nonempty: False
    show ?thesis
    proof (cases \<open>es_pos_phase p = Es_at_footer \<and> rest = []\<close>)
      case True
      then have phase: \<open>es_pos_phase p = Es_at_footer\<close> and rest: \<open>rest = []\<close> by simp_all
      have state: \<open>netty_ds_state st = Netty_read_chunk_footer\<close> using Suc.prems(1) phase by (simp add: es_inv_def es_pos_state_def)
      have buf: \<open>netty_ds_buffer st = [13, 10]\<close> using Suc.prems(1) phase rest by (simp add: es_inv_def es_pos_wire_def es_crlf_def)
      note footer = es_footer_stage(2)[OF Suc.prems(1) phase rest, of config]
      have step: \<open>netty_decode variant config st = (netty_reset_now (st\<lparr> netty_ds_buffer := [] \<rparr>), [Netty_last_http_content_object [] [] Netty_decoder_success])\<close>
        using footer state by (simp add: netty_decode_def)
      have empty: \<open>netty_ds_buffer (netty_reset_now (st\<lparr> netty_ds_buffer := [] \<rparr>)) = []\<close> by (simp add: es_reset_now_fields)
      show ?thesis
        using nonempty step buf rest phase es_loop_empty_buffer[OF empty, of variant config fuel]
        by (simp add: es_reset_now_fields es_fixed_finished_outputs_def es_objects_size_def es_content_readable_bytes_def es_pos_payload_def)
    next
      case not_final: False
      then have ready: \<open>es_pos_phase p = Es_at_footer \<longrightarrow> rest \<noteq> []\<close> by simp
      from es_decode_progress[OF Suc.prems(1) ready Suc.prems(2,3)]
      obtain st1 out p1 where step: \<open>netty_decode variant config st = (st1, out)\<close>
        and prog: \<open>es_progress variant rest p (length (netty_ds_buffer st)) st1 out p1\<close> by blast
      from prog have inv1: \<open>es_inv variant st1 p1 rest\<close> and plain: \<open>es_plain_objects out\<close> and size: \<open>es_objects_size out + es_pos_payload p1 = es_pos_payload p\<close>
        and le: \<open>length (netty_ds_buffer st1) \<le> length (netty_ds_buffer st)\<close> and strict: \<open>rest = [] \<longrightarrow> length (netty_ds_buffer st1) < length (netty_ds_buffer st)\<close>
        by (simp_all add: es_progress_def)
      show ?thesis
      proof (cases \<open>length (netty_ds_buffer st1) = length (netty_ds_buffer st)\<close>)
        case same: True
        with strict have rest: \<open>rest \<noteq> []\<close> by auto
        have loop_eq: \<open>netty_call_decode_loop variant config (Suc fuel) st = (st1, out)\<close> using nonempty step same by simp
        show ?thesis using loop_eq rest inv1 plain size by blast
      next
        case differs: False
        with le have shrink: \<open>length (netty_ds_buffer st1) < length (netty_ds_buffer st)\<close> by simp
        have fuel1: \<open>length (netty_ds_buffer st1) < fuel\<close> using shrink Suc.prems(4) by simp
        from Suc.IH[OF inv1 Suc.prems(2,3) fuel1] obtain st2 out2 where loop: \<open>netty_call_decode_loop variant config fuel st1 = (st2, out2)\<close>
          and A: \<open>rest \<noteq> [] \<longrightarrow> (\<exists>p2. es_inv variant st2 p2 rest \<and> es_plain_objects out2 \<and> es_objects_size out2 + es_pos_payload p2 = es_pos_payload p1)\<close>
          and B: \<open>rest = [] \<longrightarrow> netty_ds_state st2 = Netty_skip_initial_line_chars \<and> netty_ds_buffer st2 = [] \<and> es_fixed_finished_outputs out2 \<and> es_objects_size out2 = es_pos_payload p1\<close>
          by blast
        have loop_eq: \<open>netty_call_decode_loop variant config (Suc fuel) st = (st2, out @ out2)\<close> using nonempty step differs loop by simp
        show ?thesis
        proof (cases \<open>rest = []\<close>)
          case True
          with B have B': \<open>netty_ds_state st2 = Netty_skip_initial_line_chars\<close> \<open>netty_ds_buffer st2 = []\<close> \<open>es_fixed_finished_outputs out2\<close> \<open>es_objects_size out2 = es_pos_payload p1\<close> by simp_all
          have \<open>es_fixed_finished_outputs (out @ out2)\<close> using es_fixed_finished_outputs_append[OF _ B'(3)] plain by (simp add: es_plain_objects_def)
          then show ?thesis using loop_eq True B' size by (simp add: es_objects_size_append)
        next
          case ne: False
          with A obtain p2 where p2: \<open>es_inv variant st2 p2 rest\<close> \<open>es_plain_objects out2\<close> \<open>es_objects_size out2 + es_pos_payload p2 = es_pos_payload p1\<close> by blast
          show ?thesis using loop_eq ne p2 plain size by (auto simp: es_plain_objects_append es_objects_size_append intro!: exI[of _ p2])
        qed
      qed
    qed
  qed
qed

section \<open>9. One read and every segmentation\<close>

text \<open>
  [ByteToMessageDecoder.java:286-296] as transcribed in @{const netty_channel_read}: the bytes of the read are appended to the buffer, and @{const netty_call_decode} runs the loop with the length of
  the buffer as the fuel. The bytes of the read are no longer to come: the invariant is restated with them in the buffer.
\<close>

lemma es_pos_state_buffer_update: \<open>es_pos_state (st\<lparr> netty_ds_buffer := b \<rparr>) p = es_pos_state st p\<close>
  by (cases \<open>es_pos_phase p\<close>) (simp_all add: es_pos_state_def)

lemma es_inv_after_read:
  assumes \<open>es_inv variant st p (read_bytes @ rest)\<close>
  shows \<open>es_inv variant (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ read_bytes \<rparr>) p rest\<close>
  using assms by (simp add: es_inv_def es_pos_state_buffer_update)

lemma es_chunk_channel_read:
  assumes \<open>es_inv variant st p (netty_bytes_of_string read_bytes @ rest)\<close> \<open>0 < netty_config_max_chunk_size config\<close> \<open>netty_config_allow_partial_chunks config\<close>
  shows \<open>\<exists>st1 outs. netty_channel_read variant config st read_bytes = (st1, outs) \<and>
    (rest \<noteq> [] \<longrightarrow> (\<exists>p1. es_inv variant st1 p1 rest \<and> es_plain_objects outs \<and> es_objects_size outs + es_pos_payload p1 = es_pos_payload p)) \<and>
    (rest = [] \<longrightarrow> netty_ds_state st1 = Netty_skip_initial_line_chars \<and> netty_ds_buffer st1 = [] \<and> es_fixed_finished_outputs outs \<and> es_objects_size outs = es_pos_payload p)\<close>
proof -
  note inv = es_inv_after_read[OF assms(1)]
  have fuel: \<open>length (netty_ds_buffer (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string read_bytes \<rparr>)) < Suc (length (netty_ds_buffer st @ netty_bytes_of_string read_bytes))\<close>
    by simp
  from es_chunk_loop[OF inv assms(2,3) fuel]
  show ?thesis unfolding netty_channel_read_def netty_call_decode_def by simp
qed

text \<open>
  Every segmentation: the reads are non-empty, and @{text future} is what the client has not sent yet. With @{text \<open>future \<noteq> []\<close>} (a prefix of the body) the decoder ends at a position, with
  plain contents emitted and no response from the decoder; with @{text \<open>future = []\<close>} (the whole body) the last content has been emitted and the decoder is reset.
\<close>

definition es_segments_bytes :: \<open>string list \<Rightarrow> int list\<close> where
  \<open>es_segments_bytes reads = concat (map netty_bytes_of_string reads)\<close>

lemma es_chunk_read_all:
  assumes \<open>es_inv variant st p (es_segments_bytes reads @ future)\<close> \<open>\<forall>read_bytes \<in> set reads. read_bytes \<noteq> []\<close> \<open>0 < netty_config_max_chunk_size config\<close>
    \<open>netty_config_allow_partial_chunks config\<close> \<open>reads \<noteq> [] \<or> future \<noteq> []\<close>
  shows \<open>\<exists>st1 outs. netty_channel_read_all variant config reads st = (st1, outs) \<and>
    (future \<noteq> [] \<longrightarrow> (\<exists>p1. es_inv variant st1 p1 future \<and> es_plain_objects outs \<and> es_objects_size outs + es_pos_payload p1 = es_pos_payload p)) \<and>
    (future = [] \<longrightarrow> netty_ds_state st1 = Netty_skip_initial_line_chars \<and> netty_ds_buffer st1 = [] \<and> es_fixed_finished_outputs outs \<and> es_objects_size outs = es_pos_payload p)\<close>
  using assms
proof (induction reads arbitrary: st p)
  case Nil
  then show ?case by (auto simp: es_segments_bytes_def es_plain_objects_def es_objects_size_def)
next
  case (Cons read_bytes reads)
  have nonempty: \<open>read_bytes \<noteq> []\<close> using Cons.prems(2) by simp
  have bytes_ne: \<open>netty_bytes_of_string read_bytes \<noteq> []\<close> using nonempty by (simp add: netty_bytes_of_string_def)
  define rest where \<open>rest = es_segments_bytes reads @ future\<close>
  have inv: \<open>es_inv variant st p (netty_bytes_of_string read_bytes @ rest)\<close> using Cons.prems(1) by (simp add: es_segments_bytes_def rest_def)
  have rest_ne_iff: \<open>(rest \<noteq> []) = (reads \<noteq> [] \<or> future \<noteq> [])\<close>
  proof -
    have \<open>reads \<noteq> [] \<Longrightarrow> es_segments_bytes reads \<noteq> []\<close> using Cons.prems(2) by (cases reads) (simp_all add: es_segments_bytes_def netty_bytes_of_string_def)
    moreover have \<open>es_segments_bytes [] = []\<close> by (simp add: es_segments_bytes_def)
    ultimately show ?thesis by (cases reads) (auto simp: rest_def)
  qed
  from es_chunk_channel_read[OF inv Cons.prems(3,4)]
  obtain st1 out1 where read: \<open>netty_channel_read variant config st read_bytes = (st1, out1)\<close>
    and A: \<open>rest \<noteq> [] \<longrightarrow> (\<exists>p1. es_inv variant st1 p1 rest \<and> es_plain_objects out1 \<and> es_objects_size out1 + es_pos_payload p1 = es_pos_payload p)\<close>
    and B: \<open>rest = [] \<longrightarrow> netty_ds_state st1 = Netty_skip_initial_line_chars \<and> netty_ds_buffer st1 = [] \<and> es_fixed_finished_outputs out1 \<and> es_objects_size out1 = es_pos_payload p\<close> by blast
  show ?case
  proof (cases \<open>rest = []\<close>)
    case True
    with rest_ne_iff have \<open>reads = []\<close> \<open>future = []\<close> by simp_all
    then show ?thesis using read B True by simp
  next
    case False
    with A obtain p1 where p1: \<open>es_inv variant st1 p1 rest\<close> \<open>es_plain_objects out1\<close> \<open>es_objects_size out1 + es_pos_payload p1 = es_pos_payload p\<close> by blast
    have inv1: \<open>es_inv variant st1 p1 (es_segments_bytes reads @ future)\<close> using p1(1) by (simp add: rest_def)
    from Cons.IH[OF inv1 _ Cons.prems(3,4)] Cons.prems(2) False rest_ne_iff
    obtain st2 out2 where all: \<open>netty_channel_read_all variant config reads st1 = (st2, out2)\<close>
      \<open>future \<noteq> [] \<longrightarrow> (\<exists>p2. es_inv variant st2 p2 future \<and> es_plain_objects out2 \<and> es_objects_size out2 + es_pos_payload p2 = es_pos_payload p1)\<close>
      \<open>future = [] \<longrightarrow> netty_ds_state st2 = Netty_skip_initial_line_chars \<and> netty_ds_buffer st2 = [] \<and> es_fixed_finished_outputs out2 \<and> es_objects_size out2 = es_pos_payload p1\<close> by auto
    show ?thesis
    proof (cases \<open>future = []\<close>)
      case True
      with all(3) have f: \<open>netty_ds_state st2 = Netty_skip_initial_line_chars\<close> \<open>netty_ds_buffer st2 = []\<close> \<open>es_fixed_finished_outputs out2\<close> \<open>es_objects_size out2 = es_pos_payload p1\<close> by simp_all
      have \<open>es_fixed_finished_outputs (out1 @ out2)\<close> using es_fixed_finished_outputs_append[OF _ f(3)] p1(2) by (simp add: es_plain_objects_def)
      then show ?thesis using read all(1) True f p1 by (simp add: es_objects_size_append)
    next
      case False
      with all(2) obtain p2 where p2: \<open>es_inv variant st2 p2 future\<close> \<open>es_plain_objects out2\<close> \<open>es_objects_size out2 + es_pos_payload p2 = es_pos_payload p1\<close> by blast
      show ?thesis using read all(1) False p1 p2 by (auto simp: es_plain_objects_append es_objects_size_append intro!: exI[of _ p2])
    qed
  qed
qed

section \<open>10. C2 and C3 for a chunked body at the decoder\<close>

text \<open>
  The decoder at the start of the chunked body (position @{text Es_at_size}, nothing buffered) reads the body whatever the cuts of the client's bytes.

  \<^bold>\<open>C2 (decoder level).\<close> If every chunk-size line is accepted (@{const es_chunk_ok}, @{const es_last_line_ok}) and the reads are non-empty, the decoder fails on none of them: every object that it emits is a plain content (the
  bytes of the chunks, in order) except the last, which is the end of the request with no trailers and a successful decoder result; the decoder is reset and its buffer empty.

  \<^bold>\<open>C3 (decoder level).\<close> If the reads are a proper prefix of the body, every object is a plain content, no failure is reported, and the decoder is at a position of the body.
\<close>

definition es_chunk_start_position :: \<open>es_chunk list \<Rightarrow> int list \<Rightarrow> es_position\<close> where
  \<open>es_chunk_start_position cs last_line = es_position.make Es_at_size [] cs last_line\<close>

definition es_chunked_start :: \<open>netty_decoder_variant \<Rightarrow> netty_decoder_state \<Rightarrow> es_chunk list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool\<close> where
  \<open>es_chunked_start variant st cs last_line future =
    (es_inv variant st (es_chunk_start_position cs last_line) future \<and> netty_ds_buffer st = [])\<close>

theorem es_c2_chunked_body_decoder:
  assumes \<open>es_chunked_start variant st cs last_line (es_segments_bytes reads)\<close> \<open>reads \<noteq> []\<close>
    \<open>\<forall>read_bytes \<in> set reads. read_bytes \<noteq> []\<close> \<open>0 < netty_config_max_chunk_size config\<close> \<open>netty_config_allow_partial_chunks config\<close>
  shows \<open>\<exists>st1 outs. netty_channel_read_all variant config reads st = (st1, outs) \<and> netty_ds_state st1 = Netty_skip_initial_line_chars \<and> netty_ds_buffer st1 = [] \<and>
    es_fixed_finished_outputs outs \<and> es_objects_size outs = es_payload cs\<close>
proof -
  have inv: \<open>es_inv variant st (es_chunk_start_position cs last_line) (es_segments_bytes reads @ [])\<close> using assms(1) by (simp add: es_chunked_start_def)
  from es_chunk_read_all[OF inv assms(3,4,5)] assms(2)
  show ?thesis by (simp add: es_pos_payload_def es_chunk_start_position_def es_position.defs)
qed

theorem es_c3_chunked_body_prefix_decoder:
  assumes \<open>es_chunked_start variant st cs last_line (es_segments_bytes reads @ future)\<close> \<open>future \<noteq> []\<close> \<open>\<forall>read_bytes \<in> set reads. read_bytes \<noteq> []\<close>
    \<open>0 < netty_config_max_chunk_size config\<close> \<open>netty_config_allow_partial_chunks config\<close>
  shows \<open>\<exists>st1 outs p1. netty_channel_read_all variant config reads st = (st1, outs) \<and> es_inv variant st1 p1 future \<and> es_plain_objects outs\<close>
proof -
  have inv: \<open>es_inv variant st (es_chunk_start_position cs last_line) (es_segments_bytes reads @ future)\<close> using assms(1) by (simp add: es_chunked_start_def)
  from es_chunk_read_all[OF inv assms(3,4,5)] assms(2)
  show ?thesis by blast
qed

end
