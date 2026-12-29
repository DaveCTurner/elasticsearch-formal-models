theory Body_Lines
  imports Head_Closing Chunk_Extension_Line Head_Cases2 Profile_Bridge
begin

section \<open>Overview\<close>

text \<open>
  The vocabulary and the line-level facts for the body phase of the soundness proof (RFC 9112 section 6.3 for Content-Length bodies, section 7.1 for chunked ones).
  Top-down:
  \<^enum> Section 1: a chunk-size line accepted by the decoder (@{const netty_check_chunk_extensions_in} then @{const netty_get_chunk_size}) is the digits of a
    @{const chunk_size} followed by a @{const chunk_ext}, and its value is the value of the digits, at most 2^31-1 (AF-08, AF-29).
  \<^enum> Section 2: chunks. @{text chunk_enc} is the encoding of one chunk (size line, data, CRLF) and @{text chunks_enc} of a sequence of them;
    @{text chunks_closing} says that a decoding of the rest of the body (in the sense of @{const chunked_body_decodes} and @{const chunk_sizes_bounded}) extends to
    a decoding of the body with these chunks in front, whose content has their data in front.
  \<^enum> Section 3: trailer lines. A list of field lines of the profile followed by their CRLFs is a @{const trailer_section}, and the last chunk with such a trailer
    closes a chunked body.
\<close>

section \<open>1. An accepted chunk-size line\<close>

lemma chunk_line_sound:
  assumes \<open>netty_fix_chunk_extension fixes\<close>
    \<open>netty_check_chunk_extensions_in fixes (netty_bytes_of_string line) = Netty_returns ()\<close>
    \<open>netty_get_chunk_size (netty_bytes_of_string line) = Netty_returns n\<close>
  shows \<open>\<exists>digits ext. line = digits @ ext \<and> digits \<in> lang chunk_size \<and> ext \<in> lang chunk_ext \<and> n = int (hex_value digits) \<and> n \<le> es_chunk_size_max\<close>
proof -
  have ne: \<open>line \<noteq> []\<close> using assms(3) by (auto simp: netty_get_chunk_size_def netty_bytes_of_string_def)
  have first: \<open>[hd line] \<in> lang HEXDIG\<close>
  proof (rule ccontr)
    assume \<open>[hd line] \<notin> lang HEXDIG\<close>
    then have \<open>line = [] \<or> [hd line] \<notin> lang HEXDIG\<close> by simp
    from es_chunk_size_fails_without_digits[OF this] assms(3)
    show False by simp
  qed
  define digits where \<open>digits = takeWhile (\<lambda>c. [c] \<in> lang HEXDIG) line\<close>
  define tail where \<open>tail = dropWhile (\<lambda>c. [c] \<in> lang HEXDIG) line\<close>
  have line: \<open>line = digits @ tail\<close> unfolding digits_def tail_def by simp
  have dne: \<open>digits \<noteq> []\<close> using ne first unfolding digits_def by (cases line) auto
  have dl: \<open>digits \<in> lang chunk_size\<close> using dne unfolding digits_def by (auto simp: lang_chunk_size_iff dest: set_takeWhileD)
  have ok: \<open>es_tail_after_digits_ok tail\<close>
  proof (cases \<open>tail = []\<close>)
    case True then show ?thesis by (simp add: es_tail_after_digits_ok_def)
  next
    case False
    then have \<open>\<not> [hd tail] \<in> lang HEXDIG\<close> using hd_dropWhile[of \<open>\<lambda>c. [c] \<in> lang HEXDIG\<close> line] unfolding tail_def by simp
    then show ?thesis by (simp add: es_tail_after_digits_ok_def)
  qed
  have chk: \<open>netty_check_chunk_extensions_assumed_fix_af_08 (netty_bytes_of_string (digits @ tail)) = Netty_returns ()\<close>
    using assms(1,2) line by (simp add: netty_check_chunk_extensions_in_def)
  have get: \<open>netty_get_chunk_size (netty_bytes_of_string (digits @ tail)) = Netty_returns n\<close> using assms(3) line by simp
  from es_chunk_size_line_with_extensions_iff[OF dl ok, of n] chk get
  have r: \<open>(tail = [] \<or> tail \<in> lang chunk_ext) \<and> int (hex_value digits) \<le> es_chunk_size_max \<and> n = int (hex_value digits)\<close> by simp
  show ?thesis
    by (rule exI[of _ digits], rule exI[of _ tail]) (use r line dl es_chunk_ext_Nil in auto)
qed

section \<open>2. Chunks\<close>

text \<open>
  A chunk is the size digits, the extension, CRLF, the data, CRLF (RFC 9112 section 7.1: @{verbatim \<open>chunk = chunk-size [ chunk-ext ] CRLF chunk-data CRLF\<close>}).
  The decoder only reads chunks of size 1 to 2^31-1 as data chunks (size 0 is the last chunk).
\<close>

fun chunk_enc :: \<open>octet list \<times> octet list \<times> octet list \<Rightarrow> octet list\<close> where
  \<open>chunk_enc (dg, ext, x) = dg @ ext @ crlf_s @ x @ crlf_s\<close>

fun valid_chunk :: \<open>octet list \<times> octet list \<times> octet list \<Rightarrow> bool\<close> where
  \<open>valid_chunk (dg, ext, x) \<longleftrightarrow>
    dg \<in> lang chunk_size \<and> ext \<in> lang chunk_ext \<and> x \<noteq> [] \<and> length x = hex_value dg \<and> hex_value dg \<le> 2 ^ 31 - 1\<close>

definition chunks_enc :: \<open>(octet list \<times> octet list \<times> octet list) list \<Rightarrow> octet list\<close> where
  \<open>chunks_enc C = concat (map chunk_enc C)\<close>

definition chunks_data :: \<open>(octet list \<times> octet list \<times> octet list) list \<Rightarrow> octet list\<close> where
  \<open>chunks_data C = concat (map (snd \<circ> snd) C)\<close>

lemma chunks_enc_Nil [simp]: \<open>chunks_enc [] = []\<close> and chunks_enc_Cons [simp]: \<open>chunks_enc (c # C) = chunk_enc c @ chunks_enc C\<close>
  and chunks_enc_append [simp]: \<open>chunks_enc (C @ D) = chunks_enc C @ chunks_enc D\<close>
  by (simp_all add: chunks_enc_def)

lemma chunks_data_Nil [simp]: \<open>chunks_data [] = []\<close> and chunks_data_Cons [simp]: \<open>chunks_data (c # C) = snd (snd c) @ chunks_data C\<close>
  and chunks_data_append [simp]: \<open>chunks_data (C @ D) = chunks_data C @ chunks_data D\<close>
  by (simp_all add: chunks_data_def)

lemma chunks_closing:
  assumes \<open>list_all valid_chunk C\<close> \<open>chunked_body_decodes X content trailer\<close> \<open>chunk_sizes_bounded X\<close>
  shows \<open>chunked_body_decodes (chunks_enc C @ X) (chunks_data C @ content) trailer \<and> chunk_sizes_bounded (chunks_enc C @ X)\<close>
  using assms
proof (induction C)
  case Nil then show ?case by simp
next
  case (Cons c C)
  obtain dg ext x where c: \<open>c = (dg, ext, x)\<close> by (cases c) auto
  from Cons.prems c have v: \<open>valid_chunk (dg, ext, x)\<close> \<open>list_all valid_chunk C\<close> by simp_all
  from Cons.IH[OF v(2) Cons.prems(2,3)] have ih: \<open>chunked_body_decodes (chunks_enc C @ X) (chunks_data C @ content) trailer\<close>
    \<open>chunk_sizes_bounded (chunks_enc C @ X)\<close> by simp_all
  from v(1) have f: \<open>dg \<in> lang chunk_size\<close> \<open>ext \<in> lang chunk_ext\<close> \<open>x \<noteq> []\<close> \<open>length x = hex_value dg\<close> \<open>hex_value dg \<le> 2 ^ 31 - 1\<close> by simp_all
  have xd: \<open>x \<in> lang chunk_data\<close> using f(3) by (simp add: lang_chunk_data_iff)
  have d: \<open>chunked_body_decodes (dg @ ext @ crlf_s @ x @ crlf_s @ (chunks_enc C @ X)) (x @ (chunks_data C @ content)) trailer\<close>
    by (rule decodes_chunk[OF f(1,2) xd f(4) ih(1)])
  have b: \<open>chunk_sizes_bounded (dg @ ext @ crlf_s @ x @ crlf_s @ (chunks_enc C @ X))\<close>
    by (rule bounded_chunk[OF f(1,2) xd f(4,5) ih(2)])
  show ?case using c d b by simp
qed

section \<open>3. Trailer lines\<close>

lemma colon_in_lang: \<open>[colon_octet] \<in> lang (ci '':'')\<close>
  by (simp only: lang_iff_rm) eval

lemma parses_field_line_in_lang: \<open>parses_field_line l nv \<Longrightarrow> l \<in> lang field_line\<close>
proof -
  assume \<open>parses_field_line l nv\<close>
  then obtain ows1 ows2 where h: \<open>fst nv \<in> lang field_name \<and> ows1 \<in> lang OWS \<and> snd nv \<in> lang field_value \<and> ows2 \<in> lang OWS \<and>
    l = fst nv @ [colon_octet] @ ows1 @ snd nv @ ows2\<close> unfolding parses_field_line_def by (elim exE)
  then have h1: \<open>fst nv \<in> lang field_name\<close> and h2: \<open>ows1 \<in> lang OWS\<close> and h3: \<open>snd nv \<in> lang field_value\<close> and h4: \<open>ows2 \<in> lang OWS\<close>
    and h5: \<open>l = fst nv @ colon_octet # ows1 @ snd nv @ ows2\<close> by simp_all
  have a: \<open>snd nv @ ows2 \<in> lang (field_value \<odot> OWS)\<close> by (rule lang_Seq_eq[OF refl h3 h4])
  have b: \<open>ows1 @ snd nv @ ows2 \<in> lang (OWS \<odot> (field_value \<odot> OWS))\<close> by (rule lang_Seq_eq[OF refl h2 a])
  have c: \<open>colon_octet # ows1 @ snd nv @ ows2 \<in> lang (ci '':'' \<odot> (OWS \<odot> (field_value \<odot> OWS)))\<close>
    by (rule lang_Seq_eq[OF _ colon_in_lang b]) simp
  show ?thesis unfolding field_line_def h5 by (rule lang_Seq_eq[OF refl h1 c])
qed

definition lines_with_crlf :: \<open>octet list list \<Rightarrow> octet list\<close> where
  \<open>lines_with_crlf lines = concat (map (\<lambda>l. l @ crlf_s) lines)\<close>

lemma trailer_section_of_lines:
  assumes \<open>list_all2 parses_field_line lines fs\<close>
  shows \<open>lines_with_crlf lines \<in> lang trailer_section\<close>
proof -
  have \<open>set (map (\<lambda>l. l @ crlf_s) lines) \<subseteq> lang (field_line \<odot> CRLF)\<close>
  proof
    fix w assume \<open>w \<in> set (map (\<lambda>l. l @ crlf_s) lines)\<close>
    then obtain l where l: \<open>l \<in> set lines\<close> \<open>w = l @ crlf_s\<close> by auto
    from l(1) assms obtain nv where \<open>parses_field_line l nv\<close> by (auto dest: list_all2_in)
    then show \<open>w \<in> lang (field_line \<odot> CRLF)\<close> using l(2) by (auto simp: lang_CRLF parses_field_line_in_lang)
  qed
  then show ?thesis unfolding lines_with_crlf_def trailer_section_def es_lang_Star_iff
    by (intro exI[of _ \<open>map (\<lambda>l. l @ crlf_s) lines\<close>]) simp
qed

lemma last_chunk_closing:
  assumes \<open>dg \<in> lang chunk_size\<close> \<open>hex_value dg = 0\<close> \<open>ext \<in> lang chunk_ext\<close> \<open>list_all2 parses_field_line lines fs\<close>
  shows \<open>chunked_body_decodes (dg @ ext @ crlf_s @ lines_with_crlf lines @ crlf_s) [] (lines_with_crlf lines) \<and>
    chunk_sizes_bounded (dg @ ext @ crlf_s @ lines_with_crlf lines @ crlf_s)\<close>
  using trailer_section_of_lines[OF assms(4)]
  by (intro conjI decodes_last[OF assms(1,2,3)] bounded_last[OF assms(1,2,3)])

end
