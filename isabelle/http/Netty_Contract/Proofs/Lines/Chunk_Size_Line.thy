theory Chunk_Size_Line
  imports Contract_Statement
begin

section \<open>Overview\<close>

text \<open>
  \<^bold>\<open>What this theory states.\<close> Agreement between the chunk-size line of the specification (RFC 9112 \<section>7.1, @{verbatim \<open>chunk-size = 1*HEXDIG\<close>}, followed by an optional @{text chunk_ext};
  the value of the digits is @{const hex_value}, unbounded) and the decoder's reading of it, @{const netty_get_chunk_size} (Java @{verbatim \<open>getChunkSize\<close>}) as called by @{const netty_decode_read_chunk_size}
  (Java @{verbatim \<open>READ_CHUNK_SIZE\<close>}). This is the \<^emph>\<open>size part\<close> of the chunk syntax; it concerns the decoder step, not a trace (the chunk phase is a body phase, so no trace-level statement is made,
  because the REST layer may answer before the body is parsed).

  \<^bold>\<open>Component lemmas\<close> (each with the rule it corresponds to):

  \<^enum> HEXDIG, RFC 5234 \<section>B.1: @{text soundness_chunk_line_hexdig_agrees_with_hex_nibble} (Netty's @{const netty_decode_hex_nibble} accepts exactly the octets of @{const HEXDIG}, with the value @{const hexdig_val}).
  \<^enum> chunk-size = 1*HEXDIG: @{text soundness_chunk_line_chunk_size_of_digits} (a line that is exactly the digits yields the value @{const hex_value}, or fails with @{text Number_format_exception} when the value exceeds
    the Java @{verbatim \<open>int\<close>}: the overflow is a resource limit of the decoder, not part of the grammar, hence the explicit bound).
  \<^enum> The delimiter after the digits: @{text soundness_chunk_line_chunk_size_before_extension} (digits, then BWS, then @{verbatim \<open>;\<close>}: the same value), and
    @{text soundness_chunk_line_chunk_size_fails_without_extension} (any other tail after the digits, including BWS to the end of the line, fails).
    Together: @{text soundness_chunk_line_chunk_size_line_iff}: the decoder reads a size from the line exactly when the line is ``digits, then nothing or BWS and a semicolon and more'',
    and the size is the specification's @{const hex_value}, provided it fits.
  \<^enum> The empty line and a line that does not start with a digit fail (@{text soundness_chunk_line_chunk_size_fails_without_digits}).
  \<^enum> Examples by evaluation, including the overflow and the as-shipped acceptance of tail text after BWS-semicolon (AF-08 is about the part after the semicolon).

  \<^bold>\<open>What is not proved (exceptions, status ``exception: extension grammar''):\<close> that the part after the first semicolon is in @{const chunk_ext}. The as-shipped checker
  (@{const netty_check_chunk_extensions_as_shipped}) and the AF-08 automaton (@{const netty_chunk_ext_run}) are not related to the ABNF here; the examples show the divergence of the as-shipped checker (AF-08)
  and the agreement of the automaton on a few lines. Trailers (@{const netty_read_trailing_headers}) are likewise not related here (AF-09). The line parser's treatment of CR, LF and other control characters
  (@{const netty_line_parser_parse} with @{text Invalid_chunk_extension_exception}) is the subject of the line-terminator theories for the head and is assumed away by the line argument of the lemmas below
  (a line is given without its terminator). The composition in @{const netty_decode_read_chunk_size} (extension check, then size) is not restated as a lemma: the size part is independent of the extension checker.
\<close>

section \<open>1. HEXDIG\<close>

lemma soundness_chunk_line_hexdig_agrees_with_hex_nibble:
  \<open>[c] \<in> lang HEXDIG \<longleftrightarrow> netty_decode_hex_nibble (netty_byte_of_octet c) \<noteq> - 1\<close>
  \<open>[c] \<in> lang HEXDIG \<Longrightarrow> netty_decode_hex_nibble (netty_byte_of_octet c) = int (hexdig_val c)\<close>
proof -
  have all: \<open>\<forall>c. ([c] \<in> lang HEXDIG \<longleftrightarrow> netty_decode_hex_nibble (netty_byte_of_octet c) \<noteq> - 1) \<and>
    ([c] \<in> lang HEXDIG \<longrightarrow> netty_decode_hex_nibble (netty_byte_of_octet c) = int (hexdig_val c))\<close>
    by (simp only: lang_iff_rm) (eval)
  then show \<open>[c] \<in> lang HEXDIG \<longleftrightarrow> netty_decode_hex_nibble (netty_byte_of_octet c) \<noteq> - 1\<close>
    \<open>[c] \<in> lang HEXDIG \<Longrightarrow> netty_decode_hex_nibble (netty_byte_of_octet c) = int (hexdig_val c)\<close> by blast+
qed

section \<open>2. The digits and their value\<close>

text \<open>
  The Java loop accumulates @{verbatim \<open>result = result * 16 + digit\<close>} and throws as soon as the accumulated value exceeds @{verbatim \<open>Integer.MAX_VALUE\<close>}.
  The accumulated value never decreases, so the loop throws exactly when the final value exceeds the bound; @{text soundness_chunk_line_hex_fold} is the unbounded value, read from an accumulator.
\<close>

definition soundness_chunk_line_hex_fold :: \<open>int \<Rightarrow> octet list \<Rightarrow> int\<close> where
  \<open>soundness_chunk_line_hex_fold acc digits = foldl (\<lambda>a c. 16 * a + int (hexdig_val c)) acc digits\<close>

lemma soundness_chunk_line_hex_fold_Nil [simp]: \<open>soundness_chunk_line_hex_fold acc [] = acc\<close> by (simp add: soundness_chunk_line_hex_fold_def)

lemma soundness_chunk_line_hex_fold_Cons [simp]: \<open>soundness_chunk_line_hex_fold acc (c # cs) = soundness_chunk_line_hex_fold (16 * acc + int (hexdig_val c)) cs\<close> by (simp add: soundness_chunk_line_hex_fold_def)

lemma soundness_chunk_line_hex_fold_ge: \<open>0 \<le> acc \<Longrightarrow> acc \<le> soundness_chunk_line_hex_fold acc digits\<close>
proof (induction digits arbitrary: acc)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  have \<open>acc \<le> 16 * acc + int (hexdig_val c)\<close> using Cons.prems by simp
  moreover have \<open>0 \<le> 16 * acc + int (hexdig_val c)\<close> using Cons.prems by simp
  ultimately show ?case using Cons.IH[of \<open>16 * acc + int (hexdig_val c)\<close>] by simp
qed

lemma soundness_chunk_line_hex_fold_is_hex_value: \<open>soundness_chunk_line_hex_fold (int acc) digits = int (foldl (\<lambda>a c. 16 * a + hexdig_val c) acc digits)\<close>
proof (induction digits arbitrary: acc)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  then show ?case using Cons.IH[of \<open>16 * acc + hexdig_val c\<close>] by simp
qed

lemma soundness_chunk_line_hex_fold_zero_is_hex_value: \<open>soundness_chunk_line_hex_fold 0 digits = int (hex_value digits)\<close>
  using soundness_chunk_line_hex_fold_is_hex_value[of 0 digits] by (simp add: hex_value_def)

definition soundness_chunk_line_chunk_size_max :: int where
  \<open>soundness_chunk_line_chunk_size_max = 2147483647\<close>

lemma soundness_chunk_line_chunk_size_loop_at_end: \<open>length hex \<le> i \<Longrightarrow> netty_get_chunk_size_loop hex i r = Netty_returns r\<close>
  by (subst netty_get_chunk_size_loop.simps) simp

lemma soundness_chunk_line_chunk_size_loop_hex_digit:
  assumes \<open>i < length hex\<close> \<open>netty_decode_hex_nibble (hex ! i) = d\<close> \<open>d \<noteq> - 1\<close>
  shows \<open>netty_get_chunk_size_loop hex i r =
    (if 2147483647 < r * 16 + d then Netty_throws (Number_format_exception ''Chunk size overflow'') else netty_get_chunk_size_loop hex (Suc i) (r * 16 + d))\<close>
  using assms by (subst netty_get_chunk_size_loop.simps) simp

text \<open>
  The loop of @{const netty_get_chunk_size_loop} on a position inside the digits. @{text before} is the part of the line already consumed.
\<close>

lemma soundness_chunk_line_chunk_size_loop_over_digits:
  assumes \<open>\<forall>c \<in> set digits. [c] \<in> lang HEXDIG\<close> \<open>0 \<le> acc\<close>
    \<open>acc \<le> soundness_chunk_line_chunk_size_max\<close>
  shows \<open>netty_get_chunk_size_loop (netty_bytes_of_string (before @ digits @ rest)) (length before) acc =
    (if soundness_chunk_line_hex_fold acc digits \<le> soundness_chunk_line_chunk_size_max
     then netty_get_chunk_size_loop (netty_bytes_of_string (before @ digits @ rest)) (length before + length digits) (soundness_chunk_line_hex_fold acc digits)
     else Netty_throws (Number_format_exception ''Chunk size overflow''))\<close>
  using assms(1,2,3)
proof (induction digits arbitrary: before acc)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  let ?bytes = \<open>netty_bytes_of_string (before @ (c # cs) @ rest)\<close>
  have idx: \<open>?bytes ! length before = netty_byte_of_octet c\<close> by (simp add: netty_bytes_of_string_def nth_append)
  have len: \<open>length before < length ?bytes\<close> by (simp add: netty_bytes_of_string_def)
  have nib: \<open>netty_decode_hex_nibble (netty_byte_of_octet c) = int (hexdig_val c)\<close>
    using Cons.prems(1) soundness_chunk_line_hexdig_agrees_with_hex_nibble(2) by simp
  have step: \<open>netty_get_chunk_size_loop ?bytes (length before) acc =
    (if soundness_chunk_line_chunk_size_max < 16 * acc + int (hexdig_val c) then Netty_throws (Number_format_exception ''Chunk size overflow'')
     else netty_get_chunk_size_loop ?bytes (Suc (length before)) (16 * acc + int (hexdig_val c)))\<close>
    using soundness_chunk_line_chunk_size_loop_hex_digit[OF len, of \<open>int (hexdig_val c)\<close> acc] idx nib Cons.prems(1) soundness_chunk_line_hexdig_agrees_with_hex_nibble(1)
    by (simp add: soundness_chunk_line_chunk_size_max_def mult.commute)
  have ih_prems: \<open>\<forall>x \<in> set cs. [x] \<in> lang HEXDIG\<close> using Cons.prems(1) by simp
  show ?case
  proof (cases \<open>16 * acc + int (hexdig_val c) > soundness_chunk_line_chunk_size_max\<close>)
    case True
    have \<open>soundness_chunk_line_hex_fold acc (c # cs) \<ge> 16 * acc + int (hexdig_val c)\<close> using soundness_chunk_line_hex_fold_ge[of \<open>16 * acc + int (hexdig_val c)\<close> cs] Cons.prems(2) by simp
    with True show ?thesis using step by simp
  next
    case False
    have shift: \<open>before @ (c # cs) @ rest = (before @ [c]) @ cs @ rest\<close> by simp
    have ih: \<open>?bytes = netty_bytes_of_string ((before @ [c]) @ cs @ rest)\<close> by simp
    note IH = Cons.IH[OF ih_prems, of \<open>16 * acc + int (hexdig_val c)\<close> \<open>before @ [c]\<close>]
    show ?thesis using False step shift IH Cons.prems(2) by (simp add: soundness_chunk_line_chunk_size_max_def)
  qed
qed

text \<open>The line that is exactly the digits.\<close>

theorem soundness_chunk_line_chunk_size_of_digits:
  assumes \<open>digits \<in> lang chunk_size\<close>
  shows \<open>netty_get_chunk_size (netty_bytes_of_string digits) =
    (if int (hex_value digits) \<le> soundness_chunk_line_chunk_size_max then Netty_returns (int (hex_value digits)) else Netty_throws (Number_format_exception ''Chunk size overflow''))\<close>
proof -
  from assms have ne: \<open>digits \<noteq> []\<close> and hex: \<open>\<forall>c \<in> set digits. [c] \<in> lang HEXDIG\<close> by (simp_all add: lang_chunk_size_iff)
  define bytes where \<open>bytes = netty_bytes_of_string digits\<close>
  have bytes_length: \<open>length bytes = length digits\<close> by (simp add: bytes_def netty_bytes_of_string_def)
  have loop: \<open>netty_get_chunk_size_loop bytes 0 0 =
    (if soundness_chunk_line_hex_fold 0 digits \<le> soundness_chunk_line_chunk_size_max then netty_get_chunk_size_loop bytes (length digits) (soundness_chunk_line_hex_fold 0 digits)
     else Netty_throws (Number_format_exception ''Chunk size overflow''))\<close>
    using soundness_chunk_line_chunk_size_loop_over_digits[OF hex, of 0 \<open>[]\<close> \<open>[]\<close>] by (simp add: soundness_chunk_line_chunk_size_max_def bytes_def[symmetric])
  have entry: \<open>netty_get_chunk_size bytes = netty_get_chunk_size_loop bytes 0 0\<close>
    using ne bytes_length by (simp add: netty_get_chunk_size_def)
  have finish: \<open>netty_get_chunk_size_loop bytes (length digits) v = Netty_returns v\<close> for v
    by (rule soundness_chunk_line_chunk_size_loop_at_end) (simp add: bytes_length)
  show ?thesis unfolding bytes_def[symmetric] entry loop finish by (simp add: soundness_chunk_line_hex_fold_zero_is_hex_value)
qed

section \<open>3. What may follow the digits\<close>

text \<open>
  After the digits the loop meets an octet that is not a hex digit. @{text es_chunk_size_skip_bws} is the Java inner loop (@{verbatim \<open>while (b == SP || b == HT)\<close>}): it returns the first byte
  that is neither SP nor HTAB, or throws when the line ends first.
\<close>

definition soundness_chunk_line_is_bws_byte :: \<open>int \<Rightarrow> bool\<close> where
  \<open>soundness_chunk_line_is_bws_byte b = (b = 32 \<or> b = 9)\<close>

lemma soundness_chunk_line_chunk_size_skip_bws_step:
  \<open>netty_get_chunk_size_skip_bws hex i j =
    (if hex ! (i + j) = 32 \<or> hex ! (i + j) = 9
     then (if length hex \<le> i + (j + 1) then Netty_throws (Number_format_exception ''Invalid chunk size; expected extensions'')
           else netty_get_chunk_size_skip_bws hex i (j + 1))
     else Netty_returns (hex ! (i + j)))\<close>
  by (rule netty_get_chunk_size_skip_bws.simps)

lemma soundness_chunk_line_chunk_size_skip_bws_to_terminator:
  assumes \<open>list_all soundness_chunk_line_is_bws_byte whitespace\<close> \<open>\<not> soundness_chunk_line_is_bws_byte b\<close> \<open>i + j = length before\<close>
  shows \<open>netty_get_chunk_size_skip_bws (before @ whitespace @ b # after) i j = Netty_returns b\<close>
  using assms
proof (induction whitespace arbitrary: before j)
  case Nil
  define hex where \<open>hex = before @ b # after\<close>
  have \<open>hex ! (i + j) = b\<close> using Nil.prems(3) by (simp add: hex_def nth_append)
  then show ?case using Nil.prems(2) by (subst soundness_chunk_line_chunk_size_skip_bws_step) (simp add: hex_def[symmetric] soundness_chunk_line_is_bws_byte_def)
next
  case (Cons w ws)
  note IH = Cons.IH and prems = Cons.prems
  from prems have w: \<open>soundness_chunk_line_is_bws_byte w\<close> and ws: \<open>list_all soundness_chunk_line_is_bws_byte ws\<close> by simp_all
  define hex where \<open>hex = before @ (w # ws) @ b # after\<close>
  have at: \<open>hex ! (i + j) = w\<close> using prems(3) by (simp add: hex_def nth_append)
  have inside: \<open>\<not> length hex \<le> i + (j + 1)\<close> using prems(3) by (simp add: hex_def)
  have shift: \<open>hex = (before @ [w]) @ ws @ b # after\<close> by (simp add: hex_def)
  have ih: \<open>netty_get_chunk_size_skip_bws hex i (j + 1) = Netty_returns b\<close>
    unfolding shift by (rule IH[OF ws prems(2)]) (use prems(3) in simp)
  have main: \<open>netty_get_chunk_size_skip_bws hex i j = Netty_returns b\<close>
    using w at inside ih by (subst soundness_chunk_line_chunk_size_skip_bws_step) (simp add: soundness_chunk_line_is_bws_byte_def)
  show ?case using main unfolding hex_def by assumption
qed

lemma soundness_chunk_line_chunk_size_skip_bws_to_end_of_line:
  assumes \<open>list_all soundness_chunk_line_is_bws_byte whitespace\<close> \<open>i + j = length before\<close> \<open>whitespace \<noteq> []\<close>
  shows \<open>\<exists>message. netty_get_chunk_size_skip_bws (before @ whitespace) i j = Netty_throws (Number_format_exception message)\<close>
  using assms
proof (induction whitespace arbitrary: before j)
  case Nil
  then show ?case by simp
next
  case (Cons w ws)
  note IH = Cons.IH and prems = Cons.prems
  from prems have w: \<open>soundness_chunk_line_is_bws_byte w\<close> and ws: \<open>list_all soundness_chunk_line_is_bws_byte ws\<close> by simp_all
  define hex where \<open>hex = before @ w # ws\<close>
  have at: \<open>hex ! (i + j) = w\<close> using prems(2) by (simp add: hex_def nth_append)
  show ?case
  proof (cases ws)
    case Nil
    have \<open>length hex \<le> i + (j + 1)\<close> using prems(2) Nil by (simp add: hex_def)
    then have main: \<open>\<exists>message. netty_get_chunk_size_skip_bws hex i j = Netty_throws (Number_format_exception message)\<close>
      using w at by (subst soundness_chunk_line_chunk_size_skip_bws_step) (simp add: soundness_chunk_line_is_bws_byte_def)
    then show ?thesis unfolding hex_def by assumption
  next
    case (Cons w2 ws2)
    have inside: \<open>\<not> length hex \<le> i + (j + 1)\<close> using prems(2) Cons by (simp add: hex_def)
    have shift: \<open>hex = (before @ [w]) @ ws\<close> by (simp add: hex_def)
    have ih: \<open>\<exists>message. netty_get_chunk_size_skip_bws hex i (j + 1) = Netty_throws (Number_format_exception message)\<close>
      unfolding shift by (rule IH[OF ws]) (use prems(2) Cons in simp_all)
    have main: \<open>\<exists>message. netty_get_chunk_size_skip_bws hex i j = Netty_throws (Number_format_exception message)\<close>
      using w at inside ih by (subst soundness_chunk_line_chunk_size_skip_bws_step) (simp add: soundness_chunk_line_is_bws_byte_def)
    then show ?thesis unfolding hex_def by assumption
  qed
qed

lemma soundness_chunk_line_chunk_size_skip_bws_only_throws_number_format:
  \<open>netty_get_chunk_size_skip_bws hex i j = Netty_throws e \<Longrightarrow> \<exists>message. e = Number_format_exception message\<close>
proof (induction \<open>length hex - (i + j)\<close> arbitrary: j rule: less_induct)
  case less
  show ?case
  proof (cases \<open>hex ! (i + j) = 32 \<or> hex ! (i + j) = 9\<close>)
    case True
    show ?thesis
    proof (cases \<open>length hex \<le> i + (j + 1)\<close>)
      case True
      then show ?thesis using less.prems \<open>hex ! (i + j) = 32 \<or> hex ! (i + j) = 9\<close> by (subst (asm) soundness_chunk_line_chunk_size_skip_bws_step) auto
    next
      case False
      then have \<open>netty_get_chunk_size_skip_bws hex i (j + 1) = Netty_throws e\<close>
        using less.prems \<open>hex ! (i + j) = 32 \<or> hex ! (i + j) = 9\<close> by (subst (asm) soundness_chunk_line_chunk_size_skip_bws_step) simp
      moreover have \<open>length hex - (i + (j + 1)) < length hex - (i + j)\<close> using False by arith
      ultimately show ?thesis using less.hyps by blast
    qed
  next
    case False
    then show ?thesis using less.prems by (subst (asm) soundness_chunk_line_chunk_size_skip_bws_step) simp
  qed
qed

lemma soundness_chunk_line_netty_byte_of_octet_iff:
  assumes \<open>octet_code target < 128\<close>
  shows \<open>netty_byte_of_octet c = netty_byte_of_octet target \<longleftrightarrow> c = target\<close>
proof
  assume \<open>netty_byte_of_octet c = netty_byte_of_octet target\<close>
  moreover have \<open>octet_code c < 256\<close> unfolding octet_code_def by (cases c) (auto simp: of_char_def)
  ultimately have \<open>octet_code c = octet_code target\<close>
    using assms by (auto simp: netty_byte_of_octet_def split: if_splits)
  then show \<open>c = target\<close> unfolding octet_code_def by (simp add: of_char_eq_iff)
qed simp

lemma soundness_chunk_line_netty_byte_sp: \<open>netty_byte_of_octet c = 32 \<longleftrightarrow> c = sp_octet\<close>
  using soundness_chunk_line_netty_byte_of_octet_iff[of sp_octet c] by (simp add: netty_byte_of_octet_def octet_code_def)

lemma soundness_chunk_line_netty_byte_htab: \<open>netty_byte_of_octet c = 9 \<longleftrightarrow> c = htab_octet\<close>
  using soundness_chunk_line_netty_byte_of_octet_iff[of htab_octet c] by (simp add: netty_byte_of_octet_def octet_code_def)

lemma soundness_chunk_line_netty_byte_semicolon: \<open>netty_byte_of_octet c = 59 \<longleftrightarrow> c = CHR '';''\<close>
  using soundness_chunk_line_netty_byte_of_octet_iff[of \<open>CHR '';''\<close> c] by (simp add: netty_byte_of_octet_def octet_code_def)

lemma soundness_chunk_line_is_bws_byte_of_octet: \<open>soundness_chunk_line_is_bws_byte (netty_byte_of_octet c) \<longleftrightarrow> ows_octet c\<close>
  by (simp add: soundness_chunk_line_is_bws_byte_def ows_octet_def soundness_chunk_line_netty_byte_sp soundness_chunk_line_netty_byte_htab)

lemma soundness_chunk_line_bws_byte_is_not_a_digit: \<open>soundness_chunk_line_is_bws_byte b \<Longrightarrow> netty_decode_hex_nibble b = - 1\<close>
  by (auto simp: soundness_chunk_line_is_bws_byte_def netty_decode_hex_nibble_def)

lemma soundness_chunk_line_semicolon_is_not_a_digit: \<open>netty_decode_hex_nibble 59 = - 1\<close>
  by (simp add: netty_decode_hex_nibble_def)

lemma soundness_chunk_line_chunk_size_loop_non_digit:
  assumes \<open>i < length hex\<close> \<open>netty_decode_hex_nibble (hex ! i) = - 1\<close>
  shows \<open>netty_get_chunk_size_loop hex i r = netty_bind (netty_get_chunk_size_skip_bws hex i 0) (\<lambda>b.
    if b = 59 then (if i = 0 then Netty_throws (Number_format_exception ''Empty chunk size'') else Netty_returns r)
    else Netty_throws (Number_format_exception ''Invalid character in chunk size''))\<close>
  using assms by (subst netty_get_chunk_size_loop.simps) simp

text \<open>
  The tail after the digits, in the specification's terms: nothing, or BWS and a semicolon (the start of a @{const chunk_ext} item, @{verbatim \<open>BWS ";" ...\<close>}) followed by anything.
\<close>

definition soundness_chunk_line_extension_follows :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>soundness_chunk_line_extension_follows tail = (\<exists>whitespace extension_rest. list_all ows_octet whitespace \<and> tail = whitespace @ CHR '';'' # extension_rest)\<close>

definition soundness_chunk_line_tail_after_digits_ok :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>soundness_chunk_line_tail_after_digits_ok tail = (tail = [] \<or> [hd tail] \<notin> lang HEXDIG)\<close>

text \<open>
  Every size read of the line is bounded by Java's @{verbatim \<open>int\<close>}; the dichotomy below is the one of @{text soundness_chunk_line_chunk_size_of_digits}.
\<close>

theorem soundness_chunk_line_chunk_size_before_extension:
  assumes \<open>digits \<in> lang chunk_size\<close> \<open>list_all ows_octet whitespace\<close>
  shows \<open>netty_get_chunk_size (netty_bytes_of_string (digits @ whitespace @ CHR '';'' # extension_rest)) =
    (if int (hex_value digits) \<le> soundness_chunk_line_chunk_size_max then Netty_returns (int (hex_value digits)) else Netty_throws (Number_format_exception ''Chunk size overflow''))\<close>
proof -
  from assms(1) have ne: \<open>digits \<noteq> []\<close> and hex: \<open>\<forall>c \<in> set digits. [c] \<in> lang HEXDIG\<close> by (simp_all add: lang_chunk_size_iff)
  define bytes where \<open>bytes = netty_bytes_of_string (digits @ whitespace @ CHR '';'' # extension_rest)\<close>
  define ws_bytes where \<open>ws_bytes = netty_bytes_of_string whitespace\<close>
  have bytes_eq: \<open>bytes = netty_bytes_of_string digits @ ws_bytes @ 59 # netty_bytes_of_string extension_rest\<close>
    using soundness_chunk_line_netty_byte_semicolon[of \<open>CHR '';''\<close>] by (simp add: bytes_def ws_bytes_def netty_bytes_of_string_def)
  have ws_ok: \<open>list_all soundness_chunk_line_is_bws_byte ws_bytes\<close> using assms(2) by (simp add: ws_bytes_def netty_bytes_of_string_def list.pred_map list_all_iff soundness_chunk_line_is_bws_byte_of_octet)
  have n_digits: \<open>length (netty_bytes_of_string digits) = length digits\<close> by (simp add: netty_bytes_of_string_def)
  have inside: \<open>length digits < length bytes\<close> by (simp add: bytes_eq n_digits)
  have at: \<open>bytes ! length digits = (ws_bytes @ 59 # netty_bytes_of_string extension_rest) ! 0\<close> by (simp add: bytes_eq n_digits nth_append)
  have not_digit: \<open>netty_decode_hex_nibble (bytes ! length digits) = - 1\<close>
  proof (cases ws_bytes)
    case Nil
    then show ?thesis using at soundness_chunk_line_semicolon_is_not_a_digit by simp
  next
    case (Cons w ws)
    then show ?thesis using at ws_ok soundness_chunk_line_bws_byte_is_not_a_digit by simp
  qed
  have skip: \<open>netty_get_chunk_size_skip_bws bytes (length digits) 0 = Netty_returns 59\<close>
    unfolding bytes_eq by (rule soundness_chunk_line_chunk_size_skip_bws_to_terminator[OF ws_ok]) (simp_all add: n_digits soundness_chunk_line_is_bws_byte_def)
  have digits_first: \<open>netty_get_chunk_size_loop bytes 0 0 =
    (if soundness_chunk_line_hex_fold 0 digits \<le> soundness_chunk_line_chunk_size_max then netty_get_chunk_size_loop bytes (length digits) (soundness_chunk_line_hex_fold 0 digits)
     else Netty_throws (Number_format_exception ''Chunk size overflow''))\<close>
    using soundness_chunk_line_chunk_size_loop_over_digits[OF hex, of 0 \<open>[]\<close> \<open>whitespace @ CHR '';'' # extension_rest\<close>] by (simp add: soundness_chunk_line_chunk_size_max_def bytes_def)
  have after: \<open>netty_get_chunk_size_loop bytes (length digits) v = Netty_returns v\<close> for v
    using soundness_chunk_line_chunk_size_loop_non_digit[OF inside not_digit, of v] skip ne by (simp add: netty_bind_def)
  have entry: \<open>netty_get_chunk_size bytes = netty_get_chunk_size_loop bytes 0 0\<close>
    using ne bytes_eq by (simp add: netty_get_chunk_size_def n_digits)
  show ?thesis unfolding bytes_def[symmetric] entry digits_first after by (simp add: soundness_chunk_line_hex_fold_zero_is_hex_value)
qed

theorem soundness_chunk_line_chunk_size_fails_without_extension:
  assumes \<open>digits \<in> lang chunk_size\<close> \<open>tail \<noteq> []\<close> \<open>soundness_chunk_line_tail_after_digits_ok tail\<close> \<open>\<not> soundness_chunk_line_extension_follows tail\<close>
  shows \<open>\<exists>message. netty_get_chunk_size (netty_bytes_of_string (digits @ tail)) = Netty_throws (Number_format_exception message)\<close>
proof -
  from assms(1) have ne: \<open>digits \<noteq> []\<close> and hex: \<open>\<forall>c \<in> set digits. [c] \<in> lang HEXDIG\<close> by (simp_all add: lang_chunk_size_iff)
  define whitespace where \<open>whitespace = takeWhile ows_octet tail\<close>
  define rest where \<open>rest = dropWhile ows_octet tail\<close>
  have split: \<open>tail = whitespace @ rest\<close> by (simp add: whitespace_def rest_def)
  have ws_ok: \<open>list_all ows_octet whitespace\<close> unfolding whitespace_def list_all_iff using set_takeWhileD by fast
  define bytes where \<open>bytes = netty_bytes_of_string (digits @ tail)\<close>
  define ws_bytes where \<open>ws_bytes = netty_bytes_of_string whitespace\<close>
  have ws_bytes_ok: \<open>list_all soundness_chunk_line_is_bws_byte ws_bytes\<close>
    using ws_ok by (simp add: ws_bytes_def netty_bytes_of_string_def list.pred_map list_all_iff soundness_chunk_line_is_bws_byte_of_octet)
  have n_digits: \<open>length (netty_bytes_of_string digits) = length digits\<close> by (simp add: netty_bytes_of_string_def)
  have inside: \<open>length digits < length bytes\<close> using assms(2) by (simp add: bytes_def netty_bytes_of_string_def)
  have first_not_digit: \<open>netty_decode_hex_nibble (bytes ! length digits) = - 1\<close>
  proof -
    obtain t ts where tail: \<open>tail = t # ts\<close> using assms(2) by (cases tail) auto
    have \<open>bytes ! length digits = netty_byte_of_octet t\<close> using tail by (simp add: bytes_def netty_bytes_of_string_def nth_append)
    moreover have \<open>[t] \<notin> lang HEXDIG\<close> using assms(3) tail by (simp add: soundness_chunk_line_tail_after_digits_ok_def)
    ultimately show ?thesis using soundness_chunk_line_hexdig_agrees_with_hex_nibble(1) by simp
  qed
  have digits_first: \<open>netty_get_chunk_size_loop bytes 0 0 =
    (if soundness_chunk_line_hex_fold 0 digits \<le> soundness_chunk_line_chunk_size_max then netty_get_chunk_size_loop bytes (length digits) (soundness_chunk_line_hex_fold 0 digits)
     else Netty_throws (Number_format_exception ''Chunk size overflow''))\<close>
    using soundness_chunk_line_chunk_size_loop_over_digits[OF hex, of 0 \<open>[]\<close> tail] by (simp add: soundness_chunk_line_chunk_size_max_def bytes_def)
  have entry: \<open>netty_get_chunk_size bytes = netty_get_chunk_size_loop bytes 0 0\<close>
    using ne inside by (simp add: netty_get_chunk_size_def bytes_def netty_bytes_of_string_def)
  have after: \<open>\<exists>message. netty_get_chunk_size_loop bytes (length digits) v = Netty_throws (Number_format_exception message)\<close> for v
  proof (cases rest)
    case Nil
    have wne: \<open>whitespace \<noteq> []\<close> using split Nil assms(2) by simp
    have bytes_eq: \<open>bytes = netty_bytes_of_string digits @ ws_bytes\<close> using split Nil by (simp add: bytes_def ws_bytes_def netty_bytes_of_string_def)
    have \<open>ws_bytes \<noteq> []\<close> using wne by (simp add: ws_bytes_def netty_bytes_of_string_def)
    then have m: \<open>\<exists>message. netty_get_chunk_size_skip_bws bytes (length digits) 0 = Netty_throws (Number_format_exception message)\<close>
      unfolding bytes_eq using soundness_chunk_line_chunk_size_skip_bws_to_end_of_line[OF ws_bytes_ok, of \<open>length digits\<close> 0 \<open>netty_bytes_of_string digits\<close>] n_digits by simp
    then obtain message where m': \<open>netty_get_chunk_size_skip_bws bytes (length digits) 0 = Netty_throws (Number_format_exception message)\<close> by blast
    show ?thesis using soundness_chunk_line_chunk_size_loop_non_digit[OF inside first_not_digit, of v] m' by (simp add: netty_bind_def)
  next
    case (Cons c more)
    have c_not_ows: \<open>\<not> ows_octet c\<close> using Cons by (metis dropWhile_eq_Cons_conv rest_def)
    have c_not_semi: \<open>c \<noteq> CHR '';''\<close>
    proof
      assume \<open>c = CHR '';''\<close>
      then have \<open>soundness_chunk_line_extension_follows tail\<close> using split Cons ws_ok by (auto simp: soundness_chunk_line_extension_follows_def)
      with assms(4) show False by simp
    qed
    have bytes_eq: \<open>bytes = netty_bytes_of_string digits @ ws_bytes @ netty_byte_of_octet c # netty_bytes_of_string more\<close>
      using split Cons by (simp add: bytes_def ws_bytes_def netty_bytes_of_string_def)
    have c_byte: \<open>\<not> soundness_chunk_line_is_bws_byte (netty_byte_of_octet c)\<close> using c_not_ows soundness_chunk_line_is_bws_byte_of_octet by simp
    have skip: \<open>netty_get_chunk_size_skip_bws bytes (length digits) 0 = Netty_returns (netty_byte_of_octet c)\<close>
      unfolding bytes_eq by (rule soundness_chunk_line_chunk_size_skip_bws_to_terminator[OF ws_bytes_ok c_byte]) (simp add: n_digits)
    have \<open>netty_byte_of_octet c \<noteq> 59\<close> using c_not_semi soundness_chunk_line_netty_byte_semicolon by simp
    then show ?thesis using soundness_chunk_line_chunk_size_loop_non_digit[OF inside first_not_digit, of v] skip by (simp add: netty_bind_def)
  qed
  show ?thesis unfolding bytes_def[symmetric] entry digits_first using after by simp
qed

theorem soundness_chunk_line_chunk_size_fails_without_digits:
  assumes \<open>line = [] \<or> [hd line] \<notin> lang HEXDIG\<close>
  shows \<open>\<exists>message. netty_get_chunk_size (netty_bytes_of_string line) = Netty_throws (Number_format_exception message)\<close>
proof (cases line)
  case Nil
  then show ?thesis by (simp add: netty_get_chunk_size_def netty_bytes_of_string_def)
next
  case (Cons c more)
  define bytes where \<open>bytes = netty_bytes_of_string line\<close>
  have inside: \<open>0 < length bytes\<close> using Cons by (simp add: bytes_def netty_bytes_of_string_def)
  have not_digit: \<open>netty_decode_hex_nibble (bytes ! 0) = - 1\<close>
    using assms Cons soundness_chunk_line_hexdig_agrees_with_hex_nibble(1) by (simp add: bytes_def netty_bytes_of_string_def)
  have \<open>netty_get_chunk_size bytes = netty_get_chunk_size_loop bytes 0 0\<close> using inside by (simp add: netty_get_chunk_size_def)
  moreover have \<open>\<exists>message. netty_get_chunk_size_loop bytes 0 0 = Netty_throws (Number_format_exception message)\<close>
  proof (cases \<open>netty_get_chunk_size_skip_bws bytes 0 0\<close>)
    case (Netty_returns b)
    then show ?thesis using soundness_chunk_line_chunk_size_loop_non_digit[OF inside not_digit, of 0] by (auto simp: netty_bind_def)
  next
    case (Netty_throws e)
    then obtain message where \<open>e = Number_format_exception message\<close> using soundness_chunk_line_chunk_size_skip_bws_only_throws_number_format by blast
    then show ?thesis using Netty_throws soundness_chunk_line_chunk_size_loop_non_digit[OF inside not_digit, of 0] by (simp add: netty_bind_def)
  qed
  ultimately show ?thesis unfolding bytes_def[symmetric] by simp
qed

text \<open>
  The two directions together: for a line that is digits followed by a tail that does not start with a digit, the decoder reads a size exactly when the tail is empty or ``BWS, semicolon, anything'',
  the digits fit Java's @{verbatim \<open>int\<close>}, and the size is then the specification's @{const hex_value}.
\<close>

theorem soundness_chunk_line_chunk_size_line_iff:
  assumes \<open>digits \<in> lang chunk_size\<close> \<open>soundness_chunk_line_tail_after_digits_ok tail\<close>
  shows \<open>netty_get_chunk_size (netty_bytes_of_string (digits @ tail)) = Netty_returns n \<longleftrightarrow>
    (tail = [] \<or> soundness_chunk_line_extension_follows tail) \<and> int (hex_value digits) \<le> soundness_chunk_line_chunk_size_max \<and> n = int (hex_value digits)\<close>
proof (cases \<open>tail = []\<close>)
  case True
  then show ?thesis using soundness_chunk_line_chunk_size_of_digits[OF assms(1)] by auto
next
  case nonempty: False
  show ?thesis
  proof (cases \<open>soundness_chunk_line_extension_follows tail\<close>)
    case True
    then obtain whitespace extension_rest where ws: \<open>list_all ows_octet whitespace\<close> and tail: \<open>tail = whitespace @ CHR '';'' # extension_rest\<close>
      by (auto simp: soundness_chunk_line_extension_follows_def)
    show ?thesis using soundness_chunk_line_chunk_size_before_extension[OF assms(1) ws, of extension_rest] True tail by (auto split: if_splits)
  next
    case no_extension: False
    from soundness_chunk_line_chunk_size_fails_without_extension[OF assms(1) nonempty assms(2) no_extension]
    show ?thesis using nonempty no_extension by auto
  qed
qed

section \<open>4. Examples\<close>

text \<open>Overflow, BWS before the semicolon, BWS to the end of the line, no digits, and extension text after the semicolon (not examined by this part of the decoder).\<close>

lemma \<open>netty_get_chunk_size (netty_bytes_of_string ''7fffffff'') = Netty_returns 2147483647\<close> by eval
lemma \<open>netty_get_chunk_size (netty_bytes_of_string ''80000000'') = Netty_throws (Number_format_exception ''Chunk size overflow'')\<close> by eval
lemma \<open>netty_get_chunk_size (netty_bytes_of_string ''1F'') = Netty_returns 31\<close> by eval
lemma \<open>netty_get_chunk_size (netty_bytes_of_string (''1'' @ [sp_octet] @ '';a'')) = Netty_returns 1\<close> by eval
lemma \<open>netty_get_chunk_size (netty_bytes_of_string (''1'' @ [sp_octet])) \<noteq> Netty_returns 1\<close> by eval
lemma \<open>netty_get_chunk_size (netty_bytes_of_string '';a'') \<noteq> Netty_returns 0\<close> by eval
lemma \<open>netty_get_chunk_size (netty_bytes_of_string []) \<noteq> Netty_returns 0\<close> by eval
lemma \<open>netty_get_chunk_size (netty_bytes_of_string ''g'') \<noteq> Netty_returns 0\<close> by eval

end
