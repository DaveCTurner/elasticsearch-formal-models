theory Framing_Bridge
  imports Read_Header_Stage
begin

section \<open>Overview\<close>

text \<open>
  The framing half of the profile bridge: what the decoder's header-level framing decision (@{const soundness_decoded_head_framing}) says about the profile's view of the same
  field lines. Sections: (1) the Transfer-Encoding list as the profile (@{const list_members}) and as Netty (@{const netty_te_chunked_fields}) see it,
  the Transfer-Encoding part; (2) header-name lookup; (3) Content-Length.
\<close>

section \<open>1. Transfer-Encoding lists\<close>

lemma soundness_framing_bridge_split_quote_aware_eq_split_commas:
  \<open>netty_split_quote_aware quoted escaped current s = split_commas_state quoted escaped current s\<close>
  by (induction s arbitrary: quoted escaped current) simp_all

lemma soundness_framing_bridge_rtrim_Cons:
  \<open>rev (dropWhile P (rev (x # w))) =
    (let r = rev (dropWhile P (rev w)) in if r = [] then (if P x then [] else [x]) else x # r)\<close>
proof (cases \<open>\<forall>y \<in> set w. P y\<close>)
  case True
  then have \<open>dropWhile P (rev w) = []\<close> by (simp add: dropWhile_eq_Nil_conv)
  moreover have \<open>dropWhile P (rev w @ [x]) = dropWhile P [x]\<close>
    using True by (intro dropWhile_append2) simp
  ultimately show ?thesis by simp
next
  case False
  then obtain y where y: \<open>y \<in> set (rev w)\<close> \<open>\<not> P y\<close> by auto
  then have \<open>dropWhile P (rev w) \<noteq> []\<close> by (auto simp: dropWhile_eq_Nil_conv)
  moreover have \<open>dropWhile P (rev w @ [x]) = dropWhile P (rev w) @ [x]\<close>
    using y by (intro dropWhile_append1) simp_all
  ultimately show ?thesis by simp
qed

lemma soundness_framing_bridge_trim_commute:
  \<open>dropWhile P (rev (dropWhile P (rev w))) = rev (dropWhile P (rev (dropWhile P w)))\<close>
proof (induction w)
  case Nil
  then show ?case by simp
next
  case (Cons x w)
  show ?case
  proof (cases \<open>P x\<close>)
    case True
    show ?thesis
    proof (cases \<open>rev (dropWhile P (rev w)) = []\<close>)
      case True
      then show ?thesis using \<open>P x\<close> Cons.IH by (auto simp: soundness_framing_bridge_rtrim_Cons dest: set_dropWhileD simp del: rev.simps)
    next
      case False
      then show ?thesis using \<open>P x\<close> Cons.IH by (auto simp: soundness_framing_bridge_rtrim_Cons dest: set_dropWhileD simp del: rev.simps)
    qed
  next
    case False
    note not_P = False
    show ?thesis
    proof (cases \<open>rev (dropWhile P (rev w)) = []\<close>)
      case True
      then show ?thesis using not_P by (simp add: soundness_framing_bridge_rtrim_Cons del: rev.simps)
    next
      case False
      then show ?thesis using not_P by (simp add: soundness_framing_bridge_rtrim_Cons del: rev.simps)
    qed
  qed
qed

lemma soundness_framing_bridge_trim_ows_agrees: \<open>trim_ows w = netty_trim_ows w\<close>
proof -
  have \<open>ows_octet = (\<lambda>c. c = CHR 0x20 \<or> c = CHR 0x09)\<close>
    by (simp add: fun_eq_iff ows_octet_def)
  then show ?thesis
    by (simp add: trim_ows_def ltrim_ows_def rtrim_ows_def netty_trim_ows_def Let_def soundness_framing_bridge_trim_commute)
qed

text \<open>
  The pieces of a Transfer-Encoding value as Netty sees them (split at every comma, trimmed of SP and HTAB, empty ones skipped) and the members of the specification's list.
  Netty's @{const netty_is_last_transfer_encoding_chunked} remembers whether the last non-empty piece is @{verbatim \<open>chunked\<close>}.
\<close>

definition soundness_framing_bridge_netty_te_pieces :: \<open>bool \<Rightarrow> string list \<Rightarrow> string list\<close> where
  \<open>soundness_framing_bridge_netty_te_pieces quote_aware te_fields =
    concat (map (\<lambda>fv. filter (\<lambda>piece. piece \<noteq> []) (map netty_trim_ows (netty_te_split quote_aware fv))) te_fields)\<close>

lemma soundness_framing_bridge_te_codings_are_netty_pieces:
  \<open>concat (map list_members te_fields) = soundness_framing_bridge_netty_te_pieces True te_fields\<close>
proof -
  have trim_funs: \<open>trim_ows = netty_trim_ows\<close> by (rule ext, rule soundness_framing_bridge_trim_ows_agrees)
  have member: \<open>list_members = (\<lambda>fv. filter (\<lambda>piece. piece \<noteq> []) (map netty_trim_ows (netty_te_split True fv)))\<close>
    by (rule ext) (simp add: list_members_def netty_te_split_def trim_funs soundness_framing_bridge_split_quote_aware_eq_split_commas)
  show ?thesis by (simp add: soundness_framing_bridge_netty_te_pieces_def member)
qed

lemma soundness_framing_bridge_te_pieces_last_chunked:
  assumes \<open>netty_te_chunked_pieces pieces seen was_last = Netty_returns (seen', was_last')\<close>
  shows \<open>was_last' = (let ms = filter (\<lambda>piece. piece \<noteq> []) pieces in
    if ms = [] then was_last else netty_content_equals_ignore_case (List.last ms) netty_header_value_chunked)\<close>
  using assms
proof (induction pieces arbitrary: seen was_last)
  case Nil
  then show ?case by simp
next
  case (Cons piece pieces)
  show ?case
  proof (cases \<open>piece = []\<close>)
    case True
    then show ?thesis using Cons by simp
  next
    case nonempty: False
    show ?thesis
    proof (cases \<open>netty_content_equals_ignore_case piece netty_header_value_chunked\<close>)
      case True
      with nonempty Cons.prems have \<open>\<not> seen\<close> by (auto split: if_splits)
      with True nonempty Cons.prems have rest: \<open>netty_te_chunked_pieces pieces True True = Netty_returns (seen', was_last')\<close> by simp
      show ?thesis using Cons.IH[OF rest] True nonempty by (auto simp: Let_def)
    next
      case False
      with nonempty Cons.prems have rest: \<open>netty_te_chunked_pieces pieces seen False = Netty_returns (seen', was_last')\<close> by simp
      show ?thesis using Cons.IH[OF rest] False nonempty by (auto simp: Let_def)
    qed
  qed
qed

lemma soundness_framing_bridge_te_fields_last_chunked:
  assumes \<open>netty_te_chunked_fields qa te_fields seen was_last = Netty_returns result\<close>
  shows \<open>result = (let ms = soundness_framing_bridge_netty_te_pieces qa te_fields in
    if ms = [] then was_last else netty_content_equals_ignore_case (List.last ms) netty_header_value_chunked)\<close>
  using assms
proof (induction te_fields arbitrary: seen was_last)
  case Nil
  then show ?case by (simp add: soundness_framing_bridge_netty_te_pieces_def)
next
  case (Cons fv fvs)
  obtain seen1 last1 where pieces:
    \<open>netty_te_chunked_pieces (map netty_trim_ows (netty_te_split qa fv)) seen was_last = Netty_returns (seen1, last1)\<close>
    and rest: \<open>netty_te_chunked_fields qa fvs seen1 last1 = Netty_returns result\<close>
  proof (cases \<open>netty_te_chunked_pieces (map netty_trim_ows (netty_te_split qa fv)) seen was_last\<close>)
    case (Netty_throws e)
    then show ?thesis using Cons.prems by simp
  next
    case (Netty_returns p)
    then show ?thesis using Cons.prems that[of \<open>fst p\<close> \<open>snd p\<close>] by simp
  qed
  have l1: \<open>last1 = (let ms = filter (\<lambda>piece. piece \<noteq> []) (map netty_trim_ows (netty_te_split qa fv)) in
    if ms = [] then was_last else netty_content_equals_ignore_case (List.last ms) netty_header_value_chunked)\<close>
    by (rule soundness_framing_bridge_te_pieces_last_chunked[OF pieces])
  note IH = Cons.IH[OF rest]
  show ?case
  proof (cases \<open>filter (\<lambda>piece. piece \<noteq> []) (map netty_trim_ows (netty_te_split qa fv)) = []\<close>)
    case True
    then show ?thesis using IH l1 by (simp add: soundness_framing_bridge_netty_te_pieces_def Let_def)
  next
    case False
    then show ?thesis
      using IH l1 by (cases \<open>soundness_framing_bridge_netty_te_pieces qa fvs = []\<close>) (auto simp: soundness_framing_bridge_netty_te_pieces_def Let_def)
  qed
qed

lemma soundness_framing_bridge_chunked_piece_is_a_coding_name:
  assumes \<open>netty_content_equals_ignore_case m netty_header_value_chunked\<close>
  shows \<open>coding_name m = m\<close> \<open>ci_equal m ''chunked''\<close>
proof -
  have lower: \<open>netty_to_lower_octet = lower_octet\<close>
    by (simp add: fun_eq_iff netty_to_lower_octet_def lower_octet_def)
  have ci: \<open>map lower_octet m = map lower_octet ''chunked''\<close>
    using assms by (simp add: netty_content_equals_ignore_case_def netty_header_value_chunked_def lower)
  show \<open>ci_equal m ''chunked''\<close> using ci by (simp add: ci_equal_def)
  have lower_chunked: \<open>map lower_octet ''chunked'' = ''chunked''\<close> by eval
  have chars: \<open>\<forall>c::octet. lower_octet c \<in> set ''chunked'' \<longrightarrow> c \<noteq> CHR 0x3B \<and> \<not> ows_octet c\<close>
    by eval
  have \<open>\<forall>c \<in> set m. c \<noteq> CHR 0x3B \<and> \<not> ows_octet c\<close>
  proof
    fix c assume \<open>c \<in> set m\<close>
    then have \<open>lower_octet c \<in> set (map lower_octet m)\<close> by simp
    then have \<open>lower_octet c \<in> set (map lower_octet ''chunked'')\<close> using ci by simp
    then have \<open>lower_octet c \<in> set ''chunked''\<close> using lower_chunked by simp
    then show \<open>c \<noteq> CHR 0x3B \<and> \<not> ows_octet c\<close> using chars by blast
  qed
  then show \<open>coding_name m = m\<close> by (simp add: coding_name_def takeWhile_eq_all_conv)
qed

theorem soundness_framing_bridge_te_last_chunked_implies_chunked_final:
  assumes \<open>netty_is_last_transfer_encoding_chunked_with True te_fields = Netty_returns True\<close>
  shows \<open>let ms = concat (map list_members te_fields) in ms \<noteq> [] \<and> ci_equal (coding_name (List.last ms)) ''chunked''\<close>
proof -
  have r: \<open>True = (let ms = soundness_framing_bridge_netty_te_pieces True te_fields in
    if ms = [] then False else netty_content_equals_ignore_case (List.last ms) netty_header_value_chunked)\<close>
    by (rule soundness_framing_bridge_te_fields_last_chunked[OF assms[unfolded netty_is_last_transfer_encoding_chunked_with_def]])
  then have \<open>soundness_framing_bridge_netty_te_pieces True te_fields \<noteq> []\<close>
    and \<open>netty_content_equals_ignore_case (List.last (soundness_framing_bridge_netty_te_pieces True te_fields)) netty_header_value_chunked\<close>
    by (auto simp: Let_def split: if_splits)
  with soundness_framing_bridge_chunked_piece_is_a_coding_name[of \<open>List.last (soundness_framing_bridge_netty_te_pieces True te_fields)\<close>]
  show ?thesis by (simp add: soundness_framing_bridge_te_codings_are_netty_pieces Let_def)
qed

section \<open>2. Looking up a field by name\<close>

text \<open>
  Netty looks fields up with @{const netty_headers_get_all} (ASCII-case-insensitive on the bytes); the profile with @{const field_values} (@{const ci_equal} on the octets).
  Both fold the case of A-Z only, so the two lookups return the same values in the same order.
\<close>

lemma soundness_framing_bridge_to_lower_byte: \<open>netty_to_lower_byte (netty_byte_of_octet c) = netty_byte_of_octet (lower_octet c)\<close>
proof -
  have \<open>\<forall>c::octet. netty_to_lower_byte (netty_byte_of_octet c) = netty_byte_of_octet (lower_octet c)\<close>
    unfolding netty_to_lower_byte_def netty_byte_of_octet_def lower_octet_def by eval
  then show ?thesis by blast
qed

lemma soundness_framing_bridge_byte_of_octet_inj: \<open>netty_byte_of_octet a = netty_byte_of_octet b \<Longrightarrow> a = b\<close>
  by (metis soundness_header_field_octet_of_byte_of_octet)

lemma soundness_framing_bridge_name_match:
  \<open>netty_ascii_string_equals_ignore_case (map netty_byte_of_octet n) (map netty_byte_of_octet t) \<longleftrightarrow> ci_equal n t\<close>
proof -
  have m: \<open>map netty_to_lower_byte (map netty_byte_of_octet n) = map netty_byte_of_octet (map lower_octet n)\<close> for n
    by (simp add: soundness_framing_bridge_to_lower_byte o_def)
  have \<open>inj netty_byte_of_octet\<close> by (rule injI) (rule soundness_framing_bridge_byte_of_octet_inj)
  then show ?thesis
    unfolding netty_ascii_string_equals_ignore_case_def ci_equal_def
    by (simp only: m inj_map_eq_map)
qed

lemma soundness_framing_bridge_get_all:
  \<open>netty_headers_get_all (soundness_header_stage_headers fs) (map netty_byte_of_octet t) = map snd (filter (\<lambda>nv. ci_equal (fst nv) t) fs)\<close>
  by (simp add: netty_headers_get_all_def soundness_header_stage_headers_def soundness_framing_bridge_name_match o_def filter_map)

lemma soundness_framing_bridge_ci_equal_lower: \<open>map lower_octet a = map lower_octet b \<Longrightarrow> ci_equal n a = ci_equal n b\<close>
  by (simp add: ci_equal_def)

lemma soundness_framing_bridge_transfer_encoding_values:
  \<open>netty_headers_get_all (soundness_header_stage_headers fs) netty_header_name_transfer_encoding = map snd (filter (\<lambda>nv. ci_equal (fst nv) ''Transfer-Encoding'') fs)\<close>
proof -
  have \<open>map lower_octet ''transfer-encoding'' = map lower_octet ''Transfer-Encoding''\<close> (is ?h) by eval
  then have h: ?h .
  show ?thesis
    unfolding netty_header_name_transfer_encoding_def netty_bytes_of_string_def
    by (subst soundness_framing_bridge_get_all) (simp only: soundness_framing_bridge_ci_equal_lower[OF h])
qed

lemma soundness_framing_bridge_content_length_values:
  \<open>netty_headers_get_all (soundness_header_stage_headers fs) netty_header_name_content_length = map snd (filter (\<lambda>nv. ci_equal (fst nv) ''Content-Length'') fs)\<close>
proof -
  have \<open>map lower_octet ''content-length'' = map lower_octet ''Content-Length''\<close> (is ?h) by eval
  then have h: ?h .
  show ?thesis
    unfolding netty_header_name_content_length_def netty_bytes_of_string_def
    by (subst soundness_framing_bridge_get_all) (simp only: soundness_framing_bridge_ci_equal_lower[OF h])
qed

section \<open>3. What the Transfer-Encoding decision says about the profile's codings\<close>

text \<open>
  The decoder accepts a Transfer-Encoding list only if @{const netty_is_last_transfer_encoding_chunked_in} returns @{const True} (so chunked is last and was not applied twice) and (AF-31)
  no piece is @{verbatim \<open>chunked\<close>} followed by parameters. The profile's rows R9112-6.3-04 (chunked final), R9112-7.1-04 (no chunked parameters) and the count of chunked codings of
  @{const es_profile_request_ok} follow. The values are @{const field_value}s: every octet at most 0x20 is SP or HTAB, so Netty's trim (everything at most 0x20) is the profile's OWS trim.
\<close>

definition soundness_framing_bridge_plain_values :: \<open>octet list list \<Rightarrow> bool\<close> where
  \<open>soundness_framing_bridge_plain_values vs \<longleftrightarrow> (\<forall>v \<in> set vs. \<forall>c \<in> set v. octet_code c \<le> 32 \<longrightarrow> ows_octet c)\<close>

definition soundness_framing_bridge_is_chunked_coding :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>soundness_framing_bridge_is_chunked_coding m \<longleftrightarrow> ci_equal (coding_name m) ''chunked''\<close>

lemma soundness_framing_bridge_lower_eq: \<open>netty_to_lower_octet = lower_octet\<close>
  by (simp add: fun_eq_iff netty_to_lower_octet_def lower_octet_def)

lemma soundness_framing_bridge_ncei_iff: \<open>netty_content_equals_ignore_case m netty_header_value_chunked \<longleftrightarrow> ci_equal m ''chunked''\<close>
  by (simp add: netty_content_equals_ignore_case_def netty_header_value_chunked_def ci_equal_def soundness_framing_bridge_lower_eq)

lemma soundness_framing_bridge_split_chars:
  \<open>\<forall>p \<in> set (netty_split_quote_aware q e cur s). \<forall>c \<in> set p. c \<in> set cur \<or> c \<in> set s\<close>
proof (induction s arbitrary: q e cur)
  case Nil
  then show ?case by simp
next
  case (Cons x s)
  note IH = Cons.IH
  have shift: \<open>\<forall>p \<in> set (netty_split_quote_aware q' e' (x # cur) s). \<forall>c \<in> set p. c \<in> set cur \<or> c = x \<or> c \<in> set s\<close> for q' e'
    using IH[of q' e' \<open>x # cur\<close>] by auto
  have fresh: \<open>\<forall>p \<in> set (netty_split_quote_aware q' False [] s). \<forall>c \<in> set p. c \<in> set s\<close> for q'
    using IH[of q' False \<open>[]\<close>] by auto
  show ?case
  proof (cases e)
    case True
    then show ?thesis using shift[of q False] by simp
  next
    case e: False
    show ?thesis
    proof (cases \<open>q \<and> x = CHR 0x5C\<close>)
      case True
      then show ?thesis using shift[of q True] e by simp
    next
      case nb: False
      show ?thesis
      proof (cases \<open>x = CHR 0x22\<close>)
        case True
        then show ?thesis using shift[of \<open>\<not> q\<close> False] e nb by simp
      next
        case nq: False
        show ?thesis
        proof (cases \<open>x = CHR 0x2C \<and> \<not> q\<close>)
          case True
          then show ?thesis using fresh e nb nq by simp
        next
          case nc: False
          then show ?thesis using shift[of q False] e nb nq nc by auto
        qed
      qed
    qed
  qed
qed

lemma soundness_framing_bridge_dropWhile_cong: \<open>\<forall>x \<in> set xs. P x = Q x \<Longrightarrow> dropWhile P xs = dropWhile Q xs\<close>
  by (induction xs) auto

lemma soundness_framing_bridge_string_trim_eq_trim_ows:
  assumes \<open>\<forall>c \<in> set p. octet_code c \<le> 32 \<longrightarrow> ows_octet c\<close>
  shows \<open>netty_string_trim p = netty_trim_ows p\<close>
proof -
  have o: \<open>ows_octet c = (c = CHR 0x20 \<or> c = CHR 0x09)\<close> for c by (simp add: ows_octet_def)
  have small: \<open>\<forall>c::octet. (c = CHR 0x20 \<or> c = CHR 0x09) \<longrightarrow> octet_code c \<le> 32\<close> by eval
  have eq: \<open>\<forall>c \<in> set p. (octet_code c \<le> 32) = (c = CHR 0x20 \<or> c = CHR 0x09)\<close>
  proof
    fix c assume \<open>c \<in> set p\<close>
    with assms have \<open>octet_code c \<le> 32 \<longrightarrow> ows_octet c\<close> by blast
    then show \<open>(octet_code c \<le> 32) = (c = CHR 0x20 \<or> c = CHR 0x09)\<close> using o[of c] small by blast
  qed
  have d1: \<open>dropWhile (\<lambda>c. octet_code c \<le> 32) p = dropWhile (\<lambda>c. c = CHR 0x20 \<or> c = CHR 0x09) p\<close>
    by (rule soundness_framing_bridge_dropWhile_cong) (use eq in blast)
  have d2: \<open>dropWhile (\<lambda>c. octet_code c \<le> 32) (rev (dropWhile (\<lambda>c. c = CHR 0x20 \<or> c = CHR 0x09) p))
    = dropWhile (\<lambda>c. c = CHR 0x20 \<or> c = CHR 0x09) (rev (dropWhile (\<lambda>c. c = CHR 0x20 \<or> c = CHR 0x09) p))\<close>
    by (rule soundness_framing_bridge_dropWhile_cong) (use eq in \<open>auto dest: set_dropWhileD\<close>)
  show ?thesis
    by (simp only: netty_string_trim_def netty_trim_ows_def Let_def d1) (simp only: d2)
qed

definition soundness_framing_bridge_chunked_pieces_plain :: \<open>octet list list \<Rightarrow> bool\<close> where
  \<open>soundness_framing_bridge_chunked_pieces_plain ps \<longleftrightarrow> (\<forall>m \<in> set ps. m \<noteq> [] \<longrightarrow> soundness_framing_bridge_is_chunked_coding m \<longrightarrow> coding_name m = m)\<close>

lemma soundness_framing_bridge_pieces_chunked_at_most_once:
  assumes \<open>netty_te_chunked_pieces ps seen lst = Netty_returns (seen', lst')\<close> \<open>soundness_framing_bridge_chunked_pieces_plain ps\<close>
  shows \<open>(if seen then 1 else 0) + length (filter soundness_framing_bridge_is_chunked_coding (filter (\<lambda>p. p \<noteq> []) ps)) \<le> 1
    \<and> seen' = (seen \<or> filter soundness_framing_bridge_is_chunked_coding (filter (\<lambda>p. p \<noteq> []) ps) \<noteq> [])\<close>
  using assms
proof (induction ps arbitrary: seen lst)
  case Nil
  then show ?case by simp
next
  case (Cons m ps)
  have plain_ps: \<open>soundness_framing_bridge_chunked_pieces_plain ps\<close> using Cons.prems(2) by (simp add: soundness_framing_bridge_chunked_pieces_plain_def)
  show ?case
  proof (cases \<open>m = []\<close>)
    case True
    then show ?thesis using Cons.IH[OF _ plain_ps] Cons.prems(1) by simp
  next
    case nonempty: False
    show ?thesis
    proof (cases \<open>netty_content_equals_ignore_case m netty_header_value_chunked\<close>)
      case True
      then have ch: \<open>soundness_framing_bridge_is_chunked_coding m\<close>
        using soundness_framing_bridge_chunked_piece_is_a_coding_name(1)[of m] soundness_framing_bridge_ncei_iff soundness_framing_bridge_chunked_piece_is_a_coding_name(2)[of m]
        by (simp add: soundness_framing_bridge_is_chunked_coding_def)
      from True nonempty Cons.prems(1) have \<open>\<not> seen\<close> by (auto split: if_splits)
      with True nonempty Cons.prems(1) have rest: \<open>netty_te_chunked_pieces ps True True = Netty_returns (seen', lst')\<close> by simp
      show ?thesis using Cons.IH[OF rest plain_ps] ch nonempty \<open>\<not> seen\<close> by simp
    next
      case False
      then have nch: \<open>\<not> soundness_framing_bridge_is_chunked_coding m\<close>
        using Cons.prems(2) nonempty soundness_framing_bridge_ncei_iff
        by (auto simp: soundness_framing_bridge_chunked_pieces_plain_def soundness_framing_bridge_is_chunked_coding_def)
      from False nonempty Cons.prems(1) have rest: \<open>netty_te_chunked_pieces ps seen False = Netty_returns (seen', lst')\<close> by simp
      show ?thesis using Cons.IH[OF rest plain_ps] nch nonempty by simp
    qed
  qed
qed

lemma soundness_framing_bridge_fields_chunked_at_most_once:
  assumes \<open>netty_te_chunked_fields qa vs seen lst = Netty_returns r\<close>
    \<open>\<forall>v \<in> set vs. soundness_framing_bridge_chunked_pieces_plain (map netty_trim_ows (netty_te_split qa v))\<close>
  shows \<open>(if seen then 1 else 0) + length (filter soundness_framing_bridge_is_chunked_coding (soundness_framing_bridge_netty_te_pieces qa vs)) \<le> 1\<close>
  using assms
proof (induction vs arbitrary: seen lst)
  case Nil
  then show ?case by (simp add: soundness_framing_bridge_netty_te_pieces_def)
next
  case (Cons v vs)
  obtain seen1 last1 where pieces:
    \<open>netty_te_chunked_pieces (map netty_trim_ows (netty_te_split qa v)) seen lst = Netty_returns (seen1, last1)\<close>
    and rest: \<open>netty_te_chunked_fields qa vs seen1 last1 = Netty_returns r\<close>
  proof (cases \<open>netty_te_chunked_pieces (map netty_trim_ows (netty_te_split qa v)) seen lst\<close>)
    case (Netty_throws e)
    then show ?thesis using Cons.prems(1) by simp
  next
    case (Netty_returns p)
    then show ?thesis using Cons.prems(1) that[of \<open>fst p\<close> \<open>snd p\<close>] by simp
  qed
  have plain1: \<open>soundness_framing_bridge_chunked_pieces_plain (map netty_trim_ows (netty_te_split qa v))\<close> using Cons.prems(2) by simp
  note P = soundness_framing_bridge_pieces_chunked_at_most_once[OF pieces plain1]
  note IH = Cons.IH[OF rest] Cons.prems(2)
  define A where \<open>A = filter (\<lambda>p. p \<noteq> []) (map netty_trim_ows (netty_te_split qa v))\<close>
  have eq: \<open>soundness_framing_bridge_netty_te_pieces qa (v # vs) = A @ soundness_framing_bridge_netty_te_pieces qa vs\<close>
    by (simp add: soundness_framing_bridge_netty_te_pieces_def A_def)
  have IH': \<open>(if seen1 then 1 else 0) + length (filter soundness_framing_bridge_is_chunked_coding (soundness_framing_bridge_netty_te_pieces qa vs)) \<le> 1\<close>
    using IH by simp
  from P have P1: \<open>(if seen then 1 else 0) + length (filter soundness_framing_bridge_is_chunked_coding A) \<le> 1\<close>
    and P2: \<open>seen1 = (seen \<or> filter soundness_framing_bridge_is_chunked_coding A \<noteq> [])\<close> by (simp_all add: A_def)
  show ?case
    using P1 P2 IH' unfolding eq
    by (cases seen; cases \<open>filter soundness_framing_bridge_is_chunked_coding A = []\<close>) (simp_all add: length_greater_0_conv)
qed


lemma soundness_framing_bridge_ows_iff: \<open>ows_octet c = (c = CHR 0x20 \<or> c = CHR 0x09)\<close>
  by (simp add: ows_octet_def)

lemma soundness_framing_bridge_te_pieces_plain_of_no_parameters:
  assumes \<open>netty_fix_quoted_transfer_coding fixes\<close> \<open>netty_fix_transfer_encoding_chunked_parameters fixes\<close>
    \<open>soundness_framing_bridge_plain_values tes\<close> \<open>\<not> netty_te_has_chunked_parameters fixes tes\<close>
  shows \<open>\<forall>v \<in> set tes. soundness_framing_bridge_chunked_pieces_plain (map netty_trim_ows (netty_te_split True v))\<close>
proof (intro ballI)
  fix v assume v: \<open>v \<in> set tes\<close>
  show \<open>soundness_framing_bridge_chunked_pieces_plain (map netty_trim_ows (netty_te_split True v))\<close>
    unfolding soundness_framing_bridge_chunked_pieces_plain_def
  proof (intro ballI impI)
    fix m assume m: \<open>m \<in> set (map netty_trim_ows (netty_te_split True v))\<close> and ne: \<open>m \<noteq> []\<close> and ch: \<open>soundness_framing_bridge_is_chunked_coding m\<close>
    from m obtain p where p: \<open>p \<in> set (netty_te_split True v)\<close> and mp: \<open>m = netty_trim_ows p\<close> by auto
    have chars: \<open>\<forall>c \<in> set p. c \<in> set v\<close>
      using soundness_framing_bridge_split_chars[of False False \<open>[]\<close> v] p by (auto simp: netty_te_split_def)
    have plain_p: \<open>\<forall>c \<in> set p. octet_code c \<le> 32 \<longrightarrow> ows_octet c\<close>
      using chars assms(3) v by (auto simp: soundness_framing_bridge_plain_values_def)
    have trim: \<open>netty_string_trim p = m\<close> using soundness_framing_bridge_string_trim_eq_trim_ows[OF plain_p] mp by simp
    show \<open>coding_name m = m\<close>
    proof (rule ccontr)
      assume neq: \<open>coding_name m \<noteq> m\<close>
      have name: \<open>takeWhile (\<lambda>c. c \<noteq> CHR 0x3B \<and> c \<noteq> CHR 0x20 \<and> c \<noteq> CHR 0x09) m = coding_name m\<close>
        by (simp add: coding_name_def soundness_framing_bridge_ows_iff)
      have id: \<open>coding_name m @ dropWhile (\<lambda>c. c \<noteq> CHR 0x3B \<and> \<not> ows_octet c) m = m\<close>
        by (simp add: coding_name_def)
      have shorter: \<open>length (coding_name m) < length m\<close>
      proof (rule ccontr)
        assume \<open>\<not> length (coding_name m) < length m\<close>
        then have dr: \<open>dropWhile (\<lambda>c. c \<noteq> CHR 0x3B \<and> \<not> ows_octet c) m = []\<close>
          using id by (metis append_Nil2 length_append less_add_same_cancel1 length_greater_0_conv not_less)
        then show False by (metis append_Nil2 dr id neq)
      qed
      have \<open>netty_chunked_with_parameters_piece (netty_string_trim p)\<close>
        using ch shorter name trim
        by (simp add: netty_chunked_with_parameters_piece_def Let_def soundness_framing_bridge_is_chunked_coding_def netty_content_equals_def soundness_framing_bridge_ncei_iff)
      with assms(1,2) p v have \<open>netty_te_has_chunked_parameters fixes tes\<close>
        by (auto simp: netty_te_has_chunked_parameters_def)
      with assms(4) show False by blast
    qed
  qed
qed

theorem soundness_framing_bridge_te_decision_facts:
  assumes \<open>netty_fix_quoted_transfer_coding fixes\<close> \<open>netty_fix_transfer_encoding_chunked_parameters fixes\<close>
    \<open>soundness_framing_bridge_plain_values tes\<close> \<open>\<not> netty_te_has_chunked_parameters fixes tes\<close>
    \<open>netty_is_last_transfer_encoding_chunked_in fixes tes = Netty_returns True\<close>
  shows \<open>(let ms = concat (map list_members tes) in ms \<noteq> [] \<and> ci_equal (coding_name (List.last ms)) ''chunked'')
    \<and> length (filter soundness_framing_bridge_is_chunked_coding (concat (map list_members tes))) \<le> 1
    \<and> (\<forall>m \<in> set (concat (map list_members tes)). \<not> (soundness_framing_bridge_is_chunked_coding m \<and> has_parameters m))\<close>
proof -
  have last: \<open>netty_is_last_transfer_encoding_chunked_with True tes = Netty_returns True\<close>
    using assms(1,5) by (simp add: netty_is_last_transfer_encoding_chunked_in_def)
  have plain: \<open>\<forall>v \<in> set tes. soundness_framing_bridge_chunked_pieces_plain (map netty_trim_ows (netty_te_split True v))\<close>
    by (rule soundness_framing_bridge_te_pieces_plain_of_no_parameters[OF assms(1-4)])
  have count: \<open>length (filter soundness_framing_bridge_is_chunked_coding (soundness_framing_bridge_netty_te_pieces True tes)) \<le> 1\<close>
    using soundness_framing_bridge_fields_chunked_at_most_once[of True tes False False True] plain last
    by (simp add: netty_is_last_transfer_encoding_chunked_with_def)
  have no_params: \<open>\<forall>m \<in> set (soundness_framing_bridge_netty_te_pieces True tes). \<not> (soundness_framing_bridge_is_chunked_coding m \<and> has_parameters m)\<close>
  proof (intro ballI notI)
    fix m assume m: \<open>m \<in> set (soundness_framing_bridge_netty_te_pieces True tes)\<close> and \<open>soundness_framing_bridge_is_chunked_coding m \<and> has_parameters m\<close>
    then obtain v where v: \<open>v \<in> set tes\<close> and mm: \<open>m \<in> set (map netty_trim_ows (netty_te_split True v))\<close> and ne: \<open>m \<noteq> []\<close>
      by (auto simp: soundness_framing_bridge_netty_te_pieces_def)
    from plain v mm ne \<open>soundness_framing_bridge_is_chunked_coding m \<and> has_parameters m\<close>
    show False
      by (auto simp: soundness_framing_bridge_chunked_pieces_plain_def has_parameters_def)
  qed
  have \<open>let ms = concat (map list_members tes) in ms \<noteq> [] \<and> ci_equal (coding_name (List.last ms)) ''chunked''\<close>
    by (rule soundness_framing_bridge_te_last_chunked_implies_chunked_final[OF last])
  then show ?thesis using count no_params by (simp add: soundness_framing_bridge_te_codings_are_netty_pieces)
qed


section \<open>4. Field values are plain, Content-Length is a decimal number\<close>

lemma soundness_framing_bridge_plain_of_field_values:
  assumes \<open>\<forall>nv \<in> set fs. snd nv \<in> lang field_value\<close>
  shows \<open>soundness_framing_bridge_plain_values (map snd fs)\<close>
proof -
  have \<open>\<forall>c::octet. soundness_header_field_value_octet c \<longrightarrow> octet_code c \<le> 32 \<longrightarrow> ows_octet c\<close>
    unfolding soundness_header_field_value_octet_def ows_octet_def by eval
  then show ?thesis
    using assms octets_satisfy_lang[OF soundness_header_field_field_value_octets] by (force simp: soundness_framing_bridge_plain_values_def)
qed

lemma soundness_framing_bridge_content_length_lang_iff:
  \<open>s \<in> lang Content_Length \<longleftrightarrow> s \<noteq> [] \<and> list_all netty_character_is_digit s\<close>
proof -
  have single: \<open>w \<in> lang DIGIT \<Longrightarrow> \<exists>c. w = [c]\<close> for w by (auto simp: DIGIT_def)
  have digit: \<open>[c] \<in> lang DIGIT \<longleftrightarrow> netty_character_is_digit c\<close> for c
    by (auto simp: DIGIT_def netty_character_is_digit_def)
  show ?thesis
    using lang_Plus1_singletons[of DIGIT s, OF single] digit
    by (simp add: Content_Length_def list_all_iff)
qed

lemma soundness_framing_bridge_digits_fold:
  assumes \<open>list_all netty_character_is_digit ds\<close>
  shows \<open>foldl (\<lambda>acc c. acc * 10 + int (octet_code c - 48)) (int a) ds = int (foldl (\<lambda>a c. 10 * a + (octet_code c - 0x30)) a ds)\<close>
  using assms
proof (induction ds arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons d ds)
  have \<open>int a * 10 + int (octet_code d - 48) = int (10 * a + (octet_code d - 48))\<close> by simp
  then show ?case using Cons.IH[of \<open>10 * a + (octet_code d - 48)\<close>] Cons.prems by (simp add: mult.commute)
qed

lemma soundness_framing_bridge_content_length_value:
  assumes \<open>list_all netty_character_is_digit f\<close> \<open>f \<noteq> []\<close> \<open>netty_long_parse_long f = Netty_returns c\<close>
  shows \<open>c = int (decimal_value f) \<and> c \<le> 2 ^ 63 - 1\<close>
proof -
  obtain d ds where f: \<open>f = d # ds\<close> using assms(2) by (cases f) auto
  have d: \<open>d \<noteq> CHR 0x2D \<and> d \<noteq> CHR 0x2B\<close>
    using assms(1) f by (auto simp: netty_character_is_digit_def octet_code_def)
  then have \<open>netty_parse_long_digits f False = Netty_returns c\<close>
    using assms(3) f by (simp add: netty_long_parse_long_def)
  then show ?thesis
    using soundness_framing_bridge_digits_fold[OF assms(1), of 0]
    by (auto simp: netty_parse_long_digits_def decimal_value_def split: if_splits)
qed

lemma soundness_framing_bridge_split_commas_digits:
  assumes \<open>list_all netty_character_is_digit s\<close>
  shows \<open>split_commas_state False False cur s = [rev cur @ s]\<close>
  using assms
proof (induction s arbitrary: cur)
  case Nil
  then show ?case by simp
next
  case (Cons x s)
  have \<open>x \<noteq> CHR 0x22 \<and> x \<noteq> CHR 0x2C\<close>
    using Cons.prems by (auto simp: netty_character_is_digit_def octet_code_def)
  then show ?case using Cons.IH[of \<open>x # cur\<close>] Cons.prems by simp
qed

lemma soundness_framing_bridge_dropWhile_none: \<open>\<forall>x \<in> set xs. \<not> P x \<Longrightarrow> dropWhile P xs = xs\<close>
  by (induction xs) auto

lemma soundness_framing_bridge_list_members_digits:
  assumes \<open>list_all netty_character_is_digit f\<close> \<open>f \<noteq> []\<close>
  shows \<open>list_members f = [f]\<close>
proof -
  have trim: \<open>netty_trim_ows f = f\<close>
  proof -
    have nows: \<open>\<forall>c \<in> set f. \<not> (c = CHR 0x20 \<or> c = CHR 0x09)\<close>
      using assms(1) by (auto simp: list_all_iff netty_character_is_digit_def octet_code_def)
    have a: \<open>dropWhile (\<lambda>c. c = CHR 0x20 \<or> c = CHR 0x09) f = f\<close>
      using nows by (rule soundness_framing_bridge_dropWhile_none)
    have b: \<open>dropWhile (\<lambda>c. c = CHR 0x20 \<or> c = CHR 0x09) (rev f) = rev f\<close>
      using nows by (intro soundness_framing_bridge_dropWhile_none) simp
    show ?thesis by (simp add: netty_trim_ows_def a b)
  qed
  show ?thesis
    using assms(2) by (simp add: list_members_def soundness_framing_bridge_split_commas_digits[OF assms(1)] soundness_framing_bridge_trim_ows_agrees trim)
qed


section \<open>5. The decoder's framing decision is the profile's framing rows\<close>

text \<open>
  @{const soundness_decoded_head_framing} is what @{text decode_read_header_sound} proves about the header block the decoder accepted. Read against the profile's view
  @{text req} of the same field lines (@{text \<open>req_fields req\<close>} are the decoder's headers), it gives the framing rows of the selection (R9112-6.3-02 / 6.1-12 both fields,
  6.3-04 chunked final, 6.3-05 valid Content-Length, 7.1-04 chunked parameters), the count of chunked codings, and the body framing: chunked with a Transfer-Encoding, else the
  Content-Length value, else no body. The decoder's @{text c} is the Content-Length it will read; @{text \<open>-1\<close>} when there is no Content-Length field.
\<close>

lemma soundness_framing_bridge_plain_mono: \<open>soundness_framing_bridge_plain_values vs \<Longrightarrow> set ws \<subseteq> set vs \<Longrightarrow> soundness_framing_bridge_plain_values ws\<close>
  by (auto simp: soundness_framing_bridge_plain_values_def)

theorem soundness_framing_bridge_profile_framing:
  assumes \<open>netty_fix_quoted_transfer_coding fixes\<close> \<open>netty_fix_transfer_encoding_chunked_parameters fixes\<close>
    \<open>\<not> CL_list_of_equal_values cfg\<close>
    \<open>\<forall>nv \<in> set (req_fields req). snd nv \<in> lang field_value\<close>
    \<open>soundness_decoded_head_framing fixes m (soundness_header_stage_headers (req_fields req)) c\<close>
    \<open>netty_hv_identity (netty_rl_version (netty_req_line m)) = Netty_http_1_1_constant \<Longrightarrow> req_version req = ''HTTP/1.1''\<close>
    \<open>netty_rl_method (netty_req_line m) = req_method req\<close>
  shows \<open>\<not> pred_R9112_6_3_02 cfg req \<and> \<not> pred_R9112_6_1_12 cfg req \<and> \<not> pred_R9112_6_3_04 cfg req \<and> \<not> pred_R9112_6_3_05 cfg req
      \<and> \<not> pred_R9112_7_1_04 cfg req
      \<and> length (filter (\<lambda>m. ci_equal (coding_name m) ''chunked'') (te_codings req)) \<le> 1
      \<and> (if field_values req ''Transfer-Encoding'' \<noteq> [] then body_framing cfg req = Chunked_framing
         else if c = - 1 then body_framing cfg req = No_body
         else body_framing cfg req = Content_length (nat c) \<and> c < 2 ^ 63)
      \<and> (req_method req = ''CONNECT'' \<longrightarrow> \<not> declares_content cfg req)\<close>
proof -
  let ?TE = \<open>field_values req ''Transfer-Encoding''\<close>
  let ?CL = \<open>field_values req ''Content-Length''\<close>
  have TE: \<open>netty_headers_get_all (soundness_header_stage_headers (req_fields req)) netty_header_name_transfer_encoding = ?TE\<close>
    by (simp add: soundness_framing_bridge_transfer_encoding_values field_values_def)
  have CL: \<open>netty_headers_get_all (soundness_header_stage_headers (req_fields req)) netty_header_name_content_length = ?CL\<close>
    by (simp add: soundness_framing_bridge_content_length_values field_values_def)
  note d = assms(5)[unfolded soundness_decoded_head_framing_def Let_def TE CL]
  have plain_all: \<open>soundness_framing_bridge_plain_values (map snd (req_fields req))\<close> by (rule soundness_framing_bridge_plain_of_field_values[OF assms(4)])
  have plainTE: \<open>soundness_framing_bridge_plain_values ?TE\<close>
    by (rule soundness_framing_bridge_plain_mono[OF plain_all]) (auto simp: field_values_def)
  have cl_nonempty_digits: \<open>?CL = [f] \<Longrightarrow> list_all netty_character_is_digit f \<Longrightarrow> netty_long_parse_long f = Netty_returns c \<Longrightarrow> f \<noteq> []\<close> for f
    by (auto simp: netty_long_parse_long_def)
  show ?thesis
  proof (cases \<open>?TE = []\<close>)
    case False
    from d False have ver: \<open>netty_hv_identity (netty_rl_version (netty_req_line m)) = Netty_http_1_1_constant\<close>
      and cl0: \<open>?CL = []\<close>
      and last: \<open>netty_is_last_transfer_encoding_chunked_in fixes ?TE = Netty_returns True\<close>
      and noparams: \<open>\<not> netty_te_has_chunked_parameters fixes ?TE\<close>
      and conn: \<open>netty_rl_method (netty_req_line m) = ''CONNECT'' \<longrightarrow> False\<close> by auto
    note facts = soundness_framing_bridge_te_decision_facts[OF assms(1,2) plainTE noparams last, unfolded soundness_framing_bridge_is_chunked_coding_def]
    have final: \<open>chunked_is_final req\<close>
      using facts by (simp add: chunked_is_final_def te_codings_def Let_def)
    have h11: \<open>http11_semantics req\<close>
      using assms(6)[OF ver] by (simp add: http11_semantics_def ver_major_def ver_minor_def octet_code_def)
    have count: \<open>length (filter (\<lambda>m. ci_equal (coding_name m) ''chunked'') (te_codings req)) \<le> 1\<close>
      using facts by (simp add: te_codings_def soundness_framing_bridge_is_chunked_coding_def)
    have noparam: \<open>\<not> pred_R9112_7_1_04 cfg req\<close>
      using facts by (auto simp: pred_R9112_7_1_04_def te_codings_def soundness_framing_bridge_is_chunked_coding_def)
    show ?thesis
      using False cl0 final h11 count noparam conn assms(7)
      by (simp add: pred_R9112_6_3_02_def pred_R9112_6_1_12_def pred_R9112_6_3_04_def pred_R9112_6_3_05_def body_framing_def)
  next
    case True
    have codings: \<open>te_codings req = []\<close> by (simp add: te_codings_def True)
    have common: \<open>\<not> pred_R9112_6_3_02 cfg req \<and> \<not> pred_R9112_6_1_12 cfg req \<and> \<not> pred_R9112_6_3_04 cfg req \<and> \<not> pred_R9112_7_1_04 cfg req
        \<and> length (filter (\<lambda>m. ci_equal (coding_name m) ''chunked'') (te_codings req)) \<le> 1\<close>
      by (simp add: True codings pred_R9112_6_3_02_def pred_R9112_6_1_12_def pred_R9112_6_3_04_def pred_R9112_7_1_04_def)
    show ?thesis
    proof (cases \<open>?CL = []\<close>)
      case cl0: True
      with d True have c: \<open>c = - 1\<close> by auto
      have invalid: \<open>\<not> content_length_valid cfg req\<close>
        using cl0 assms(3) by (simp add: content_length_valid_def)
      show ?thesis
        using common True cl0 c invalid by (simp add: pred_R9112_6_3_05_def body_framing_def declares_content_def)
    next
      case cl1: False
      with d True obtain f where f: \<open>?CL = [f]\<close> \<open>list_all netty_character_is_digit f\<close> \<open>netty_long_parse_long f = Netty_returns c\<close> \<open>0 \<le> c\<close>
        by auto
      have ne: \<open>f \<noteq> []\<close> using cl_nonempty_digits f(1-3) by blast
      note val = soundness_framing_bridge_content_length_value[OF f(2) ne f(3)]
      have valid: \<open>content_length_valid cfg req\<close>
        using f ne by (simp add: content_length_valid_def soundness_framing_bridge_content_length_lang_iff)
      have cv: \<open>content_length_value req = decimal_value f\<close>
        using f(1) soundness_framing_bridge_list_members_digits[OF f(2) ne] by (simp add: content_length_value_def)
      have nat: \<open>nat c = decimal_value f\<close> using val by simp
      have lt: \<open>c < 2 ^ 63\<close> using val by simp
      have conn: \<open>netty_rl_method (netty_req_line m) = ''CONNECT'' \<longrightarrow> c \<le> 0\<close> using d True by auto
      have cl_ne: \<open>c \<noteq> - 1\<close> using f(4) by auto
      show ?thesis
        using common True valid cv nat lt cl_ne conn assms(7) val f(1)
        by (auto simp: pred_R9112_6_3_05_def body_framing_def declares_content_def)
    qed
  qed
qed

section \<open>6. The request line carries the words of the start line\<close>

text \<open>
  @{const netty_request_decoder_create_message} keeps the method and the target as they were cut from the line, and the version is the interned
  @{text HTTP_1_1} object exactly for the text @{text \<open>HTTP/1.1\<close>} (AF-06). This links the request line of the decoder to the words the profile parses.
\<close>

lemma create_message_words:
  assumes \<open>netty_fix_http_version fixes\<close> \<open>netty_request_decoder_create_message fixes (w0, w1, w2) = Netty_returns rl\<close>
  shows \<open>netty_rl_method rl = w0 \<and> netty_rl_uri rl = w1 \<and>
    (netty_hv_identity (netty_rl_version rl) = Netty_http_1_1_constant \<longleftrightarrow> w2 = ''HTTP/1.1'')\<close>
proof -
  from assms(2) obtain rl0 where cm: \<open>netty_create_message fixes (w0, w1, w2) = Netty_returns rl0\<close>
    and rl: \<open>rl = rl0\<close>
    by (cases \<open>netty_create_message fixes (w0, w1, w2)\<close>)
       (auto simp: netty_request_decoder_create_message_def netty_bind_def split: if_splits netty_result.splits)
  from cm obtain v where v: \<open>netty_http_version_value_of fixes w2 = Netty_returns v\<close>
    by (cases \<open>netty_http_version_value_of fixes w2\<close>) (auto simp: netty_create_message_def netty_bind_def)
  from cm v obtain mt where mt: \<open>netty_http_method_value_of w0 = Netty_returns mt\<close>
    by (cases \<open>netty_http_method_value_of w0\<close>) (auto simp: netty_create_message_def netty_bind_def)
  from mt have mt0: \<open>mt = w0\<close>
    by (auto simp: netty_http_method_value_of_def netty_http_method_new_def netty_bind_def split: if_splits option.splits)
  from cm v mt have \<open>rl0 = \<lparr> netty_rl_method = mt, netty_rl_uri = w1, netty_rl_version = v \<rparr>\<close>
    by (auto simp: netty_create_message_def netty_bind_def split: option.splits)
  moreover from v assms(1) have \<open>netty_hv_identity v = Netty_http_1_1_constant \<longleftrightarrow> w2 = ''HTTP/1.1''\<close>
    by (auto simp: netty_http_version_value_of_def netty_http_version_value_of_assumed_fix_af_06_def netty_http_version_version0_def
        netty_http_1_1_def netty_http_1_0_def split: if_splits)
  ultimately show ?thesis using rl mt0 by simp
qed

end
