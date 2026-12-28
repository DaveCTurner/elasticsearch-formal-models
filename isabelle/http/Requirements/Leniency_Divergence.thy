theory Leniency_Divergence
  imports Connection_Trace Bare_LF_Stream
begin

text \<open>
  Overview (conformance/PLAN.md step B6, the desynchronisation-risk family). RFC 9112 Section 2.2 lets a recipient be lenient about a few malformed constructs, and RFC 9110 Section 11.2
  warns: ``Request smuggling ([Linhart]) is a technique that exploits differences in protocol parsing among various recipients to hide additional requests (or alter a request) within an
  apparently harmless request.'' Two servers that differ only in their leniency can therefore read the same octets as different requests.

  This theory defines the framing outcome of a stream (malformed, incomplete or a complete request with its length), and calls a stream divergent across a family of configurations when two
  members give different outcomes. Results, all for the family of the seven @{text normalise} leniency flags (128 combinations):
  \<^item> conservativity: a stream that is not malformed for the strict configuration has the same outcome under every leniency (per flag, then combined);
  \<^item> hence divergent implies strict-malformed, and divergent implies a per-flag trigger is present in the head (soundness; the trigger set over-approximates);
  \<^item> a trace predicate: a divergent input must get a 4xx response and be closed, with its relation to C1;
  \<^item> three machine-checked divergence examples and a taxonomy (one-flag, mixed-acceptance, interaction classes) found by evaluation.

  The inventory of axes at the end states which axes are covered and which are only listed.
\<close>

section \<open>Blindness of the checks to the leniency flags\<close>

lemma semantic_check_ignores_leniency:
  assumes \<open>(rq, Semantic pred) \<in> set requirement_table\<close>
  shows \<open>pred (cfg\<lparr>lenient := lenient_flags\<rparr>) req = pred cfg req\<close>
  using assms
  unfolding requirement_table_def
  by (auto simp: pred_R9112_3_02_def pred_R9112_3_03_def pred_R9112_3_2_06_def pred_R9112_6_1_09_def
      pred_R9112_6_3_02_def pred_R9112_6_3_04_def pred_R9112_6_3_05_def pred_R9112_7_1_02_def
      pred_R9112_7_1_04_def pred_R9112_7_2_01_def pred_R9110_6_2_06_def pred_R9110_7_1_01_def
      pred_R9110_9_3_6_02_def pred_R9112_3_3_01_def pred_R9112_6_1_12_def pred_R9112_6_3_11_def
      pred_R9112_7_1_1_02_def pred_R9110_4_2_1_02_def pred_R9110_4_2_2_02_def pred_R9110_4_2_4_02_def
      pred_R9110_6_2_07_def pred_R9110_9_1_02_def pred_R9110_9_3_1_01_def pred_R9110_9_3_2_03_def
      pred_R9110_9_3_5_01_def pred_R9110_10_1_1_04a_def content_length_valid_def declares_content_def
      chunk_framing_ok_def)

section \<open>Messages that no flag touches\<close>

definition rendered_head :: \<open>octet list list \<Rightarrow> octet list\<close> where
  \<open>rendered_head ls = concat (map (\<lambda>l. l @ crlf_octets) ls) @ crlf_octets\<close>

definition inert_head :: \<open>octet list list \<Rightarrow> bool\<close> where
  \<open>inert_head ls \<longleftrightarrow>
    ls \<noteq> [] \<and> lenient_start_line (hd ls) = hd ls \<and>
    (\<forall>l \<in> set ls. l \<noteq> [] \<and> cr_octet \<notin> set l \<and> lf_octet \<notin> set l \<and> nul_octet \<notin> set l) \<and>
    (\<forall>l \<in> set (tl ls). \<not> starts_ws l)\<close>

lemma take_line_inert:
  assumes \<open>lf_octet \<notin> set l\<close>
  shows \<open>take_line lf acc (l @ crlf_octets @ w) = Some (rev acc @ l, w)\<close>
  using assms
proof (induction l arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons c l)
  then have \<open>c \<noteq> lf_octet\<close> \<open>lf_octet \<notin> set l\<close> by auto
  with Cons.IH show ?case by simp
qed

lemma split_head_inert:
  assumes \<open>\<forall>l \<in> set ls. l \<noteq> [] \<and> lf_octet \<notin> set l\<close> \<open>length ls < n\<close>
  shows \<open>split_head_n n lf (rendered_head ls @ body) = Some (ls, body)\<close>
  using assms
proof (induction ls arbitrary: n)
  case Nil
  then obtain m where \<open>n = Suc m\<close> by (cases n) simp_all
  with take_line_inert[of \<open>[]\<close> lf \<open>[]\<close> body] show ?case by (simp add: rendered_head_def)
next
  case (Cons line ls)
  then obtain m where n: \<open>n = Suc m\<close> by (cases n) simp_all
  from Cons.prems have line: \<open>line \<noteq> []\<close> \<open>lf_octet \<notin> set line\<close> by simp_all
  have \<open>rendered_head (line # ls) @ body = line @ crlf_octets @ (rendered_head ls @ body)\<close>
    by (simp add: rendered_head_def)
  with take_line_inert[OF line(2), of lf \<open>[]\<close> \<open>rendered_head ls @ body\<close>] Cons.IH[of m] Cons.prems line n
  show ?case by simp
qed

lemma take_line_none:
  \<open>lf_octet \<notin> set w \<Longrightarrow> take_line lf acc w = None\<close>
proof (induction w arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons c w)
  then have \<open>c \<noteq> lf_octet\<close> \<open>lf_octet \<notin> set w\<close> by auto
  with Cons.IH show ?case by simp
qed

lemma split_head_proper_prefix:
  assumes \<open>\<forall>l \<in> set ls. l \<noteq> [] \<and> lf_octet \<notin> set l\<close> \<open>prefix @ rest = rendered_head ls\<close> \<open>rest \<noteq> []\<close>
  shows \<open>split_head_n n lf prefix = None\<close>
  using assms
proof (induction ls arbitrary: n prefix rest)
  case Nil
  have eq: \<open>prefix @ rest = [cr_octet, lf_octet]\<close> using Nil.prems(2) by (simp add: rendered_head_def)
  have \<open>length prefix + length rest = 2\<close> using arg_cong[where f = length, OF eq] by simp
  then have \<open>length prefix < 2\<close> using Nil.prems(3) by (cases rest) auto
  then have \<open>prefix = take (length prefix) [cr_octet, lf_octet]\<close> using eq by (simp add: append_eq_conv_conj)
  then have \<open>prefix = [] \<or> prefix = [cr_octet]\<close> using \<open>length prefix < 2\<close> by (cases \<open>length prefix\<close>) auto
  then show ?case by (cases n) auto
next
  case (Cons line ls)
  show ?case
  proof (cases n)
    case 0 then show ?thesis by simp
  next
    case (Suc m)
    have line: \<open>line \<noteq> []\<close> \<open>lf_octet \<notin> set line\<close> using Cons.prems(1) by simp_all
    have rendered: \<open>rendered_head (line # ls) = (line @ crlf_octets) @ rendered_head ls\<close>
      by (simp add: rendered_head_def)
    from Cons.prems(2) rendered have eq: \<open>prefix @ rest = (line @ crlf_octets) @ rendered_head ls\<close> by simp
    show ?thesis
    proof (cases \<open>\<exists>suffix. prefix = (line @ crlf_octets) @ suffix\<close>)
      case True
      then obtain suffix where pre: \<open>prefix = (line @ crlf_octets) @ suffix\<close> ..
      with eq have \<open>suffix @ rest = rendered_head ls\<close> by simp
      from Cons.IH[OF _ this Cons.prems(3), of m] Cons.prems(1)
      have \<open>split_head_n m lf suffix = None\<close> by simp
      with pre line Suc take_line_inert[OF line(2), of lf \<open>[]\<close> suffix]
      show ?thesis by simp
    next
      case False
      from eq have \<open>\<exists>extra. (prefix = (line @ crlf_octets) @ extra \<and> extra @ rest = rendered_head ls) \<or>
         (prefix @ extra = line @ crlf_octets \<and> rest = extra @ rendered_head ls)\<close>
        by (rule iffD1[OF append_eq_append_conv2])
      then obtain extra where
        \<open>(prefix = (line @ crlf_octets) @ extra \<and> extra @ rest = rendered_head ls) \<or>
         (prefix @ extra = line @ crlf_octets \<and> rest = extra @ rendered_head ls)\<close> ..
      with False have extra: \<open>line @ crlf_octets = prefix @ extra\<close> by auto
      with False have \<open>extra \<noteq> []\<close> by auto
      then have \<open>set prefix \<subseteq> set (butlast (line @ crlf_octets))\<close>
        using extra by (auto simp: butlast_append)
      moreover have \<open>butlast (line @ crlf_octets) = line @ [cr_octet]\<close> by (simp add: butlast_append)
      ultimately have \<open>lf_octet \<notin> set prefix\<close> using line(2) by auto
      then show ?thesis using Suc by (simp add: take_line_none)
    qed
  qed
qed

section \<open>Every flag is a no-op on an inert head\<close>

text \<open>
  One lemma per stage of @{const head_lines} and @{const repair_lines}, each valid whatever the value of the flag it concerns.
\<close>

lemma rendered_head_Cons: \<open>rendered_head (line # ls) = line @ crlf_octets @ rendered_head ls\<close>
  by (simp add: rendered_head_def)

lemma length_lt_rendered_head: \<open>length ls < length (rendered_head ls)\<close>
  by (induction ls) (simp_all add: rendered_head_def)

lemma bare_LF_terminator_inert:
  assumes \<open>inert_head ls\<close> \<open>length ls < n\<close>
  shows \<open>split_head_n n lf (rendered_head ls @ body) = Some (ls, body)\<close>
  using assms by (intro split_head_inert) (auto simp: inert_head_def)

lemma skip_leading_CRLF_inert:
  assumes \<open>inert_head ls\<close>
  shows \<open>strip_leading lf (rendered_head ls @ body) = rendered_head ls @ body\<close>
proof -
  from assms obtain line rest where ls: \<open>ls = line # rest\<close> and line: \<open>line \<noteq> []\<close> \<open>cr_octet \<notin> set line\<close> \<open>lf_octet \<notin> set line\<close>
    by (cases ls) (auto simp: inert_head_def)
  then obtain c line' where \<open>line = c # line'\<close> by (cases line) auto
  with line have \<open>c \<noteq> cr_octet\<close> \<open>c \<noteq> lf_octet\<close> by auto
  with ls \<open>line = c # line'\<close> show ?thesis by (simp add: rendered_head_Cons)
qed

lemma ignore_ws_lines_after_start_line_inert:
  assumes \<open>inert_head ls\<close>
  shows \<open>dropWhile starts_ws (tl ls) = tl ls\<close>
proof (cases \<open>tl ls\<close>)
  case Nil then show ?thesis by simp
next
  case (Cons h hs)
  with assms have \<open>\<not> starts_ws h\<close> unfolding inert_head_def by auto
  with Cons show ?thesis by simp
qed

lemma fold_obs_foldl_inert:
  \<open>\<forall>h \<in> set hs. \<not> starts_ws h \<Longrightarrow>
    foldl (\<lambda>acc l. if acc \<noteq> [] \<and> starts_ws l then butlast acc @ [rtrim_ows (last acc) @ [sp_octet] @ ltrim_ows l] else acc @ [l]) acc hs = acc @ hs\<close>
  by (induction hs arbitrary: acc) simp_all

lemma obs_fold_to_SP_inert:
  assumes \<open>inert_head ls\<close>
  shows \<open>fold_obs (tl ls) = tl ls\<close>
  using assms fold_obs_foldl_inert[of \<open>tl ls\<close> \<open>[]\<close>] unfolding fold_obs_def inert_head_def by simp

lemma lenient_request_line_ws_inert:
  \<open>inert_head ls \<Longrightarrow> lenient_start_line (hd ls) = hd ls\<close>
  unfolding inert_head_def by simp

lemma bare_CR_to_SP_and_NUL_to_SP_inert:
  assumes \<open>cr_octet \<notin> set line\<close> \<open>nul_octet \<notin> set line\<close>
  shows \<open>map (\<lambda>c. if (bare_CR \<and> c = cr_octet) \<or> (NUL \<and> c = nul_octet) then sp_octet else c) line = line\<close>
  using assms by (induction line) auto

lemma head_lines_inert:
  assumes \<open>inert_head ls\<close>
  shows \<open>head_lines L (rendered_head ls @ body) = Some (ls, body)\<close>
proof -
  let ?w = \<open>rendered_head ls @ body\<close>
  have \<open>length ls < length ?w + 1\<close> using length_lt_rendered_head[of ls] by simp
  from bare_LF_terminator_inert[OF assms this, of \<open>bare_LF_terminator L\<close> body]
  have split: \<open>split_head_n (length ?w + 1) (bare_LF_terminator L) ?w = Some (ls, body)\<close> .
  from skip_leading_CRLF_inert[OF assms, of \<open>bare_LF_terminator L\<close> body]
  show ?thesis unfolding head_lines_def Let_def by (simp only: if_cancel split)
qed

lemma repair_lines_inert:
  assumes \<open>inert_head ls\<close>
  shows \<open>repair_lines L ls = ls\<close>
proof -
  from assms obtain sl hs where ls: \<open>ls = sl # hs\<close> by (cases ls) (auto simp: inert_head_def)
  have lines: \<open>\<forall>l \<in> set ls. map (\<lambda>c. if (bare_CR_to_SP L \<and> c = cr_octet) \<or> (NUL_to_SP L \<and> c = nul_octet) then sp_octet else c) l = l\<close>
    using assms bare_CR_to_SP_and_NUL_to_SP_inert unfolding inert_head_def by blast
  have hs_id: \<open>map (map (\<lambda>c. if (bare_CR_to_SP L \<and> c = cr_octet) \<or> (NUL_to_SP L \<and> c = nul_octet) then sp_octet else c)) hs = hs\<close>
    by (rule map_idI) (use lines ls in auto)
  show ?thesis
    using lines hs_id ignore_ws_lines_after_start_line_inert[OF assms] obs_fold_to_SP_inert[OF assms] lenient_request_line_ws_inert[OF assms] ls
    unfolding repair_lines_def Let_def by simp
qed

lemma normalise_inert:
  assumes \<open>inert_head ls\<close>
  shows \<open>normalise L (rendered_head ls @ body) = rendered_head ls @ body\<close>
  using head_lines_inert[OF assms] repair_lines_inert[OF assms] unfolding normalise_def rendered_head_def by simp

section \<open>A strictly accepted message has an inert head\<close>

text \<open>
  The grammar excludes, from the components of the request line and of the field lines, exactly the octets that the flags repair: CR, LF and NUL everywhere, and the separators of
  @{const lenient_start_line} in the request line (RFC 9112 \<section>3: ``No whitespace is allowed in the request-target''; RFC 9110 \<section>5.6.2: a token is made of @{text tchar}).
\<close>

lemma token_octets_plain:
  \<open>octets_satisfy (\<lambda>c. \<not> is_ws_sep c \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet) token\<close>
  unfolding is_ws_sep_def ows_octet_def by eval

lemma request_target_octets_plain:
  \<open>octets_satisfy (\<lambda>c. \<not> is_ws_sep c \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet) request_target\<close>
  unfolding request_target_def is_ws_sep_def ows_octet_def by eval

lemma HTTP_version_octets_plain:
  \<open>octets_satisfy (\<lambda>c. \<not> is_ws_sep c \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet) HTTP_version\<close>
  unfolding HTTP_version_def is_ws_sep_def ows_octet_def by eval

lemma field_value_octets_value:
  \<open>octets_satisfy (\<lambda>c. c \<noteq> cr_octet \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet) field_value\<close>
  unfolding field_value_def by eval

lemma OWS_octets_value:
  \<open>octets_satisfy (\<lambda>c. c \<noteq> cr_octet \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet) OWS\<close>
  unfolding OWS_def by eval

lemma token_not_empty: \<open>[] \<notin> lang token\<close>
  by (subst lang_iff_rm) eval

lemma request_target_not_empty: \<open>[] \<notin> lang request_target\<close>
  unfolding request_target_def by (subst lang_iff_rm) eval

lemma HTTP_version_not_empty: \<open>[] \<notin> lang HTTP_version\<close>
  unfolding HTTP_version_def by (subst lang_iff_rm) eval

lemma words_aux_plain_prefix:
  \<open>\<forall>c \<in> set w. \<not> is_ws_sep c \<Longrightarrow> words_aux cur (w @ r) = words_aux (rev w @ cur) r\<close>
  by (induction w arbitrary: cur) simp_all

lemma lenient_start_line_plain:
  assumes \<open>meth \<noteq> []\<close> \<open>targ \<noteq> []\<close> \<open>vers \<noteq> []\<close>
    \<open>\<forall>c \<in> set meth. \<not> is_ws_sep c\<close> \<open>\<forall>c \<in> set targ. \<not> is_ws_sep c\<close> \<open>\<forall>c \<in> set vers. \<not> is_ws_sep c\<close>
  shows \<open>lenient_start_line (meth @ [sp_octet] @ targ @ [sp_octet] @ vers) = meth @ [sp_octet] @ targ @ [sp_octet] @ vers\<close>
proof -
  have sp: \<open>is_ws_sep sp_octet\<close> by (simp add: is_ws_sep_def ows_octet_def)
  have last: \<open>words_aux [] vers = [vers]\<close> using words_aux_plain_prefix[of vers \<open>[]\<close> \<open>[]\<close>] assms by simp
  have \<open>words_aux [] (meth @ [sp_octet] @ targ @ [sp_octet] @ vers) = [meth, targ, vers]\<close>
    using assms sp last by (simp add: words_aux_plain_prefix)
  then show ?thesis unfolding lenient_start_line_def by simp
qed

lemma plain_octets_clean:
  \<open>\<forall>c \<in> set w. \<not> is_ws_sep c \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet \<Longrightarrow> cr_octet \<notin> set w \<and> lf_octet \<notin> set w \<and> nul_octet \<notin> set w\<close>
  by (auto simp: is_ws_sep_def)

lemma value_octets_clean:
  \<open>\<forall>c \<in> set w. c \<noteq> cr_octet \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet \<Longrightarrow> cr_octet \<notin> set w \<and> lf_octet \<notin> set w \<and> nul_octet \<notin> set w\<close>
  by auto

lemma parses_request_inert_head:
  assumes \<open>parses_request raw req\<close>
  obtains ls where \<open>inert_head ls\<close> \<open>raw = rendered_head ls @ req_body req\<close>
proof -
  from assms obtain lines where
    m: \<open>req_method req \<in> lang method\<close> and t: \<open>req_target req \<in> lang request_target\<close> and v: \<open>req_version req \<in> lang HTTP_version\<close> and
    fields: \<open>list_all2 parses_field_line lines (req_fields req)\<close> and
    raw: \<open>raw = req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req @ crlf_octets @
            concat (map (\<lambda>line. line @ crlf_octets) lines) @ crlf_octets @ req_body req\<close>
    unfolding parses_request_def by blast
  let ?request_line = \<open>req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req\<close>
  have m_plain: \<open>\<forall>c \<in> set (req_method req). \<not> is_ws_sep c \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close>
    using octets_satisfy_lang[OF token_octets_plain] m unfolding method_def by blast
  have t_plain: \<open>\<forall>c \<in> set (req_target req). \<not> is_ws_sep c \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close>
    using octets_satisfy_lang[OF request_target_octets_plain t] by blast
  have v_plain: \<open>\<forall>c \<in> set (req_version req). \<not> is_ws_sep c \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close>
    using octets_satisfy_lang[OF HTTP_version_octets_plain v] by blast
  have cr_ws: \<open>is_ws_sep cr_octet\<close> by (simp add: is_ws_sep_def)
  have request_line_inert: \<open>?request_line \<noteq> [] \<and> cr_octet \<notin> set ?request_line \<and> lf_octet \<notin> set ?request_line \<and> nul_octet \<notin> set ?request_line\<close>
    using plain_octets_clean[OF m_plain] plain_octets_clean[OF t_plain] plain_octets_clean[OF v_plain] by simp
  have m_ne: \<open>req_method req \<noteq> []\<close> using m token_not_empty unfolding method_def by auto
  have t_ne: \<open>req_target req \<noteq> []\<close> using t request_target_not_empty by auto
  have v_ne: \<open>req_version req \<noteq> []\<close> using v HTTP_version_not_empty by auto
  have request_line_stable: \<open>lenient_start_line ?request_line = ?request_line\<close>
    using lenient_start_line_plain[OF m_ne t_ne v_ne] m_plain t_plain v_plain by blast
  have field_lines: \<open>\<forall>line \<in> set lines. line \<noteq> [] \<and> cr_octet \<notin> set line \<and> lf_octet \<notin> set line \<and> nul_octet \<notin> set line \<and> \<not> starts_ws line\<close>
  proof
    fix line assume line: \<open>line \<in> set lines\<close>
    from fields line obtain name_value where \<open>parses_field_line line name_value\<close>
      by (induction rule: list_all2_induct) auto
    then obtain ows1 ows2 where
      name: \<open>fst name_value \<in> lang field_name\<close> and ows1: \<open>ows1 \<in> lang OWS\<close> and field_val: \<open>snd name_value \<in> lang field_value\<close> and ows2: \<open>ows2 \<in> lang OWS\<close> and
      eq: \<open>line = fst name_value @ [colon_octet] @ ows1 @ snd name_value @ ows2\<close>
      unfolding parses_field_line_def by blast
    have name_plain: \<open>\<forall>c \<in> set (fst name_value). \<not> is_ws_sep c \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close>
      using octets_satisfy_lang[OF token_octets_plain] name unfolding field_name_def by blast
    have ows1_ok: \<open>\<forall>c \<in> set ows1. c \<noteq> cr_octet \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close>
      using octets_satisfy_lang[OF OWS_octets_value ows1] by blast
    have ows2_ok: \<open>\<forall>c \<in> set ows2. c \<noteq> cr_octet \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close>
      using octets_satisfy_lang[OF OWS_octets_value ows2] by blast
    have value_ok: \<open>\<forall>c \<in> set (snd name_value). c \<noteq> cr_octet \<and> c \<noteq> lf_octet \<and> c \<noteq> nul_octet\<close>
      using octets_satisfy_lang[OF field_value_octets_value field_val] by blast
    have \<open>\<not> starts_ws line\<close>
    proof (cases \<open>fst name_value\<close>)
      case Nil then show ?thesis using eq by (simp add: starts_ws_def ows_octet_def)
    next
      case (Cons c rest)
      with name_plain have \<open>\<not> ows_octet c\<close> by (auto simp: is_ws_sep_def)
      with Cons eq show ?thesis by (simp add: starts_ws_def)
    qed
    moreover have \<open>cr_octet \<notin> set line\<close> \<open>lf_octet \<notin> set line\<close> \<open>nul_octet \<notin> set line\<close>
      using eq plain_octets_clean[OF name_plain] value_octets_clean[OF ows1_ok] value_octets_clean[OF ows2_ok] value_octets_clean[OF value_ok]
      by simp_all
    ultimately show \<open>line \<noteq> [] \<and> cr_octet \<notin> set line \<and> lf_octet \<notin> set line \<and> nul_octet \<notin> set line \<and> \<not> starts_ws line\<close>
      using eq by auto
  qed
  have \<open>inert_head (?request_line # lines)\<close>
    using request_line_inert request_line_stable field_lines unfolding inert_head_def by auto
  moreover have \<open>raw = rendered_head (?request_line # lines) @ req_body req\<close>
    using raw by (simp add: rendered_head_def)
  ultimately show thesis by (rule that)
qed
section \<open>Acceptance of an inert head does not depend on the flags\<close>

lemma body_framing_ignores_leniency:
  \<open>body_framing (cfg\<lparr>lenient := lenient_flags\<rparr>) req = body_framing cfg req\<close>
  unfolding body_framing_def content_length_valid_def by simp

lemma header_lines_inert:
  \<open>inert_head ls \<Longrightarrow> header_lines cfg ls = tl ls\<close>
  unfolding header_lines_def using ignore_ws_lines_after_start_line_inert by simp

lemma after_colon_subset:
  \<open>c \<in> set (after_colon line) \<Longrightarrow> c \<in> set line\<close>
  unfolding after_colon_def by (meson in_set_dropD set_dropWhileD)

text \<open>
  The seven lexical rows of the table look at the header lines before repair. On an inert head none of them can see a CR, LF, NUL or a whitespace-led line, so the flags
  that some of them mention (@{text bare_CR_to_SP}, @{text NUL_to_SP}, @{text ignore_ws_lines_after_start_line}, @{text obs_fold_to_SP}) make no difference.
\<close>

lemma lexical_check_inert:
  assumes \<open>(rq, Lexical pred) \<in> set requirement_table\<close> \<open>inert_head ls\<close>
  shows \<open>pred (cfg\<lparr>lenient := flags\<rparr>) ls = pred (cfg\<lparr>lenient := other_flags\<rparr>) ls\<close>
proof -
  from assms(2) have clean: \<open>\<forall>l \<in> set ls. cr_octet \<notin> set l \<and> lf_octet \<notin> set l \<and> nul_octet \<notin> set l\<close>
    and ws: \<open>\<forall>l \<in> set (tl ls). \<not> starts_ws l\<close> unfolding inert_head_def by auto
  have tl_sub: \<open>set (tl ls) \<subseteq> set ls\<close> by (cases ls) auto
  have clean_after_colon: \<open>\<forall>l \<in> set (tl ls). cr_octet \<notin> set (after_colon l) \<and> lf_octet \<notin> set (after_colon l) \<and> nul_octet \<notin> set (after_colon l)\<close>
    using clean after_colon_subset tl_sub by blast
  have first_header: \<open>tl ls \<noteq> [] \<Longrightarrow> \<not> starts_ws (hd (tl ls))\<close> using ws by (cases \<open>tl ls\<close>) auto
  have clean_lines: \<open>\<not> (\<exists>l \<in> set ls. cr_octet \<in> set l)\<close> using clean by blast
  have no_fold: \<open>\<not> (\<exists>l \<in> set (tl ls). starts_ws l)\<close> using ws by blast
  have value_text: \<open>\<And>l. l \<in> set (tl ls) \<Longrightarrow> field_value_text l = after_colon l\<close> using ws by (simp add: field_value_text_def)
  from assms(1) show ?thesis
    unfolding requirement_table_def
    using value_text clean_lines no_fold first_header clean_after_colon header_lines_inert[OF assms(2)]
    by (auto simp: pred_R9112_2_2_04_def pred_R9112_2_2_09_def pred_R9112_5_1_01_def pred_R9112_5_2_02_def
        pred_R9110_5_5_04_def pred_R9112_C_1_01_def pred_R9110_5_4_02_def)
qed

lemma entry_ok_inert:
  assumes \<open>e \<in> set requirement_table\<close> \<open>inert_head ls\<close>
  shows \<open>entry_ok (cfg\<lparr>lenient := flags\<rparr>) (rendered_head ls @ body) req e =
    entry_ok (cfg\<lparr>lenient := other_flags\<rparr>) (rendered_head ls @ body) req e\<close>
proof (cases \<open>snd e\<close>)
  case (Semantic pred)
  with assms(1) have mem: \<open>(fst e, Semantic pred) \<in> set requirement_table\<close> by (metis surjective_pairing)
  have \<open>pred (cfg\<lparr>lenient := flags\<rparr>) req = pred cfg req\<close> \<open>pred (cfg\<lparr>lenient := other_flags\<rparr>) req = pred cfg req\<close>
    by (rule semantic_check_ignores_leniency[OF mem])+
  then show ?thesis using Semantic unfolding entry_ok_def by simp
next
  case (Lexical pred)
  with assms(1) have mem: \<open>(fst e, Lexical pred) \<in> set requirement_table\<close> by (metis surjective_pairing)
  have \<open>pred (cfg\<lparr>lenient := flags\<rparr>) ls = pred (cfg\<lparr>lenient := other_flags\<rparr>) ls\<close> by (rule lexical_check_inert[OF mem assms(2)])
  then show ?thesis using Lexical head_lines_inert[OF assms(2)] unfolding entry_ok_def by simp
next
  case Grammar
  then show ?thesis using normalise_inert[OF assms(2)] unfolding entry_ok_def by simp
qed

lemma complete_request_inert:
  assumes \<open>inert_head ls\<close>
  shows \<open>complete_request (cfg\<lparr>lenient := flags\<rparr>) sel (rendered_head ls @ body) \<longleftrightarrow>
    complete_request (cfg\<lparr>lenient := other_flags\<rparr>) sel (rendered_head ls @ body)\<close>
proof -
  have entries: \<open>(\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok (cfg\<lparr>lenient := flags\<rparr>) (rendered_head ls @ body) req e) =
    (\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok (cfg\<lparr>lenient := other_flags\<rparr>) (rendered_head ls @ body) req e)\<close> for req
    using entry_ok_inert[OF _ assms] by blast
  show ?thesis
    unfolding complete_request_def
    using head_lines_inert[OF assms] normalise_inert[OF assms] body_framing_ignores_leniency entries by simp
qed

text \<open>
  A proper prefix of an inert head has no terminated header section, under any flags: the empty line that ends the header section has not arrived.
\<close>

lemma strip_leading_prefix_inert:
  assumes \<open>inert_head ls\<close> \<open>prefix @ rest = rendered_head ls\<close>
  shows \<open>strip_leading lf prefix = prefix\<close>
proof (cases prefix)
  case Nil then show ?thesis by simp
next
  case (Cons c more)
  from assms(1) obtain line others where ls: \<open>ls = line # others\<close> \<open>line \<noteq> []\<close> \<open>cr_octet \<notin> set line\<close> \<open>lf_octet \<notin> set line\<close>
    unfolding inert_head_def by (cases ls) auto
  then obtain first line' where line: \<open>line = first # line'\<close> by (cases line) auto
  from assms(2) Cons ls line have \<open>c = first\<close> by (simp add: rendered_head_Cons)
  with ls line have ne: \<open>first \<noteq> cr_octet\<close> \<open>first \<noteq> lf_octet\<close> by auto
  with ls line Cons \<open>c = first\<close> show ?thesis by simp
qed

lemma proper_prefix_not_complete:
  assumes \<open>inert_head ls\<close> \<open>prefix @ rest = rendered_head ls\<close> \<open>rest \<noteq> []\<close>
  shows \<open>\<not> complete_request cfg sel prefix\<close>
proof
  assume \<open>complete_request cfg sel prefix\<close>
  then obtain terminated after where \<open>head_lines (lenient cfg) prefix = Some (terminated, after)\<close>
    unfolding complete_request_def by blast
  moreover have \<open>head_lines (lenient cfg) prefix = None\<close>
  proof -
    have lines: \<open>\<forall>l \<in> set ls. l \<noteq> [] \<and> lf_octet \<notin> set l\<close> using assms(1) unfolding inert_head_def by blast
    have \<open>split_head_n (length prefix + 1) (bare_LF_terminator (lenient cfg)) prefix = None\<close>
      by (rule split_head_proper_prefix[OF lines assms(2,3)])
    with strip_leading_prefix_inert[OF assms(1,2), of \<open>bare_LF_terminator (lenient cfg)\<close>]
    show ?thesis unfolding head_lines_def Let_def by (simp only: if_cancel)
  qed
  ultimately show False by simp
qed

lemma complete_request_prefix_inert:
  assumes \<open>inert_head ls\<close>
  shows \<open>complete_request (cfg\<lparr>lenient := flags\<rparr>) sel (take n (rendered_head ls @ rest)) \<longleftrightarrow>
    complete_request (cfg\<lparr>lenient := other_flags\<rparr>) sel (take n (rendered_head ls @ rest))\<close>
proof (cases \<open>length (rendered_head ls) \<le> n\<close>)
  case True
  then have \<open>take n (rendered_head ls @ rest) = rendered_head ls @ take (n - length (rendered_head ls)) rest\<close> by simp
  with complete_request_inert[OF assms] show ?thesis by simp
next
  case False
  then have \<open>take n (rendered_head ls @ rest) @ drop n (rendered_head ls) = rendered_head ls\<close> and \<open>drop n (rendered_head ls) \<noteq> []\<close> by simp_all
  from proper_prefix_not_complete[OF assms this(1) this(2)]
  show ?thesis by simp
qed

text \<open>
  Conversely, a request that a server without any leniency accepts has an inert head: this is what the grammar proves (@{text parses_request_inert_head}).
\<close>

lemma strict_complete_request_inert_head:
  assumes \<open>complete_request (cfg\<lparr>lenient := no_leniency\<rparr>) sel msg\<close>
  obtains ls body where \<open>inert_head ls\<close> \<open>msg = rendered_head ls @ body\<close>
proof -
  from assms obtain req where \<open>parses_request (normalise no_leniency msg) req\<close>
    unfolding complete_request_def by auto
  then have parsed: \<open>parses_request msg req\<close> by (simp only: normalise_no_leniency)
  show thesis using parses_request_inert_head[OF parsed] that by blast
qed

section \<open>The framing outcome of a stream\<close>

text \<open>
  What a server with a given configuration makes of a stream of octets, as far as the framing of the first request is concerned (the three classes of theory @{text Framing}, with the
  information that distinguishes two accepted readings):

  \<^item> @{text Outcome_malformed}: @{const stream_malformed}; no extension of the stream is a request;
  \<^item> @{text Outcome_incomplete}: @{const stream_incomplete}; more octets can still complete a request;
  \<^item> @{text \<open>Outcome_complete n req\<close>}: @{const stream_well_formed}; the first @{text n} octets are the first request (the shortest prefix that is a @{const complete_request}), and
    @{text req} is its parse after @{const normalise}.

  The length and the request are what a request-smuggling attack plays on: two recipients that accept the same stream but disagree on @{text n} or on @{text req} desynchronise.
\<close>

datatype framing_outcome = Outcome_malformed | Outcome_incomplete | Outcome_complete nat http_request

definition first_complete_length :: \<open>server_config \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> nat\<close> where
  \<open>first_complete_length cfg sel raw = (LEAST n. complete_request cfg sel (take n raw))\<close>

definition parsed_request :: \<open>leniency \<Rightarrow> octet list \<Rightarrow> http_request\<close> where
  \<open>parsed_request flags msg = (THE req. parses_request (normalise flags msg) req)\<close>

definition framing_outcome :: \<open>server_config \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> framing_outcome\<close> where
  \<open>framing_outcome cfg sel raw =
    (if stream_well_formed cfg sel raw
     then Outcome_complete (first_complete_length cfg sel raw) (parsed_request (lenient cfg) (take (first_complete_length cfg sel raw) raw))
     else if stream_incomplete cfg sel raw then Outcome_incomplete
     else Outcome_malformed)\<close>

lemma stream_well_formed_take_iff:
  \<open>stream_well_formed cfg sel raw \<longleftrightarrow> (\<exists>n. complete_request cfg sel (take n raw))\<close>
proof
  assume \<open>stream_well_formed cfg sel raw\<close>
  then obtain msg rest where \<open>raw = msg @ rest\<close> \<open>complete_request cfg sel msg\<close> unfolding stream_well_formed_def by blast
  then show \<open>\<exists>n. complete_request cfg sel (take n raw)\<close> by (intro exI[of _ \<open>length msg\<close>]) simp
next
  assume \<open>\<exists>n. complete_request cfg sel (take n raw)\<close>
  then obtain n where \<open>complete_request cfg sel (take n raw)\<close> ..
  then show \<open>stream_well_formed cfg sel raw\<close>
    unfolding stream_well_formed_def by (intro exI[of _ \<open>take n raw\<close>] exI[of _ \<open>drop n raw\<close>]) simp
qed

text \<open>The outcome is a faithful rendering of the three stream classes.\<close>

lemma framing_outcome_malformed_iff: \<open>framing_outcome cfg sel raw = Outcome_malformed \<longleftrightarrow> stream_malformed cfg sel raw\<close>
  unfolding framing_outcome_def stream_malformed_def by simp

lemma framing_outcome_incomplete_iff: \<open>framing_outcome cfg sel raw = Outcome_incomplete \<longleftrightarrow> stream_incomplete cfg sel raw\<close>
  unfolding framing_outcome_def using stream_classes_disjoint(1) by auto

lemma framing_outcome_complete_iff: \<open>(\<exists>n req. framing_outcome cfg sel raw = Outcome_complete n req) \<longleftrightarrow> stream_well_formed cfg sel raw\<close>
  unfolding framing_outcome_def by auto

lemma accepting_and_rejecting_outcomes_differ:
  assumes \<open>stream_well_formed cfg1 sel raw\<close> \<open>stream_malformed cfg2 sel raw\<close>
  shows \<open>framing_outcome cfg1 sel raw \<noteq> framing_outcome cfg2 sel raw\<close>
proof
  assume same: \<open>framing_outcome cfg1 sel raw = framing_outcome cfg2 sel raw\<close>
  from assms(1) obtain n req where \<open>framing_outcome cfg1 sel raw = Outcome_complete n req\<close> using framing_outcome_complete_iff by blast
  with same have c2: \<open>framing_outcome cfg2 sel raw = Outcome_complete n req\<close> by simp
  from assms(2) have \<open>framing_outcome cfg2 sel raw = Outcome_malformed\<close> by (simp add: framing_outcome_malformed_iff)
  with c2 show False by simp
qed

section \<open>Outcomes agree on messages that no flag touches\<close>

text \<open>
  The core of conservativity. If the stream starts with an inert head (@{const rendered_head}), then for any two leniency settings the outcome is the same: the prefixes that are
  complete requests are the same, hence the first one and its parse, and the extensions that complete the stream are the same.
\<close>

lemma complete_prefix_covers_head:
  assumes \<open>inert_head ls\<close> \<open>complete_request cfg sel (take n (rendered_head ls @ rest))\<close>
  shows \<open>length (rendered_head ls) \<le> n\<close>
proof (rule ccontr)
  assume \<open>\<not> length (rendered_head ls) \<le> n\<close>
  then have short: \<open>n < length (rendered_head ls)\<close> by simp
  then have \<open>take n (rendered_head ls @ rest) @ drop n (rendered_head ls) = rendered_head ls\<close> by simp
  moreover from short have \<open>drop n (rendered_head ls) \<noteq> []\<close> by simp
  ultimately show False using proper_prefix_not_complete[OF assms(1)] assms(2) by simp
qed

lemma framing_outcome_inert_head:
  assumes \<open>inert_head ls\<close> and raw: \<open>raw = rendered_head ls @ rest\<close>
  shows \<open>framing_outcome (cfg\<lparr>lenient := flags\<rparr>) sel raw = framing_outcome (cfg\<lparr>lenient := other_flags\<rparr>) sel raw\<close>
proof -
  have agree: \<open>complete_request (cfg\<lparr>lenient := flags\<rparr>) sel (take n raw) = complete_request (cfg\<lparr>lenient := other_flags\<rparr>) sel (take n raw)\<close> for n
    unfolding raw by (rule complete_request_prefix_inert[OF assms(1)])
  have well_formed: \<open>stream_well_formed (cfg\<lparr>lenient := flags\<rparr>) sel raw = stream_well_formed (cfg\<lparr>lenient := other_flags\<rparr>) sel raw\<close>
    by (simp add: stream_well_formed_take_iff agree)
  have extended: \<open>complete_request (cfg\<lparr>lenient := flags\<rparr>) sel (raw @ ext) = complete_request (cfg\<lparr>lenient := other_flags\<rparr>) sel (raw @ ext)\<close> for ext
    unfolding raw append_assoc by (rule complete_request_inert[OF assms(1)])
  have incomplete: \<open>stream_incomplete (cfg\<lparr>lenient := flags\<rparr>) sel raw = stream_incomplete (cfg\<lparr>lenient := other_flags\<rparr>) sel raw\<close>
    by (simp add: stream_incomplete_def well_formed extended)
  have same_length: \<open>first_complete_length (cfg\<lparr>lenient := flags\<rparr>) sel raw = first_complete_length (cfg\<lparr>lenient := other_flags\<rparr>) sel raw\<close>
    by (simp add: first_complete_length_def agree)
  show ?thesis
  proof (cases \<open>stream_well_formed (cfg\<lparr>lenient := flags\<rparr>) sel raw\<close>)
    case True
    define n where \<open>n = first_complete_length (cfg\<lparr>lenient := flags\<rparr>) sel raw\<close>
    from True obtain m where \<open>complete_request (cfg\<lparr>lenient := flags\<rparr>) sel (take m raw)\<close> unfolding stream_well_formed_take_iff by blast
    then have \<open>complete_request (cfg\<lparr>lenient := flags\<rparr>) sel (take n raw)\<close> unfolding n_def first_complete_length_def by (rule LeastI)
    from complete_prefix_covers_head[OF assms(1) this[unfolded raw]]
    have \<open>take n raw = rendered_head ls @ take (n - length (rendered_head ls)) rest\<close> unfolding raw by simp
    then have \<open>normalise flags (take n raw) = normalise other_flags (take n raw)\<close> by (simp add: normalise_inert[OF assms(1)])
    then have parsed: \<open>parsed_request flags (take n raw) = parsed_request other_flags (take n raw)\<close> unfolding parsed_request_def by simp
    have \<open>stream_well_formed (cfg\<lparr>lenient := other_flags\<rparr>) sel raw\<close> using True well_formed by simp
    moreover have \<open>first_complete_length (cfg\<lparr>lenient := other_flags\<rparr>) sel raw = n\<close> using same_length unfolding n_def by simp
    ultimately show ?thesis using True parsed unfolding framing_outcome_def n_def[symmetric] by simp
  next
    case False
    then have \<open>\<not> stream_well_formed (cfg\<lparr>lenient := other_flags\<rparr>) sel raw\<close> using well_formed by simp
    with False incomplete show ?thesis unfolding framing_outcome_def by simp
  qed
qed

text \<open>
  If the stream stops inside an inert head, both outcomes are @{text Outcome_incomplete} as soon as the head can be completed to an accepted request.
\<close>

lemma framing_outcome_inside_inert_head:
  assumes \<open>inert_head ls\<close> \<open>raw @ missing = rendered_head ls\<close> \<open>missing \<noteq> []\<close> \<open>complete_request (cfg\<lparr>lenient := flags\<rparr>) sel (rendered_head ls @ body)\<close>
  shows \<open>framing_outcome (cfg\<lparr>lenient := flags\<rparr>) sel raw = Outcome_incomplete\<close>
proof -
  have \<open>\<not> stream_well_formed (cfg\<lparr>lenient := flags\<rparr>) sel raw\<close>
  proof
    assume \<open>stream_well_formed (cfg\<lparr>lenient := flags\<rparr>) sel raw\<close>
    then obtain msg rest where raw: \<open>raw = msg @ rest\<close> and c: \<open>complete_request (cfg\<lparr>lenient := flags\<rparr>) sel msg\<close> unfolding stream_well_formed_def by blast
    from assms(2) raw have \<open>msg @ (rest @ missing) = rendered_head ls\<close> by simp
    with proper_prefix_not_complete[OF assms(1) this] assms(3) c
    show False by simp
  qed
  moreover have \<open>stream_incomplete (cfg\<lparr>lenient := flags\<rparr>) sel raw\<close>
    unfolding stream_incomplete_def
  proof (intro conjI)
    show \<open>\<not> stream_well_formed (cfg\<lparr>lenient := flags\<rparr>) sel raw\<close> by fact
    show \<open>\<exists>ext. ext \<noteq> [] \<and> complete_request (cfg\<lparr>lenient := flags\<rparr>) sel (raw @ ext)\<close>
    proof (rule exI[of _ \<open>missing @ body\<close>], intro conjI)
      show \<open>missing @ body \<noteq> []\<close> using assms(3) by simp
      have eq: \<open>raw @ (missing @ body) = rendered_head ls @ body\<close> using assms(2) by (metis append_assoc)
      show \<open>complete_request (cfg\<lparr>lenient := flags\<rparr>) sel (raw @ (missing @ body))\<close> unfolding eq by (rule assms(4))
    qed
  qed
  ultimately show ?thesis using framing_outcome_incomplete_iff by blast
qed

section \<open>Conservativity: leniency cannot change what a strict server accepts\<close>

text \<open>
  The configurations compared share every parameter but the leniency flags: @{text \<open>with_leniency base flags\<close>} is @{text base} with the flags replaced, and @{text \<open>strict_config base\<close>}
  is the same server without any leniency.
\<close>

abbreviation with_leniency :: \<open>server_config \<Rightarrow> leniency \<Rightarrow> server_config\<close> where
  \<open>with_leniency base flags \<equiv> base\<lparr>lenient := flags\<rparr>\<close>

abbreviation strict_config :: \<open>server_config \<Rightarrow> server_config\<close> where
  \<open>strict_config base \<equiv> with_leniency base no_leniency\<close>

text \<open>
  The statement is stronger than ``a well-formed stream is read identically'': it covers every stream that is not malformed for the strict server, so also the incomplete ones.
  Its content, flag by flag, is in the stage lemmas above (@{text bare_LF_terminator_inert}, @{text skip_leading_CRLF_inert}, @{text ignore_ws_lines_after_start_line_inert}, @{text obs_fold_to_SP_inert},
  @{text lenient_request_line_ws_inert}, @{text bare_CR_to_SP_and_NUL_to_SP_inert}): a head that the strict grammar accepts is a fixed point of each repair.
\<close>

theorem framing_outcome_conservative:
  assumes \<open>\<not> stream_malformed (strict_config base) sel raw\<close>
  shows \<open>framing_outcome (with_leniency base flags) sel raw = framing_outcome (strict_config base) sel raw\<close>
proof -
  from assms stream_classes_exhaustive consider
    (accepted) \<open>stream_well_formed (strict_config base) sel raw\<close> | (extendable) \<open>stream_incomplete (strict_config base) sel raw\<close> by blast
  then show ?thesis
  proof cases
    case accepted
    then obtain msg rest where raw: \<open>raw = msg @ rest\<close> and c: \<open>complete_request (strict_config base) sel msg\<close> unfolding stream_well_formed_def by blast
    from strict_complete_request_inert_head[OF c] obtain ls body where inert: \<open>inert_head ls\<close> and msg: \<open>msg = rendered_head ls @ body\<close> .
    have \<open>raw = rendered_head ls @ (body @ rest)\<close> using raw msg by simp
    then show ?thesis by (rule framing_outcome_inert_head[OF inert])
  next
    case extendable
    then obtain ext where ext: \<open>complete_request (strict_config base) sel (raw @ ext)\<close> unfolding stream_incomplete_def by blast
    from strict_complete_request_inert_head[OF ext]
    obtain ls body where inert: \<open>inert_head ls\<close> and eq: \<open>raw @ ext = rendered_head ls @ body\<close> .
    from iffD1[OF append_eq_append_conv2 eq] obtain us where
      cases: \<open>raw = rendered_head ls @ us \<and> us @ ext = body \<or> raw @ us = rendered_head ls \<and> ext = us @ body\<close> by blast
    then show ?thesis
    proof (elim disjE conjE)
      assume \<open>raw = rendered_head ls @ us\<close>
      then show ?thesis by (rule framing_outcome_inert_head[OF inert])
    next
      assume cut: \<open>raw @ us = rendered_head ls\<close> and ext_eq: \<open>ext = us @ body\<close>
      show ?thesis
      proof (cases \<open>us = []\<close>)
        case True
        with cut have \<open>raw = rendered_head ls @ []\<close> by simp
        then show ?thesis by (rule framing_outcome_inert_head[OF inert])
      next
        case False
        have strict_complete: \<open>complete_request (strict_config base) sel (rendered_head ls @ body)\<close> using ext by (simp only: eq)
        then have lenient_complete: \<open>complete_request (with_leniency base flags) sel (rendered_head ls @ body)\<close>
          using complete_request_inert[OF inert] by blast
        have \<open>framing_outcome (with_leniency base flags) sel raw = Outcome_incomplete\<close>
          by (rule framing_outcome_inside_inert_head[OF inert cut False lenient_complete])
        moreover have \<open>framing_outcome (strict_config base) sel raw = Outcome_incomplete\<close>
          by (rule framing_outcome_inside_inert_head[OF inert cut False strict_complete])
        ultimately show ?thesis by simp
      qed
    qed
  qed
qed

text \<open>The statement asked for: a stream that is well-formed without leniency is read identically under every leniency.\<close>

corollary conservativity_well_formed:
  assumes \<open>stream_well_formed (strict_config base) sel raw\<close>
  shows \<open>framing_outcome (with_leniency base flags) sel raw = framing_outcome (strict_config base) sel raw\<close>
  using framing_outcome_conservative[OF stream_well_formed_not_malformed[OF assms]] .

subsection \<open>One lemma per flag\<close>

text \<open>The same, for a configuration in which one flag is the only leniency, each flag named.\<close>

lemma bare_LF_terminator_conservative:
  \<open>\<not> stream_malformed (strict_config base) sel raw \<Longrightarrow>
    framing_outcome (with_leniency base (no_leniency\<lparr>bare_LF_terminator := True\<rparr>)) sel raw = framing_outcome (strict_config base) sel raw\<close>
  by (rule framing_outcome_conservative)

lemma skip_leading_CRLF_conservative:
  \<open>\<not> stream_malformed (strict_config base) sel raw \<Longrightarrow>
    framing_outcome (with_leniency base (no_leniency\<lparr>skip_leading_CRLF := True\<rparr>)) sel raw = framing_outcome (strict_config base) sel raw\<close>
  by (rule framing_outcome_conservative)

lemma bare_CR_to_SP_conservative:
  \<open>\<not> stream_malformed (strict_config base) sel raw \<Longrightarrow>
    framing_outcome (with_leniency base (no_leniency\<lparr>bare_CR_to_SP := True\<rparr>)) sel raw = framing_outcome (strict_config base) sel raw\<close>
  by (rule framing_outcome_conservative)

lemma NUL_to_SP_conservative:
  \<open>\<not> stream_malformed (strict_config base) sel raw \<Longrightarrow>
    framing_outcome (with_leniency base (no_leniency\<lparr>NUL_to_SP := True\<rparr>)) sel raw = framing_outcome (strict_config base) sel raw\<close>
  by (rule framing_outcome_conservative)

lemma ignore_ws_lines_after_start_line_conservative:
  \<open>\<not> stream_malformed (strict_config base) sel raw \<Longrightarrow>
    framing_outcome (with_leniency base (no_leniency\<lparr>ignore_ws_lines_after_start_line := True\<rparr>)) sel raw = framing_outcome (strict_config base) sel raw\<close>
  by (rule framing_outcome_conservative)

lemma lenient_request_line_ws_conservative:
  \<open>\<not> stream_malformed (strict_config base) sel raw \<Longrightarrow>
    framing_outcome (with_leniency base (no_leniency\<lparr>lenient_request_line_ws := True\<rparr>)) sel raw = framing_outcome (strict_config base) sel raw\<close>
  by (rule framing_outcome_conservative)

lemma obs_fold_to_SP_conservative:
  \<open>\<not> stream_malformed (strict_config base) sel raw \<Longrightarrow>
    framing_outcome (with_leniency base (no_leniency\<lparr>obs_fold_to_SP := True\<rparr>)) sel raw = framing_outcome (strict_config base) sel raw\<close>
  by (rule framing_outcome_conservative)

section \<open>Divergence across a family of configurations\<close>

subsection \<open>Enumerating every combination of the leniency flags\<close>

text \<open>
  The record @{text leniency} has seven Boolean fields, so there are @{text \<open>2^7 = 128\<close>} leniencies. @{text all_leniencies} lists them by a seven-fold list comprehension over
  @{term \<open>[True, False]\<close>}; @{text every_leniency_enumerated} says that no leniency is missing (record surjectivity) and @{text all_leniencies_distinct} that none is listed twice.
\<close>

definition leniency_of_flags :: \<open>bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> leniency\<close> where
  \<open>leniency_of_flags a b c d e f g =
    \<lparr>bare_LF_terminator = a, skip_leading_CRLF = b, bare_CR_to_SP = c, NUL_to_SP = d,
      ignore_ws_lines_after_start_line = e, lenient_request_line_ws = f, obs_fold_to_SP = g\<rparr>\<close>

definition all_leniencies :: \<open>leniency list\<close> where
  \<open>all_leniencies =
    [leniency_of_flags a b c d e f g. a \<leftarrow> [True, False], b \<leftarrow> [True, False], c \<leftarrow> [True, False], d \<leftarrow> [True, False],
      e \<leftarrow> [True, False], f \<leftarrow> [True, False], g \<leftarrow> [True, False]]\<close>

lemma every_leniency_enumerated: \<open>L \<in> set all_leniencies\<close>
proof -
  have \<open>L = leniency_of_flags (bare_LF_terminator L) (skip_leading_CRLF L) (bare_CR_to_SP L) (NUL_to_SP L)
    (ignore_ws_lines_after_start_line L) (lenient_request_line_ws L) (obs_fold_to_SP L)\<close>
    unfolding leniency_of_flags_def by simp
  moreover have \<open>leniency_of_flags a b c d e f g \<in> set all_leniencies\<close> for a b c d e f g
    unfolding all_leniencies_def by (cases a; cases b; cases c; cases d; cases e; cases f; cases g) simp_all
  ultimately show ?thesis by metis
qed

lemma all_leniencies_length: \<open>length all_leniencies = 128\<close>
  unfolding all_leniencies_def by (simp add: length_concat)

lemma all_leniencies_distinct: \<open>distinct all_leniencies\<close>
  unfolding all_leniencies_def leniency_of_flags_def by eval

subsection \<open>Divergence\<close>

text \<open>
  Divergence is a property of a stream and of a @{emph \<open>family\<close>} of configurations: some two members read the stream differently. The definition is generic, so that further axes
  (see the inventory below) are further families, not further theory.
\<close>

definition outcome_varies :: \<open>('a \<Rightarrow> 'b) \<Rightarrow> 'a set \<Rightarrow> bool\<close> where
  \<open>outcome_varies f family \<longleftrightarrow> (\<exists>x \<in> family. \<exists>y \<in> family. f x \<noteq> f y)\<close>

definition divergent_across :: \<open>server_config set \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>divergent_across family sel raw \<longleftrightarrow> outcome_varies (\<lambda>cfg. framing_outcome cfg sel raw) family\<close>

definition leniency_family :: \<open>server_config \<Rightarrow> server_config set\<close> where
  \<open>leniency_family base = with_leniency base ` set all_leniencies\<close>

definition leniency_divergent :: \<open>server_config \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>leniency_divergent base sel raw \<longleftrightarrow> divergent_across (leniency_family base) sel raw\<close>

lemma leniency_family_eq: \<open>leniency_family base = range (with_leniency base)\<close>
  unfolding leniency_family_def using every_leniency_enumerated by auto

lemma leniency_divergent_I:
  assumes \<open>framing_outcome (with_leniency base flags_a) sel raw \<noteq> framing_outcome (with_leniency base flags_b) sel raw\<close>
  shows \<open>leniency_divergent base sel raw\<close>
  unfolding leniency_divergent_def divergent_across_def outcome_varies_def leniency_family_eq using assms by blast

lemma leniency_divergent_E:
  assumes \<open>leniency_divergent base sel raw\<close>
  obtains flags_a flags_b where \<open>framing_outcome (with_leniency base flags_a) sel raw \<noteq> framing_outcome (with_leniency base flags_b) sel raw\<close>
  using assms unfolding leniency_divergent_def divergent_across_def outcome_varies_def leniency_family_eq by blast

text \<open>
  Theorem scope. The theorems on divergence in this theory are about the family @{const leniency_family}: the seven @{text normalise} flags varied freely, with everything else
  (the base configuration, the requirement selection, the segmentation of the input, the limits) fixed, and about the first request of the stream. They do not characterise divergence
  in general; section ``Inventory of axes'' lists what is left out.

  Corollary of conservativity: divergence needs a stream that the strict server rejects.
\<close>

corollary leniency_divergent_strict_malformed:
  assumes \<open>leniency_divergent base sel raw\<close>
  shows \<open>stream_malformed (strict_config base) sel raw\<close>
proof (rule ccontr)
  assume strict_ok: \<open>\<not> stream_malformed (strict_config base) sel raw\<close>
  from assms obtain L1 L2 where \<open>framing_outcome (with_leniency base L1) sel raw \<noteq> framing_outcome (with_leniency base L2) sel raw\<close>
    by (rule leniency_divergent_E)
  with framing_outcome_conservative[OF strict_ok, of L1] framing_outcome_conservative[OF strict_ok, of L2]
  show False by simp
qed

section \<open>Where divergence can come from: triggers\<close>

text \<open>
  A @{emph \<open>trigger\<close>} is a feature of the strictly split header section that one of the seven flags reacts to. The triggers are computed on the lines of
  @{term \<open>head_lines no_leniency raw\<close>}, i.e. on the header section as the strict reading sees it (lines end in CRLF; a bare LF, a bare CR and a NUL stay inside the line).

  \<^item> @{text Trigger_bare_LF} (flag @{text bare_LF_terminator}; RFC 9112 \<section>2.2 ``a recipient MAY recognize a single LF as a line terminator and ignore any preceding CR''): an LF inside a line;
  \<^item> @{text Trigger_leading_empty_line} (@{text skip_leading_CRLF}; \<section>2.2 ``a server [...] SHOULD ignore at least one empty line (CRLF) received prior to the request-line''): the
    strict split ends at the very first line, so there are no lines at all;
  \<^item> @{text Trigger_bare_CR} (@{text bare_CR_to_SP}; \<section>2.2 ``a recipient of such a bare CR MUST consider that element to be invalid or replace each bare CR with SP''): a CR inside a line;
  \<^item> @{text Trigger_NUL} (@{text NUL_to_SP}; RFC 9110 \<section>5.5 ``Field values containing CR, LF, or NUL characters are invalid and dangerous [...] a recipient of CR, LF, or NUL within a field
    value MUST either reject the message or replace each of those characters with SP''): a NUL inside a line;
  \<^item> @{text Trigger_ws_led_first_header} (@{text ignore_ws_lines_after_start_line}; \<section>2.2 ``A recipient that receives whitespace between the start-line and the first header field
    MUST either reject the message as invalid or consume each whitespace-preceded line without further processing of it''): the line after the start-line begins with SP or HTAB;
  \<^item> @{text Trigger_request_line_separators} (@{text lenient_request_line_ws}; \<section>3 ``Recipients MAY instead parse on whitespace-delimited word boundaries and, aside from the CRLF
    terminator, treat any form of whitespace as the SP separator''): the start-line is changed by @{const lenient_start_line};
  \<^item> @{text Trigger_obs_fold} (@{text obs_fold_to_SP}; \<section>5.2 ``a server that is not an intermediary MAY [...] replace each received obs-fold with one or more SP octets''): a later line
    (after the first header) begins with SP or HTAB.

  One more constructor, @{text Trigger_head_unterminated}, stands for ``the strict reading finds no empty line''. It is the case in which the triggers cannot be read off the lines, and it
  is deliberately kept as a trigger so that the soundness theorem stays true: for a stream that is still being received, or one that uses bare LF throughout, the strict reading sees no
  complete head, and what the flags do to such a prefix is not characterised here.
\<close>

datatype leniency_trigger =
  Trigger_bare_LF | Trigger_leading_empty_line | Trigger_bare_CR | Trigger_NUL |
  Trigger_ws_led_first_header | Trigger_request_line_separators | Trigger_obs_fold | Trigger_head_unterminated

definition trigger_in_lines :: \<open>leniency_trigger \<Rightarrow> octet list list \<Rightarrow> bool\<close> where
  \<open>trigger_in_lines t ls \<longleftrightarrow>
    (case t of
       Trigger_bare_LF \<Rightarrow> \<exists>l \<in> set ls. lf_octet \<in> set l
     | Trigger_leading_empty_line \<Rightarrow> ls = []
     | Trigger_bare_CR \<Rightarrow> \<exists>l \<in> set ls. cr_octet \<in> set l
     | Trigger_NUL \<Rightarrow> \<exists>l \<in> set ls. nul_octet \<in> set l
     | Trigger_ws_led_first_header \<Rightarrow> ls \<noteq> [] \<and> tl ls \<noteq> [] \<and> starts_ws (hd (tl ls))
     | Trigger_request_line_separators \<Rightarrow> ls \<noteq> [] \<and> lenient_start_line (hd ls) \<noteq> hd ls
     | Trigger_obs_fold \<Rightarrow> \<exists>l \<in> set (drop 2 ls). starts_ws l
     | Trigger_head_unterminated \<Rightarrow> False)\<close>

definition stream_trigger :: \<open>leniency_trigger \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>stream_trigger t raw \<longleftrightarrow>
    (case head_lines no_leniency raw of
       None \<Rightarrow> t = Trigger_head_unterminated
     | Some (ls, rest) \<Rightarrow> trigger_in_lines t ls)\<close>

definition triggers_of :: \<open>octet list \<Rightarrow> leniency_trigger set\<close> where
  \<open>triggers_of raw = {t. stream_trigger t raw}\<close>

lemma split_head_n_lines_not_empty:
  assumes \<open>split_head_n n lf w = Some (ls, b)\<close>
  shows \<open>\<forall>l \<in> set ls. l \<noteq> []\<close>
  using assms
proof (induction n arbitrary: w ls)
  case 0 then show ?case by simp
next
  case (Suc n)
  from Suc.prems obtain l r where lr: \<open>take_line lf [] w = Some (l, r)\<close> by (auto split: option.splits)
  show ?case
  proof (cases \<open>l = []\<close>)
    case True
    with Suc.prems lr show ?thesis by simp
  next
    case False
    with Suc.prems lr obtain ls' where \<open>split_head_n n lf r = Some (ls', b)\<close> \<open>ls = l # ls'\<close>
      by (auto split: option.splits)
    with Suc.IH False show ?thesis by simp
  qed
qed

lemma strict_head_lines_inert_iff:
  assumes \<open>head_lines no_leniency raw = Some (ls, rest)\<close>
  shows \<open>inert_head ls \<longleftrightarrow> (\<forall>t. \<not> trigger_in_lines t ls)\<close>
proof -
  have split: \<open>split_head_n (length raw + 1) False raw = Some (ls, rest)\<close>
    using assms unfolding head_lines_def no_leniency_def by simp
  have nonempty: \<open>\<forall>l \<in> set ls. l \<noteq> []\<close> by (rule split_head_n_lines_not_empty[OF split])
  show ?thesis
  proof
    assume inert: \<open>inert_head ls\<close>
    then have ls: \<open>ls \<noteq> []\<close> and start: \<open>lenient_start_line (hd ls) = hd ls\<close>
      and clean: \<open>\<forall>l \<in> set ls. cr_octet \<notin> set l \<and> lf_octet \<notin> set l \<and> nul_octet \<notin> set l\<close>
      and tail: \<open>\<forall>l \<in> set (tl ls). \<not> starts_ws l\<close> unfolding inert_head_def by auto
    have \<open>set (drop 2 ls) \<subseteq> set (tl ls)\<close> by (cases ls) (auto dest: in_set_dropD)
    with tail clean ls start show \<open>\<forall>t. \<not> trigger_in_lines t ls\<close>
      by (auto simp: trigger_in_lines_def dest: bspec split: leniency_trigger.split)
  next
    assume \<open>\<forall>t. \<not> trigger_in_lines t ls\<close>
    then have none: \<open>\<not> trigger_in_lines t ls\<close> for t by blast
    have ls: \<open>ls \<noteq> []\<close> using none[of Trigger_leading_empty_line] by (simp add: trigger_in_lines_def)
    have start: \<open>lenient_start_line (hd ls) = hd ls\<close> using none[of Trigger_request_line_separators] ls by (simp add: trigger_in_lines_def)
    have clean: \<open>\<forall>l \<in> set ls. cr_octet \<notin> set l \<and> lf_octet \<notin> set l \<and> nul_octet \<notin> set l\<close>
      using none[of Trigger_bare_LF] none[of Trigger_bare_CR] none[of Trigger_NUL] by (auto simp: trigger_in_lines_def)
    have tail: \<open>\<forall>l \<in> set (tl ls). \<not> starts_ws l\<close>
    proof
      fix l assume l: \<open>l \<in> set (tl ls)\<close>
      from ls obtain a rs where lsE: \<open>ls = a # rs\<close> by (cases ls) auto
      with l have lrs: \<open>l \<in> set rs\<close> by simp
      show \<open>\<not> starts_ws l\<close>
      proof (cases rs)
        case Nil with lrs show ?thesis by simp
      next
        case (Cons b rs')
        show ?thesis
        proof (cases \<open>l = b\<close>)
          case True
          with none[of Trigger_ws_led_first_header] lsE Cons
          show ?thesis by (simp add: trigger_in_lines_def)
        next
          case False
          with lrs Cons have \<open>l \<in> set rs'\<close> by simp
          with none[of Trigger_obs_fold] lsE Cons show ?thesis by (auto simp: trigger_in_lines_def)
        qed
      qed
    qed
    from ls start clean tail nonempty show \<open>inert_head ls\<close> unfolding inert_head_def by blast
  qed
qed

text \<open>
  Soundness. If no trigger is present, the message is a fixed point of @{const normalise} under every leniency and, by @{text framing_outcome_inert_head}, the outcome does not depend on the flags.
  Hence divergence implies some trigger, which together with the corollary above gives: a divergent stream is strictly malformed @{emph \<open>and\<close>} carries a trigger.
\<close>

theorem no_trigger_not_divergent:
  assumes \<open>triggers_of raw = {}\<close>
  shows \<open>\<not> leniency_divergent base sel raw\<close>
proof
  assume div: \<open>leniency_divergent base sel raw\<close>
  from assms have no: \<open>\<not> stream_trigger t raw\<close> for t unfolding triggers_of_def by blast
  from no[of Trigger_head_unterminated] obtain ls rest where hl: \<open>head_lines no_leniency raw = Some (ls, rest)\<close>
    unfolding stream_trigger_def by (auto split: option.splits)
  from no hl have no_lines: \<open>\<forall>t. \<not> trigger_in_lines t ls\<close> unfolding stream_trigger_def by simp
  from iffD2[OF strict_head_lines_inert_iff[OF hl] no_lines]
  have inert: \<open>inert_head ls\<close> .
  have \<open>split_head_n (length raw + 1) False raw = Some (ls, rest)\<close>
    using hl unfolding head_lines_def no_leniency_def by simp
  from split_head_n_reconstructs[OF this] have raw: \<open>raw = rendered_head ls @ rest\<close> unfolding rendered_head_def by simp
  from div obtain L1 L2 where \<open>framing_outcome (with_leniency base L1) sel raw \<noteq> framing_outcome (with_leniency base L2) sel raw\<close>
    by (rule leniency_divergent_E)
  with framing_outcome_inert_head[OF inert raw] show False by simp
qed

corollary leniency_divergent_has_trigger:
  assumes \<open>leniency_divergent base sel raw\<close>
  shows \<open>triggers_of raw \<noteq> {}\<close>
  using assms no_trigger_not_divergent by blast

corollary leniency_divergent_trigger_and_malformed:
  assumes \<open>leniency_divergent base sel raw\<close>
  shows \<open>stream_malformed (strict_config base) sel raw \<and> triggers_of raw \<noteq> {}\<close>
  using assms leniency_divergent_strict_malformed leniency_divergent_has_trigger by blast

text \<open>
  The triggers are an over-approximation: the converse of @{text leniency_divergent_has_trigger} is false. A trigger says that some flag has something to repair, not that the repair
  changes the outcome. A repair that still leaves the stream malformed (a bare LF in a line that is invalid for another reason too, a NUL in a name that stays invalid when it becomes SP), or
  that is accepted but renders the same request as another flag does, gives a trigger without divergence. The taxonomy below exhibits such streams.
\<close>

section \<open>Trace level: a divergent input must be refused and the connection closed\<close>

text \<open>
  C1 (theory @{text Connection_Trace}) reads: if the delivered octets are malformed, the first response has a status prescribed by a violated row, and the server closes the connection
  if some violated row obliges it to (@{const close_obligation}). The closing is conditional because some rows (R9112-3-2-06, say) do not ask for it.

  A divergent input is a different situation: whichever flags a downstream recipient has, the reading of the stream differs from another recipient's, so any octets that follow on the same
  connection (the ``smuggled'' request) may be read as a request by one and as part of the body by the other. The only safe behaviour is to refuse and to stop reading, whatever the rows
  that are violated say about closing. The predicate @{text divergent_input_rejected_and_closed} therefore asks for both, irrespective of @{const rq_close}.

  Status. The predicate asks for @{emph \<open>some\<close>} 4xx status (@{text client_error_status}), not for one particular code. RFC 9110 \<section>15.5: ``The 4xx (Client Error) class of status code indicates
  that the client seems to have erred.'' Of the rows in @{const requirement_table}, 25 prescribe 400 and one each 411, 414, 417 and 431; which of them applies to a divergent stream depends
  on the violated row, and is already C1's business. A 5xx would blame the server for a bad request and a 2xx or 3xx would accept it, which are the two things a divergent input must not get.
  Caveat: four rows prescribe a 5xx (501 for R9112-3-02, R9112-6.1-09 and R9110-9.1-02; 505 for an unsupported HTTP version). The relation to C1 below therefore needs the hypothesis that
  the statuses prescribed for the input are 4xx; whether the predicate should also accept those 5xx (``not implemented'' is a refusal, too) is an open question.

  Only the first request of the connection is classified (as everywhere in theory @{text Framing}); a divergent stream is refused with the first response.
\<close>

definition client_error_status :: \<open>nat \<Rightarrow> bool\<close> where
  \<open>client_error_status status \<longleftrightarrow> 400 \<le> status \<and> status \<le> 499\<close>

definition first_response_is_client_error :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>first_response_is_client_error sent \<longleftrightarrow> (\<exists>status. client_error_status status \<and> first_response_has_status status sent)\<close>

definition divergent_input_rejected_and_closed :: \<open>server_config set \<Rightarrow> selection \<Rightarrow> connection_trace \<Rightarrow> bool\<close> where
  \<open>divergent_input_rejected_and_closed family sel trace \<longleftrightarrow>
    (divergent_across family sel (received_bytes trace) \<longrightarrow>
      first_response_is_client_error (sent_bytes trace) \<and> server_closed_connection trace)\<close>

text \<open>
  What the predicate adds to C1, for the leniency family: on a divergent input the stream is malformed for the strict server (so C1 applies to it) and the close is demanded without
  condition.
\<close>

lemma divergent_rejected_and_closed_consequences:
  assumes \<open>divergent_input_rejected_and_closed (leniency_family base) sel trace\<close> \<open>leniency_divergent base sel (received_bytes trace)\<close>
  shows \<open>stream_malformed (strict_config base) sel (received_bytes trace)\<close>
    and \<open>first_response_is_client_error (sent_bytes trace)\<close> and \<open>server_closed_connection trace\<close>
proof -
  show \<open>stream_malformed (strict_config base) sel (received_bytes trace)\<close> by (rule leniency_divergent_strict_malformed[OF assms(2)])
  from assms have \<open>first_response_is_client_error (sent_bytes trace) \<and> server_closed_connection trace\<close>
    unfolding divergent_input_rejected_and_closed_def leniency_divergent_def by blast
  then show \<open>first_response_is_client_error (sent_bytes trace)\<close> and \<open>server_closed_connection trace\<close> by simp_all
qed

text \<open>
  Relation to C1. For the strict server, C1 (@{const malformed_input_rejected}) together with the obligation to close implies the predicate: a divergent stream is malformed for the strict server,
  the status C1 gives is prescribed by a row and so, by hypothesis, is a 4xx, and the close is what C1 gives when @{const close_obligation} holds. The close obligation and the 4xx hypothesis are the only extra hypotheses: where the obligation
  fails (no violated row asks for a close under the chosen @{text closing_origins}) the predicate is strictly stronger than C1, which is the point of stating it separately.
\<close>

theorem C1_with_close_obligation_implies_divergent_rejected_and_closed:
  assumes c1: \<open>malformed_input_rejected closing_origins (strict_config base) sel trace\<close>
    and obliged: \<open>close_obligation closing_origins (strict_config base) sel (received_bytes trace)\<close>
    and client_errors: \<open>\<forall>status \<in> prescribed_statuses (strict_config base) sel (received_bytes trace). client_error_status status\<close>
  shows \<open>divergent_input_rejected_and_closed (leniency_family base) sel trace\<close>
  unfolding divergent_input_rejected_and_closed_def
proof (intro impI)
  assume \<open>divergent_across (leniency_family base) sel (received_bytes trace)\<close>
  then have div: \<open>leniency_divergent base sel (received_bytes trace)\<close> unfolding leniency_divergent_def .
  have malformed: \<open>stream_malformed (strict_config base) sel (received_bytes trace)\<close> by (rule leniency_divergent_strict_malformed[OF div])
  from c1 malformed have \<open>\<exists>status \<in> prescribed_statuses (strict_config base) sel (received_bytes trace). first_response_has_status status (sent_bytes trace)\<close>
    unfolding malformed_input_rejected_def malformed_input_gets_prescribed_status_def by blast
  then obtain status where \<open>status \<in> prescribed_statuses (strict_config base) sel (received_bytes trace)\<close> \<open>first_response_has_status status (sent_bytes trace)\<close> ..
  then have \<open>first_response_is_client_error (sent_bytes trace)\<close>
    unfolding first_response_is_client_error_def using client_errors by blast
  moreover have \<open>server_closed_connection trace\<close> by (rule malformed_input_rejected_requires_close[OF c1 malformed obliged])
  ultimately show \<open>first_response_is_client_error (sent_bytes trace) \<and> server_closed_connection trace\<close> by simp
qed

section \<open>Examples: divergent streams\<close>

subsection \<open>Two helper lemmas\<close>

text \<open>
  A stream that begins with a control octet is malformed for the strict server: the first line of any request it accepts is non-empty and has no CR, LF or NUL in it
  (@{text strict_complete_request_inert_head}), and a prefix of the stream and an extension of it begin with the same octet.
\<close>

lemma strict_leading_control_octet_malformed:
  assumes \<open>raw = c # r\<close> \<open>c = cr_octet \<or> c = lf_octet \<or> c = nul_octet\<close>
  shows \<open>stream_malformed (strict_config base) sel raw\<close>
proof -
  have first_octet: \<open>\<exists>d rest. msg = d # rest \<and> d \<noteq> c\<close> if complete: \<open>complete_request (strict_config base) sel msg\<close> for msg
  proof -
    from strict_complete_request_inert_head[OF complete]
    obtain ls body where \<open>inert_head ls\<close> \<open>msg = rendered_head ls @ body\<close> .
    then obtain l ls' where ls: \<open>ls = l # ls'\<close> and l: \<open>l \<noteq> []\<close> \<open>cr_octet \<notin> set l\<close> \<open>lf_octet \<notin> set l\<close> \<open>nul_octet \<notin> set l\<close>
      unfolding inert_head_def by (cases ls) auto
    from l obtain d l' where \<open>l = d # l'\<close> by (cases l) auto
    with l assms(2) have \<open>d \<noteq> c\<close> by auto
    with \<open>msg = rendered_head ls @ body\<close> ls \<open>l = d # l'\<close>
    show ?thesis by (auto simp: rendered_head_def)
  qed
  have not_well_formed: \<open>\<not> stream_well_formed (strict_config base) sel raw\<close>
  proof
    assume \<open>stream_well_formed (strict_config base) sel raw\<close>
    then obtain msg rest where msg: \<open>raw = msg @ rest\<close> \<open>complete_request (strict_config base) sel msg\<close> unfolding stream_well_formed_def by blast
    from first_octet[OF msg(2)] obtain d m where \<open>msg = d # m\<close> \<open>d \<noteq> c\<close> by blast
    with msg(1) assms(1) show False by simp
  qed
  have not_incomplete: \<open>\<not> stream_incomplete (strict_config base) sel raw\<close>
  proof
    assume \<open>stream_incomplete (strict_config base) sel raw\<close>
    then obtain ext where \<open>complete_request (strict_config base) sel (raw @ ext)\<close> unfolding stream_incomplete_def by blast
    from first_octet[OF this] obtain d m where \<open>raw @ ext = d # m\<close> \<open>d \<noteq> c\<close> by blast
    with assms(1) show False by simp
  qed
  from not_well_formed not_incomplete show ?thesis unfolding stream_malformed_def by simp
qed

text \<open>
  A variant of @{text complete_request_render} for a stream whose normalisation is a rendered request, not the stream itself: this is how a message that needs a repair is shown to be
  accepted by a lenient server.
\<close>

lemma complete_request_repaired:
  assumes \<open>m \<in> lang method\<close> \<open>t \<in> lang request_target\<close> \<open>v \<in> lang HTTP_version\<close> \<open>\<forall>(n, x) \<in> set fs. n \<in> lang field_name \<and> x \<in> lang field_value\<close>
    \<open>normalise (lenient cfg) raw = render m t v fs b\<close> \<open>head_lines (lenient cfg) raw \<noteq> None\<close>
    \<open>body_complete_ex (body_framing cfg (mk_req m t v fs b)) b\<close>
    \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg raw (mk_req m t v fs b) e\<close>
  shows \<open>complete_request cfg sel raw\<close>
proof -
  from assms(6) obtain ls after where hl: \<open>head_lines (lenient cfg) raw = Some (ls, after)\<close> by auto
  have parsed: \<open>parses_request (normalise (lenient cfg) raw) (mk_req m t v fs b)\<close>
    unfolding assms(5) by (rule render_parses[OF assms(1-4)])
  have body: \<open>body_complete (body_framing cfg (mk_req m t v fs b)) (req_body (mk_req m t v fs b))\<close>
    unfolding body_complete_eq_ex mk_req_def using assms(7) unfolding mk_req_def by simp
  show ?thesis unfolding complete_request_def using hl parsed body assms(8) by blast
qed

subsection \<open>The three standard examples\<close>

text \<open>
  Bare LF in a header value (RFC 9110 \<section>5.5: ``Field values containing CR, LF, or NUL characters are invalid and dangerous, due to the varying ways that implementations might parse
  and interpret those characters''). A recipient that treats the LF as a line terminator reads a @{verbatim \<open>Content-Length\<close>} header that a recipient that does not has hidden inside the value of @{text X}.
  The strict server rejects the message (R9110-5.5-04); the server with @{text bare_LF_terminator} accepts it as a POST with a five-octet body.
\<close>

abbreviation bare_LF_in_value_stream :: \<open>octet list\<close> where
  \<open>bare_LF_in_value_stream \<equiv> ''POST / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ ''X: y'' @ [lf_octet] @ ''Content-Length: 5'' @ crlf_s @ crlf_s @ ''hello''\<close>

lemma bare_LF_in_value_diverges: \<open>leniency_divergent default_config enabled_default bare_LF_in_value_stream\<close>
proof (rule leniency_divergent_I[where flags_a = \<open>no_leniency\<lparr>bare_LF_terminator := True\<rparr>\<close> and flags_b = no_leniency], rule accepting_and_rejecting_outcomes_differ)
  show \<open>stream_well_formed (with_leniency default_config (no_leniency\<lparr>bare_LF_terminator := True\<rparr>)) enabled_default bare_LF_in_value_stream\<close>
    by (rule complete_request_well_formed[where rest = \<open>[]\<close>, simplified], rule complete_request_repaired[where
          m = \<open>''POST''\<close> and t = \<open>''/''\<close> and v = \<open>''HTTP/1.1''\<close> and fs = \<open>[(''Host'', ''a''), (''X'', ''y''), (''Content-Length'', ''5'')]\<close> and b = \<open>''hello''\<close>],
        (eval+)[8])
  have row: \<open>(rq_R9110_5_5_04, Lexical pred_R9110_5_5_04) \<in> set requirement_table\<close> \<open>enabled_default rq_R9110_5_5_04\<close>
    by (simp_all add: requirement_table_def enabled_default_def rq_R9110_5_5_04_def mkreq_def requirement_template_def)
  show \<open>stream_malformed (with_leniency default_config no_leniency) enabled_default bare_LF_in_value_stream\<close>
    by (rule lexical_violation_stream_malformed[where cfg = \<open>with_leniency default_config no_leniency\<close> and r = rq_R9110_5_5_04 and p = pred_R9110_5_5_04],
        simp add: no_leniency_def, rule row(1), rule row(2), simp only: fires.simps, eval)
qed

text \<open>
  Leading empty line (RFC 9112 \<section>2.2: ``a server that is expecting to receive and parse a request-line SHOULD ignore at least one empty line (CRLF) received prior to the request-line''). A recipient
  that skips it reads a request where the strict one sees none: the first octet is a CR.
\<close>

abbreviation leading_CRLF_stream :: \<open>octet list\<close> where
  \<open>leading_CRLF_stream \<equiv> crlf_s @ ''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ crlf_s\<close>

lemma leading_CRLF_diverges: \<open>leniency_divergent default_config enabled_default leading_CRLF_stream\<close>
proof (rule leniency_divergent_I[where flags_a = \<open>no_leniency\<lparr>skip_leading_CRLF := True\<rparr>\<close> and flags_b = no_leniency], rule accepting_and_rejecting_outcomes_differ)
  show \<open>stream_well_formed (with_leniency default_config (no_leniency\<lparr>skip_leading_CRLF := True\<rparr>)) enabled_default leading_CRLF_stream\<close>
    by (rule complete_request_well_formed[where rest = \<open>[]\<close>, simplified], rule complete_request_repaired[where
          m = \<open>''GET''\<close> and t = \<open>''/''\<close> and v = \<open>''HTTP/1.1''\<close> and fs = \<open>[(''Host'', ''a'')]\<close> and b = \<open>[]\<close>],
        (eval+)[8])
  show \<open>stream_malformed (with_leniency default_config no_leniency) enabled_default leading_CRLF_stream\<close>
    by (rule strict_leading_control_octet_malformed[where c = cr_octet and r = \<open>tl leading_CRLF_stream\<close>]) simp_all
qed

text \<open>
  Obs-fold (RFC 9112 \<section>5.2: ``a server that is not an intermediary MAY [...] replace each received obs-fold with one or more SP octets prior to interpreting the field value or forwarding the message
  downstream''). The continuation line begins with @{verbatim \<open>Transfer-Encoding: chunked\<close>}: a recipient that does not fold reads a second framing header, one that folds reads a longer value of @{text X}.
  The strict server rejects the message (R9112-5.2-02).
\<close>

abbreviation obs_fold_stream :: \<open>octet list\<close> where
  \<open>obs_fold_stream \<equiv> ''POST / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ ''X: b'' @ crlf_s @ '' Transfer-Encoding: chunked'' @ crlf_s @ ''Content-Length: 0'' @ crlf_s @ crlf_s\<close>

lemma obs_fold_diverges: \<open>leniency_divergent default_config enabled_default obs_fold_stream\<close>
proof (rule leniency_divergent_I[where flags_a = \<open>no_leniency\<lparr>obs_fold_to_SP := True\<rparr>\<close> and flags_b = no_leniency], rule accepting_and_rejecting_outcomes_differ)
  show \<open>stream_well_formed (with_leniency default_config (no_leniency\<lparr>obs_fold_to_SP := True\<rparr>)) enabled_default obs_fold_stream\<close>
    by (rule complete_request_well_formed[where rest = \<open>[]\<close>, simplified], rule complete_request_repaired[where
          m = \<open>''POST''\<close> and t = \<open>''/''\<close> and v = \<open>''HTTP/1.1''\<close> and fs = \<open>[(''Host'', ''a''), (''X'', ''b Transfer-Encoding: chunked''), (''Content-Length'', ''0'')]\<close> and b = \<open>[]\<close>],
        (eval+)[8])
  have row: \<open>(rq_R9112_5_2_02, Lexical pred_R9112_5_2_02) \<in> set requirement_table\<close> \<open>enabled_default rq_R9112_5_2_02\<close>
    by (simp_all add: requirement_table_def enabled_default_def rq_R9112_5_2_02_def mkreq_def requirement_template_def)
  show \<open>stream_malformed (with_leniency default_config no_leniency) enabled_default obs_fold_stream\<close>
    by (rule lexical_violation_stream_malformed[where cfg = \<open>with_leniency default_config no_leniency\<close> and r = rq_R9112_5_2_02 and p = pred_R9112_5_2_02],
        simp add: no_leniency_def, rule row(1), rule row(2), simp only: fires.simps, eval)
qed

section \<open>Taxonomy of divergent streams, evaluated over all 128 leniencies\<close>

text \<open>
  The three examples above are proved against @{const framing_outcome}, which is not executable (it is defined through @{const complete_request}). To explore which @{emph \<open>kinds\<close>} of divergence the
  seven flags give rise to, this section evaluates an executable proxy of the outcome on every one of the 128 leniencies of @{const all_leniencies}.

  The proxy @{text head_verdict} looks at the head only: it is the normalised message if the head is terminated and the normalisation is in @{const HTTP_message_request}, and @{const None}
  otherwise. It ignores the body framing and the requirement rows, so it can only be used one way round: two leniencies with different verdicts read the head differently (distinct normalised messages
  are distinct requests, because @{const parses_request} determines the message from the request), and the examples below show where, not that, a divergence reaches the framing outcome.

  Classes, by how the verdicts over the family are spread:

  \<^item> @{emph \<open>one-flag\<close>}: the head is accepted exactly by the leniencies that have one given flag, and always read the same way (@{text one_flag_class});
  \<^item> @{emph \<open>mixed acceptance\<close>}: at least two different leniencies accept the head and read it as different requests (@{text mixed_acceptance});
  \<^item> @{emph \<open>interaction\<close>}: no single flag makes the head acceptable, a combination does: acceptance requires all of several flags (@{text interaction_class});
  \<^item> @{emph \<open>trigger without divergence\<close>}: a trigger is present and every leniency rejects (the converse of the soundness theorem is false).
\<close>

definition head_verdict :: \<open>leniency \<Rightarrow> octet list \<Rightarrow> octet list option\<close> where
  \<open>head_verdict L raw = (if head_lines L raw \<noteq> None \<and> normalise L raw \<in> lang HTTP_message_request then Some (normalise L raw) else None)\<close>

definition accepted_readings :: \<open>octet list \<Rightarrow> octet list list\<close> where
  \<open>accepted_readings raw = remdups (List.map_filter (\<lambda>L. head_verdict L raw) all_leniencies)\<close>

definition accepted_exactly_when :: \<open>(leniency \<Rightarrow> bool) \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>accepted_exactly_when P raw \<longleftrightarrow> (\<forall>L \<in> set all_leniencies. (head_verdict L raw \<noteq> None) = P L)\<close>

definition one_flag_class :: \<open>(leniency \<Rightarrow> bool) \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>one_flag_class flag raw \<longleftrightarrow> accepted_exactly_when flag raw \<and> length (accepted_readings raw) = 1\<close>

definition mixed_acceptance :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>mixed_acceptance raw \<longleftrightarrow> length (accepted_readings raw) \<ge> 2\<close>

definition interaction_class :: \<open>(leniency \<Rightarrow> bool) list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>interaction_class flags raw \<longleftrightarrow> accepted_exactly_when (\<lambda>L. \<forall>flag \<in> set flags. flag L) raw \<and> length flags \<ge> 2\<close>

subsection \<open>One-flag classes\<close>

lemma one_flag_classes:
  \<open>one_flag_class bare_LF_terminator
    (''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ [lf_octet] @ ''X: b'' @ crlf_s @ crlf_s)\<close>
  \<open>one_flag_class skip_leading_CRLF
    (crlf_s @ ''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ crlf_s)\<close>
  \<open>one_flag_class bare_CR_to_SP
    (''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ [cr_octet] @ ''b'' @ crlf_s @ crlf_s)\<close>
  \<open>one_flag_class NUL_to_SP
    (''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ [nul_octet] @ ''b'' @ crlf_s @ crlf_s)\<close>
  \<open>one_flag_class ignore_ws_lines_after_start_line
    (''GET / HTTP/1.1'' @ crlf_s @ '' X: y'' @ crlf_s @ ''Host: a'' @ crlf_s @ crlf_s)\<close>
  \<open>one_flag_class lenient_request_line_ws
    (''GET'' @ [htab_octet] @ ''/ HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ crlf_s)\<close>
  \<open>one_flag_class obs_fold_to_SP
    (''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ '' b'' @ crlf_s @ crlf_s)\<close>
  by (eval+)[7]

text \<open>
  Negative result for the two whitespace-led-line flags. On a whitespace-led line directly after the start-line, @{text obs_fold_to_SP} does not accept: there is no field line to fold it into, so
  only @{text ignore_ws_lines_after_start_line} does (the sixth example above, @{text one_flag_classes}), and the two never accept the same head differently when that is the only whitespace-led line.
\<close>

subsection \<open>Mixed acceptance\<close>

text \<open>
  Two leniencies that accept the same stream and read it differently are the worst case for request smuggling: neither rejects, so no one notices. The family contains one. With a bare LF
  inside a whitespace-led first line, @{text ignore_ws_lines_after_start_line} on its own drops the whole line, bare LF and the @{verbatim \<open>Host\<close>} after it included; with @{text bare_LF_terminator} as well it
  drops only the part before the LF and keeps the @{verbatim \<open>Host\<close>} field. A server with the first reading and one with the second disagree on the host of the request.
\<close>

abbreviation ws_led_line_with_bare_LF :: \<open>octet list\<close> where
  \<open>ws_led_line_with_bare_LF \<equiv> ''GET / HTTP/1.1'' @ crlf_s @ '' X: y'' @ [lf_octet] @ ''Host: a'' @ crlf_s @ crlf_s\<close>

lemma mixed_acceptance_example: \<open>mixed_acceptance ws_led_line_with_bare_LF\<close>
  by eval

lemma mixed_acceptance_readings:
  \<open>head_verdict (no_leniency\<lparr>ignore_ws_lines_after_start_line := True\<rparr>) ws_led_line_with_bare_LF = Some (''GET / HTTP/1.1'' @ crlf_s @ crlf_s)\<close>
  \<open>head_verdict (no_leniency\<lparr>ignore_ws_lines_after_start_line := True, bare_LF_terminator := True\<rparr>) ws_led_line_with_bare_LF =
    Some (''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ crlf_s)\<close>
  by eval+

subsection \<open>Interaction classes\<close>

text \<open>
  No single flag accepts these streams, a combination does.

  \<^item> A leading bare LF: @{text skip_leading_CRLF} only strips CRLF pairs unless @{text bare_LF_terminator} says that a lone LF is an empty line too.
  \<^item> A bare LF before a continuation line: without @{text bare_LF_terminator} the LF is inside a value and the line is invalid, without @{text obs_fold_to_SP} the continuation line is invalid.
\<close>

lemma interaction_classes:
  \<open>interaction_class [skip_leading_CRLF, bare_LF_terminator]
    ([lf_octet] @ ''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ crlf_s)\<close>
  \<open>interaction_class [bare_LF_terminator, obs_fold_to_SP]
    (''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ [lf_octet] @ '' b'' @ crlf_s @ crlf_s)\<close>
  by (eval+)[2]

subsection \<open>A trigger without divergence\<close>

text \<open>
  The line @{verbatim \<open>X: y<LF>Z\<close>} has a bare LF, so @{text Trigger_bare_LF} is present, but splitting it at the LF leaves @{verbatim \<open>Z\<close>} without a colon: every leniency rejects the head. The same holds for a
  NUL in a field name. This is why the soundness theorem @{text no_trigger_not_divergent} has no converse. (The statement is about the head proxy, not the full outcome.)
\<close>

abbreviation bare_LF_in_invalid_line :: \<open>octet list\<close> where
  \<open>bare_LF_in_invalid_line \<equiv> ''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ ''X: y'' @ [lf_octet] @ ''Z'' @ crlf_s @ crlf_s\<close>

lemma trigger_without_divergence:
  \<open>stream_trigger Trigger_bare_LF bare_LF_in_invalid_line\<close>
  \<open>accepted_exactly_when (\<lambda>_. False) bare_LF_in_invalid_line\<close>
  by (eval+)[2]

section \<open>Framing axes: where a request ends\<close>

text \<open>
  The seven flags above change how the head is read. The axes of this section change how the length of the body is determined, which is what separates one request from the next and
  so what a smuggling attack plays on. In the model the choices are parameters of @{typ server_config} (and the selection of rows), and the framing is
  determined by @{const body_framing} and by the semantic rows of @{const requirement_table}. This lets the same style of theorem be proved as for the flags: a trigger predicate on
  the parsed request, and soundness (no trigger in any message of the stream implies that the axis cannot change the outcome). The axes are

  \<^item> Content-Length syntax (RFC 9112 Section 6.2 and 6.3 item 5): one value, a list of equal values, repeated field lines, signs, whitespace, leading zeros. Parameter
    @{const CL_list_of_equal_values}. RFC 9112 Section 6.3: ``the field value can be successfully parsed as a comma-separated list (Section 5.6.1 of [HTTP]), all values in the list are valid, and
    all values in the list are the same (in which case, the message is processed with that single value used as the Content-Length field value).''
  \<^item> Transfer-Encoding together with Content-Length (Section 6.3 item 3): ``If a message is received with both a Transfer-Encoding and a Content-Length header field, the Transfer-Encoding overrides
    the Content-Length. Such a message might indicate an attempt to perform request smuggling (Section 11.2) or response splitting (Section 11.1) and ought to be handled as an error.'' The
    override is fixed in @{const body_framing}; the only choice in the model is whether the OUGHT row R9112-6.3-02 rejects the request, an axis of the row selection. Section 6.2: ``A sender MUST NOT
    send a Content-Length header field in any message that contains a Transfer-Encoding header field.''
  \<^item> Unknown and obsolete transfer codings (Section 6.1): ``A recipient MUST be able to parse the chunked transfer coding''; a server that receives ``a transfer coding it does not
    understand SHOULD respond with 501 (Not Implemented)''; and (item 4 of Section 6.3) if chunked is not the final coding the request is rejected with 400 and closed. Parameter
    @{const known_codings}.
  \<^item> Chunk-size and chunk-extension syntax (Section 7.1, 7.1.1): ``A recipient MUST ignore unrecognized chunk extensions. A server ought to limit the total length of chunk extensions received in a
    request to an amount reasonable for the services provided''. Parameter @{const max_chunk_ext_length}. The syntax of the chunked body (@{const chunked_body_decodes}) is fixed in the model.

  The theorems are again about the head-independent part of the story: they are exact statements about @{const framing_outcome} (not the head-level proxy of the taxonomy), but each
  covers one axis, with all the other parameters of the configuration and the selection held fixed (arbitrary but equal in the two configurations compared).
\<close>

subsection \<open>Splitting acceptance into a part that sees the request and a part that does not\<close>

definition semantic_accepts :: \<open>server_config \<Rightarrow> selection \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>semantic_accepts cfg sel req \<longleftrightarrow>
    (\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> (case snd e of Semantic p \<Rightarrow> \<not> p cfg req | _ \<Rightarrow> True))\<close>

definition static_accepts :: \<open>server_config \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>static_accepts cfg sel msg \<longleftrightarrow>
    (\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow>
      (case snd e of
         Semantic _ \<Rightarrow> True
       | Lexical p \<Rightarrow> \<not> (case head_lines (lenient cfg) msg of Some (ls, _) \<Rightarrow> ls \<noteq> [] \<and> p cfg ls | None \<Rightarrow> False)
       | Grammar \<Rightarrow> normalise (lenient cfg) msg \<in> lang HTTP_message_request))\<close>

lemma complete_request_split:
  \<open>complete_request cfg sel msg \<longleftrightarrow>
    static_accepts cfg sel msg \<and>
    (\<exists>ls after req. head_lines (lenient cfg) msg = Some (ls, after) \<and> parses_request (normalise (lenient cfg) msg) req \<and>
      body_complete (body_framing cfg req) (req_body req) \<and> semantic_accepts cfg sel req)\<close>
proof
  assume \<open>complete_request cfg sel msg\<close>
  then obtain ls after req where hd: \<open>head_lines (lenient cfg) msg = Some (ls, after)\<close> and p: \<open>parses_request (normalise (lenient cfg) msg) req\<close>
    and b: \<open>body_complete (body_framing cfg req) (req_body req)\<close> and ent: \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg msg req e\<close>
    unfolding complete_request_def by blast
  have \<open>static_accepts cfg sel msg\<close> \<open>semantic_accepts cfg sel req\<close>
    using ent unfolding static_accepts_def semantic_accepts_def entry_ok_def by (auto split: rq_check.splits)
  with hd p b show \<open>static_accepts cfg sel msg \<and> (\<exists>ls after req. head_lines (lenient cfg) msg = Some (ls, after) \<and> parses_request (normalise (lenient cfg) msg) req \<and>
      body_complete (body_framing cfg req) (req_body req) \<and> semantic_accepts cfg sel req)\<close> by blast
next
  assume \<open>static_accepts cfg sel msg \<and> (\<exists>ls after req. head_lines (lenient cfg) msg = Some (ls, after) \<and> parses_request (normalise (lenient cfg) msg) req \<and>
      body_complete (body_framing cfg req) (req_body req) \<and> semantic_accepts cfg sel req)\<close>
  then show \<open>complete_request cfg sel msg\<close>
    unfolding complete_request_def static_accepts_def semantic_accepts_def entry_ok_def by (auto split: rq_check.splits)
qed

text \<open>
  @{text \<open>parse_has trig flags msg\<close>}: the (unique) parse of the message after the repairs of @{text flags} has the trigger. A stream has the trigger when one of the messages
  that decide its outcome does: a prefix of the stream (is it a complete request?) or an extension of it (can it still become one?).
\<close>

definition parse_has :: \<open>(http_request \<Rightarrow> bool) \<Rightarrow> leniency \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>parse_has trig flags msg \<longleftrightarrow> (\<exists>req. parses_request (normalise flags msg) req \<and> trig req)\<close>

definition stream_axis_trigger :: \<open>(http_request \<Rightarrow> bool) \<Rightarrow> leniency \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>stream_axis_trigger trig flags raw \<longleftrightarrow> (\<exists>n. parse_has trig flags (take n raw)) \<or> (\<exists>ext. parse_has trig flags (raw @ ext))\<close>

lemma complete_request_axis_invariant:
  assumes \<open>lenient cfg' = lenient cfg\<close> \<open>static_accepts cfg' sel' msg = static_accepts cfg sel msg\<close> \<open>\<not> parse_has trig (lenient cfg) msg\<close>
    and \<open>\<And>req. \<not> trig req \<Longrightarrow> body_framing cfg' req = body_framing cfg req \<and> semantic_accepts cfg' sel' req = semantic_accepts cfg sel req\<close>
  shows \<open>complete_request cfg' sel' msg = complete_request cfg sel msg\<close>
proof -
  have \<open>(\<exists>ls after req. head_lines (lenient cfg') msg = Some (ls, after) \<and> parses_request (normalise (lenient cfg') msg) req \<and>
      body_complete (body_framing cfg' req) (req_body req) \<and> semantic_accepts cfg' sel' req) =
    (\<exists>ls after req. head_lines (lenient cfg) msg = Some (ls, after) \<and> parses_request (normalise (lenient cfg) msg) req \<and>
      body_complete (body_framing cfg req) (req_body req) \<and> semantic_accepts cfg sel req)\<close>
    using assms(1,3,4) unfolding parse_has_def by metis
  then show ?thesis unfolding complete_request_split using assms(2) by simp
qed

theorem framing_outcome_axis_invariant:
  assumes lenient: \<open>lenient cfg' = lenient cfg\<close> and static: \<open>\<And>msg. static_accepts cfg' sel' msg = static_accepts cfg sel msg\<close>
    and untriggered: \<open>\<not> stream_axis_trigger trig (lenient cfg) raw\<close>
    and per_request: \<open>\<And>req. \<not> trig req \<Longrightarrow> body_framing cfg' req = body_framing cfg req \<and> semantic_accepts cfg' sel' req = semantic_accepts cfg sel req\<close>
  shows \<open>framing_outcome cfg' sel' raw = framing_outcome cfg sel raw\<close>
proof -
  have prefix: \<open>complete_request cfg' sel' (take n raw) = complete_request cfg sel (take n raw)\<close> for n
    by (rule complete_request_axis_invariant[OF lenient static _ per_request]) (use untriggered in \<open>auto simp: stream_axis_trigger_def\<close>)
  have extended: \<open>complete_request cfg' sel' (raw @ ext) = complete_request cfg sel (raw @ ext)\<close> for ext
    by (rule complete_request_axis_invariant[OF lenient static _ per_request]) (use untriggered in \<open>auto simp: stream_axis_trigger_def\<close>)
  have well_formed: \<open>stream_well_formed cfg' sel' raw = stream_well_formed cfg sel raw\<close>
    by (simp add: stream_well_formed_take_iff prefix)
  have incomplete: \<open>stream_incomplete cfg' sel' raw = stream_incomplete cfg sel raw\<close>
    by (simp add: stream_incomplete_def well_formed extended)
  have same_length: \<open>first_complete_length cfg' sel' raw = first_complete_length cfg sel raw\<close>
    by (simp add: first_complete_length_def prefix)
  show ?thesis by (simp add: framing_outcome_def well_formed incomplete same_length lenient)
qed

subsection \<open>Content-Length syntax\<close>

text \<open>
  Trigger: there is a Content-Length field and it is not a single field line whose value is a plain @{term Content_Length} (@{verbatim \<open>1*DIGIT\<close>}, RFC 9110 Section 8.6). A list, a repeated
  field line, a sign, an inner space or any other non-digit is a trigger; so is a value that is the empty string. Absent the trigger, @{const content_length_valid} does not depend on the parameter,
  because both readings accept the one valid value and reject the absent field. Leading zeros are not a trigger: @{verbatim \<open>007\<close>} is a valid single value in both readings (value 7). What the model
  does not have is a reading that compares list members as numbers, so that @{verbatim \<open>05, 5\<close>} is a list of equal values; that would be another parameter of the same axis.
\<close>

definition content_length_trigger :: \<open>http_request \<Rightarrow> bool\<close> where
  \<open>content_length_trigger req \<longleftrightarrow>
    field_values req ''Content-Length'' \<noteq> [] \<and> \<not> (\<exists>v. field_values req ''Content-Length'' = [v] \<and> v \<in> lang Content_Length)\<close>

lemma content_length_valid_untriggered:
  assumes \<open>\<not> content_length_trigger req\<close>
  shows \<open>content_length_valid cfg' req = content_length_valid cfg req\<close>
proof (cases \<open>field_values req ''Content-Length''\<close>)
  case Nil
  then show ?thesis by (simp add: content_length_valid_def)
next
  case (Cons v vs)
  with assms have \<open>vs = []\<close> \<open>v \<in> lang Content_Length\<close> unfolding content_length_trigger_def by auto
  with Cons show ?thesis by (simp add: content_length_valid_def)
qed

lemma lexical_check_ignores_framing_axes:
  assumes \<open>(rq, Lexical p) \<in> set requirement_table\<close>
  shows \<open>p (cfg\<lparr>CL_list_of_equal_values := a\<rparr>) ls = p cfg ls\<close> \<open>p (cfg\<lparr>known_codings := k\<rparr>) ls = p cfg ls\<close>
    \<open>p (cfg\<lparr>max_chunk_ext_length := m\<rparr>) ls = p cfg ls\<close>
  using assms unfolding requirement_table_def
  by (auto simp: pred_R9112_2_2_04_def pred_R9112_2_2_09_def pred_R9112_5_1_01_def pred_R9112_5_2_02_def pred_R9110_5_5_04_def
      pred_R9112_C_1_01_def pred_R9110_5_4_02_def header_lines_def)

lemma static_accepts_cong:
  assumes \<open>lenient cfg' = lenient cfg\<close> \<open>\<And>rq p ls. (rq, Lexical p) \<in> set requirement_table \<Longrightarrow> p cfg' ls = p cfg ls\<close>
  shows \<open>static_accepts cfg' sel msg = static_accepts cfg sel msg\<close>
  unfolding static_accepts_def
  apply (intro ball_cong[OF refl])
  subgoal for e
    by (cases e; cases \<open>snd e\<close>; use assms in \<open>auto split: option.splits prod.splits\<close>)
  done

lemma static_accepts_ignores_framing_axes:
  \<open>static_accepts (cfg\<lparr>CL_list_of_equal_values := a\<rparr>) sel msg = static_accepts cfg sel msg\<close>
  \<open>static_accepts (cfg\<lparr>known_codings := k\<rparr>) sel msg = static_accepts cfg sel msg\<close>
  \<open>static_accepts (cfg\<lparr>max_chunk_ext_length := m\<rparr>) sel msg = static_accepts cfg sel msg\<close>
  by (rule static_accepts_cong; simp add: lexical_check_ignores_framing_axes)+

lemma semantic_check_content_length_axis:
  assumes \<open>(rq, Semantic p) \<in> set requirement_table\<close> and valid: \<open>content_length_valid (cfg\<lparr>CL_list_of_equal_values := a\<rparr>) req = content_length_valid cfg req\<close>
  shows \<open>p (cfg\<lparr>CL_list_of_equal_values := a\<rparr>) req = p cfg req\<close>
  using assms(1) unfolding requirement_table_def
  by (auto simp: valid pred_R9112_3_02_def pred_R9112_3_03_def pred_R9112_3_2_06_def pred_R9112_6_1_09_def
      pred_R9112_6_3_02_def pred_R9112_6_3_04_def pred_R9112_6_3_05_def pred_R9112_7_1_02_def
      pred_R9112_7_1_04_def pred_R9112_7_2_01_def pred_R9110_6_2_06_def pred_R9110_7_1_01_def
      pred_R9110_9_3_6_02_def pred_R9112_3_3_01_def pred_R9112_6_1_12_def pred_R9112_6_3_11_def
      pred_R9112_7_1_1_02_def pred_R9110_4_2_1_02_def pred_R9110_4_2_2_02_def pred_R9110_4_2_4_02_def
      pred_R9110_6_2_07_def pred_R9110_9_1_02_def pred_R9110_9_3_1_01_def pred_R9110_9_3_2_03_def
      pred_R9110_9_3_5_01_def pred_R9110_10_1_1_04a_def declares_content_def chunk_framing_ok_def)

theorem content_length_axis_invariant:
  assumes \<open>\<not> stream_axis_trigger content_length_trigger (lenient cfg) raw\<close>
  shows \<open>framing_outcome (cfg\<lparr>CL_list_of_equal_values := a\<rparr>) sel raw = framing_outcome (cfg\<lparr>CL_list_of_equal_values := b\<rparr>) sel raw\<close>
proof (rule framing_outcome_axis_invariant[where trig = content_length_trigger])
  show \<open>lenient (cfg\<lparr>CL_list_of_equal_values := a\<rparr>) = lenient (cfg\<lparr>CL_list_of_equal_values := b\<rparr>)\<close> by simp
  show \<open>static_accepts (cfg\<lparr>CL_list_of_equal_values := a\<rparr>) sel msg = static_accepts (cfg\<lparr>CL_list_of_equal_values := b\<rparr>) sel msg\<close> for msg
    by (simp add: static_accepts_ignores_framing_axes)
  show \<open>\<not> stream_axis_trigger content_length_trigger (lenient (cfg\<lparr>CL_list_of_equal_values := b\<rparr>)) raw\<close> using assms by simp
  fix req
  assume \<open>\<not> content_length_trigger req\<close>
  then have valid: \<open>content_length_valid (cfg\<lparr>CL_list_of_equal_values := b\<rparr>\<lparr>CL_list_of_equal_values := a\<rparr>) req = content_length_valid (cfg\<lparr>CL_list_of_equal_values := b\<rparr>) req\<close>
    by (rule content_length_valid_untriggered)
  show \<open>body_framing (cfg\<lparr>CL_list_of_equal_values := a\<rparr>) req = body_framing (cfg\<lparr>CL_list_of_equal_values := b\<rparr>) req \<and>
      semantic_accepts (cfg\<lparr>CL_list_of_equal_values := a\<rparr>) sel req = semantic_accepts (cfg\<lparr>CL_list_of_equal_values := b\<rparr>) sel req\<close>
  proof (intro conjI)
    show \<open>body_framing (cfg\<lparr>CL_list_of_equal_values := a\<rparr>) req = body_framing (cfg\<lparr>CL_list_of_equal_values := b\<rparr>) req\<close>
      using valid by (simp add: body_framing_def)
    show \<open>semantic_accepts (cfg\<lparr>CL_list_of_equal_values := a\<rparr>) sel req = semantic_accepts (cfg\<lparr>CL_list_of_equal_values := b\<rparr>) sel req\<close>
    proof -
      have key: \<open>(case snd e of Semantic p \<Rightarrow> \<not> p (cfg\<lparr>CL_list_of_equal_values := a\<rparr>) req | _ \<Rightarrow> True) =
          (case snd e of Semantic p \<Rightarrow> \<not> p (cfg\<lparr>CL_list_of_equal_values := b\<rparr>) req | _ \<Rightarrow> True)\<close> if \<open>e \<in> set requirement_table\<close> for e
      proof (cases \<open>snd e\<close>)
        case (Semantic p)
        then have \<open>(fst e, Semantic p) \<in> set requirement_table\<close> using that by (metis prod.collapse)
        from semantic_check_content_length_axis[OF this valid] Semantic
        show ?thesis by simp
      qed simp_all
      show ?thesis unfolding semantic_accepts_def by (rule ball_cong[OF refl]) (use key in auto)
    qed
  qed
qed

subsection \<open>Unknown transfer codings\<close>

text \<open>
  RFC 9112 Section 6.1: a server that ``receives a request message with a transfer coding it does not understand SHOULD respond with 501''. The model's parameter is the set of codings the server
  knows (@{const known_codings}, @{const None} for all); R9112-6.1-09 fires on a coding outside it. Every configuration of the family understands @{verbatim \<open>chunked\<close>}, because Section 6.1 says a
  recipient MUST be able to parse it. The trigger is then a coding other than @{verbatim \<open>chunked\<close>} in the Transfer-Encoding of the request (Section 6.3 item 4 already rejects it when it is
  the final one, whatever the parameter). Note that the parameter does not change @{const body_framing}: the model fixes that the framing is chunked when chunked is final, so a server that
  ignores the codings before @{verbatim \<open>chunked\<close>} and one that rejects them differ only by this row.
\<close>

definition coding_trigger :: \<open>http_request \<Rightarrow> bool\<close> where
  \<open>coding_trigger req \<longleftrightarrow> (\<exists>m \<in> set (te_codings req). \<not> ci_equal (coding_name m) ''chunked'')\<close>

definition knows_chunked :: \<open>octet list list option \<Rightarrow> bool\<close> where
  \<open>knows_chunked k \<longleftrightarrow> (case k of None \<Rightarrow> True | Some ks \<Rightarrow> ''chunked'' \<in> set ks)\<close>

lemma unknown_coding_row_untriggered:
  assumes \<open>knows_chunked k\<close> \<open>\<not> coding_trigger req\<close>
  shows \<open>\<not> pred_R9112_6_1_09 (cfg\<lparr>known_codings := k\<rparr>) req\<close>
proof (cases k)
  case None
  then show ?thesis by (simp add: pred_R9112_6_1_09_def)
next
  case (Some ks)
  with assms(1) have \<open>''chunked'' \<in> set ks\<close> by (simp add: knows_chunked_def)
  with assms(2) show ?thesis by (auto simp: Some pred_R9112_6_1_09_def coding_trigger_def)
qed

lemma semantic_check_known_codings_axis:
  assumes \<open>(rq, Semantic p) \<in> set requirement_table\<close> and row: \<open>pred_R9112_6_1_09 (cfg\<lparr>known_codings := k\<rparr>) req = pred_R9112_6_1_09 cfg req\<close>
  shows \<open>p (cfg\<lparr>known_codings := k\<rparr>) req = p cfg req\<close>
  using assms(1) unfolding requirement_table_def
  by (auto simp: row pred_R9112_3_02_def pred_R9112_3_03_def pred_R9112_3_2_06_def
      pred_R9112_6_3_02_def pred_R9112_6_3_04_def pred_R9112_6_3_05_def pred_R9112_7_1_02_def
      pred_R9112_7_1_04_def pred_R9112_7_2_01_def pred_R9110_6_2_06_def pred_R9110_7_1_01_def
      pred_R9110_9_3_6_02_def pred_R9112_3_3_01_def pred_R9112_6_1_12_def pred_R9112_6_3_11_def
      pred_R9112_7_1_1_02_def pred_R9110_4_2_1_02_def pred_R9110_4_2_2_02_def pred_R9110_4_2_4_02_def
      pred_R9110_6_2_07_def pred_R9110_9_1_02_def pred_R9110_9_3_1_01_def pred_R9110_9_3_2_03_def
      pred_R9110_9_3_5_01_def pred_R9110_10_1_1_04a_def content_length_valid_def declares_content_def chunk_framing_ok_def)

theorem known_codings_axis_invariant:
  assumes \<open>knows_chunked k1\<close> \<open>knows_chunked k2\<close> \<open>\<not> stream_axis_trigger coding_trigger (lenient cfg) raw\<close>
  shows \<open>framing_outcome (cfg\<lparr>known_codings := k1\<rparr>) sel raw = framing_outcome (cfg\<lparr>known_codings := k2\<rparr>) sel raw\<close>
proof (rule framing_outcome_axis_invariant[where trig = coding_trigger])
  show \<open>lenient (cfg\<lparr>known_codings := k1\<rparr>) = lenient (cfg\<lparr>known_codings := k2\<rparr>)\<close> by simp
  show \<open>static_accepts (cfg\<lparr>known_codings := k1\<rparr>) sel msg = static_accepts (cfg\<lparr>known_codings := k2\<rparr>) sel msg\<close> for msg
    by (simp add: static_accepts_ignores_framing_axes)
  show \<open>\<not> stream_axis_trigger coding_trigger (lenient (cfg\<lparr>known_codings := k2\<rparr>)) raw\<close> using assms(3) by simp
  fix req
  assume \<open>\<not> coding_trigger req\<close>
  then have rows: \<open>pred_R9112_6_1_09 (cfg\<lparr>known_codings := k2\<rparr>\<lparr>known_codings := k1\<rparr>) req = pred_R9112_6_1_09 (cfg\<lparr>known_codings := k2\<rparr>) req\<close>
    using unknown_coding_row_untriggered[OF assms(1)] unknown_coding_row_untriggered[OF assms(2)] by simp
  show \<open>body_framing (cfg\<lparr>known_codings := k1\<rparr>) req = body_framing (cfg\<lparr>known_codings := k2\<rparr>) req \<and>
      semantic_accepts (cfg\<lparr>known_codings := k1\<rparr>) sel req = semantic_accepts (cfg\<lparr>known_codings := k2\<rparr>) sel req\<close>
  proof (intro conjI)
    show \<open>body_framing (cfg\<lparr>known_codings := k1\<rparr>) req = body_framing (cfg\<lparr>known_codings := k2\<rparr>) req\<close>
      by (simp add: body_framing_def content_length_valid_def)
    show \<open>semantic_accepts (cfg\<lparr>known_codings := k1\<rparr>) sel req = semantic_accepts (cfg\<lparr>known_codings := k2\<rparr>) sel req\<close>
    proof -
      have key: \<open>(case snd e of Semantic p \<Rightarrow> \<not> p (cfg\<lparr>known_codings := k1\<rparr>) req | _ \<Rightarrow> True) =
          (case snd e of Semantic p \<Rightarrow> \<not> p (cfg\<lparr>known_codings := k2\<rparr>) req | _ \<Rightarrow> True)\<close> if \<open>e \<in> set requirement_table\<close> for e
      proof (cases \<open>snd e\<close>)
        case (Semantic p)
        then have \<open>(fst e, Semantic p) \<in> set requirement_table\<close> using that by (metis prod.collapse)
        from semantic_check_known_codings_axis[OF this rows] Semantic
        show ?thesis by simp
      qed simp_all
      show ?thesis unfolding semantic_accepts_def by (rule ball_cong[OF refl]) (use key in auto)
    qed
  qed
qed

subsection \<open>Chunk extensions\<close>

text \<open>
  RFC 9112 Section 7.1.1: ``A recipient MUST ignore unrecognized chunk extensions. A server ought to limit the total length of chunk extensions received in a request''. The model's parameter is
  the limit on the total extension length (@{const max_chunk_ext_length}; R9112-7.1.1-02). Trigger: some chunked prefix of the body has a non-empty extension. Without one the row cannot fire
  for any limit, because it needs an extension longer than the limit. The syntax of the chunk-size and of the extension (RFC 9112 Section 7.1: @{verbatim \<open>chunk-size = 1*HEXDIG\<close>}) is not a parameter of
  the model, so that axis (AF-08: an implementation checker that accepts or rejects differently) is not characterised here.
\<close>

definition chunk_ext_trigger :: \<open>http_request \<Rightarrow> bool\<close> where
  \<open>chunk_ext_trigger req \<longleftrightarrow> (\<exists>pre post n. req_body req = pre @ post \<and> chunked_ext_total pre n \<and> 0 < n)\<close>

lemma chunk_ext_row_untriggered:
  assumes \<open>\<not> chunk_ext_trigger req\<close>
  shows \<open>\<not> pred_R9112_7_1_1_02 cfg req\<close>
proof
  assume \<open>pred_R9112_7_1_1_02 cfg req\<close>
  then obtain limit pre post n where \<open>req_body req = pre @ post\<close> \<open>chunked_ext_total pre n\<close> \<open>limit < n\<close>
    unfolding pred_R9112_7_1_1_02_def by (auto split: option.splits)
  with assms show False unfolding chunk_ext_trigger_def by auto
qed

lemma semantic_check_chunk_ext_axis:
  assumes \<open>(rq, Semantic p) \<in> set requirement_table\<close> and row: \<open>pred_R9112_7_1_1_02 (cfg\<lparr>max_chunk_ext_length := m\<rparr>) req = pred_R9112_7_1_1_02 cfg req\<close>
  shows \<open>p (cfg\<lparr>max_chunk_ext_length := m\<rparr>) req = p cfg req\<close>
  using assms(1) unfolding requirement_table_def
  by (auto simp: row pred_R9112_3_02_def pred_R9112_3_03_def pred_R9112_3_2_06_def pred_R9112_6_1_09_def
      pred_R9112_6_3_02_def pred_R9112_6_3_04_def pred_R9112_6_3_05_def pred_R9112_7_1_02_def
      pred_R9112_7_1_04_def pred_R9112_7_2_01_def pred_R9110_6_2_06_def pred_R9110_7_1_01_def
      pred_R9110_9_3_6_02_def pred_R9112_3_3_01_def pred_R9112_6_1_12_def pred_R9112_6_3_11_def
      pred_R9110_4_2_1_02_def pred_R9110_4_2_2_02_def pred_R9110_4_2_4_02_def
      pred_R9110_6_2_07_def pred_R9110_9_1_02_def pred_R9110_9_3_1_01_def pred_R9110_9_3_2_03_def
      pred_R9110_9_3_5_01_def pred_R9110_10_1_1_04a_def content_length_valid_def declares_content_def chunk_framing_ok_def)

theorem chunk_ext_limit_axis_invariant:
  assumes \<open>\<not> stream_axis_trigger chunk_ext_trigger (lenient cfg) raw\<close>
  shows \<open>framing_outcome (cfg\<lparr>max_chunk_ext_length := m1\<rparr>) sel raw = framing_outcome (cfg\<lparr>max_chunk_ext_length := m2\<rparr>) sel raw\<close>
proof (rule framing_outcome_axis_invariant[where trig = chunk_ext_trigger])
  show \<open>lenient (cfg\<lparr>max_chunk_ext_length := m1\<rparr>) = lenient (cfg\<lparr>max_chunk_ext_length := m2\<rparr>)\<close> by simp
  show \<open>static_accepts (cfg\<lparr>max_chunk_ext_length := m1\<rparr>) sel msg = static_accepts (cfg\<lparr>max_chunk_ext_length := m2\<rparr>) sel msg\<close> for msg
    by (simp add: static_accepts_ignores_framing_axes)
  show \<open>\<not> stream_axis_trigger chunk_ext_trigger (lenient (cfg\<lparr>max_chunk_ext_length := m2\<rparr>)) raw\<close> using assms by simp
  fix req
  assume \<open>\<not> chunk_ext_trigger req\<close>
  then have rows: \<open>pred_R9112_7_1_1_02 (cfg\<lparr>max_chunk_ext_length := m2\<rparr>\<lparr>max_chunk_ext_length := m1\<rparr>) req = pred_R9112_7_1_1_02 (cfg\<lparr>max_chunk_ext_length := m2\<rparr>) req\<close>
    using chunk_ext_row_untriggered by simp
  show \<open>body_framing (cfg\<lparr>max_chunk_ext_length := m1\<rparr>) req = body_framing (cfg\<lparr>max_chunk_ext_length := m2\<rparr>) req \<and>
      semantic_accepts (cfg\<lparr>max_chunk_ext_length := m1\<rparr>) sel req = semantic_accepts (cfg\<lparr>max_chunk_ext_length := m2\<rparr>) sel req\<close>
  proof (intro conjI)
    show \<open>body_framing (cfg\<lparr>max_chunk_ext_length := m1\<rparr>) req = body_framing (cfg\<lparr>max_chunk_ext_length := m2\<rparr>) req\<close>
      by (simp add: body_framing_def content_length_valid_def)
    show \<open>semantic_accepts (cfg\<lparr>max_chunk_ext_length := m1\<rparr>) sel req = semantic_accepts (cfg\<lparr>max_chunk_ext_length := m2\<rparr>) sel req\<close>
    proof -
      have key: \<open>(case snd e of Semantic p \<Rightarrow> \<not> p (cfg\<lparr>max_chunk_ext_length := m1\<rparr>) req | _ \<Rightarrow> True) =
          (case snd e of Semantic p \<Rightarrow> \<not> p (cfg\<lparr>max_chunk_ext_length := m2\<rparr>) req | _ \<Rightarrow> True)\<close> if \<open>e \<in> set requirement_table\<close> for e
      proof (cases \<open>snd e\<close>)
        case (Semantic p)
        then have \<open>(fst e, Semantic p) \<in> set requirement_table\<close> using that by (metis prod.collapse)
        from semantic_check_chunk_ext_axis[OF this rows] Semantic
        show ?thesis by simp
      qed simp_all
      show ?thesis unfolding semantic_accepts_def by (rule ball_cong[OF refl]) (use key in auto)
    qed
  qed
qed

subsection \<open>Transfer-Encoding together with Content-Length\<close>

text \<open>
  RFC 9112 Section 6.3 item 3 fixes which field wins: the Transfer-Encoding. A server that instead lets the Content-Length win frames the same octets differently, which is the classic CL.TE and TE.CL
  desynchronisation: the front end and the back end disagree on where the request ends. The model has no switch for it; @{text body_framing_cl_first} is the definition of the other reading, so that the
  axis is stated and its trigger (both fields present) is exact. The one switch the model does have is the row-selection axis: whether R9112-6.3-02 (the OUGHT of item 3) rejects such a request.
\<close>

definition te_cl_trigger :: \<open>http_request \<Rightarrow> bool\<close> where
  \<open>te_cl_trigger req \<longleftrightarrow> field_values req ''Transfer-Encoding'' \<noteq> [] \<and> field_values req ''Content-Length'' \<noteq> []\<close>

definition body_framing_cl_first :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> body_length\<close> where
  \<open>body_framing_cl_first cfg req =
    (if field_values req ''Content-Length'' \<noteq> []
     then (if content_length_valid cfg req then Content_length (content_length_value req) else Unframed)
     else if field_values req ''Transfer-Encoding'' \<noteq> []
     then (if chunked_is_final req \<and> http11_semantics req then Chunked_framing else Unframed)
     else No_body)\<close>

lemma body_framing_precedence_untriggered:
  assumes \<open>\<not> te_cl_trigger req\<close>
  shows \<open>body_framing_cl_first cfg req = body_framing cfg req\<close>
  using assms unfolding te_cl_trigger_def body_framing_cl_first_def body_framing_def by auto

lemma row_6_3_02_only_semantic:
  assumes \<open>e \<in> set requirement_table\<close> \<open>fst e = rq_R9112_6_3_02\<close>
  shows \<open>snd e = Semantic pred_R9112_6_3_02\<close>
  using assms
  by (auto simp: requirement_table_def rq_R9112_6_3_02_def rq_R9112_2_2_04_def rq_R9112_2_2_09_def rq_R9112_2_2_10_def rq_R9112_3_02_def
      rq_R9112_3_03_def rq_R9112_3_2_06_def rq_R9112_5_1_01_def rq_R9112_5_2_02_def rq_R9110_5_5_04_def rq_R9112_6_1_09_def rq_R9112_6_3_04_def
      rq_R9112_6_3_05_def rq_R9112_6_3_06_def rq_R9112_7_1_02_def rq_R9112_7_1_04_def rq_R9112_7_2_01_def rq_R9110_6_2_06_def rq_R9110_7_1_01_def
      rq_R9110_9_3_6_02_def rq_R9112_3_3_01_def rq_R9112_6_1_12_def rq_R9112_6_3_11_def rq_R9112_7_1_1_02_def rq_R9112_C_1_01_def
      rq_R9110_4_2_1_02_def rq_R9110_4_2_2_02_def rq_R9110_4_2_4_02_def rq_R9110_5_4_02_def rq_R9110_6_2_07_def rq_R9110_9_1_02_def
      rq_R9110_9_3_1_01_def rq_R9110_9_3_2_03_def rq_R9110_9_3_5_01_def rq_R9110_10_1_1_04a_def mkreq_def mkreq_content_on_def requirement_template_def)

theorem te_cl_row_axis_invariant:
  assumes sel: \<open>\<And>r. r \<noteq> rq_R9112_6_3_02 \<Longrightarrow> sel' r = sel r\<close> and untriggered: \<open>\<not> stream_axis_trigger te_cl_trigger (lenient cfg) raw\<close>
  shows \<open>framing_outcome cfg sel' raw = framing_outcome cfg sel raw\<close>
proof (rule framing_outcome_axis_invariant[where trig = te_cl_trigger])
  show \<open>lenient cfg = lenient cfg\<close> by simp
  show \<open>static_accepts cfg sel' msg = static_accepts cfg sel msg\<close> for msg
    unfolding static_accepts_def
  proof (rule ball_cong[OF refl])
    fix e
    assume e: \<open>e \<in> set requirement_table\<close>
    show \<open>(sel' (fst e) \<longrightarrow> (case snd e of Semantic _ \<Rightarrow> True | Lexical p \<Rightarrow> \<not> (case head_lines (lenient cfg) msg of Some (ls, _) \<Rightarrow> ls \<noteq> [] \<and> p cfg ls | None \<Rightarrow> False)
        | Grammar \<Rightarrow> normalise (lenient cfg) msg \<in> lang HTTP_message_request)) =
      (sel (fst e) \<longrightarrow> (case snd e of Semantic _ \<Rightarrow> True | Lexical p \<Rightarrow> \<not> (case head_lines (lenient cfg) msg of Some (ls, _) \<Rightarrow> ls \<noteq> [] \<and> p cfg ls | None \<Rightarrow> False)
        | Grammar \<Rightarrow> normalise (lenient cfg) msg \<in> lang HTTP_message_request))\<close>
    proof (cases \<open>fst e = rq_R9112_6_3_02\<close>)
      case True
      with row_6_3_02_only_semantic[OF e] show ?thesis by simp
    next
      case False
      with sel show ?thesis by simp
    qed
  qed
  show \<open>\<not> stream_axis_trigger te_cl_trigger (lenient cfg) raw\<close> by (rule untriggered)
  fix req
  assume \<open>\<not> te_cl_trigger req\<close>
  then have none: \<open>\<not> pred_R9112_6_3_02 cfg req\<close> by (simp add: pred_R9112_6_3_02_def te_cl_trigger_def)
  have \<open>semantic_accepts cfg sel' req = semantic_accepts cfg sel req\<close>
    unfolding semantic_accepts_def
  proof (rule ball_cong[OF refl])
    fix e
    assume e: \<open>e \<in> set requirement_table\<close>
    show \<open>(sel' (fst e) \<longrightarrow> (case snd e of Semantic p \<Rightarrow> \<not> p cfg req | _ \<Rightarrow> True)) = (sel (fst e) \<longrightarrow> (case snd e of Semantic p \<Rightarrow> \<not> p cfg req | _ \<Rightarrow> True))\<close>
    proof (cases \<open>fst e = rq_R9112_6_3_02\<close>)
      case True
      with row_6_3_02_only_semantic[OF e] none show ?thesis by simp
    next
      case False
      with sel show ?thesis by simp
    qed
  qed
  then show \<open>body_framing cfg req = body_framing cfg req \<and> semantic_accepts cfg sel' req = semantic_accepts cfg sel req\<close> by simp
qed

subsection \<open>Examples of the framing axes\<close>

text \<open>
  Each example evaluates the axis predicate on a request that differs only in the axis. Content-Length: a list or a repeated value is accepted when the equal-value setting is on and rejected
  when it is off; a differing list, a sign and a list whose members differ as strings are invalid either way; leading zeros are a valid single value either way. Codings: an unknown coding
  before chunked is acceptable only to a server that does not list it as known. TE with CL: the Transfer-Encoding wins in the model, the Content-Length in the other reading.
\<close>

lemma example_content_length_syntax_axis:
  shows \<open>content_length_valid (default_config\<lparr>CL_list_of_equal_values := True\<rparr>) (get11 [(''Content-Length'', ''5, 5'')] [])\<close>
    and \<open>\<not> content_length_valid (default_config\<lparr>CL_list_of_equal_values := False\<rparr>) (get11 [(''Content-Length'', ''5, 5'')] [])\<close>
    and \<open>content_length_valid (default_config\<lparr>CL_list_of_equal_values := True\<rparr>) (get11 [(''Content-Length'', ''5''), (''Content-Length'', ''5'')] [])\<close>
    and \<open>\<not> content_length_valid (default_config\<lparr>CL_list_of_equal_values := False\<rparr>) (get11 [(''Content-Length'', ''5''), (''Content-Length'', ''5'')] [])\<close>
    and \<open>\<not> content_length_valid (default_config\<lparr>CL_list_of_equal_values := True\<rparr>) (get11 [(''Content-Length'', ''5, 6'')] [])\<close>
    and \<open>\<not> content_length_valid (default_config\<lparr>CL_list_of_equal_values := True\<rparr>) (get11 [(''Content-Length'', ''+5'')] [])\<close>
    and \<open>\<not> content_length_valid (default_config\<lparr>CL_list_of_equal_values := True\<rparr>) (get11 [(''Content-Length'', ''05, 5'')] [])\<close>
    and \<open>content_length_valid (default_config\<lparr>CL_list_of_equal_values := True\<rparr>) (get11 [(''Content-Length'', ''007'')] [])\<close>
    and \<open>content_length_valid (default_config\<lparr>CL_list_of_equal_values := False\<rparr>) (get11 [(''Content-Length'', ''007'')] [])\<close>
  by eval+

lemma example_known_codings_axis:
  shows \<open>pred_R9112_6_1_09 (default_config\<lparr>known_codings := Some [''chunked'']\<rparr>) (get11 [(''Transfer-Encoding'', ''gzip, chunked'')] [])\<close>
    and \<open>\<not> pred_R9112_6_1_09 (default_config\<lparr>known_codings := None\<rparr>) (get11 [(''Transfer-Encoding'', ''gzip, chunked'')] [])\<close>
  by eval+

lemma example_te_cl_precedence_axis:
  shows \<open>body_framing default_config (get11 [(''Content-Length'', ''4''), (''Transfer-Encoding'', ''chunked'')] []) = Chunked_framing\<close>
    and \<open>body_framing_cl_first default_config (get11 [(''Content-Length'', ''4''), (''Transfer-Encoding'', ''chunked'')] []) = Content_length 4\<close>
    and \<open>te_cl_trigger (get11 [(''Content-Length'', ''4''), (''Transfer-Encoding'', ''chunked'')] [])\<close>
    and \<open>pred_R9112_6_3_02 default_config (get11 [(''Content-Length'', ''4''), (''Transfer-Encoding'', ''chunked'')] [])\<close>
  by eval+

text \<open>
  The chunk-extension limit example is @{text example_chunk_extension_limit} in the Predicates theory: the same chunked body satisfies the row under a limit of 3 and violates it with no limit.
\<close>

section \<open>Other axes: segmentation and limits\<close>

text \<open>
  Reading the same octets can also differ because of how they arrive. A segmentation of a stream is a split into non-empty reads. The declarative model sees only the concatenation, so it is
  segmentation-independent by construction (lemma below); the point of the definition is to compare it with implementations. The Netty finding (Impl/Netty_Segmentation_Independence) is
  that a request line exactly at the size limit followed by CRLF is accepted when read in one piece but rejected when a read ends between the CR and the LF, and that a run of leading CR/LF
  octets longer than the limit is rejected in one piece but skipped byte by byte. Such an observation @{text out} is divergent when two segmentations disagree.
\<close>

definition segmentations :: \<open>octet list \<Rightarrow> octet list list set\<close> where
  \<open>segmentations raw = {segs. concat segs = raw \<and> [] \<notin> set segs}\<close>

definition segmentation_divergent :: \<open>(octet list list \<Rightarrow> 'b) \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>segmentation_divergent out raw \<longleftrightarrow> outcome_varies out (segmentations raw)\<close>

lemma declarative_outcome_segmentation_independent:
  \<open>\<not> segmentation_divergent (\<lambda>segs. framing_outcome cfg sel (concat segs)) raw\<close>
  by (auto simp: segmentation_divergent_def outcome_varies_def segmentations_def)

text \<open>
  Limits are an axis of the same kind: a family of configurations that differ in one size limit (here the maximum target length; the field-line, field-value, field-section, method-length
  limits and Netty's initial-line, header and chunk limits are analogous) and @{const divergent_across} applied to it. Two servers with different limits legitimately disagree on long
  inputs, so divergence along this axis is expected and is what makes the limits observable to a smuggler; it is not claimed to be a defect.
\<close>

definition target_limit_family :: \<open>server_config \<Rightarrow> nat option set \<Rightarrow> server_config set\<close> where
  \<open>target_limit_family base limits = {base\<lparr>max_target_length := l\<rparr> | l. l \<in> limits}\<close>

definition target_limit_divergent :: \<open>server_config \<Rightarrow> nat option set \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>target_limit_divergent base limits sel raw \<longleftrightarrow> divergent_across (target_limit_family base limits) sel raw\<close>

section \<open>Inventory of leniency and choice axes\<close>

text \<open>
  Modelled here. The leniency theorems cover one axis: the seven @{text normalise} flags of the leniency record, enumerated by @{const all_leniencies}, with the base configuration, the row
  selection, the segmentation and the limits held fixed, and only the first request of the stream classified. Everything else below is listed but not characterised; the structure
  (@{const outcome_varies}, @{const divergent_across}, @{const segmentation_divergent}, @{const target_limit_divergent}) is open to it.

  \<^descr>[Leniency flags (modelled)] RFC 9112 Section 2.2: ``a recipient MAY recognize a single LF as a line terminator and ignore any preceding CR''; ``a sender MUST NOT generate a bare CR ...
  a recipient of such a bare CR MUST consider that element to be invalid or replace each bare CR with SP''; ``a server that is expecting to receive and parse a request-line SHOULD ignore at
  least one empty line (CRLF) received prior to the request-line''; whitespace between the start-line and the first header field MUST be rejected or consumed (Section 2.2); the request-line
  may be split on whitespace other than SP (Section 3); obs-fold in a field value is rejected or replaced by SP (Section 5.2); RFC 9110 Section 5.5: CR, LF or NUL in a field value is invalid
  or replaced by SP.
  \<^descr>[Row selection (listed)] Which requirement rows are enforced (@{text enabled_default} versus @{text enabled_all}) changes which streams are malformed; this is a row-level axis.
  \<^descr>[Segmentation and limits (defined, not characterised)] The definitions above; the declarative model is independent of segmentation, the Netty decoder is not (finding in
  Netty_Segmentation_Independence). Limit parameters: @{text max_method_length}, @{text max_target_length}, @{text max_field_line_length}, @{text max_field_value_length},
  @{text max_field_section_length}; Netty's initial-line (4096), header (8192, Elasticsearch 16384) and chunk size limits.
  \<^descr>[Framing parameters (characterised per axis)] Section "Framing axes" above. Each theorem varies one axis with all others fixed and states that a request without the axis's trigger
  has the same @{const framing_outcome}: Content-Length syntax (RFC 9112 Section 6.3 item 5; @{text CL_list_of_equal_values}; @{thm content_length_axis_invariant}), unknown transfer
  codings (Sections 6.1, 6.3 item 3; @{text known_codings}, AF-16; @{thm known_codings_axis_invariant}), the chunk-extension limit (Section 7.1.1; @{text max_chunk_ext_length};
  @{thm chunk_ext_limit_axis_invariant}) and the row that rejects Transfer-Encoding together with Content-Length (Section 6.3 item 3, ``might indicate an attempt to perform request
  smuggling ... and ought to be handled as an error''; @{thm te_cl_row_axis_invariant}). The triggers are over-approximations on the parsed request, so the converse is false.
  The head-level taxonomy proxy of the leniency flags does not see body framing; these theorems are at the level of @{const framing_outcome}, which does, but only for the first request.
  Defined but not characterised: the other reading of Transfer-Encoding versus Content-Length precedence (@{const body_framing_cl_first}; the model hard-codes Transfer-Encoding winning, so
  this is not a model switch); comparing list members of Content-Length numerically rather than as strings (so that ``05, 5'' would be valid); chunk-size and chunk-extension syntax
  (@{text chunked_body_decodes} is fixed; AF-08); trailer validation (AF-09).
  \<^descr>[Charsets (listed)] Which octets are accepted in field names and field values (RFC 9110 Section 5.5).
  \<^descr>[Request target and Host (listed)] Request-target forms and validation (AF-03), Host handling (AF-04; RFC 9112 Section 3.2).
  \<^descr>[Implementation switches (listed)] The @{text netty_decoder_variant} fields (@{text netty_fix_http_version} AF-06, @{text netty_fix_websocket_content_length} AF-07,
  @{text netty_fix_chunk_extension} AF-08, @{text netty_fix_unknown_transfer_coding} AF-16, @{text netty_fix_request_target} AF-03, @{text netty_fix_host_header} AF-04,
  @{text netty_fix_trailer_validation} AF-09) and the @{text netty_decoder_config} fields (@{text allow_duplicate_content_lengths}, @{text strict_line_parsing},
  @{text use_rfc9112_transfer_encoding}, @{text chunked_supported}, @{text allow_partial_chunks}). AF-05 (an over-long line gives 400 rather than 414) and AF-01 (no close after a
  header-phase 400) concern the response, not the framing outcome. See conformance/ASSUMED_FIXES.md.

  Consequently ``not divergent'' for the leniency theorems means only: not divergent along the seven flags. The framing theorems add four further axes, each separately, with the rest fixed;
  combinations across axes, and everything marked listed, are not covered. Segmentation and limits findings are recorded as AF-18 in conformance/ASSUMED_FIXES.md.
\<close>

end
