theory Header_Field
  imports Request_Line
begin

section \<open>Overview\<close>

text \<open>
  Component agreement for one header field line between the RFC 9112 grammar
  (\<open>parses_field_line\<close>, from the spec) and the decoder's handling of the line
  (\<open>soundness_header_field_decoder_line\<close>: Netty's \<open>splitHeader\<close> followed by \<open>DefaultHttpHeaders.add\<close>
  with the default name and value validators).

  Grammar rules covered (RFC 9112 \<section>5, RFC 9110 \<section>5.1, \<section>5.5, \<section>5.6.2):
  \<^item> \<open>field-line = field-name ":" OWS field-value OWS\<close>
  \<^item> \<open>field-name = token\<close>: \<open>soundness_header_field_name_validator_accepts_iff\<close>, \<open>soundness_header_field_token_octets_ok\<close>
  \<^item> \<open>OWS = *( SP / HTAB )\<close>: \<open>soundness_header_field_ows_iff_lang\<close>, \<open>soundness_header_field_netty_ows_iff\<close>
  \<^item> \<open>field-value = *field-content\<close>, no leading/trailing whitespace, no CTL
    (\<open>soundness_header_field_field_value_iff\<close>, \<open>soundness_header_field_value_validator_accepts_iff\<close>); this covers NUL,
    bare CR and DEL in values

  Main results: \<open>soundness_header_field_field_line_accepted_of_parses\<close>,
  \<open>soundness_header_field_field_line_parses_of_accepted\<close> and the iff \<open>soundness_header_field_field_line_agreement\<close>.
  No assumed fix is needed at field-line level: Netty's validators coincide with
  the grammar. Whitespace before the colon is rejected because it is not a token
  character (RFC 9112 \<section>5.1).
\<close>

section \<open>1. Character classes: what the grammar and the decoder let through\<close>

text \<open>
  RFC 9110 \<section>5.5: @{verbatim \<open>field-content = field-vchar [ 1*( SP / HTAB / field-vchar ) field-vchar ]\<close>}, @{verbatim \<open>field-vchar = VCHAR / obs-text\<close>}, @{verbatim \<open>field-value = *field-content\<close>};
  \<section>5.6.3: @{verbatim \<open>OWS = *( SP / HTAB )\<close>}. A value is therefore empty or starts and ends with a @{verbatim \<open>field-vchar\<close>} (not SP or HTAB) and has only SP, HTAB, VCHAR and
  obs-text in between. In octet terms (@{text soundness_header_field_value_octet}): HTAB, or at least 0x20 and not DEL; NUL, CR, LF and the other controls are outside the grammar.
  The decoder's value validator (@{const netty_default_value_validator}) accepts exactly the same octets (the first one must also be at least 0x21).
\<close>

definition soundness_header_field_value_octet :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>soundness_header_field_value_octet c = (octet_code c = 9 \<or> (32 \<le> octet_code c \<and> octet_code c \<noteq> 127))\<close>

lemma soundness_header_field_star_of_chars: \<open>\<forall>c \<in> set w. [c] \<in> lang a \<Longrightarrow> w \<in> lang (Star a)\<close>
proof (induction w)
  case Nil
  show ?case by (rule lang_Star_Nil)
next
  case (Cons c w)
  from Cons.prems have \<open>[c] \<in> lang a\<close> \<open>\<forall>x \<in> set w. [x] \<in> lang a\<close> by simp_all
  from lang_Star_Cons[OF this(1) Cons.IH[OF this(2)]]
  show ?case by simp
qed

lemma soundness_header_field_ows_of_ows_octets: \<open>\<forall>c \<in> set w. ows_octet c \<Longrightarrow> w \<in> lang OWS\<close>
  unfolding OWS_def
  by (rule soundness_header_field_star_of_chars) (auto simp: ows_octet_def SP_def HTAB_def lang_Octet)

lemma soundness_header_field_ows_iff_lang: \<open>w \<in> lang OWS \<longleftrightarrow> (\<forall>c \<in> set w. ows_octet c)\<close>
  using lang_OWS_ows soundness_header_field_ows_of_ows_octets by blast

lemma soundness_header_field_field_vchar_iff: \<open>[c] \<in> lang field_vchar \<longleftrightarrow> soundness_header_field_value_octet c \<and> \<not> ows_octet c\<close>
proof -
  have \<open>\<forall>c::octet. netty_octets_match field_vchar [c] = (soundness_header_field_value_octet c \<and> \<not> ows_octet c)\<close>
    unfolding soundness_header_field_value_octet_def ows_octet_def by eval
  then show ?thesis by (simp add: netty_octets_match_iff)
qed

lemma soundness_header_field_netty_ows_iff: \<open>netty_is_ows (netty_byte_of_octet c) \<longleftrightarrow> ows_octet c\<close>
proof -
  have \<open>\<forall>c::octet. netty_is_ows (netty_byte_of_octet c) = ows_octet c\<close>
    unfolding ows_octet_def by eval
  then show ?thesis by simp
qed

lemma soundness_header_field_ows_byte_is_whitespace: \<open>ows_octet c \<Longrightarrow> netty_is_whitespace (netty_byte_of_octet c)\<close>
proof -
  have \<open>\<forall>c::octet. ows_octet c \<longrightarrow> netty_is_whitespace (netty_byte_of_octet c)\<close>
    unfolding ows_octet_def by eval
  then show \<open>ows_octet c \<Longrightarrow> ?thesis\<close> by blast
qed

lemma soundness_header_field_field_vchar_byte_not_whitespace: \<open>[c] \<in> lang field_vchar \<Longrightarrow> \<not> netty_is_whitespace (netty_byte_of_octet c)\<close>
proof -
  have \<open>\<forall>c::octet. netty_octets_match field_vchar [c] \<longrightarrow> \<not> netty_is_whitespace (netty_byte_of_octet c)\<close> by eval
  then show \<open>[c] \<in> lang field_vchar \<Longrightarrow> ?thesis\<close> by (auto simp: netty_octets_match_iff)
qed

lemma soundness_header_field_field_value_octets: \<open>octets_satisfy (\<lambda>c. soundness_header_field_value_octet c) field_value\<close>
  unfolding field_value_def soundness_header_field_value_octet_def by eval

lemma soundness_header_field_field_value_of_chars:
  assumes \<open>v \<noteq> []\<close> \<open>\<not> ows_octet (hd v)\<close> \<open>\<not> ows_octet (last v)\<close> \<open>\<forall>c \<in> set v. soundness_header_field_value_octet c\<close>
  shows \<open>v \<in> lang field_value\<close>
proof -
  have vchar: \<open>[c] \<in> lang field_vchar\<close> if \<open>c \<in> set v\<close> \<open>\<not> ows_octet c\<close> for c using that assms(4) soundness_header_field_field_vchar_iff by blast
  have single: \<open>[c] \<in> lang field_content\<close> if \<open>[c] \<in> lang field_vchar\<close> for c
    unfolding field_content_def by (rule lang_Seq_eq[OF _ that]) (auto simp: Opt_def intro: exI[of _ \<open>[]\<close>])
  have inner_single: \<open>\<And>w. w \<in> lang (SP \<oplus> HTAB \<oplus> field_vchar) \<Longrightarrow> \<exists>c. w = [c]\<close>
    by (auto simp: SP_def HTAB_def lang_Octet dest: lang_field_vchar_E)
  obtain c w where v: \<open>v = c # w\<close> using assms(1) by (cases v) auto
  have c_vchar: \<open>[c] \<in> lang field_vchar\<close> using vchar[of c] assms(2) v by simp
  show ?thesis
  proof (cases \<open>w = []\<close>)
    case True
    with v have \<open>v = [c] @ []\<close> by simp
    moreover have \<open>[c] @ [] \<in> lang (Star field_content)\<close> by (rule lang_Star_Cons[OF single[OF c_vchar] lang_Star_Nil])
    ultimately show ?thesis unfolding field_value_def by metis
  next
    case False
    define mid where \<open>mid = butlast w\<close>
    define d where \<open>d = last w\<close>
    have w: \<open>w = mid @ [d]\<close> using False by (simp add: mid_def d_def)
    have d_vchar: \<open>[d] \<in> lang field_vchar\<close> using vchar[of d] assms(3) v w by simp
    show ?thesis
    proof (cases \<open>mid = []\<close>)
      case True
      with v w have \<open>v = [c] @ [d] @ []\<close> by simp
      moreover have \<open>[c] @ [d] @ [] \<in> lang (Star field_content)\<close>
        by (rule lang_Star_Cons[OF single[OF c_vchar] lang_Star_Cons[OF single[OF d_vchar] lang_Star_Nil]])
      ultimately show ?thesis unfolding field_value_def by metis
    next
      case False
      have mid_in: \<open>mid \<in> lang (Plus1 (SP \<oplus> HTAB \<oplus> field_vchar))\<close>
      proof (subst lang_Plus1_singletons[OF inner_single])
        show \<open>mid \<noteq> [] \<and> (\<forall>x \<in> set mid. [x] \<in> lang (SP \<oplus> HTAB \<oplus> field_vchar))\<close>
        proof (intro conjI ballI)
          show \<open>mid \<noteq> []\<close> by fact
          fix x assume \<open>x \<in> set mid\<close>
          then have xv: \<open>x \<in> set v\<close> using v w by auto
          show \<open>[x] \<in> lang (SP \<oplus> HTAB \<oplus> field_vchar)\<close>
          proof (cases \<open>ows_octet x\<close>)
            case True
            then show ?thesis by (auto simp: ows_octet_def SP_def HTAB_def lang_Octet)
          next
            case False
            with vchar[OF xv] show ?thesis by simp
          qed
        qed
      qed
      have \<open>mid @ [d] \<in> lang (Plus1 (SP \<oplus> HTAB \<oplus> field_vchar) \<odot> field_vchar)\<close> by (rule lang_Seq_eq[OF refl mid_in d_vchar])
      then have \<open>[c] @ (mid @ [d]) \<in> lang field_content\<close>
        unfolding field_content_def by (rule lang_Seq_eq[OF refl c_vchar lang_Opt_I])
      then have \<open>v \<in> lang field_content\<close> using v w by simp
      then have \<open>v @ [] \<in> lang (Star field_content)\<close> by (rule lang_Star_Cons[OF _ lang_Star_Nil])
      then show ?thesis unfolding field_value_def by simp
    qed
  qed
qed

lemma soundness_header_field_field_value_iff:
  \<open>v \<in> lang field_value \<longleftrightarrow> v = [] \<or> (\<not> ows_octet (hd v) \<and> \<not> ows_octet (last v) \<and> (\<forall>c \<in> set v. soundness_header_field_value_octet c))\<close>
proof
  assume \<open>v \<in> lang field_value\<close>
  from field_value_outer[OF this] octets_satisfy_lang[OF soundness_header_field_field_value_octets \<open>v \<in> lang field_value\<close>]
  show \<open>v = [] \<or> (\<not> ows_octet (hd v) \<and> \<not> ows_octet (last v) \<and> (\<forall>c \<in> set v. soundness_header_field_value_octet c))\<close> by (auto simp: outer_not_ows_def)
next
  assume \<open>v = [] \<or> (\<not> ows_octet (hd v) \<and> \<not> ows_octet (last v) \<and> (\<forall>c \<in> set v. soundness_header_field_value_octet c))\<close>
  then show \<open>v \<in> lang field_value\<close>
  proof (elim disjE)
    assume \<open>v = []\<close>
    then show ?thesis unfolding field_value_def by (simp add: lang_Star_Nil)
  next
    assume h: \<open>\<not> ows_octet (hd v) \<and> \<not> ows_octet (last v) \<and> (\<forall>c \<in> set v. soundness_header_field_value_octet c)\<close>
    show ?thesis
    proof (cases \<open>v = []\<close>)
      case True
      then show ?thesis unfolding field_value_def by (simp add: lang_Star_Nil)
    next
      case False
      with h show ?thesis by (intro soundness_header_field_field_value_of_chars) auto
    qed
  qed
qed


section \<open>2. The decoder's scan of a header line (@{const netty_split_header})\<close>

text \<open>
  @{verbatim \<open>splitHeader\<close>} (HttpObjectDecoder.java:1177-1224) makes three scans over the line: for the first colon, over the OWS after it
  (@{verbatim \<open>findNonWhitespace\<close>}, which throws on any other Java whitespace byte) and backwards over the trailing OWS
  (@{verbatim \<open>findEndOfString\<close>}). Each scan is characterised on its own, then composed in @{text soundness_header_field_split_header_iff}.
\<close>

lemma soundness_header_field_ows_byte_whitespace: \<open>netty_is_ows b \<Longrightarrow> netty_is_whitespace b\<close>
proof -
  have \<open>netty_is_whitespace 32\<close> \<open>netty_is_whitespace 9\<close> unfolding netty_is_whitespace_def netty_table_get_def by eval+
  then show \<open>netty_is_ows b \<Longrightarrow> ?thesis\<close> by (auto simp: netty_is_ows_def)
qed

lemma soundness_header_field_name_end_scan:
  \<open>lim = length line \<Longrightarrow> s \<le> lim \<Longrightarrow>
    netty_split_header_name_end True line s lim = s + length (takeWhile (\<lambda>b. b \<noteq> 58) (drop s line))\<close>
proof (induct True line s lim rule: netty_split_header_name_end.induct)
  case (1 line name_end limit)
  show ?case
  proof (cases \<open>name_end < limit\<close>)
    case True
    then have d: \<open>drop name_end line = line ! name_end # drop (Suc name_end) line\<close> using 1(2) by (simp add: Cons_nth_drop_Suc)
    show ?thesis
    proof (cases \<open>line ! name_end = 58\<close>)
      case True
      with \<open>name_end < limit\<close> d show ?thesis by simp
    next
      case False
      with \<open>name_end < limit\<close> d 1 show ?thesis by simp
    qed
  next
    case False
    with 1 show ?thesis by simp
  qed
qed

lemma soundness_header_field_drop_cons: \<open>drop c line = y # zs \<Longrightarrow> c < length line \<and> line ! c = y \<and> drop (Suc c) line = zs\<close>
proof -
  assume h: \<open>drop c line = y # zs\<close>
  then have hc: \<open>c < length line\<close> by (metis drop_eq_Nil2 list.discI not_less)
  show ?thesis using Cons_nth_drop_Suc[OF hc] h hc by auto
qed

lemma soundness_header_field_find_non_whitespace_scan:
  assumes \<open>drop c line = os @ rest\<close> \<open>\<forall>b \<in> set os. netty_is_ows b\<close> \<open>\<forall>x r. rest = x # r \<longrightarrow> \<not> netty_is_ows x\<close>
  shows \<open>netty_find_non_whitespace line c (length line) =
    (case rest of
       [] \<Rightarrow> Netty_returns (length line)
     | x # _ \<Rightarrow>
         if \<not> netty_is_whitespace x then Netty_returns (c + length os)
         else Netty_throws (Illegal_argument_exception ''Invalid separator, only a single space or horizontal tab allowed''))\<close>
  using assms
proof (induction os arbitrary: c)
  case Nil
  show ?case
  proof (cases rest)
    case Nil
    with \<open>drop c line = [] @ rest\<close> have \<open>length line \<le> c\<close> by simp
    then show ?thesis using Nil by (auto simp: netty_find_non_whitespace.simps)
  next
    case (Cons x r)
    from soundness_header_field_drop_cons[of c line x r] Nil.prems(1) Cons
    have \<open>c < length line\<close> \<open>line ! c = x\<close> by simp_all
    moreover have \<open>\<not> netty_is_ows x\<close> using Nil.prems(3) Cons by simp
    ultimately show ?thesis using Cons by (simp add: netty_find_non_whitespace.simps)
  qed
next
  case (Cons y os)
  from soundness_header_field_drop_cons[of c line y \<open>os @ rest\<close>] Cons.prems(1)
  have cl: \<open>c < length line\<close> \<open>line ! c = y\<close> \<open>drop (Suc c) line = os @ rest\<close> by simp_all
  have y: \<open>netty_is_ows y\<close> using Cons.prems(2) by simp
  have step: \<open>netty_find_non_whitespace line c (length line) = netty_find_non_whitespace line (Suc c) (length line)\<close>
    using cl y soundness_header_field_ows_byte_whitespace by (simp add: netty_find_non_whitespace.simps)
  show ?case using Cons.IH[OF cl(3)] Cons.prems(2,3) step by (simp split: list.splits)
qed

lemma soundness_header_field_find_end_scan:
  assumes \<open>xs \<noteq> []\<close> \<open>\<not> netty_is_ows x\<close> \<open>\<forall>b \<in> set ys. netty_is_ows b\<close> \<open>k \<le> length ys\<close>
  shows \<open>netty_find_end_of_string_loop (xs @ x # ys) 0 (length xs + k) = length xs + 1\<close>
  using assms(4)
proof (induction k)
  case 0
  show ?case using assms(1,2) by (subst netty_find_end_of_string_loop.simps) (auto simp: nth_append)
next
  case (Suc k)
  have \<open>(xs @ x # ys) ! (length xs + Suc k) = ys ! k\<close> by (simp add: nth_append)
  moreover have \<open>netty_is_ows (ys ! k)\<close> using assms(3) Suc.prems by simp
  ultimately show ?case using Suc by (subst netty_find_end_of_string_loop.simps) simp
qed

lemma soundness_header_field_split_header_of_shape:
  assumes \<open>line = pre @ 58 # os @ val @ ts\<close> \<open>58 \<notin> set pre\<close> \<open>\<forall>b \<in> set os. netty_is_ows b\<close> \<open>\<forall>b \<in> set ts. netty_is_ows b\<close>
    \<open>val = [] \<and> ts = [] \<or> val \<noteq> [] \<and> \<not> netty_is_whitespace (hd val) \<and> \<not> netty_is_ows (last val)\<close>
  shows \<open>netty_split_header True line = Netty_returns (pre, map netty_octet_of_byte val)\<close>
proof -
  have name_end: \<open>netty_split_header_name_end True line 0 (length line) = length pre\<close>
  proof -
    have \<open>takeWhile (\<lambda>b. b \<noteq> 58) line = pre\<close> 
    proof -
      have \<open>\<And>pre. 58 \<notin> set pre \<Longrightarrow> takeWhile (\<lambda>b. b \<noteq> (58::int)) (pre @ 58 # rest) = pre\<close> for rest
      proof -
        fix pre :: \<open>int list\<close> assume \<open>58 \<notin> set pre\<close>
        then show \<open>takeWhile (\<lambda>b. b \<noteq> (58::int)) (pre @ 58 # rest) = pre\<close> by (induction pre) auto
      qed
      from this[OF assms(2)] assms(1) show ?thesis by blast
    qed
    then show ?thesis using soundness_header_field_name_end_scan[of \<open>length line\<close> line 0] by simp
  qed
  have colon_end: \<open>netty_split_header_colon_end line (length pre) (length line) = Suc (length pre)\<close>
    using assms(1) by (simp add: nth_append)
  have lt: \<open>length pre < length line\<close> using assms(1) by simp
  have name: \<open>netty_split_header_name line 0 (length pre - 0) = pre\<close> using assms(1) by (simp add: netty_split_header_name_def)
  have drop_c: \<open>drop (Suc (length pre)) line = os @ (val @ ts)\<close> using assms(1) by simp
  show ?thesis
  proof (cases \<open>val = []\<close>)
    case True
    with assms(5) have ts: \<open>ts = []\<close> by simp
    have \<open>netty_find_non_whitespace line (Suc (length pre)) (length line) = Netty_returns (length line)\<close>
      using soundness_header_field_find_non_whitespace_scan[OF drop_c assms(3)] True ts by simp
    then show ?thesis using True ts name_end colon_end lt name
      by (simp add: netty_split_header_def Let_def netty_bind_def del: netty_split_header_name_end.simps netty_split_header_colon_end.simps netty_find_non_whitespace.simps netty_find_end_of_string_loop.simps)
  next
    case False
    with assms(5) have hd: \<open>\<not> netty_is_whitespace (hd val)\<close> and last: \<open>\<not> netty_is_ows (last val)\<close> by simp_all
    obtain x r where val: \<open>val = x # r\<close> using False by (cases val) auto
    have nows: \<open>\<forall>y r'. val @ ts = y # r' \<longrightarrow> \<not> netty_is_ows y\<close> using hd val soundness_header_field_ows_byte_whitespace by auto
    have vs: \<open>netty_find_non_whitespace line (Suc (length pre)) (length line) = Netty_returns (Suc (length pre) + length os)\<close>
      using soundness_header_field_find_non_whitespace_scan[OF drop_c assms(3) nows] val hd by simp
    define xs where \<open>xs = pre @ 58 # os @ butlast val\<close>
    have line: \<open>line = xs @ last val # ts\<close> using assms(1) False by (simp add: xs_def)
    have xs_ne: \<open>xs \<noteq> []\<close> by (simp add: xs_def)
    have ll: \<open>length line - 1 = length xs + length ts\<close> using line by simp
    have key: \<open>netty_find_end_of_string_loop line 0 (length xs + length ts) = length xs + 1\<close>
      by (subst line) (rule soundness_header_field_find_end_scan[OF xs_ne last assms(4) order_refl])
    have vend: \<open>netty_find_end_of_string line 0 (length line) = length xs + 1\<close>
      unfolding netty_find_end_of_string_def using key ll by simp
    have len: \<open>length xs + 1 - (Suc (length pre) + length os) = length val\<close> using False by (simp add: xs_def)
    have lt2: \<open>Suc (length pre + length os) < length line\<close> using assms(1) False by (cases val) auto
    have lx: \<open>length pre + length os < length xs\<close> using False by (cases val) (auto simp: xs_def)
    have \<open>take (length val) (drop (Suc (length pre) + length os) line) = val\<close> using assms(1) by simp
    then show ?thesis using False vs name_end colon_end lt name vend len lt2 lx
      by (simp add: netty_split_header_def Let_def netty_bind_def netty_lang_ascii_string_def del: netty_split_header_name_end.simps netty_split_header_colon_end.simps netty_find_non_whitespace.simps netty_find_end_of_string_loop.simps)
  qed
qed

lemma soundness_header_field_split_header_shape_of_returns:
  assumes \<open>netty_split_header True line = Netty_returns nv\<close>
  shows \<open>\<exists>pre os val ts. line = pre @ 58 # os @ val @ ts \<and> 58 \<notin> set pre \<and> (\<forall>b \<in> set os. netty_is_ows b) \<and> (\<forall>b \<in> set ts. netty_is_ows b) \<and>
    (val = [] \<and> ts = [] \<or> val \<noteq> [] \<and> \<not> netty_is_whitespace (hd val) \<and> \<not> netty_is_ows (last val))\<close>
proof -
  have colon: \<open>58 \<in> set line\<close>
  proof (rule ccontr)
    assume \<open>58 \<notin> set line\<close>
    then have tw: \<open>takeWhile (\<lambda>b. b \<noteq> 58) line = line\<close> by (subst takeWhile_eq_all_conv) auto
    have \<open>netty_split_header_name_end True line 0 (length line) = length line\<close> using soundness_header_field_name_end_scan[of \<open>length line\<close> line 0] by (simp add: tw del: netty_split_header_name_end.simps netty_split_header_colon_end.simps netty_find_non_whitespace.simps netty_find_end_of_string_loop.simps)
    with assms show False by (simp add: netty_split_header_def Let_def del: netty_split_header_name_end.simps netty_split_header_colon_end.simps netty_find_non_whitespace.simps netty_find_end_of_string_loop.simps)
  qed
  obtain pre post where line: \<open>line = pre @ 58 # post\<close> and pre: \<open>58 \<notin> set pre\<close> using split_list_first[OF colon] by blast
  define os where \<open>os = takeWhile netty_is_ows post\<close>
  define rest where \<open>rest = dropWhile netty_is_ows post\<close>
  have post: \<open>post = os @ rest\<close> by (simp add: os_def rest_def)
  have os_ows: \<open>\<forall>b \<in> set os. netty_is_ows b\<close> using set_takeWhileD by (fastforce simp: os_def)
  have rest_nows: \<open>\<forall>x r. rest = x # r \<longrightarrow> \<not> netty_is_ows x\<close> by (metis dropWhile_eq_Cons_conv rest_def)
  have name_end: \<open>netty_split_header_name_end True line 0 (length line) = length pre\<close>
  proof -
    have \<open>\<And>pre. 58 \<notin> set pre \<Longrightarrow> takeWhile (\<lambda>b. b \<noteq> (58::int)) (pre @ 58 # rest) = pre\<close> for rest
    proof -
      fix pre :: \<open>int list\<close> assume \<open>58 \<notin> set pre\<close>
      then show \<open>takeWhile (\<lambda>b. b \<noteq> (58::int)) (pre @ 58 # rest) = pre\<close> by (induction pre) auto
    qed
    from this[OF pre] line show ?thesis using soundness_header_field_name_end_scan[of \<open>length line\<close> line 0] by simp
  qed
  have colon_end: \<open>netty_split_header_colon_end line (length pre) (length line) = Suc (length pre)\<close> using line by (simp add: nth_append)
  have lt: \<open>length pre < length line\<close> using line by simp
  have drop_c: \<open>drop (Suc (length pre)) line = os @ rest\<close> using line post by simp
  note scan = soundness_header_field_find_non_whitespace_scan[OF drop_c os_ows rest_nows]
  show ?thesis
  proof (cases rest)
    case Nil
    with post line os_ows show ?thesis by (intro exI[of _ pre] exI[of _ post] exI[of _ \<open>[]\<close>]) (auto simp: pre)
  next
    case (Cons x r)
    have x_ws: \<open>\<not> netty_is_whitespace x\<close>
    proof
      assume \<open>netty_is_whitespace x\<close>
      with scan Cons have \<open>netty_find_non_whitespace line (Suc (length pre)) (length line) = Netty_throws (Illegal_argument_exception ''Invalid separator, only a single space or horizontal tab allowed'')\<close> by simp
      then have \<open>netty_split_header True line = Netty_throws (Illegal_argument_exception ''Invalid separator, only a single space or horizontal tab allowed'')\<close>
        using name_end colon_end lt by (simp add: netty_split_header_def Let_def netty_bind_def del: netty_split_header_name_end.simps netty_split_header_colon_end.simps netty_find_non_whitespace.simps netty_find_end_of_string_loop.simps)
      with assms show False by simp
    qed
    define ts where \<open>ts = rev (takeWhile netty_is_ows (rev rest))\<close>
    define val where \<open>val = rev (dropWhile netty_is_ows (rev rest))\<close>
    have rest_eq: \<open>rest = val @ ts\<close> by (metis append_take_drop_id rev_append rev_rev_ident ts_def val_def takeWhile_dropWhile_id)
    have ts_ows: \<open>\<forall>b \<in> set ts. netty_is_ows b\<close> using set_takeWhileD by (fastforce simp: ts_def)
    have dw_ne: \<open>dropWhile netty_is_ows (rev rest) \<noteq> []\<close>
    proof
      assume \<open>dropWhile netty_is_ows (rev rest) = []\<close>
      then have \<open>\<forall>b \<in> set (rev rest). netty_is_ows b\<close> by (simp add: dropWhile_eq_Nil_conv)
      with Cons rest_nows show False by auto
    qed
    then have val_ne: \<open>val \<noteq> []\<close> by (simp add: val_def)
    have last_val: \<open>\<not> netty_is_ows (last val)\<close>
      using hd_dropWhile[OF dw_ne] by (simp add: val_def last_rev)
    have hd_val: \<open>hd val = x\<close> using val_ne rest_eq Cons by (cases val) auto
    show ?thesis
      by (intro exI[of _ pre] exI[of _ os] exI[of _ val] exI[of _ ts])
         (use line post rest_eq pre os_ows ts_ows val_ne last_val hd_val x_ws in auto)
  qed
qed

definition soundness_header_field_decoder_line :: \<open>octet list \<Rightarrow> (netty_header_name \<times> netty_header_value) netty_result\<close> where
  \<open>soundness_header_field_decoder_line line =
    netty_bind (netty_split_header True (netty_bytes_of_string line)) (\<lambda>nv.
      netty_bind (netty_headers_add [] (fst nv) (snd nv)) (\<lambda>_. Netty_returns nv))\<close>



section \<open>3. Validators and the agreement theorem\<close>

text \<open>
  After the split the header goes through @{const netty_headers_add}: the name validator (non-empty, token characters only) and the value
  validator (@{const netty_default_value_validator}, the transcription of @{verbatim \<open>HttpHeaderValidationUtil.validateValidHeaderValue\<close>}).
  @{const soundness_header_field_decoder_line} is the verdict of both on one field line (the part of @{verbatim \<open>readHeaders\<close>} that does not depend on the previous
  line). Theorem @{text soundness_header_field_field_line_agreement} says that it returns exactly when @{const parses_field_line} holds, with the same name and value.
\<close>

lemma soundness_header_field_octet_of_byte_of_octet: \<open>netty_octet_of_byte (netty_byte_of_octet c) = c\<close>
proof -
  have \<open>\<forall>c::octet. netty_octet_of_byte (netty_byte_of_octet c) = c\<close> by eval
  then show ?thesis by blast
qed

lemma soundness_header_field_byte_is_colon: \<open>netty_byte_of_octet c = 58 \<longleftrightarrow> c = colon_octet\<close>
proof -
  have \<open>\<forall>c::octet. netty_byte_of_octet c = 58 \<longleftrightarrow> c = colon_octet\<close> by eval
  then show ?thesis by blast
qed

lemma soundness_header_field_token_octets_ok: \<open>octets_satisfy (\<lambda>c. c \<noteq> colon_octet \<and> netty_is_valid_token_char (netty_byte_of_octet c)) token\<close>
  unfolding token_def tchar_def by eval

lemma soundness_header_field_name_validator_accepts_iff:
  \<open>netty_default_name_validator n = None \<longleftrightarrow> n \<noteq> [] \<and> (\<forall>b \<in> set n. netty_is_valid_token_char b)\<close>
  by (cases n) (auto simp: netty_default_name_validator_def netty_validate_ascii_string_token_def netty_first_index_def split: if_splits)

lemma soundness_header_field_value_validator_accepts_iff:
  \<open>netty_default_value_validator v = None \<longleftrightarrow>
    v = [] \<or> (33 \<le> octet_code (hd v) \<and> octet_code (hd v) \<noteq> 127 \<and>
      (\<forall>c \<in> set (tl v). \<not> ((octet_code c < 32 \<and> octet_code c \<noteq> 9) \<or> octet_code c = 127)))\<close>
  by (cases v)
     (auto simp: netty_default_value_validator_def netty_validate_valid_header_value_def netty_verify_valid_header_value_char_sequence_def
        netty_first_index_def Let_def split: if_splits option.splits)

lemma soundness_header_field_map_byte_decomp:
  assumes \<open>map netty_byte_of_octet L = pre @ 58 # os @ val @ ts\<close>
  obtains pre' os' val' ts' where \<open>L = pre' @ colon_octet # os' @ val' @ ts'\<close> \<open>map netty_byte_of_octet pre' = pre\<close> \<open>map netty_byte_of_octet os' = os\<close>
    \<open>map netty_byte_of_octet val' = val\<close> \<open>map netty_byte_of_octet ts' = ts\<close>
proof -
  from assms obtain pre' r1 where L1: \<open>L = pre' @ r1\<close> \<open>map netty_byte_of_octet pre' = pre\<close> \<open>map netty_byte_of_octet r1 = 58 # os @ val @ ts\<close>
    by (auto simp: map_eq_append_conv)
  from L1(3) obtain c r2 where r1: \<open>r1 = c # r2\<close> \<open>netty_byte_of_octet c = 58\<close> \<open>map netty_byte_of_octet r2 = os @ val @ ts\<close> by (auto simp: map_eq_Cons_conv)
  from r1(3) obtain os' r3 where r2: \<open>r2 = os' @ r3\<close> \<open>map netty_byte_of_octet os' = os\<close> \<open>map netty_byte_of_octet r3 = val @ ts\<close> using r1(3) by (metis map_eq_append_conv)
  from r2(3) obtain val' ts' where r3: \<open>r3 = val' @ ts'\<close> \<open>map netty_byte_of_octet val' = val\<close> \<open>map netty_byte_of_octet ts' = ts\<close> using r2(3) by (metis map_eq_append_conv)
  show thesis using L1 r1 r2 r3 soundness_header_field_byte_is_colon by (intro that[of pre' os' val' ts']) auto
qed


lemma soundness_header_field_value_nonows_code: \<open>soundness_header_field_value_octet c \<Longrightarrow> \<not> ows_octet c \<Longrightarrow> 33 \<le> octet_code c \<and> octet_code c \<noteq> 127\<close>
proof -
  have \<open>\<forall>c::octet. soundness_header_field_value_octet c \<longrightarrow> \<not> ows_octet c \<longrightarrow> 33 \<le> octet_code c \<and> octet_code c \<noteq> 127\<close> unfolding soundness_header_field_value_octet_def ows_octet_def by eval
  then show \<open>soundness_header_field_value_octet c \<Longrightarrow> \<not> ows_octet c \<Longrightarrow> ?thesis\<close> by blast
qed

lemma soundness_header_field_field_name_facts:
  assumes \<open>n \<in> lang field_name\<close>
  shows \<open>n \<noteq> []\<close> \<open>\<forall>c \<in> set n. c \<noteq> colon_octet \<and> netty_is_valid_token_char (netty_byte_of_octet c)\<close>
proof -
  have \<open>[] \<notin> lang field_name\<close> unfolding lang_iff_rm field_name_def token_def tchar_def by eval
  with assms show \<open>n \<noteq> []\<close> by auto
  show \<open>\<forall>c \<in> set n. c \<noteq> colon_octet \<and> netty_is_valid_token_char (netty_byte_of_octet c)\<close>
    using octets_satisfy_lang[OF soundness_header_field_token_octets_ok] assms unfolding field_name_def by blast
qed

lemma soundness_header_field_field_line_accepted_of_parses:
  assumes \<open>parses_field_line L (n, v)\<close>
  shows \<open>soundness_header_field_decoder_line L = Netty_returns (map netty_byte_of_octet n, v)\<close>
proof -
  from assms obtain ows1 ows2 where h: \<open>n \<in> lang field_name\<close> \<open>ows1 \<in> lang OWS\<close> \<open>v \<in> lang field_value\<close> \<open>ows2 \<in> lang OWS\<close>
    \<open>L = n @ colon_octet # ows1 @ v @ ows2\<close> by (auto simp: parses_field_line_def)
  note n = soundness_header_field_field_name_facts[OF h(1)]
  have v: \<open>v = [] \<or> (\<not> ows_octet (hd v) \<and> \<not> ows_octet (last v) \<and> (\<forall>c \<in> set v. soundness_header_field_value_octet c))\<close> using h(3) soundness_header_field_field_value_iff by blast
  obtain os val ts where shape: \<open>L = n @ colon_octet # os @ val @ ts\<close> \<open>val = v\<close> \<open>\<forall>c \<in> set os. ows_octet c\<close> \<open>\<forall>c \<in> set ts. ows_octet c\<close>
    \<open>val = [] \<and> ts = [] \<or> val \<noteq> [] \<and> \<not> ows_octet (hd val) \<and> \<not> ows_octet (last val) \<and> (\<forall>c \<in> set val. soundness_header_field_value_octet c)\<close>
  proof (cases \<open>v = []\<close>)
    case True
    then show thesis using h lang_OWS_ows that[of \<open>ows1 @ ows2\<close> \<open>[]\<close> \<open>[]\<close>] by auto
  next
    case False
    then show thesis using h v lang_OWS_ows that[of ows1 v ows2] by auto
  qed
  have bytes: \<open>map netty_byte_of_octet L = map netty_byte_of_octet n @ 58 # map netty_byte_of_octet os @ map netty_byte_of_octet val @ map netty_byte_of_octet ts\<close>
    using shape(1) soundness_header_field_byte_is_colon[of colon_octet] by simp
  have p1: \<open>58 \<notin> set (map netty_byte_of_octet n)\<close>
  proof
    assume \<open>58 \<in> set (map netty_byte_of_octet n)\<close>
    then obtain c where \<open>c \<in> set n\<close> \<open>netty_byte_of_octet c = 58\<close> by auto
    with n(2) soundness_header_field_byte_is_colon
    show False by blast
  qed
  have p2: \<open>\<forall>b \<in> set (map netty_byte_of_octet os). netty_is_ows b\<close> using shape(3) soundness_header_field_netty_ows_iff by auto
  have p3: \<open>\<forall>b \<in> set (map netty_byte_of_octet ts). netty_is_ows b\<close> using shape(4) soundness_header_field_netty_ows_iff by auto
  have p4: \<open>map netty_byte_of_octet val = [] \<and> map netty_byte_of_octet ts = [] \<or>
      map netty_byte_of_octet val \<noteq> [] \<and> \<not> netty_is_whitespace (hd (map netty_byte_of_octet val)) \<and> \<not> netty_is_ows (last (map netty_byte_of_octet val))\<close>
  proof (cases \<open>val = []\<close>)
    case True
    then show ?thesis using shape(5) by simp
  next
    case False
    with shape(5) have s5: \<open>\<not> ows_octet (hd val)\<close> \<open>\<not> ows_octet (last val)\<close> \<open>\<forall>c \<in> set val. soundness_header_field_value_octet c\<close> by simp_all
    have \<open>hd val \<in> set val\<close> using False by simp
    then have \<open>[hd val] \<in> lang field_vchar\<close> using s5 soundness_header_field_field_vchar_iff by blast
    then show ?thesis using False s5 soundness_header_field_field_vchar_byte_not_whitespace soundness_header_field_netty_ows_iff by (simp add: hd_map last_map)
  qed
  have split: \<open>netty_split_header True (netty_bytes_of_string L) = Netty_returns (map netty_byte_of_octet n, v)\<close>
    using soundness_header_field_split_header_of_shape[OF bytes p1 p2 p3 p4] shape(2) by (simp add: netty_bytes_of_string_def soundness_header_field_octet_of_byte_of_octet comp_def)
  have name_ok: \<open>netty_default_name_validator (map netty_byte_of_octet n) = None\<close>
    using n by (auto simp: soundness_header_field_name_validator_accepts_iff)
  have value_ok: \<open>netty_default_value_validator v = None\<close>
  proof (cases \<open>v = []\<close>)
    case True
    then show ?thesis by (simp add: soundness_header_field_value_validator_accepts_iff)
  next
    case False
    with v have v': \<open>\<not> ows_octet (hd v)\<close> \<open>\<forall>c \<in> set v. soundness_header_field_value_octet c\<close> by simp_all
    have \<open>33 \<le> octet_code (hd v)\<close> \<open>octet_code (hd v) \<noteq> 127\<close> using soundness_header_field_value_nonows_code[of \<open>hd v\<close>] v' False by auto
    have \<open>\<forall>c \<in> set (tl v). soundness_header_field_value_octet c\<close> using v'(2) False by (meson list.set_sel(2))
    then show ?thesis using False \<open>33 \<le> octet_code (hd v)\<close> \<open>octet_code (hd v) \<noteq> 127\<close> by (auto simp: soundness_header_field_value_validator_accepts_iff soundness_header_field_value_octet_def)
  qed
  show ?thesis
    unfolding soundness_header_field_decoder_line_def using split name_ok value_ok
    by (simp add: netty_bind_def netty_headers_add_def netty_headers_add_with_def)
qed


lemma soundness_header_field_field_line_parses_of_accepted:
  assumes \<open>soundness_header_field_decoder_line L = Netty_returns (nb, v)\<close>
  shows \<open>\<exists>n. parses_field_line L (n, v) \<and> nb = map netty_byte_of_octet n\<close>
proof -
  from assms obtain nv where split: \<open>netty_split_header True (netty_bytes_of_string L) = Netty_returns nv\<close>
    and add: \<open>netty_headers_add [] (fst nv) (snd nv) \<noteq> Netty_throws e\<close> for e
    by (cases \<open>netty_split_header True (netty_bytes_of_string L)\<close>) (auto simp: soundness_header_field_decoder_line_def netty_bind_def split: netty_result.splits)
  from assms split obtain nb' v' where nv: \<open>nv = (nb', v')\<close> by (cases nv) auto
  from assms split nv have validators: \<open>netty_default_name_validator nb = None\<close> \<open>netty_default_value_validator v = None\<close> \<open>nb' = nb\<close> \<open>v' = v\<close>
    by (auto simp: soundness_header_field_decoder_line_def netty_bind_def netty_headers_add_def netty_headers_add_with_def split: option.splits netty_result.splits)
  from soundness_header_field_split_header_shape_of_returns[OF split]
  obtain pre os val ts where
    shape: \<open>netty_bytes_of_string L = pre @ 58 # os @ val @ ts\<close> \<open>58 \<notin> set pre\<close> \<open>\<forall>b \<in> set os. netty_is_ows b\<close> \<open>\<forall>b \<in> set ts. netty_is_ows b\<close>
    \<open>val = [] \<and> ts = [] \<or> val \<noteq> [] \<and> \<not> netty_is_whitespace (hd val) \<and> \<not> netty_is_ows (last val)\<close> by blast
  from soundness_header_field_split_header_of_shape[OF shape] split nv validators
  have nb_v: \<open>nb = pre\<close> \<open>v = map netty_octet_of_byte val\<close> by simp_all
  from shape(1) have \<open>map netty_byte_of_octet L = pre @ 58 # os @ val @ ts\<close> by (simp add: netty_bytes_of_string_def)
  from soundness_header_field_map_byte_decomp[OF this]
  obtain pre' os' val' ts' where L: \<open>L = pre' @ colon_octet # os' @ val' @ ts'\<close>
    and m: \<open>map netty_byte_of_octet pre' = pre\<close> \<open>map netty_byte_of_octet os' = os\<close> \<open>map netty_byte_of_octet val' = val\<close> \<open>map netty_byte_of_octet ts' = ts\<close> .
  have v_eq: \<open>v = val'\<close>
  proof -
    have \<open>v = map netty_octet_of_byte (map netty_byte_of_octet val')\<close> using nb_v(2) m(3) by simp
    then show ?thesis by (simp add: soundness_header_field_octet_of_byte_of_octet comp_def)
  qed
  have nb_pre: \<open>nb = map netty_byte_of_octet pre'\<close> using nb_v(1) m(1) by simp
  have name_valid: \<open>pre' \<noteq> []\<close> \<open>\<forall>c \<in> set pre'. netty_is_valid_token_char (netty_byte_of_octet c)\<close>
    using validators(1) nb_v(1) m(1) by (auto simp: soundness_header_field_name_validator_accepts_iff)
  have tok: \<open>pre' \<in> lang field_name\<close> unfolding field_name_def by (simp add: lang_token_iff_netty_valid name_valid)
  have os_ows: \<open>os' \<in> lang OWS\<close> using m(2) shape(3) by (intro soundness_header_field_ows_of_ows_octets) (auto simp: soundness_header_field_netty_ows_iff)
  from shape(5) show ?thesis
  proof
    assume e: \<open>val = [] \<and> ts = []\<close>
    then have \<open>val' = []\<close> \<open>ts' = []\<close> using m by simp_all
    have empty_ows: \<open>[] \<in> lang OWS\<close> by (rule soundness_header_field_ows_of_ows_octets) simp
    have empty_value: \<open>[] \<in> lang field_value\<close> unfolding field_value_def by (rule lang_Star_Nil)
    have \<open>parses_field_line L (pre', v)\<close> unfolding parses_field_line_def
      by (rule exI[of _ os'], rule exI[of _ \<open>[]\<close>]) (use L v_eq tok os_ows empty_ows empty_value \<open>val' = []\<close> \<open>ts' = []\<close> in auto)
    then show ?thesis using nb_pre by blast
  next
    assume e: \<open>val \<noteq> [] \<and> \<not> netty_is_whitespace (hd val) \<and> \<not> netty_is_ows (last val)\<close>
    then have ne: \<open>val' \<noteq> []\<close> using m(3) by auto
    have hd': \<open>\<not> ows_octet (hd val')\<close> using e m(3) ne soundness_header_field_ows_byte_is_whitespace by (auto simp: hd_map)
    have last': \<open>\<not> ows_octet (last val')\<close> using e m(3) ne soundness_header_field_netty_ows_iff by (auto simp: last_map)
    have chars: \<open>\<forall>c \<in> set val'. soundness_header_field_value_octet c\<close>
    proof -
      have a: \<open>33 \<le> octet_code (hd v)\<close> \<open>octet_code (hd v) \<noteq> 127\<close> \<open>\<forall>c \<in> set (tl v). \<not> ((octet_code c < 32 \<and> octet_code c \<noteq> 9) \<or> octet_code c = 127)\<close>
        using validators(2) ne v_eq by (auto simp: soundness_header_field_value_validator_accepts_iff)
      show ?thesis
      proof
        fix c assume c: \<open>c \<in> set val'\<close>
        show \<open>soundness_header_field_value_octet c\<close>
        proof (cases \<open>c = hd val'\<close>)
          case True
          then show ?thesis using a v_eq by (auto simp: soundness_header_field_value_octet_def)
        next
          case False
          with c ne have \<open>c \<in> set (tl val')\<close> by (cases val') auto
          then show ?thesis using a(3) v_eq by (auto simp: soundness_header_field_value_octet_def)
        qed
      qed
    qed
    have \<open>val' \<in> lang field_value\<close> using hd' last' chars ne soundness_header_field_field_value_iff by blast
    moreover have ts_ows: \<open>ts' \<in> lang OWS\<close> using m(4) shape(4) by (intro soundness_header_field_ows_of_ows_octets) (auto simp: soundness_header_field_netty_ows_iff)
    ultimately have \<open>parses_field_line L (pre', v)\<close> unfolding parses_field_line_def
      by (rule_tac exI[of _ os'], rule_tac exI[of _ ts']) (use L v_eq tok os_ows in auto)
    then show ?thesis using nb_pre by blast
  qed
qed

theorem soundness_header_field_field_line_agreement:
  \<open>(\<exists>name_bytes value. soundness_header_field_decoder_line L = Netty_returns (name_bytes, value)) \<longleftrightarrow> (\<exists>name value. parses_field_line L (name, value))\<close>
  using soundness_header_field_field_line_accepted_of_parses soundness_header_field_field_line_parses_of_accepted by blast

end
