theory Header_Stage
  imports Header_Field Line_Parser
begin

section \<open>Overview\<close>

text \<open>
  Soundness of the header loop (contract part header fields, and the obs-fold part of the leading-lines and request-line parts), whole-buffer decoder, one direction:
  \<^emph>\<open>whatever @{const netty_read_headers_loop} accepts is what the profile reads\<close>.

  Top-down:
  \<^enum> Section 1: the profile's view of the lines of the head. @{const obs_fold_step} (RFC 9112 section 5.2: an obs-fold is replaced by a SP) is applied to
    the raw lines; @{text soundness_header_stage_invariant} relates the decoder state to the folded lines read so far: the completed ones are field lines of the profile
    (@{const parses_field_line}) and are exactly the decoder's headers, the last one is the pending header (name, value) of the Java locals.
  \<^enum> Section 2: @{const netty_string_trim} is the profile's trimming of OWS, for a continuation line that AF-19 let through.
  \<^enum> Section 3: adding the pending header (@{verbatim \<open>headers.add(name, value)\<close>}) succeeds only if the pending line is a field line of the profile.
  \<^enum> Section 4: one line (@{const netty_read_headers_handle_line_checked}) preserves @{text soundness_header_stage_invariant}, with the profile folding the line in
    (@{const obs_fold_step}). This is the line-level soundness lemma: continuation or new field, same as the profile.
\<close>

section \<open>1. The invariant\<close>

definition soundness_header_stage_headers :: \<open>(octet list \<times> octet list) list \<Rightarrow> netty_headers\<close> where
  \<open>soundness_header_stage_headers fs = map (\<lambda>nv. (map netty_byte_of_octet (fst nv), snd nv)) fs\<close>

definition soundness_header_stage_ows :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>soundness_header_stage_ows w = (\<forall>c \<in> set w. ows_octet c)\<close>

text \<open>
  @{text \<open>soundness_header_stage_invariant st acc\<close>}: @{text acc} are the lines of the head after the request-line, folded as the profile does so far. Either there is none, and the decoder has no
  pending header and no header; or the last folded line is the pending header, and the earlier ones are the fields in the decoder's headers.
  The pending line is @{text \<open>pre ":" ows1 v ows2\<close>}: @{text pre} the pending name, @{text v} the pending value, the OWS around it. The value does not end in OWS.
\<close>

definition soundness_header_stage_invariant :: \<open>netty_decoder_state \<Rightarrow> octet list list \<Rightarrow> bool\<close> where
  \<open>soundness_header_stage_invariant st acc =
    (netty_ds_message st \<noteq> None \<and>
     ((acc = [] \<and> netty_ds_name st = None \<and> netty_ds_headers st = []) \<or>
      (\<exists>fs acc0 pre o1 v o2. acc = acc0 @ [pre @ colon_octet # o1 @ v @ o2] \<and> list_all2 parses_field_line acc0 fs \<and>
        netty_ds_headers st = soundness_header_stage_headers fs \<and> netty_ds_name st = Some (map netty_byte_of_octet pre) \<and> netty_ds_value st = v \<and>
        colon_octet \<notin> set pre \<and> soundness_header_stage_ows o1 \<and> soundness_header_stage_ows o2 \<and> (v = [] \<or> \<not> ows_octet (last v)))))\<close>

section \<open>2. The trimming of a continuation line\<close>

lemma soundness_header_stage_split_trailing_ows: \<open>w = rtrim_ows w @ rev (takeWhile ows_octet (rev w))\<close>
proof -
  have \<open>rev w = takeWhile ows_octet (rev w) @ dropWhile ows_octet (rev w)\<close> by simp
  then have \<open>w = rev (dropWhile ows_octet (rev w)) @ rev (takeWhile ows_octet (rev w))\<close>
    by (metis rev_append rev_rev_ident)
  then show ?thesis by (simp add: rtrim_ows_def)
qed

lemma soundness_header_stage_trailing_ows_ows: \<open>soundness_header_stage_ows (rev (takeWhile ows_octet (rev w)))\<close>
  by (auto simp: soundness_header_stage_ows_def dest: set_takeWhileD)

lemma soundness_header_stage_rtrim_last_not_ows: \<open>rtrim_ows w \<noteq> [] \<Longrightarrow> \<not> ows_octet (last (rtrim_ows w))\<close>
  unfolding rtrim_ows_def by (simp add: last_rev hd_dropWhile)

lemma soundness_header_stage_rtrim_pending:
  assumes \<open>soundness_header_stage_ows o1\<close> \<open>soundness_header_stage_ows o2\<close> \<open>v = [] \<or> \<not> ows_octet (last v)\<close>
  shows \<open>rtrim_ows (pre @ colon_octet # o1 @ v @ o2) = pre @ colon_octet # (if v = [] then [] else o1 @ v)\<close>
proof -
  have colon: \<open>\<not> ows_octet colon_octet\<close> by (simp add: ows_octet_def)
  have o2: \<open>dropWhile ows_octet (rev o2 @ X) = dropWhile ows_octet X\<close> for X
    using assms(2) by (intro dropWhile_append2) (simp add: soundness_header_stage_ows_def)
  show ?thesis
  proof (cases \<open>v = []\<close>)
    case True
    have o1: \<open>dropWhile ows_octet (rev o1 @ X) = dropWhile ows_octet X\<close> for X
      using assms(1) by (intro dropWhile_append2) (simp add: soundness_header_stage_ows_def)
    from True show ?thesis by (simp add: rtrim_ows_def o2 o1 colon)
  next
    case False
    with assms(3) have nl: \<open>\<not> ows_octet (last v)\<close> by simp
    from False have rv: \<open>rev v = last v # rev (butlast v)\<close> by (cases v rule: rev_cases) simp_all
    from False show ?thesis by (simp add: rtrim_ows_def o2 rv nl)
  qed
qed

lemma soundness_header_stage_ows_cases:
  assumes \<open>\<not> ((netty_byte_of_octet c < 32 \<and> netty_byte_of_octet c \<noteq> 9) \<or> netty_byte_of_octet c = 127)\<close>
  shows \<open>octet_code c \<le> 32 \<longleftrightarrow> ows_octet c\<close>
proof -
  have \<open>\<forall>c::octet. \<not> ((netty_byte_of_octet c < 32 \<and> netty_byte_of_octet c \<noteq> 9) \<or> netty_byte_of_octet c = 127) \<longrightarrow> (octet_code c \<le> 32 \<longleftrightarrow> ows_octet c)\<close>
    unfolding ows_octet_def by eval
  with assms show ?thesis by blast
qed

lemma soundness_header_stage_trim_is_ows_trim:
  assumes \<open>\<not> netty_has_control_octet (map netty_byte_of_octet l)\<close>
  shows \<open>netty_string_trim l = rtrim_ows (ltrim_ows l)\<close>
proof -
  have \<open>\<forall>c \<in> set l. octet_code c \<le> 32 \<longleftrightarrow> ows_octet c\<close>
    using assms soundness_header_stage_ows_cases by (auto simp: netty_has_control_octet_def)
  then have d: \<open>dropWhile (\<lambda>c. octet_code c \<le> 32) w = dropWhile ows_octet w\<close> if \<open>set w \<subseteq> set l\<close> for w
    using that by (intro dropWhile_cong) auto
  have sub: \<open>set (dropWhile ows_octet l) \<subseteq> set l\<close> by (meson set_dropWhileD subsetI)
  have \<open>set (rev (dropWhile ows_octet l)) \<subseteq> set l\<close> using sub by simp
  from d[of l] d[of \<open>rev (dropWhile ows_octet l)\<close>] this
  show ?thesis
    by (simp add: netty_string_trim_def Let_def rtrim_ows_def ltrim_ows_def)
qed

lemma soundness_header_stage_ascii_string_of_line: \<open>netty_lang_ascii_string (map netty_byte_of_octet l) 0 (length l) = l\<close>
  by (simp add: netty_lang_ascii_string_def comp_def soundness_header_field_octet_of_byte_of_octet)

section \<open>3. Adding the pending header\<close>

lemma soundness_header_stage_headers_add_sound:
  assumes \<open>netty_headers_add H name v = Netty_returns H'\<close>
  shows \<open>H' = H @ [(name, v)] \<and> netty_default_name_validator name = None \<and> netty_default_value_validator v = None\<close>
  using assms
  by (auto simp: netty_headers_add_def netty_headers_add_with_def split: option.splits)

lemma soundness_header_stage_pending_parses:
  assumes \<open>netty_default_name_validator (map netty_byte_of_octet pre) = None\<close> \<open>netty_default_value_validator v = None\<close>
    \<open>soundness_header_stage_ows o1\<close> \<open>soundness_header_stage_ows o2\<close> \<open>v = [] \<or> \<not> ows_octet (last v)\<close>
  shows \<open>parses_field_line (pre @ colon_octet # o1 @ v @ o2) (pre, v)\<close>
proof -
  have name_valid: \<open>pre \<noteq> []\<close> \<open>\<forall>c \<in> set pre. netty_is_valid_token_char (netty_byte_of_octet c)\<close>
    using assms(1) by (auto simp: soundness_header_field_name_validator_accepts_iff)
  have tok: \<open>pre \<in> lang field_name\<close> unfolding field_name_def by (simp add: lang_token_iff_netty_valid name_valid)
  have os: \<open>o1 \<in> lang OWS\<close> \<open>o2 \<in> lang OWS\<close> using assms(3,4) by (simp_all add: soundness_header_field_ows_iff_lang soundness_header_stage_ows_def)
  have fv: \<open>v \<in> lang field_value\<close>
  proof (cases \<open>v = []\<close>)
    case True
    then show ?thesis unfolding field_value_def by (simp add: lang_Star_Nil)
  next
    case False
    have a: \<open>33 \<le> octet_code (hd v)\<close> \<open>octet_code (hd v) \<noteq> 127\<close> \<open>\<forall>c \<in> set (tl v). \<not> ((octet_code c < 32 \<and> octet_code c \<noteq> 9) \<or> octet_code c = 127)\<close>
      using assms(2) False by (auto simp: soundness_header_field_value_validator_accepts_iff)
    have big: \<open>\<forall>c::octet. 33 \<le> octet_code c \<longrightarrow> \<not> ows_octet c\<close> unfolding ows_octet_def by eval
    have hd: \<open>\<not> ows_octet (hd v)\<close> using a(1) big by blast
    have chars: \<open>\<forall>c \<in> set v. soundness_header_field_value_octet c\<close>
    proof
      fix c assume c: \<open>c \<in> set v\<close>
      show \<open>soundness_header_field_value_octet c\<close>
      proof (cases \<open>c = hd v\<close>)
        case True
        then show ?thesis using a by (auto simp: soundness_header_field_value_octet_def)
      next
        case False
        with c have \<open>c \<in> set (tl v)\<close> by (cases v) auto
        then show ?thesis using a(3) by (auto simp: soundness_header_field_value_octet_def)
      qed
    qed
    show ?thesis using soundness_header_field_field_value_iff False assms(5) hd chars by blast
  qed
  show ?thesis unfolding parses_field_line_def
    by (rule exI[of _ o1], rule exI[of _ o2]) (use tok os fv in auto)
qed

lemma soundness_header_stage_add_pending_header_sound:
  assumes \<open>soundness_header_stage_invariant st (acc0 @ [cur])\<close> \<open>netty_add_pending_header st = Netty_st_ok st1\<close>
  shows \<open>\<exists>fs. list_all2 parses_field_line (acc0 @ [cur]) fs \<and> netty_ds_headers st1 = soundness_header_stage_headers fs \<and> netty_ds_message st1 \<noteq> None\<close>
proof -
  have msg: \<open>netty_ds_message st \<noteq> None\<close> using assms(1) by (simp add: soundness_header_stage_invariant_def)
  have ne: \<open>acc0 @ [cur] \<noteq> []\<close> by simp
  have ex: \<open>\<exists>fs acc1 pre o1 v o2. acc0 @ [cur] = acc1 @ [pre @ colon_octet # o1 @ v @ o2] \<and> list_all2 parses_field_line acc1 fs \<and>
        netty_ds_headers st = soundness_header_stage_headers fs \<and> netty_ds_name st = Some (map netty_byte_of_octet pre) \<and> netty_ds_value st = v \<and>
        soundness_header_stage_ows o1 \<and> soundness_header_stage_ows o2 \<and> (v = [] \<or> \<not> ows_octet (last v))\<close>
    using assms(1) ne unfolding soundness_header_stage_invariant_def by blast
  from ex obtain fs acc1 pre o1 v o2 where h: \<open>acc0 @ [cur] = acc1 @ [pre @ colon_octet # o1 @ v @ o2]\<close> \<open>list_all2 parses_field_line acc1 fs\<close>
    \<open>netty_ds_headers st = soundness_header_stage_headers fs\<close> \<open>netty_ds_name st = Some (map netty_byte_of_octet pre)\<close> \<open>netty_ds_value st = v\<close>
    \<open>soundness_header_stage_ows o1\<close> \<open>soundness_header_stage_ows o2\<close> \<open>v = [] \<or> \<not> ows_octet (last v)\<close> by blast
  from h(1) have acc: \<open>acc0 = acc1\<close> \<open>cur = pre @ colon_octet # o1 @ v @ o2\<close> by simp_all
  from assms(2) h(4,5) obtain H where
    add: \<open>netty_headers_add (netty_ds_headers st) (map netty_byte_of_octet pre) v = Netty_returns H\<close> and
    st1: \<open>st1 = netty_ds_set_headers st H\<close>
    by (auto simp: netty_add_pending_header_def split: netty_result.splits)
  note sound = soundness_header_stage_headers_add_sound[OF add]
  have pl: \<open>parses_field_line cur (pre, v)\<close>
    unfolding acc(2) by (rule soundness_header_stage_pending_parses[OF _ _ h(6,7,8)]) (use sound in auto)
  from msg obtain m where m: \<open>netty_ds_message st = Some m\<close> by auto
  have \<open>list_all2 parses_field_line (acc0 @ [cur]) (fs @ [(pre, v)])\<close>
    using h(2) pl acc(1) by (intro list_all2_appendI) simp_all
  moreover have \<open>netty_ds_headers st1 = soundness_header_stage_headers (fs @ [(pre, v)])\<close>
    using sound h(3) m unfolding st1 by (simp add: netty_ds_headers_def netty_ds_set_headers_def soundness_header_stage_headers_def)
  moreover have \<open>netty_ds_message st1 \<noteq> None\<close> using m unfolding st1 by (simp add: netty_ds_set_headers_def)
  ultimately show ?thesis by blast
qed

section \<open>4. One line\<close>

lemma soundness_header_stage_byte_ws_iff: \<open>netty_byte_of_octet c = 32 \<or> netty_byte_of_octet c = 9 \<longleftrightarrow> ows_octet c\<close>
proof -
  have \<open>\<forall>c::octet. (netty_byte_of_octet c = 32 \<or> netty_byte_of_octet c = 9) = ows_octet c\<close> unfolding ows_octet_def by eval
  then show ?thesis by blast
qed

lemma soundness_header_stage_continuation_iff:
  assumes \<open>l \<noteq> []\<close>
  shows \<open>netty_is_continuation_line b (hd (map netty_byte_of_octet l)) \<longleftrightarrow> b \<and> ows_octet (hd l)\<close>
  using assms soundness_header_stage_byte_ws_iff by (simp add: netty_is_continuation_line_def hd_map)

lemma soundness_header_stage_invariant_name_none: \<open>soundness_header_stage_invariant st acc \<Longrightarrow> (netty_ds_name st = None) = (acc = [])\<close>
  unfolding soundness_header_stage_invariant_def by auto

text \<open>
  An obs-fold continuation line (AF-19 on) is folded into the pending header as the profile folds it: the pending value gains
  @{text \<open>SP t\<close>}, @{text t} the line without its OWS (@{verbatim \<open>trim()\<close>}, RFC 9112 section 5.2).
\<close>

lemma soundness_header_stage_continuation_sound:
  assumes \<open>soundness_header_stage_invariant st (acc0 @ [cur])\<close> \<open>l \<noteq> []\<close> \<open>ows_octet (hd l)\<close>
    \<open>\<not> netty_has_control_octet (map netty_byte_of_octet l)\<close> \<open>netty_string_trim l \<noteq> []\<close>
  shows \<open>soundness_header_stage_invariant (st\<lparr> netty_ds_value := netty_append_continuation_line (netty_ds_value st) (map netty_byte_of_octet l) \<rparr>) (obs_fold_step (acc0 @ [cur]) l)\<close>
proof -
  have ex: \<open>\<exists>fs pre o1 v o2. cur = pre @ colon_octet # o1 @ v @ o2 \<and> list_all2 parses_field_line acc0 fs \<and>
        netty_ds_headers st = soundness_header_stage_headers fs \<and> netty_ds_name st = Some (map netty_byte_of_octet pre) \<and> netty_ds_value st = v \<and>
        colon_octet \<notin> set pre \<and> soundness_header_stage_ows o1 \<and> soundness_header_stage_ows o2 \<and> (v = [] \<or> \<not> ows_octet (last v))\<close>
    using assms(1) unfolding soundness_header_stage_invariant_def by blast
  then obtain fs pre o1 v o2 where cur: \<open>cur = pre @ colon_octet # o1 @ v @ o2\<close> and h: \<open>list_all2 parses_field_line acc0 fs\<close>
    \<open>netty_ds_headers st = soundness_header_stage_headers fs\<close> \<open>netty_ds_name st = Some (map netty_byte_of_octet pre)\<close> \<open>netty_ds_value st = v\<close>
    \<open>colon_octet \<notin> set pre\<close> \<open>soundness_header_stage_ows o1\<close> \<open>soundness_header_stage_ows o2\<close> \<open>v = [] \<or> \<not> ows_octet (last v)\<close> by blast
  have msg: \<open>netty_ds_message st \<noteq> None\<close> using assms(1) by (simp add: soundness_header_stage_invariant_def)
  define t where \<open>t = netty_string_trim l\<close>
  define u where \<open>u = ltrim_ows l\<close>
  define o2' where \<open>o2' = rev (takeWhile ows_octet (rev u))\<close>
  have t_eq: \<open>t = rtrim_ows u\<close> unfolding t_def u_def by (rule soundness_header_stage_trim_is_ows_trim[OF assms(4)])
  have u_eq: \<open>u = t @ o2'\<close> using soundness_header_stage_split_trailing_ows[of u] t_eq unfolding o2'_def by simp
  have t_ne: \<open>t \<noteq> []\<close> using assms(5) unfolding t_def .
  have t_last: \<open>\<not> ows_octet (last t)\<close> using soundness_header_stage_rtrim_last_not_ows[of u] t_eq t_ne by simp
  have o2'_ows: \<open>soundness_header_stage_ows o2'\<close> unfolding o2'_def by (rule soundness_header_stage_trailing_ows_ows)
  have cont: \<open>netty_append_continuation_line v (map netty_byte_of_octet l) = v @ sp_octet # t\<close>
    unfolding netty_append_continuation_line_def t_def by (simp add: soundness_header_stage_ascii_string_of_line Let_def)
  have rt: \<open>rtrim_ows cur = pre @ colon_octet # (if v = [] then [] else o1 @ v)\<close>
    unfolding cur by (rule soundness_header_stage_rtrim_pending[OF h(6,7,8)])
  define o1' where \<open>o1' = (if v = [] then [] else o1)\<close>
  define v' where \<open>v' = v @ sp_octet # t\<close>
  have o1'_ows: \<open>soundness_header_stage_ows o1'\<close> using h(6) unfolding o1'_def soundness_header_stage_ows_def by simp
  have fold: \<open>obs_fold_step (acc0 @ [cur]) l = acc0 @ [pre @ colon_octet # o1' @ v' @ o2']\<close>
    using assms(2,3) rt u_eq unfolding obs_fold_step_def starts_ws_def u_def[symmetric] o1'_def v'_def by (cases \<open>v = []\<close>) simp_all
  have hh: \<open>netty_ds_headers (st\<lparr> netty_ds_value := x \<rparr>) = netty_ds_headers st\<close> for x by (simp add: netty_ds_headers_def)
  have lastv: \<open>\<not> ows_octet (last v')\<close> using t_ne t_last unfolding v'_def by simp
  have valid: \<open>netty_ds_message (st\<lparr> netty_ds_value := x \<rparr>) \<noteq> None\<close> for x using msg by simp
  have newval: \<open>netty_ds_value (st\<lparr> netty_ds_value := netty_append_continuation_line (netty_ds_value st) (map netty_byte_of_octet l) \<rparr>) = v'\<close>
    using cont h(4) unfolding v'_def by simp
  show ?thesis
    unfolding fold soundness_header_stage_invariant_def
    by (rule conjI[OF valid], rule disjI2, rule exI[of _ fs], rule exI[of _ acc0], rule exI[of _ pre],
        rule exI[of _ o1'], rule exI[of _ v'], rule exI[of _ o2'])
       (use h o2'_ows o1'_ows lastv newval in \<open>simp add: hh\<close>)
qed

lemma soundness_header_stage_add_pending_header_ok:
  assumes \<open>soundness_header_stage_invariant st acc\<close> \<open>netty_add_pending_header st = Netty_st_ok st0\<close>
  shows \<open>\<exists>fs. list_all2 parses_field_line acc fs \<and> netty_ds_headers st0 = soundness_header_stage_headers fs \<and> netty_ds_message st0 \<noteq> None\<close>
proof (cases acc rule: rev_cases)
  case Nil
  with assms(1) have \<open>netty_ds_name st = None\<close> \<open>netty_ds_headers st = []\<close> \<open>netty_ds_message st \<noteq> None\<close> by (simp_all add: soundness_header_stage_invariant_def)
  with assms(2) Nil show ?thesis by (auto simp: netty_add_pending_header_def soundness_header_stage_headers_def)
next
  case (snoc acc0 cur)
  from soundness_header_stage_add_pending_header_sound[OF assms(1)[unfolded snoc] assms(2)] snoc
  show ?thesis by blast
qed

text \<open>
  A line that is not a continuation starts a new field: the pending header is added (it is a field line of the profile), and the
  line is split (@{const netty_split_header}) into the new pending name, value and the OWS around it.
\<close>

lemma soundness_header_stage_new_field_sound:
  assumes \<open>soundness_header_stage_invariant st acc\<close> \<open>l \<noteq> []\<close> \<open>\<not> (acc \<noteq> [] \<and> ows_octet (hd l))\<close>
    \<open>netty_read_headers_handle_line st (map netty_byte_of_octet l) = Netty_st_ok st1\<close>
  shows \<open>soundness_header_stage_invariant st1 (acc @ [l])\<close>
proof -
  have nc: \<open>\<not> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd (map netty_byte_of_octet l))\<close>
    using soundness_header_stage_continuation_iff[OF assms(2)] soundness_header_stage_invariant_name_none[OF assms(1)] assms(3) by simp
  from assms(4) nc obtain st0 where pend: \<open>netty_add_pending_header st = Netty_st_ok st0\<close>
    by (cases \<open>netty_add_pending_header st\<close>) (auto simp: netty_read_headers_handle_line_def netty_st_bind_def)
  from soundness_header_stage_add_pending_header_ok[OF assms(1) pend]
  obtain fs where
    fs: \<open>list_all2 parses_field_line acc fs\<close> \<open>netty_ds_headers st0 = soundness_header_stage_headers fs\<close> \<open>netty_ds_message st0 \<noteq> None\<close> by blast
  from assms(4) nc pend obtain nm vl where
    split: \<open>netty_split_header True (map netty_byte_of_octet l) = Netty_returns (nm, vl)\<close> and
    st1: \<open>st1 = st0\<lparr> netty_ds_name := Some nm, netty_ds_value := vl \<rparr>\<close>
    by (cases \<open>netty_split_header True (map netty_byte_of_octet l)\<close>)
       (auto simp: netty_read_headers_handle_line_def netty_st_bind_def netty_is_decoding_request_def split: prod.splits)
  from soundness_header_field_split_header_shape_of_returns[OF split]
  obtain pre os val ts where
    shape: \<open>map netty_byte_of_octet l = pre @ 58 # os @ val @ ts\<close> \<open>58 \<notin> set pre\<close> \<open>\<forall>b \<in> set os. netty_is_ows b\<close> \<open>\<forall>b \<in> set ts. netty_is_ows b\<close>
    \<open>val = [] \<and> ts = [] \<or> val \<noteq> [] \<and> \<not> netty_is_whitespace (hd val) \<and> \<not> netty_is_ows (last val)\<close> by blast
  from soundness_header_field_split_header_of_shape[OF shape] split
  have nv: \<open>nm = pre\<close> \<open>vl = map netty_octet_of_byte val\<close> by simp_all
  from soundness_header_field_map_byte_decomp[OF shape(1)]
  obtain pre' os' val' ts' where L: \<open>l = pre' @ colon_octet # os' @ val' @ ts'\<close>
    and m: \<open>map netty_byte_of_octet pre' = pre\<close> \<open>map netty_byte_of_octet os' = os\<close> \<open>map netty_byte_of_octet val' = val\<close> \<open>map netty_byte_of_octet ts' = ts\<close> .
  have colon: \<open>colon_octet \<notin> set pre'\<close>
  proof
    assume c: \<open>colon_octet \<in> set pre'\<close>
    then have \<open>netty_byte_of_octet colon_octet \<in> set pre\<close> using m(1) by force
    moreover have \<open>netty_byte_of_octet colon_octet = 58\<close> using soundness_header_field_byte_is_colon by blast
    ultimately show False using shape(2) by simp
  qed
  have os_ows: \<open>soundness_header_stage_ows os'\<close> using shape(3) m(2) by (auto simp: soundness_header_stage_ows_def soundness_header_field_netty_ows_iff)
  have soundness_trailer_stage_ows: \<open>soundness_header_stage_ows ts'\<close> using shape(4) m(4) by (auto simp: soundness_header_stage_ows_def soundness_header_field_netty_ows_iff)
  have vl: \<open>vl = val'\<close>
  proof -
    have \<open>vl = map netty_octet_of_byte (map netty_byte_of_octet val')\<close> using nv(2) m(3) by simp
    then show ?thesis by (simp add: comp_def soundness_header_field_octet_of_byte_of_octet)
  qed
  have lastv: \<open>val' = [] \<or> \<not> ows_octet (last val')\<close>
  proof (cases \<open>val' = []\<close>)
    case True then show ?thesis by simp
  next
    case False
    with m(3) shape(5) have \<open>\<not> netty_is_ows (last val)\<close> by auto
    then show ?thesis using m(3) False by (auto simp: last_map soundness_header_field_netty_ows_iff)
  qed
  have hh: \<open>netty_ds_headers st1 = soundness_header_stage_headers fs\<close> using fs(2) unfolding st1 by (simp add: netty_ds_headers_def)
  have msg: \<open>netty_ds_message st1 \<noteq> None\<close> using fs(3) unfolding st1 by simp
  have nname: \<open>netty_ds_name st1 = Some (map netty_byte_of_octet pre')\<close> using nv(1) m(1) unfolding st1 by simp
  have nval: \<open>netty_ds_value st1 = val'\<close> using vl unfolding st1 by simp
  show ?thesis
    unfolding soundness_header_stage_invariant_def L
    by (rule conjI[OF msg], rule disjI2, rule exI[of _ fs], rule exI[of _ acc], rule exI[of _ pre'],
        rule exI[of _ os'], rule exI[of _ val'], rule exI[of _ ts'])
       (use fs(1) hh nname nval colon os_ows soundness_trailer_stage_ows lastv in simp)
qed

theorem soundness_header_stage_handle_line_sound:
  assumes \<open>netty_fix_obs_fold_control_octets fixes\<close> \<open>soundness_header_stage_invariant st acc\<close> \<open>l \<noteq> []\<close>
    \<open>netty_read_headers_handle_line_checked fixes st (map netty_byte_of_octet l) = Netty_st_ok st1\<close>
  shows \<open>soundness_header_stage_invariant st1 (obs_fold_step acc l)\<close>
proof (cases \<open>acc \<noteq> [] \<and> ows_octet (hd l)\<close>)
  case True
  then obtain acc0 cur where acc: \<open>acc = acc0 @ [cur]\<close> by (cases acc rule: rev_cases) auto
  have cont: \<open>netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd (map netty_byte_of_octet l))\<close>
    using soundness_header_stage_continuation_iff[OF assms(3)] soundness_header_stage_invariant_name_none[OF assms(2)] True by simp
  from assms(4) cont assms(1) have ok: \<open>\<not> netty_has_control_octet (map netty_byte_of_octet l)\<close> \<open>\<not> netty_is_blank_line (map netty_byte_of_octet l)\<close>
    and st1: \<open>st1 = st\<lparr> netty_ds_value := netty_append_continuation_line (netty_ds_value st) (map netty_byte_of_octet l) \<rparr>\<close>
    by (auto simp: netty_read_headers_handle_line_checked_def netty_continuation_line_rejected_assumed_fix_af_19_def netty_read_headers_handle_line_def
        split: if_splits)
  have nb: \<open>netty_string_trim l \<noteq> []\<close> using ok(2) by (simp add: netty_is_blank_line_def soundness_header_stage_ascii_string_of_line)
  show ?thesis unfolding st1 acc using soundness_header_stage_continuation_sound[OF assms(2)[unfolded acc] assms(3) _ ok(1) nb] True by blast
next
  case False
  have nc: \<open>\<not> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd (map netty_byte_of_octet l))\<close>
    using soundness_header_stage_continuation_iff[OF assms(3)] soundness_header_stage_invariant_name_none[OF assms(2)] False by simp
  from assms(4) nc have h: \<open>netty_read_headers_handle_line st (map netty_byte_of_octet l) = Netty_st_ok st1\<close>
    by (auto simp: netty_read_headers_handle_line_checked_def netty_continuation_line_rejected_assumed_fix_af_19_def split: if_splits)
  have fs: \<open>obs_fold_step acc l = acc @ [l]\<close> using False assms(3) unfolding obs_fold_step_def starts_ws_def by (cases \<open>acc = []\<close>) simp_all
  show ?thesis unfolding fs by (rule soundness_header_stage_new_field_sound[OF assms(2,3) False h])
qed

end
