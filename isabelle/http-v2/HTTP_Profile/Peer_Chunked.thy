theory Peer_Chunked
  imports Peer_Head_Profile
begin

section \<open>The chunked body: no repair of a peer changes the boundary of a profile-accepted body\<close>

text \<open>
  Part 3 of the proof of the anti-smuggling statements (parts 1 and 2 are the head, theories @{text Peer_Head} and @{text Peer_Head_Profile}).

  A body that Elasticsearch decodes as chunked (@{const chunked_body_decodes}) has a strict trailer section: its field lines are in the grammar of a field line, so they have no CR, LF or NUL, do
  not start with whitespace and are ended by CRLF. The peer's repairs of the trailer section (D3: bare LF as terminator, obs-fold, bare CR, NUL) therefore never fire on it: the peer reads
  the trailer section as it is (lemma @{text peer_trailer_strict}). The chunk-size lines and the chunk data are not repaired at all, and a chunk-size line ends at its first CRLF, so
  the proof of prefix-freeness of the chunked grammar (@{text chunked_body_decodes_prefix_free}) carries over to the peer:

  \<^item> @{text peer_chunked_agrees}: if Elasticsearch decodes @{text bq} and the peer reads @{text x} as a chunked body, and one of them is a prefix of the other (@{text \<open>bq @ f = x @ g\<close>} with @{text f}
    or @{text g} empty), then @{text \<open>x = bq\<close>} and the repaired body is @{text bq}.
\<close>

subsection \<open>A strict field line is read as it is\<close>

lemma peer_fix_ctl_free: \<open>\<forall>c \<in> set w. \<not> ctl_octet c \<Longrightarrow> peer_fix_ctl s off i w = Some w\<close>
proof (induction w arbitrary: i)
  case Nil then show ?case by simp
next
  case (Cons c r)
  then have \<open>\<not> (c = cr_octet \<or> c = lf_octet \<or> c = nul_octet)\<close> unfolding ctl_octet_def by simp
  moreover have \<open>peer_fix_ctl s off (Suc i) r = Some r\<close> using Cons by simp
  ultimately show ?case by simp
qed

lemma peer_fix_lines_free: \<open>list_all (\<lambda>x. \<forall>c \<in> set (snd x). \<not> ctl_octet c) xs \<Longrightarrow> peer_fix_lines s xs = Some (map snd xs)\<close>
proof (induction xs)
  case Nil then show ?case by (simp add: peer_fix_lines_def)
next
  case (Cons x xs)
  obtain ofs l where x: \<open>x = (ofs, l)\<close> by (cases x)
  from Cons.prems x have l: \<open>\<forall>c \<in> set l. \<not> ctl_octet c\<close> by simp
  from Cons have \<open>peer_fix_lines s xs = Some (map snd xs)\<close> by simp
  then show ?case using x peer_fix_ctl_free[OF l] by (simp add: peer_fix_lines_def)
qed

lemma peer_fold_plain: \<open>list_all (\<lambda>x. \<not> starts_ws (snd x)) hs \<Longrightarrow> peer_fold s acc hs = Some (rev acc @ hs)\<close>
proof (induction hs arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons x hs)
  obtain ofs l where x: \<open>x = (ofs, l)\<close> by (cases x)
  from Cons.prems x have \<open>\<not> starts_ws l\<close> by simp
  moreover from Cons.IH[of \<open>(ofs, l) # acc\<close>] Cons.prems have \<open>peer_fold s ((ofs, l) # acc) hs = Some (rev ((ofs, l) # acc) @ hs)\<close> by simp
  ultimately show ?case using x by simp
qed

lemma peer_field_lines_strict:
  assumes \<open>list_all (\<lambda>x. \<not> starts_ws (snd x) \<and> (\<forall>c \<in> set (snd x). \<not> ctl_octet c)) tg\<close>
  shows \<open>peer_field_lines s tg = Some (map snd tg)\<close>
proof -
  have nows: \<open>list_all (\<lambda>x. \<not> starts_ws (snd x)) tg\<close> using assms by (simp add: list_all_iff)
  have noctl: \<open>list_all (\<lambda>x. \<forall>c \<in> set (snd x). \<not> ctl_octet c) tg\<close> using assms by (simp add: list_all_iff)
  have ph: \<open>peer_headers s tg = Some tg\<close>
  proof (cases tg)
    case Nil then show ?thesis by (simp add: peer_headers_def)
  next
    case (Cons x r)
    obtain ofs l where x: \<open>x = (ofs, l)\<close> by (cases x)
    from nows Cons x have \<open>\<not> starts_ws l\<close> by simp
    then show ?thesis using peer_fold_plain[OF nows, of s \<open>[]\<close>] Cons x by (simp add: peer_headers_def)
  qed
  show ?thesis using ph peer_fix_lines_free[OF noctl] unfolding peer_field_lines_def by simp
qed

subsection \<open>The trailer section of a decoded body\<close>

definition strict_field_line :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>strict_field_line l \<longleftrightarrow> l \<noteq> [] \<and> lf_free l \<and> \<not> starts_ws l \<and> (\<forall>c \<in> set l. \<not> ctl_octet c)\<close>

lemma trailer_lines:
  assumes \<open>trailer \<in> lang trailer_section\<close>
  obtains TL where \<open>trailer = render_lines TL\<close> \<open>list_all strict_field_line TL\<close>
proof -
  from assms obtain ws where ws: \<open>trailer = concat ws\<close> \<open>set ws \<subseteq> lang (field_line \<odot> CRLF)\<close>
    by (auto simp: trailer_section_eq_Star trailer_line_def Star_def)
  from lines_decompose[OF ws(2)] obtain lines flds where ld: \<open>concat ws = concat (map (\<lambda>line. line @ crlf_octets) lines)\<close> \<open>list_all2 parses_field_line lines flds\<close> by blast
  have \<open>list_all strict_field_line lines\<close>
  proof -
    have \<open>\<forall>l \<in> set lines. l \<noteq> [] \<and> \<not> starts_ws l \<and> (\<forall>c \<in> set l. \<not> ctl_octet c)\<close> by (rule parsed_field_lines_facts[OF ld(2)])
    then show ?thesis unfolding strict_field_line_def lf_free_def ctl_octet_def by (auto simp: list_all_iff)
  qed
  moreover have \<open>trailer = render_lines lines\<close> using ws(1) ld(1) by (simp add: render_lines_def)
  ultimately show thesis by (rule that[rotated])
qed

lemma peer_trailer_strict:
  assumes \<open>list_all strict_field_line TL\<close> \<open>length TL < F\<close>
  shows \<open>\<exists>tg. peer_split s F off (render_lines TL @ crlf_octets @ b) = Some (tg, b) \<and> peer_field_lines s tg = Some TL\<close>
proof -
  have raw: \<open>list_all (\<lambda>l. l \<noteq> [] \<and> lf_octet \<notin> set l) TL\<close> using assms(1) unfolding strict_field_line_def lf_free_def by (simp add: list_all_iff)
  from split_exact[OF raw assms(2), of s off b] obtain tg where tg: \<open>map snd tg = TL\<close> \<open>peer_split s F off (render_lines TL @ crlf_octets @ b) = Some (tg, b)\<close> by blast
  have \<open>list_all (\<lambda>x. \<not> starts_ws (snd x) \<and> (\<forall>c \<in> set (snd x). \<not> ctl_octet c)) tg\<close>
  proof -
    have h: \<open>\<forall>l \<in> set TL. strict_field_line l\<close> using assms(1) by (simp add: list_all_iff)
    have sf: \<open>\<forall>x \<in> set tg. strict_field_line (snd x)\<close>
    proof
      fix x assume x: \<open>x \<in> set tg\<close>
      have \<open>snd x \<in> set TL\<close> using tg(1) x by (metis imageI list.set_map)
      then show \<open>strict_field_line (snd x)\<close> using h by blast
    qed
    show ?thesis using sf unfolding strict_field_line_def by (simp add: list_all_iff)
  qed
  from peer_field_lines_strict[OF this, of s] tg show ?thesis by auto
qed

text \<open>
  The peer's split of a trailer section and what follows, whichever of the two (the trailer section of Elasticsearch, the part the peer has received) is longer:
  both are the same split, so the octets after the trailer section are empty.
\<close>

lemma peer_trailer_split_agree:
  assumes tl: \<open>list_all strict_field_line TL\<close>
    and peer: \<open>peer_split s (length rest' + 1) off rest' = Some (ls, [])\<close>
    and eq: \<open>render_lines TL @ crlf_octets @ f = rest' @ g\<close> and fg: \<open>f = [] \<or> g = []\<close>
  shows \<open>f = [] \<and> g = [] \<and> rest' = render_lines TL @ crlf_octets \<and> (\<exists>tg. ls = tg \<and> peer_field_lines s tg = Some TL)\<close>
proof -
  have lenTL: \<open>length TL \<le> length (render_lines TL)\<close> by (rule length_render_lines)
  from fg show ?thesis
  proof
    assume f: \<open>f = []\<close>
    have lt: \<open>length TL < length (render_lines TL @ crlf_octets) + 1\<close> using lenTL by simp
    from peer_trailer_strict[OF tl lt, of s off \<open>[]\<close>]
    obtain tg where tg1: \<open>peer_split s (length (render_lines TL @ crlf_octets) + 1) off (render_lines TL @ crlf_octets @ []) = Some (tg, [])\<close>
      and tg2: \<open>peer_field_lines s tg = Some TL\<close> by blast
    have e: \<open>render_lines TL @ crlf_octets = rest' @ g\<close> using eq f by simp
    from split_extend[OF peer, of g] have p1: \<open>peer_split s (length rest' + 1) off (rest' @ g) = Some (ls, g)\<close> by simp
    have p2: \<open>peer_split s ((length rest' + 1) + (length (rest' @ g) + 1)) off (rest' @ g) = Some (ls, g)\<close> by (rule split_more_fuel[OF p1])
    have t2: \<open>peer_split s ((length (rest' @ g) + 1) + (length rest' + 1)) off (rest' @ g) = Some (tg, [])\<close>
      using split_more_fuel[OF tg1, of \<open>length rest' + 1\<close>] e by simp
    from p2 t2 have \<open>Some (ls, g) = Some (tg, [])\<close> by (simp add: add.commute)
    then have g: \<open>g = []\<close> and ls: \<open>ls = tg\<close> by simp_all
    show ?thesis using f g ls tg2 e by auto
  next
    assume g: \<open>g = []\<close>
    have lt: \<open>length TL < length rest' + 1\<close> using eq g lenTL by auto
    from peer_trailer_strict[OF tl lt, of s off f]
    obtain tg where tg1: \<open>peer_split s (length rest' + 1) off (render_lines TL @ crlf_octets @ f) = Some (tg, f)\<close>
      and tg2: \<open>peer_field_lines s tg = Some TL\<close> by blast
    have \<open>peer_split s (length rest' + 1) off (render_lines TL @ crlf_octets @ f) = Some (ls, [])\<close> using peer eq g by simp
    with tg1 have \<open>Some (tg, f) = Some (ls, [])\<close> by simp
    then show ?thesis using g tg2 eq by auto
  qed
qed

subsection \<open>The chunked body\<close>

theorem peer_chunked_agrees:
  assumes \<open>chunked_body_decodes bq c t\<close>
  shows \<open>peer_chunked s off x rx \<Longrightarrow> bq @ f = x @ g \<Longrightarrow> f = [] \<or> g = [] \<Longrightarrow> f = [] \<and> g = [] \<and> rx = bq\<close>
  using assms
proof (induction arbitrary: off x rx f g)
  case (decodes_last digits ext trailer)
  from trailer_lines[OF decodes_last.hyps(4)] obtain TL where TL: \<open>trailer = render_lines TL\<close> \<open>list_all strict_field_line TL\<close> .
  from decodes_last.prems(1) show ?case
  proof (cases rule: peer_chunked.cases)
    case (peer_chunked_last digits' ext' rest' ls fs)
    have eq: \<open>digits @ ext @ crlf_octets @ (render_lines TL @ crlf_octets @ f) = digits' @ ext' @ crlf_octets @ (rest' @ g)\<close>
      using decodes_last.prems(2) peer_chunked_last(1) TL(1) by simp
    from chunk_head_unique[OF decodes_last.hyps(1) peer_chunked_last(3) decodes_last.hyps(3) peer_chunked_last(5) eq]
    have hd: \<open>digits = digits'\<close> \<open>ext = ext'\<close> \<open>render_lines TL @ crlf_octets @ f = rest' @ g\<close> by simp_all
    from peer_trailer_split_agree[OF TL(2) peer_chunked_last(6) hd(3) decodes_last.prems(3)]
    obtain tg where r: \<open>f = []\<close> \<open>g = []\<close> \<open>rest' = render_lines TL @ crlf_octets\<close>
      \<open>ls = tg\<close> \<open>peer_field_lines s tg = Some TL\<close> by blast
    have \<open>fs = TL\<close> using peer_chunked_last(7) r(4,5) by simp
    then show ?thesis using r(1,2) peer_chunked_last(1,2) hd(1,2) TL(1) by simp
  next
    case (peer_chunked_data digits' ext' data' rest' rrest)
    have eq: \<open>digits @ ext @ crlf_octets @ (trailer @ crlf_octets @ f) = digits' @ ext' @ crlf_octets @ (data' @ crlf_octets @ rest' @ g)\<close>
      using decodes_last.prems(2) peer_chunked_data(1) by simp
    from chunk_head_unique[OF decodes_last.hyps(1) peer_chunked_data(3) decodes_last.hyps(3) peer_chunked_data(4) eq]
    have \<open>digits = digits'\<close> by simp
    moreover have \<open>0 < hex_value digits'\<close> by (rule chunk_data_size_pos[OF peer_chunked_data(5) peer_chunked_data(6)])
    ultimately show ?thesis using decodes_last.hyps(2) by simp
  qed
next
  case (decodes_chunk digits ext data rest content trailer)
  from decodes_chunk.prems(1) show ?case
  proof (cases rule: peer_chunked.cases)
    case (peer_chunked_last digits' ext' rest' ls fs)
    have eq: \<open>digits @ ext @ crlf_octets @ (data @ crlf_octets @ rest @ f) = digits' @ ext' @ crlf_octets @ (rest' @ g)\<close>
      using decodes_chunk.prems(2) peer_chunked_last(1) by simp
    from chunk_head_unique[OF decodes_chunk.hyps(1) peer_chunked_last(3) decodes_chunk.hyps(2) peer_chunked_last(5) eq]
    have \<open>digits = digits'\<close> by simp
    moreover have \<open>0 < hex_value digits\<close> by (rule chunk_data_size_pos[OF decodes_chunk.hyps(3) decodes_chunk.hyps(4)])
    ultimately show ?thesis using peer_chunked_last(4) by simp
  next
    case (peer_chunked_data digits' ext' data' rest' rrest)
    have eq: \<open>digits @ ext @ crlf_octets @ (data @ crlf_octets @ rest @ f) = digits' @ ext' @ crlf_octets @ (data' @ crlf_octets @ rest' @ g)\<close>
      using decodes_chunk.prems(2) peer_chunked_data(1) by simp
    from chunk_head_unique[OF decodes_chunk.hyps(1) peer_chunked_data(3) decodes_chunk.hyps(2) peer_chunked_data(4) eq]
    have hd: \<open>digits = digits'\<close> \<open>ext = ext'\<close> \<open>data @ crlf_octets @ rest @ f = data' @ crlf_octets @ rest' @ g\<close> by simp_all
    have len: \<open>length data = length data'\<close> using decodes_chunk.hyps(4) peer_chunked_data(6) hd(1) by simp
    have \<open>data = data' \<and> crlf_octets @ rest @ f = crlf_octets @ rest' @ g\<close> by (rule length_determines_data[OF len hd(3)])
    then have dd: \<open>data = data'\<close> \<open>rest @ f = rest' @ g\<close> by simp_all
    from decodes_chunk.IH[OF peer_chunked_data(7) dd(2) decodes_chunk.prems(3)]
    have \<open>f = [] \<and> g = [] \<and> rrest = rest\<close> .
    then show ?thesis using peer_chunked_data(1,2) hd(1,2) dd(1) decodes_chunk.prems(2) by simp
  qed
qed

end
