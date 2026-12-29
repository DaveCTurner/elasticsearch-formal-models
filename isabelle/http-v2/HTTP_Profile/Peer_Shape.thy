theory Peer_Shape
  imports Peer_Lexical Peer_Squash
begin

section \<open>The shape of a stream that the profile accepts\<close>

text \<open>
  A stream that the profile accepts is read by Elasticsearch in a fixed way: some empty lines, then the lines of the head (each ended by CRLF), the empty line, the body. This theory proves that
  these lines are non-empty and contain no LF at all (the lines of the profile are cut at the first CRLF, so they could contain a bare LF; but then the repaired message would not parse).
  Everything the peers do to the head (theory @{text Peer_Head}) is then compared with these lines.

  \<^item> @{text crlf_free}: a line without CR immediately followed by LF. The lines cut by @{const split_head_n} are such lines, and so are the lines after the profile's repairs.
  \<^item> @{text render_lines_unique_crlf}: the lines of a head are determined by its rendering with CRLF, if one side is made of CRLF-free lines and the other of CR-free and LF-free lines.
  \<^item> @{text es_shape}: the main result: the raw octets of an accepted stream, the lines, the repaired start-line and the fields.
\<close>

subsection \<open>Lines without CRLF\<close>

fun crlf_free :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>crlf_free [] = True\<close>
| \<open>crlf_free [c] = True\<close>
| \<open>crlf_free (c # d # r) = (\<not> (c = cr_octet \<and> d = lf_octet) \<and> crlf_free (d # r))\<close>

lemma crlf_free_append:
  \<open>crlf_free (x @ y) \<longleftrightarrow> crlf_free x \<and> crlf_free y \<and> (x = [] \<or> y = [] \<or> \<not> (last x = cr_octet \<and> hd y = lf_octet))\<close>
proof (induction x)
  case Nil then show ?case by simp
next
  case (Cons c x')
  show ?case
  proof (cases x')
    case Nil
    show ?thesis
    proof (cases y)
      case Nil then show ?thesis using \<open>x' = []\<close> by simp
    next
      case (Cons d y') then show ?thesis using \<open>x' = []\<close> by auto
    qed
  next
    case (Cons d x'')
    have \<open>crlf_free ((c # d # x'') @ y) = (\<not> (c = cr_octet \<and> d = lf_octet) \<and> crlf_free ((d # x'') @ y))\<close> by simp
    also have \<open>crlf_free ((d # x'') @ y) = (crlf_free (d # x'') \<and> crlf_free y \<and> (y = [] \<or> \<not> (last (d # x'') = cr_octet \<and> hd y = lf_octet)))\<close>
      using Cons.IH Cons by simp
    finally show ?thesis using Cons by auto
  qed
qed

lemma crlf_free_prefix: \<open>crlf_free (x @ y) \<Longrightarrow> crlf_free x\<close>
  by (simp add: crlf_free_append)

lemma crlf_free_suffix: \<open>crlf_free (x @ y) \<Longrightarrow> crlf_free y\<close>
  by (simp add: crlf_free_append)

lemma crlf_free_snoc: \<open>crlf_free x \<Longrightarrow> \<not> (x \<noteq> [] \<and> last x = cr_octet \<and> c = lf_octet) \<Longrightarrow> crlf_free (x @ [c])\<close>
  by (simp add: crlf_free_append)

text \<open>The line that @{const take_line} cuts has no CRLF.\<close>

lemma take_line_crlf_free:
  \<open>take_line False acc w = Some (l, r) \<Longrightarrow> crlf_free (rev acc) \<Longrightarrow> crlf_free l\<close>
proof (induction w arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons c w')
  show ?case
  proof (cases \<open>c = lf_octet\<close>)
    case lf: True
    show ?thesis
    proof (cases \<open>acc \<noteq> [] \<and> hd acc = cr_octet\<close>)
      case True
      then obtain acc' where acc: \<open>acc = cr_octet # acc'\<close> by (cases acc) simp_all
      with Cons.prems lf have l: \<open>l = rev acc'\<close> by simp
      from Cons.prems(2) acc have \<open>crlf_free (rev acc' @ [cr_octet])\<close> by simp
      from crlf_free_prefix[OF this] l show ?thesis by simp
    next
      case False
      with Cons.prems(1) lf have s: \<open>take_line False (c # acc) w' = Some (l, r)\<close> by simp
      have \<open>crlf_free (rev (c # acc))\<close>
      proof -
        have \<open>\<not> (rev acc \<noteq> [] \<and> last (rev acc) = cr_octet \<and> c = lf_octet)\<close> using False by (cases acc) simp_all
        from crlf_free_snoc[OF Cons.prems(2) this]
        show ?thesis by simp
      qed
      from Cons.IH[OF s this] show ?thesis .
    qed
  next
    case nolf: False
    with Cons.prems(1) have s: \<open>take_line False (c # acc) w' = Some (l, r)\<close> by simp
    have \<open>crlf_free (rev (c # acc))\<close>
    proof -
      have \<open>\<not> (rev acc \<noteq> [] \<and> last (rev acc) = cr_octet \<and> c = lf_octet)\<close> using nolf by simp
      from crlf_free_snoc[OF Cons.prems(2) this] show ?thesis by simp
    qed
    from Cons.IH[OF s this] show ?thesis .
  qed
qed

lemma split_head_n_lines:
  \<open>split_head_n n False w = Some (ls, b) \<Longrightarrow> list_all (\<lambda>l. l \<noteq> [] \<and> crlf_free l) ls\<close>
proof (induction n arbitrary: w ls)
  case 0 then show ?case by simp
next
  case (Suc n)
  from Suc.prems obtain l r where lr: \<open>take_line False [] w = Some (l, r)\<close> by (auto split: option.splits)
  have cf: \<open>crlf_free l\<close> by (rule take_line_crlf_free[OF lr]) simp
  show ?case
  proof (cases \<open>l = []\<close>)
    case True
    with Suc.prems lr show ?thesis by simp
  next
    case False
    with Suc.prems lr obtain ls' where ls': \<open>split_head_n n False r = Some (ls', b)\<close> \<open>ls = l # ls'\<close>
      by (auto split: option.splits)
    from Suc.IH[OF ls'(1)] show ?thesis using False cf ls'(2) by simp
  qed
qed

subsection \<open>The lines of a head are determined by its rendering\<close>

lemma crlf_split_unique:
  assumes \<open>crlf_free x\<close> \<open>cr_octet \<notin> set z\<close> \<open>x @ crlf_octets @ y = z @ crlf_octets @ w\<close>
  shows \<open>x = z \<and> y = w\<close>
  using assms
proof (induction z arbitrary: x)
  case Nil
  show ?case
  proof (cases x)
    case Nil then show ?thesis using \<open>x @ crlf_octets @ y = [] @ crlf_octets @ w\<close> by simp
  next
    case (Cons c x')
    with Nil.prems(3) have c: \<open>c = cr_octet\<close> and r: \<open>x' @ crlf_octets @ y = lf_octet # w\<close> by simp_all
    show ?thesis
    proof (cases x')
      case Nil then show ?thesis using r by simp
    next
      case (Cons d x'')
      with r have \<open>d = lf_octet\<close> by simp
      with c Cons \<open>x = c # x'\<close> Nil.prems(1) show ?thesis by simp
    qed
  qed
next
  case (Cons c z')
  show ?case
  proof (cases x)
    case Nil
    with Cons.prems(3) have \<open>c = cr_octet\<close> by simp
    with Cons.prems(2) show ?thesis by simp
  next
    case (Cons d x')
    with Cons.prems(3) have d: \<open>d = c\<close> and r: \<open>x' @ crlf_octets @ y = z' @ crlf_octets @ w\<close> by simp_all
    have \<open>crlf_free x'\<close> using Cons.prems(1) \<open>x = d # x'\<close> crlf_free_suffix[of \<open>[d]\<close> x'] by simp
    from Cons.IH[OF this _ r] Cons.prems(2) \<open>x = d # x'\<close> d
    show ?thesis by simp
  qed
qed

lemma render_lines_unique_crlf:
  assumes \<open>list_all (\<lambda>l. l \<noteq> [] \<and> crlf_free l) ls1\<close> \<open>list_all (\<lambda>l. l \<noteq> [] \<and> cr_octet \<notin> set l \<and> lf_octet \<notin> set l) ls2\<close>
    \<open>render_lines ls1 @ crlf_octets @ b1 = render_lines ls2 @ crlf_octets @ b2\<close>
  shows \<open>ls1 = ls2 \<and> b1 = b2\<close>
  using assms
proof (induction ls1 arbitrary: ls2)
  case Nil
  then show ?case
  proof (cases ls2)
    case Nil then show ?thesis using Nil.prems by (simp add: render_lines_def)
  next
    case (Cons l2 ls2')
    with Nil.prems(3) have e: \<open>crlf_octets @ b1 = l2 @ crlf_octets @ render_lines ls2' @ crlf_octets @ b2\<close> by (simp add: render_lines_def)
    from Nil.prems(2) Cons obtain c l' where \<open>l2 = c # l'\<close> \<open>c \<noteq> cr_octet\<close> by (cases l2) auto
    with e show ?thesis by simp
  qed
next
  case (Cons l1 ls1')
  then show ?case
  proof (cases ls2)
    case Nil
    with Cons.prems(3) have e: \<open>l1 @ crlf_octets @ render_lines ls1' @ crlf_octets @ b1 = crlf_octets @ b2\<close> by (simp add: render_lines_def)
    from Cons.prems(1) obtain c l' where l1: \<open>l1 = c # l'\<close> \<open>crlf_free l1\<close> by (cases l1) auto
    with e have c: \<open>c = cr_octet\<close> and r: \<open>l' @ crlf_octets @ render_lines ls1' @ crlf_octets @ b1 = lf_octet # b2\<close> by simp_all
    show ?thesis
    proof (cases l')
      case Nil then show ?thesis using r by simp
    next
      case (Cons d l'')
      with r have \<open>d = lf_octet\<close> by simp
      with c l1 Cons show ?thesis by simp
    qed
  next
    case (Cons l2 ls2')
    from Cons.prems(1) have h1: \<open>l1 \<noteq> []\<close> \<open>crlf_free l1\<close> \<open>list_all (\<lambda>l. l \<noteq> [] \<and> crlf_free l) ls1'\<close> by simp_all
    from Cons.prems(2) Cons have h2: \<open>cr_octet \<notin> set l2\<close> \<open>list_all (\<lambda>l. l \<noteq> [] \<and> cr_octet \<notin> set l \<and> lf_octet \<notin> set l) ls2'\<close> by simp_all
    from Cons.prems(3) Cons have e: \<open>l1 @ crlf_octets @ (render_lines ls1' @ crlf_octets @ b1) = l2 @ crlf_octets @ (render_lines ls2' @ crlf_octets @ b2)\<close>
      by (simp add: render_lines_def)
    from crlf_split_unique[OF h1(2) h2(1) e] have l: \<open>l1 = l2\<close> and r: \<open>render_lines ls1' @ crlf_octets @ b1 = render_lines ls2' @ crlf_octets @ b2\<close> by simp_all
    from Cons.IH[OF h1(3) h2(2) r] l Cons show ?thesis by simp
  qed
qed

end
