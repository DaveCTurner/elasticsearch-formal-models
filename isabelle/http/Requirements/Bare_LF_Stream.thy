theory Bare_LF_Stream
  imports Chunked_Prefix_Freeness
begin

section \<open>A bare LF in the request line makes the stream malformed\<close>

text \<open>
  RFC 9112 \<section>2.2: ``Although the line terminator for the start-line and fields is the sequence CRLF, a recipient MAY recognize a single LF as a line terminator and ignore any preceding CR.''
  That is the leniency @{text bare_LF_terminator}; it is off by default, and then a lone LF (one not preceded by CR) is not a line terminator. This theory proves the stream-level
  consequence for a recipient with no leniency at all (@{term \<open>lenient cfg = no_leniency\<close>}, e.g. @{const default_config}):

  \<^item> @{text bare_lf_stream_malformed}: if the first LF of the stream is not preceded by a CR, then the stream is @{const stream_malformed}: it is not well-formed, and
    it is not incomplete either, whatever octets are appended and whatever prefix is taken. The octets after the LF are irrelevant, and so is whether the header section is terminated yet.

  Note that this is stronger than the lexical violations of theory @{text Framing}, which need the header section to be terminated first
  (@{text lexical_violation_stream_malformed}): the input @{text \<open>"GET / HTTP/1.1" LF LF\<close>}, in which no CRLF CRLF has been seen, is already conclusively malformed
  (@{text bare_lf_example_malformed}). Under the lenient @{text bare_LF_terminator}, in contrast, the same input is an empty-line-terminated head (@{text leniency_example_grammar}
  of theory @{text Predicates}).

  The argument, from the bottom up.

  \<^enum> The request line is @{text \<open>method SP request-target SP HTTP-version\<close>} (\<section>3). A method is a token (RFC 9110 \<section>9.1), a made of @{text tchar}s,
    a request-target is one of four forms (\<section>3.2) made of URI characters, and an HTTP-version is @{text \<open>"HTTP" "/" DIGIT "." DIGIT\<close>}. None of these can contain an LF
    (@{text method_contains_no_lf}, @{text request_target_contains_no_lf}, @{text HTTP_version_contains_no_lf}); neither does the SP. So the request line has no LF at all
    (@{text request_line_contains_no_lf}).
  \<^enum> A request is a request line, then CRLF, then the rest (\<section>2.1). So the first LF of a request is the one of the CRLF that ends the request line, and it
    is preceded by a CR (@{text parses_request_first_lf}).
  \<^enum> Without leniency the normalisation of a message is the identity (@{text normalise_no_leniency}), because a line is cut at a CRLF and rebuilt with the same CRLF.
    So the first LF of a complete request, as of the message itself, is preceded by CR (@{text complete_request_first_lf}).
  \<^enum> Appending octets to a stream, or cutting octets off the end of it as long as the LF is kept, does not change what precedes its first LF.
    A complete request that is comparable to the stream (a prefix or an extension of it) would give two different octet lists before the same first LF (@{text first_lf_unique}):
    one that ends with CR, and one that does not. This is the contradiction that proves @{text bare_lf_stream_malformed}.
\<close>

subsection \<open>No LF in the components of the request line\<close>

text \<open>
  RFC 9110 \<section>5.6.2: a token is one or more @{text tchar}: letters, digits and the punctuation of the RFC; control characters, SP and the delimiters are excluded, and LF is a control character.
\<close>

lemma not_lf_octets:
  \<open>\<forall>c \<in> set w. c \<noteq> lf_octet \<Longrightarrow> lf_octet \<notin> set w\<close>
  by (rule notI) (drule bspec, assumption, simp)

lemma token_octets_are_not_lf:
  \<open>octets_satisfy (\<lambda>c. c \<noteq> lf_octet) token\<close>
  by eval

lemma method_contains_no_lf:
  \<open>m \<in> lang method \<Longrightarrow> lf_octet \<notin> set m\<close>
proof -
  assume m: \<open>m \<in> lang method\<close>
  have \<open>m \<in> lang token\<close> using m unfolding method_def .
  from octets_satisfy_lang[OF token_octets_are_not_lf this]
  show ?thesis by (rule not_lf_octets)
qed

text \<open>
  RFC 9112 \<section>3.2: ``No whitespace is allowed in the request-target.'' Each of the four forms is made of URI characters (RFC 3986: unreserved, percent-encoded, sub-delims, @{verbatim \<open>":"\<close>},
  @{verbatim \<open>"@"\<close>}, @{verbatim \<open>"/"\<close>}, @{verbatim \<open>"?"\<close>}) or is @{verbatim \<open>"*"\<close>}, so there is no CR or LF in it.
\<close>

lemma request_target_octets_are_not_lf:
  \<open>octets_satisfy (\<lambda>c. c \<noteq> lf_octet) request_target\<close>
  unfolding request_target_def by eval

lemma request_target_contains_no_lf:
  \<open>t \<in> lang request_target \<Longrightarrow> lf_octet \<notin> set t\<close>
proof -
  assume t: \<open>t \<in> lang request_target\<close>
  from octets_satisfy_lang[OF request_target_octets_are_not_lf t]
  show ?thesis by (rule not_lf_octets)
qed

text \<open>RFC 9112 \<section>2.3: @{text \<open>HTTP-version = HTTP-name "/" DIGIT "." DIGIT\<close>}, so it is made of letters, digits, @{verbatim \<open>"/"\<close>} and @{verbatim \<open>"."\<close>}.\<close>

lemma HTTP_version_octets_are_not_lf:
  \<open>octets_satisfy (\<lambda>c. c \<noteq> lf_octet) HTTP_version\<close>
  unfolding HTTP_version_def by eval

lemma HTTP_version_contains_no_lf:
  \<open>v \<in> lang HTTP_version \<Longrightarrow> lf_octet \<notin> set v\<close>
proof -
  assume v: \<open>v \<in> lang HTTP_version\<close>
  from octets_satisfy_lang[OF HTTP_version_octets_are_not_lf v]
  show ?thesis by (rule not_lf_octets)
qed

text \<open>RFC 9112 \<section>3: the request line is @{text \<open>method SP request-target SP HTTP-version\<close>}; SP is not LF.\<close>

lemma request_line_contains_no_lf:
  assumes \<open>m \<in> lang method\<close> \<open>t \<in> lang request_target\<close> \<open>v \<in> lang HTTP_version\<close>
  shows \<open>lf_octet \<notin> set (m @ [sp_octet] @ t @ [sp_octet] @ v)\<close>
proof -
  have m1: \<open>lf_octet \<notin> set m\<close> by (rule method_contains_no_lf[OF assms(1)])
  have t1: \<open>lf_octet \<notin> set t\<close> by (rule request_target_contains_no_lf[OF assms(2)])
  have v1: \<open>lf_octet \<notin> set v\<close> by (rule HTTP_version_contains_no_lf[OF assms(3)])
  show ?thesis using m1 t1 v1 by simp
qed

subsection \<open>The first LF of a request ends its request line\<close>

text \<open>
  The first LF of a word is a decomposition @{text \<open>u @ [LF] @ b\<close>} with no LF in @{text u}. It is unique: the octets before it are determined by the word.
\<close>

lemma first_lf_unique:
  \<open>lf_octet \<notin> set x \<Longrightarrow> lf_octet \<notin> set z \<Longrightarrow> x @ [lf_octet] @ y = z @ [lf_octet] @ w \<Longrightarrow> x = z\<close>
proof (induction x arbitrary: z)
  case Nil
  show ?case
  proof (cases z)
    case Nil then show ?thesis by simp
  next
    case (Cons c z')
    from Nil.prems(3) Cons have \<open>c = lf_octet\<close> by simp
    with Nil.prems(2) Cons show ?thesis by simp
  qed
next
  case (Cons c x')
  show ?case
  proof (cases z)
    case Nil
    from Cons.prems(3) Nil have \<open>c = lf_octet\<close> by simp
    with Cons.prems(1) show ?thesis by simp
  next
    case (Cons d z')
    from Cons.prems(3) Cons have cd: \<open>c = d\<close> and rest: \<open>x' @ [lf_octet] @ y = z' @ [lf_octet] @ w\<close> by simp_all
    from Cons.prems(1) have x1: \<open>lf_octet \<notin> set x'\<close> by simp
    from Cons.prems(2) Cons have z1: \<open>lf_octet \<notin> set z'\<close> by simp
    from Cons.IH[OF x1 z1 rest] cd Cons show ?thesis by simp
  qed
qed

text \<open>
  RFC 9112 \<section>2.1 and \<section>3: a request is its request line followed by CRLF. The request line has no LF, so the first LF of the request is that of the CRLF, preceded by a CR.
\<close>

lemma parses_request_first_lf:
  assumes \<open>parses_request raw req\<close>
  obtains x rest where \<open>raw = x @ [cr_octet] @ [lf_octet] @ rest\<close> \<open>lf_octet \<notin> set x\<close>
proof -
  from assms obtain lines where
    m: \<open>req_method req \<in> lang method\<close> and t: \<open>req_target req \<in> lang request_target\<close> and v: \<open>req_version req \<in> lang HTTP_version\<close> and
    raw: \<open>raw = req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req @ crlf_octets @
            concat (map (\<lambda>line. line @ crlf_octets) lines) @ crlf_octets @ req_body req\<close>
    unfolding parses_request_def by blast
  have nolf: \<open>lf_octet \<notin> set (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req)\<close>
    by (rule request_line_contains_no_lf[OF m t v])
  have eq: \<open>raw = (req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req) @ [cr_octet] @ [lf_octet] @
      (concat (map (\<lambda>line. line @ crlf_octets) lines) @ crlf_octets @ req_body req)\<close>
    using raw by simp
  from eq nolf show ?thesis by (rule that)
qed

subsection \<open>Without leniency, normalisation is the identity\<close>

text \<open>
  @{const take_line} without @{text bare_LF_terminator} cuts a word at its first CRLF, and nothing is lost: the line, CRLF and the rest give back the word.
\<close>

lemma take_line_reconstructs:
  \<open>take_line False acc w = Some (l, r) \<Longrightarrow> rev acc @ w = l @ [cr_octet, lf_octet] @ r\<close>
proof (induction w arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons c w')
  show ?case
  proof (cases \<open>c = lf_octet\<close>)
    case True
    show ?thesis
    proof (cases \<open>acc \<noteq> [] \<and> hd acc = cr_octet\<close>)
      case True
      with Cons.prems \<open>c = lf_octet\<close> have l: \<open>l = rev (tl acc)\<close> and r: \<open>r = w'\<close> by simp_all
      from True obtain acc' where acc: \<open>acc = cr_octet # acc'\<close> by (cases acc) simp_all
      show ?thesis using l r acc \<open>c = lf_octet\<close> by simp
    next
      case False
      with Cons.prems \<open>c = lf_octet\<close> have \<open>take_line False (c # acc) w' = Some (l, r)\<close> by simp
      from Cons.IH[OF this] show ?thesis by simp
    qed
  next
    case False
    with Cons.prems have \<open>take_line False (c # acc) w' = Some (l, r)\<close> by simp
    from Cons.IH[OF this] show ?thesis by simp
  qed
qed

lemma split_head_n_reconstructs:
  \<open>split_head_n n False w = Some (ls, b) \<Longrightarrow> w = concat (map (\<lambda>l. l @ crlf_octets) ls) @ crlf_octets @ b\<close>
proof (induction n arbitrary: w ls)
  case 0 then show ?case by simp
next
  case (Suc n)
  from Suc.prems obtain l r where lr: \<open>take_line False [] w = Some (l, r)\<close>
    by (auto split: option.splits)
  from take_line_reconstructs[OF lr] have w: \<open>w = l @ [cr_octet, lf_octet] @ r\<close> by simp
  show ?case
  proof (cases \<open>l = []\<close>)
    case True
    with Suc.prems lr have \<open>ls = []\<close> \<open>b = r\<close> by simp_all
    with w True show ?thesis by simp
  next
    case False
    with Suc.prems lr obtain ls' where ls': \<open>split_head_n n False r = Some (ls', b)\<close> \<open>ls = l # ls'\<close>
      by (auto split: option.splits)
    from Suc.IH[OF ls'(1)] have \<open>r = concat (map (\<lambda>l. l @ crlf_octets) ls') @ crlf_octets @ b\<close> .
    with w ls'(2) show ?thesis by simp
  qed
qed

lemma normalise_no_leniency:
  \<open>normalise no_leniency raw = raw\<close>
proof (cases \<open>head_lines no_leniency raw\<close>)
  case None
  then show ?thesis unfolding normalise_def by simp
next
  case (Some p)
  then obtain ls b where p: \<open>head_lines no_leniency raw = Some (ls, b)\<close> by (cases p) simp
  then have \<open>split_head_n (length raw + 1) False raw = Some (ls, b)\<close>
    unfolding head_lines_def no_leniency_def by simp
  from split_head_n_reconstructs[OF this] have raw: \<open>raw = concat (map (\<lambda>l. l @ crlf_octets) ls) @ crlf_octets @ b\<close> .
  have rep: \<open>repair_lines no_leniency ls = ls\<close>
    by (cases ls) (simp_all add: repair_lines_def no_leniency_def)
  show ?thesis using p rep raw unfolding normalise_def by simp
qed

subsection \<open>The stream theorem\<close>

text \<open>
  A complete request, without leniency, has a first LF that is preceded by CR.
\<close>

lemma complete_request_first_lf:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>complete_request cfg sel msg\<close>
  obtains x rest where \<open>msg = x @ [cr_octet] @ [lf_octet] @ rest\<close> \<open>lf_octet \<notin> set x\<close>
proof -
  from assms(2) obtain req where req: \<open>parses_request (normalise (lenient cfg) msg) req\<close>
    unfolding complete_request_def by blast
  from req assms(1) have \<open>parses_request msg req\<close> by (simp only: normalise_no_leniency)
  from parses_request_first_lf[OF this] obtain x rest where \<open>msg = x @ [cr_octet] @ [lf_octet] @ rest\<close> \<open>lf_octet \<notin> set x\<close> .
  then show thesis by (rule that)
qed

text \<open>
  RFC 9112 \<section>2.2 (without the @{text bare_LF_terminator} leniency): if the first LF of the stream is not preceded by a CR (or is its first octet),
  no prefix of the stream and no extension of it is a complete request. So the stream is malformed, not incomplete: no continuation can repair it.
\<close>

theorem bare_lf_stream_malformed:
  assumes \<open>lenient cfg = no_leniency\<close> \<open>raw = u @ [lf_octet] @ b\<close> \<open>lf_octet \<notin> set u\<close> \<open>u = [] \<or> last u \<noteq> cr_octet\<close>
  shows \<open>stream_malformed cfg sel raw\<close>
proof -
  have bare: \<open>u = x @ [cr_octet] \<Longrightarrow> False\<close> for x
    using assms(4) by simp
  have key: \<open>\<not> complete_request cfg sel msg\<close> if rel: \<open>(\<exists>rest. raw = msg @ rest) \<or> (\<exists>ext. msg = raw @ ext)\<close> for msg
  proof
    assume cr: \<open>complete_request cfg sel msg\<close>
    from complete_request_first_lf[OF assms(1) cr]
    obtain x rest where
      x: \<open>msg = x @ [cr_octet] @ [lf_octet] @ rest\<close> \<open>lf_octet \<notin> set x\<close> .
    have xcr: \<open>lf_octet \<notin> set (x @ [cr_octet])\<close> using x(2) by simp
    have msg: \<open>msg = (x @ [cr_octet]) @ [lf_octet] @ rest\<close> using x(1) by simp
    from rel show False
    proof
      assume \<open>\<exists>rest'. raw = msg @ rest'\<close>
      then obtain rest' where \<open>raw = msg @ rest'\<close> by blast
      with msg assms(2) have \<open>(x @ [cr_octet]) @ [lf_octet] @ (rest @ rest') = u @ [lf_octet] @ b\<close> by simp
      from first_lf_unique[OF xcr assms(3) this] have xu: \<open>x @ [cr_octet] = u\<close> .
      show False by (rule bare[OF xu[symmetric]])
    next
      assume \<open>\<exists>ext. msg = raw @ ext\<close>
      then obtain ext where \<open>msg = raw @ ext\<close> by blast
      with msg assms(2) have \<open>(x @ [cr_octet]) @ [lf_octet] @ rest = u @ [lf_octet] @ (b @ ext)\<close> by simp
      from first_lf_unique[OF xcr assms(3) this] have xu: \<open>x @ [cr_octet] = u\<close> .
      show False by (rule bare[OF xu[symmetric]])
    qed
  qed
  show ?thesis
    unfolding stream_malformed_def stream_incomplete_def stream_well_formed_def
    using key by blast
qed

subsection \<open>Example\<close>

text \<open>
  The input of @{text malformed_example_grammar} (theory @{text Predicates}), @{text \<open>"GET / HTTP/1.1" LF LF\<close>}, under the default configuration: its first LF follows the
  @{text 1}, not a CR. No CRLF CRLF has been seen, yet it is already malformed, not incomplete.
\<close>

lemma bare_lf_example_malformed:
  \<open>malformed_stream_default (''GET / HTTP/1.1'' @ [lf_octet, lf_octet])\<close>
proof -
  have len: \<open>lenient default_config = no_leniency\<close> by (simp add: default_config_def)
  have notlf: \<open>lf_octet \<notin> set ''GET / HTTP/1.1''\<close> by eval
  have last1: \<open>last ''GET / HTTP/1.1'' \<noteq> cr_octet\<close> by eval
  have raw: \<open>''GET / HTTP/1.1'' @ [lf_octet, lf_octet] = ''GET / HTTP/1.1'' @ [lf_octet] @ [lf_octet]\<close> by simp
  have \<open>stream_malformed default_config enabled_default (''GET / HTTP/1.1'' @ [lf_octet] @ [lf_octet])\<close>
    by (rule bare_lf_stream_malformed[OF len refl notlf disjI2[OF last1]])
  then show ?thesis using raw by simp
qed

end
