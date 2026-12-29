theory Framing
  imports Predicates Request_Unique
begin

section \<open>Message framing and the classification of a request stream\<close>

text \<open>
  RFC 9112 \<section>6 determines where a message ends; this is what separates one request from the next on a connection, and therefore where request smuggling happens.
  This theory formalises, for requests,

  \<^item> the message body length (@{text body_framing}, RFC 9112 \<section>6.3), and
  \<^item> a classification of a raw octet stream as @{emph \<open>well-formed\<close>} (a complete request followed by the rest of the stream), @{emph \<open>incomplete\<close>} (RFC 9112 \<section>8, A-18: the
    octets so far are the beginning of a request that the server can still accept) or @{emph \<open>malformed\<close>} (neither).

  All three classes are relative to a server configuration and a selection of requirements, as for @{const malformed_request}.
\<close>

subsection \<open>Body length (RFC 9112 \<section>6.3, request side)\<close>

text \<open>
  RFC 9112 \<section>6.3, items 3 to 7 for requests:

  @{verbatim \<open>3. If a message is received with both a Transfer-Encoding and a Content-Length header field, the Transfer-Encoding overrides the Content-Length.\<close>}
  @{verbatim \<open>4. If a Transfer-Encoding header field is present in a request and the chunked transfer coding is not the final encoding, the message body length cannot be
     determined reliably; the server MUST respond with the 400 (Bad Request) status code and then close the connection.\<close>}
  @{verbatim \<open>5. If a message is received without Transfer-Encoding and with an invalid Content-Length header field, then the message framing is invalid [...]\<close>}
  @{verbatim \<open>6. If a valid Content-Length header field is present without Transfer-Encoding, its decimal value defines the expected message body length in octets.\<close>}
  @{verbatim \<open>8. If this is a request message and none of the above are true, then the message body length is zero (no message body is present).\<close>}

  @{text Unframed} stands for the cases that are errors (items 4 and 5). Judgement call: a Transfer-Encoding field in a request that does not have HTTP/1.1 semantics is also
  unframed (see the notes on RFC 9112 \<section>6.1 in @{verbatim \<open>docs/REQUIREMENTS.md\<close>}), because the server cannot be sure how such a sender framed the message.
\<close>

datatype body_length = No_body | Content_length nat | Chunked_framing | Unframed

definition body_framing :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> body_length\<close> where
  \<open>body_framing cfg req =
    (if field_values req ''Transfer-Encoding'' \<noteq> []
     then (if chunked_is_final req \<and> http11_semantics req then Chunked_framing else Unframed)
     else if field_values req ''Content-Length'' \<noteq> []
     then (if content_length_valid cfg req then Content_length (content_length_value req) else Unframed)
     else No_body)\<close>

lemma body_framing_Unframed_iff:
  \<open>body_framing cfg req = Unframed \<longleftrightarrow>
    pred_R9112_6_3_04 cfg req \<or> pred_R9112_6_3_05 cfg req \<or> (field_values req ''Transfer-Encoding'' \<noteq> [] \<and> \<not> http11_semantics req)\<close>
  by (auto simp: body_framing_def pred_R9112_6_3_04_def pred_R9112_6_3_05_def)

text \<open>
  @{text \<open>body_complete fr body\<close>}: the octets @{text body} are exactly one message body of framing @{text fr}.
  For chunked framing, the whole body must be consumed by the decoding procedure of RFC 9112 \<section>7.1.3 (@{const chunked_body_decodes}).
\<close>

definition body_complete :: \<open>body_length \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>body_complete fr body =
    (case fr of
       No_body \<Rightarrow> body = []
     | Content_length n \<Rightarrow> length body = n
     | Chunked_framing \<Rightarrow> (\<exists>content trailer. chunked_body_decodes body content trailer)
     | Unframed \<Rightarrow> False)\<close>

lemma body_complete_exec:
  \<open>body_complete fr body \<longleftrightarrow>
    (case fr of
       No_body \<Rightarrow> body = []
     | Content_length n \<Rightarrow> length body = n
     | Chunked_framing \<Rightarrow> chunked_decode_exec (length body) body \<noteq> []
     | Unframed \<Rightarrow> False)\<close>
proof (cases fr)
  case Chunked_framing
  have \<open>(\<exists>c t. chunked_body_decodes body c t) \<longleftrightarrow> (\<exists>c t. (c, t) \<in> set (chunked_decode_exec (length body) body))\<close>
    using chunked_decode_exec_iff[of body \<open>length body\<close>] by auto
  also have \<open>\<dots> \<longleftrightarrow> chunked_decode_exec (length body) body \<noteq> []\<close>
    by (cases \<open>chunked_decode_exec (length body) body\<close>) auto
  finally show ?thesis using Chunked_framing by (simp add: body_complete_def)
qed (simp_all add: body_complete_def)

subsection \<open>Complete requests and the classification of a stream\<close>

text \<open>
  @{text \<open>complete_request cfg sel msg\<close>}: @{text msg} is exactly one request that the server accepts under @{text cfg} and @{text sel}, that is

  \<^item> its header section is terminated (@{const head_lines}),
  \<^item> after the leniency repairs it parses as @{const HTTP_message_request} into some @{text req},
  \<^item> the octets after the header section are exactly the message body that @{const body_framing} determines for @{text req}, and
  \<^item> no selected requirement of @{const requirement_table} is violated.

  The last item is @{text entry_ok}. It is the negation of the corresponding clause of @{const fires}, except that the semantic checks are applied to the witness @{text req}
  (in @{const fires} they are applied to every parse). The two agree because the parse is unique (@{text parses_request_unique}, see @{text complete_request_not_malformed}).
\<close>

definition entry_ok :: \<open>server_config \<Rightarrow> octet list \<Rightarrow> http_request \<Rightarrow> requirement \<times> rq_check \<Rightarrow> bool\<close> where
  \<open>entry_ok cfg msg req e =
    (case snd e of
       Semantic p \<Rightarrow> \<not> p cfg req
     | Lexical p \<Rightarrow> \<not> (case head_lines (lenient cfg) msg of Some (ls, _) \<Rightarrow> ls \<noteq> [] \<and> p cfg ls | None \<Rightarrow> False)
     | Grammar \<Rightarrow> normalise (lenient cfg) msg \<in> lang HTTP_message_request)\<close>

definition complete_request :: \<open>server_config \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>complete_request cfg sel msg \<longleftrightarrow>
    (\<exists>ls after req.
      head_lines (lenient cfg) msg = Some (ls, after) \<and>
      parses_request (normalise (lenient cfg) msg) req \<and>
      body_complete (body_framing cfg req) (req_body req) \<and>
      (\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg msg req e))\<close>

definition stream_well_formed :: \<open>server_config \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>stream_well_formed cfg sel raw \<longleftrightarrow> (\<exists>msg rest. raw = msg @ rest \<and> complete_request cfg sel msg)\<close>

text \<open>
  RFC 9112 \<section>8 (A-18): an incomplete request is a proper prefix of a well-formed one: more octets can still complete it.
  A stream that already contains a complete request is classed as well-formed, whatever follows, so the classes are disjoint by construction.
\<close>

definition stream_incomplete :: \<open>server_config \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>stream_incomplete cfg sel raw \<longleftrightarrow>
    \<not> stream_well_formed cfg sel raw \<and> (\<exists>ext. ext \<noteq> [] \<and> complete_request cfg sel (raw @ ext))\<close>

definition stream_malformed :: \<open>server_config \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>stream_malformed cfg sel raw \<longleftrightarrow> \<not> stream_well_formed cfg sel raw \<and> \<not> stream_incomplete cfg sel raw\<close>

abbreviation malformed_stream_default :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>malformed_stream_default \<equiv> stream_malformed default_config enabled_default\<close>

lemma stream_classes_exhaustive:
  \<open>stream_well_formed cfg sel raw \<or> stream_incomplete cfg sel raw \<or> stream_malformed cfg sel raw\<close>
  unfolding stream_malformed_def by blast

lemma stream_classes_disjoint:
  \<open>\<not> (stream_well_formed cfg sel raw \<and> stream_incomplete cfg sel raw)\<close>
  \<open>\<not> (stream_well_formed cfg sel raw \<and> stream_malformed cfg sel raw)\<close>
  \<open>\<not> (stream_incomplete cfg sel raw \<and> stream_malformed cfg sel raw)\<close>
  unfolding stream_incomplete_def stream_malformed_def by blast+

lemma stream_well_formed_not_malformed:
  \<open>stream_well_formed cfg sel raw \<Longrightarrow> \<not> stream_malformed cfg sel raw\<close>
  using stream_classes_disjoint(2) by blast

lemma complete_request_well_formed:
  \<open>complete_request cfg sel msg \<Longrightarrow> stream_well_formed cfg sel (msg @ rest)\<close>
  unfolding stream_well_formed_def by blast

text \<open>
  Relation to @{const malformed_request}: a complete request is not malformed in the sense of @{const malformed_request}. This uses the uniqueness of the decomposition
  (theory @{text Request_Unique}): the semantic checks of @{const fires} range over every parse of the normalised message, and there is only one.
\<close>

lemma complete_request_not_malformed:
  assumes \<open>complete_request cfg sel msg\<close>
  shows \<open>\<not> malformed_request cfg sel msg\<close>
proof
  assume \<open>malformed_request cfg sel msg\<close>
  then obtain e where e: \<open>e \<in> set requirement_table\<close> \<open>sel (fst e)\<close> \<open>fires cfg msg (snd e)\<close>
    unfolding malformed_request_def by blast
  from assms(1) obtain req where req: \<open>parses_request (normalise (lenient cfg) msg) req\<close>
    \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg msg req e\<close>
    unfolding complete_request_def by blast
  with e have ok: \<open>entry_ok cfg msg req e\<close> by blast
  show False
  proof (cases \<open>snd e\<close>)
    case (Semantic p)
    with e(3) obtain r' where r1: \<open>parses_request (normalise (lenient cfg) msg) r'\<close> and r2: \<open>p cfg r'\<close>
      by auto
    from parses_request_unique[OF req(1) r1] have \<open>req = r'\<close> .
    then show False using ok Semantic r2 unfolding entry_ok_def by simp
  qed (use ok e(3) in \<open>simp_all add: entry_ok_def\<close>)
qed

subsection \<open>Stability of the header section under appending octets\<close>

text \<open>
  If the header section of @{text w} is terminated, appending octets does not change it: this is what lets a lexical violation in the head of an incomplete or longer stream be
  conclusive (@{text lexical_violation_stream_malformed}). Leading empty lines (@{text skip_leading_CRLF}) are left out of the statement.
\<close>

lemma take_line_append:
  \<open>take_line lf acc w = Some (l, r) \<Longrightarrow> take_line lf acc (w @ e) = Some (l, r @ e)\<close>
  by (induction w arbitrary: acc) (auto split: if_splits)

lemma split_head_n_append:
  \<open>split_head_n n lf w = Some (ls, b) \<Longrightarrow> split_head_n n lf (w @ e) = Some (ls, b @ e)\<close>
proof (induction n arbitrary: w ls)
  case 0 then show ?case by simp
next
  case (Suc n)
  from Suc.prems obtain l r where lr: \<open>take_line lf [] w = Some (l, r)\<close>
    by (auto split: option.splits)
  note tl = take_line_append[OF lr, of e]
  show ?case
  proof (cases \<open>l = []\<close>)
    case True with Suc.prems lr tl show ?thesis by simp
  next
    case False
    with Suc.prems lr obtain ls' where \<open>split_head_n n lf r = Some (ls', b)\<close> \<open>ls = l # ls'\<close>
      by (auto split: option.splits)
    with Suc.IH[of r ls'] False tl show ?thesis by simp
  qed
qed

lemma split_head_n_mono:
  \<open>split_head_n n lf w = Some x \<Longrightarrow> n \<le> m \<Longrightarrow> split_head_n m lf w = Some x\<close>
proof (induction n arbitrary: m w x)
  case 0 then show ?case by simp
next
  case (Suc n)
  then obtain m' where m: \<open>m = Suc m'\<close> by (cases m) auto
  from Suc.prems obtain l r where lr: \<open>take_line lf [] w = Some (l, r)\<close>
    by (auto split: option.splits)
  show ?case
  proof (cases \<open>l = []\<close>)
    case True with Suc.prems lr m show ?thesis by simp
  next
    case False
    with Suc.prems lr obtain ls' b where \<open>split_head_n n lf r = Some (ls', b)\<close> \<open>x = (l # ls', b)\<close>
      by (auto split: option.splits)
    with Suc.IH[of r \<open>(ls', b)\<close> m'] Suc.prems(2) m False lr
    show ?thesis by simp
  qed
qed

lemma head_lines_append:
  assumes \<open>\<not> skip_leading_CRLF cfg\<close> \<open>head_lines cfg w = Some (ls, a)\<close>
  shows \<open>head_lines cfg (w @ e) = Some (ls, a @ e)\<close>
proof -
  have h: \<open>head_lines cfg v = split_head_n (length v + 1) (bare_LF_terminator cfg) v\<close> for v
    using assms(1) unfolding head_lines_def Let_def by simp
  from assms(2) have \<open>split_head_n (length w + 1) (bare_LF_terminator cfg) w = Some (ls, a)\<close>
    by (simp only: h)
  from split_head_n_append[OF this, of e]
  have \<open>split_head_n (length w + 1) (bare_LF_terminator cfg) (w @ e) = Some (ls, a @ e)\<close> .
  from split_head_n_mono[OF this, of \<open>length (w @ e) + 1\<close>]
  show ?thesis by (simp only: h) simp
qed

subsection \<open>Lexical violations in the head are conclusive\<close>

text \<open>
  If the header section of the stream is already terminated and a lexical requirement is violated in it, then no prefix of the stream and no extension of it is a complete
  request; the stream is malformed rather than incomplete (this is the case of whitespace before the colon, obs-fold, a bare CR and a bare LF in a header line).
\<close>

lemma lexical_violation_stream_malformed:
  assumes \<open>\<not> skip_leading_CRLF (lenient cfg)\<close> \<open>(r, Lexical p) \<in> set requirement_table\<close> \<open>sel r\<close> \<open>fires cfg raw (Lexical p)\<close>
  shows \<open>stream_malformed cfg sel raw\<close>
proof -
  from assms(4) obtain ls after where hl: \<open>head_lines (lenient cfg) raw = Some (ls, after)\<close> \<open>ls \<noteq> []\<close> \<open>p cfg ls\<close>
    by (auto split: option.splits)
  have key: \<open>\<not> complete_request cfg sel msg\<close> if rel: \<open>(\<exists>rest. raw = msg @ rest) \<or> (\<exists>ext. msg = raw @ ext)\<close> for msg
  proof
    assume \<open>complete_request cfg sel msg\<close>
    then obtain ls' after' where h': \<open>head_lines (lenient cfg) msg = Some (ls', after')\<close>
      \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> (\<exists>req. entry_ok cfg msg req e)\<close>
      unfolding complete_request_def by blast
    have \<open>ls' = ls\<close>
      using rel
    proof
      assume \<open>\<exists>rest. raw = msg @ rest\<close>
      then obtain rest where \<open>raw = msg @ rest\<close> by blast
      with head_lines_append[OF assms(1) h'(1), of rest] hl(1)
      show ?thesis by simp
    next
      assume \<open>\<exists>ext. msg = raw @ ext\<close>
      then obtain ext where \<open>msg = raw @ ext\<close> by blast
      with head_lines_append[OF assms(1) hl(1), of ext] h'(1)
      show ?thesis by simp
    qed
    with h'(1) hl have \<open>fires cfg msg (Lexical p)\<close> by simp
    moreover from h'(2) assms(2,3) obtain req where \<open>entry_ok cfg msg req (r, Lexical p)\<close> by auto
    ultimately show False by (simp add: entry_ok_def)
  qed
  show ?thesis
    unfolding stream_malformed_def stream_incomplete_def stream_well_formed_def
    using key by blast
qed

subsection \<open>Semantic violations in the head are conclusive, and truncated bodies\<close>

text \<open>
  A decomposition of a message extends to the message followed by further octets by appending them to the body (@{text parses_request_append}); because the decomposition is unique
  (@{text parses_request_unique}) every decomposition of a longer or shorter stream is of this form. So the fields and the version, which is all that the head-only requirements
  and @{const body_framing} look at, are the same for a stream, its prefixes and its extensions that still have the same header section.
  This gives stream-level proofs for semantic violations (@{text semantic_violation_stream_malformed}) and shows that a body cut short is not well-formed
  (@{text body_cut_short_not_well_formed}).
\<close>

lemma normalise_append:
  assumes \<open>\<not> skip_leading_CRLF cfg\<close> \<open>head_lines cfg w = Some (ls, a)\<close>
  shows \<open>normalise cfg (w @ e) = normalise cfg w @ e\<close>
  using head_lines_append[OF assms] assms(2) by (simp add: normalise_def)

lemma parses_request_append:
  assumes \<open>parses_request w req\<close>
  shows \<open>parses_request (w @ e) (req\<lparr>req_body := req_body req @ e\<rparr>)\<close>
proof -
  from assms obtain lines where \<open>req_method req \<in> lang method\<close> \<open>req_target req \<in> lang request_target\<close> \<open>req_version req \<in> lang HTTP_version\<close>
    \<open>list_all2 parses_field_line lines (req_fields req)\<close>
    \<open>w = req_method req @ [sp_octet] @ req_target req @ [sp_octet] @ req_version req @ crlf_octets @
      concat (map (\<lambda>line. line @ crlf_octets) lines) @ crlf_octets @ req_body req\<close>
    unfolding parses_request_def by blast
  then show ?thesis
    unfolding parses_request_def by (intro exI[of _ lines]) simp
qed

lemma parses_request_extend_unique:
  assumes \<open>parses_request w req\<close> \<open>parses_request (w @ e) req'\<close>
  shows \<open>req' = req\<lparr>req_body := req_body req @ e\<rparr>\<close>
  by (rule parses_request_unique[OF assms(2) parses_request_append[OF assms(1)]])

definition head_only :: \<open>(server_config \<Rightarrow> http_request \<Rightarrow> bool) \<Rightarrow> bool\<close> where
  \<open>head_only p \<longleftrightarrow> (\<forall>cfg req body. p cfg (req\<lparr>req_body := body\<rparr>) = p cfg req)\<close>

lemma head_only_pred_R9112_6_3_02: \<open>head_only pred_R9112_6_3_02\<close>
  unfolding head_only_def pred_R9112_6_3_02_def field_values_def by simp

lemma field_values_body_update: \<open>field_values (req\<lparr>req_body := body\<rparr>) n = field_values req n\<close>
  by (simp add: field_values_def)

lemma te_codings_body_update: \<open>te_codings (req\<lparr>req_body := body\<rparr>) = te_codings req\<close>
  by (simp add: te_codings_def field_values_body_update)

lemma body_framing_body_update: \<open>body_framing cfg (req\<lparr>req_body := body\<rparr>) = body_framing cfg req\<close>
  by (simp add: body_framing_def chunked_is_final_def http11_semantics_def content_length_valid_def content_length_value_def
      field_values_body_update te_codings_body_update)

lemma complete_request_obtain:
  assumes \<open>complete_request cfg sel msg\<close>
  obtains ls a req where \<open>head_lines (lenient cfg) msg = Some (ls, a)\<close> \<open>parses_request (normalise (lenient cfg) msg) req\<close>
    \<open>body_complete (body_framing cfg req) (req_body req)\<close> \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg msg req e\<close>
  proof -
  from assms[unfolded complete_request_def] show thesis
    by (elim exE conjE) (erule that; assumption)
qed

lemma complete_request_prefix:
  assumes \<open>\<not> skip_leading_CRLF (lenient cfg)\<close> \<open>head_lines (lenient cfg) raw = Some (ls, after)\<close> \<open>parses_request (normalise (lenient cfg) raw) req\<close>
    \<open>raw = msg @ rest\<close> \<open>complete_request cfg sel msg\<close>
  obtains req' where \<open>parses_request (normalise (lenient cfg) msg) req'\<close> \<open>req = req'\<lparr>req_body := req_body req' @ rest\<rparr>\<close>
    \<open>body_complete (body_framing cfg req') (req_body req')\<close> \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg msg req' e\<close>
proof (rule complete_request_obtain[OF assms(5)])
  fix ls' after' req'
  assume h1: \<open>head_lines (lenient cfg) msg = Some (ls', after')\<close> and h2: \<open>parses_request (normalise (lenient cfg) msg) req'\<close>
    and h3: \<open>body_complete (body_framing cfg req') (req_body req')\<close>
    and h4: \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg msg req' e\<close>
  have ne: \<open>normalise (lenient cfg) raw = normalise (lenient cfg) msg @ rest\<close> by (rule trans[OF arg_cong[of raw \<open>msg @ rest\<close> \<open>normalise (lenient cfg)\<close>, OF assms(4)] normalise_append[OF assms(1) h1]])
  have pr: \<open>parses_request (normalise (lenient cfg) msg @ rest) req\<close> by (subst ne[symmetric], rule assms(3))
  have eq: \<open>req = req'\<lparr>req_body := req_body req' @ rest\<rparr>\<close> by (rule parses_request_unique[OF pr parses_request_append[OF h2]])
  show ?thesis by (rule that[OF h2 eq h3 h4])
qed

lemma complete_request_extension:
  assumes \<open>\<not> skip_leading_CRLF (lenient cfg)\<close> \<open>head_lines (lenient cfg) raw = Some (ls, after)\<close> \<open>parses_request (normalise (lenient cfg) raw) req\<close>
    \<open>msg = raw @ ext\<close> \<open>complete_request cfg sel msg\<close>
  obtains req' where \<open>parses_request (normalise (lenient cfg) msg) req'\<close> \<open>req' = req\<lparr>req_body := req_body req @ ext\<rparr>\<close>
    \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg msg req' e\<close>
proof (rule complete_request_obtain[OF assms(5)])
  fix ls' after' req'
  assume h1: \<open>head_lines (lenient cfg) msg = Some (ls', after')\<close> and h2: \<open>parses_request (normalise (lenient cfg) msg) req'\<close>
    and h3: \<open>body_complete (body_framing cfg req') (req_body req')\<close>
    and h4: \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg msg req' e\<close>
  have ne: \<open>normalise (lenient cfg) msg = normalise (lenient cfg) raw @ ext\<close>
    by (rule trans[OF arg_cong[of msg \<open>raw @ ext\<close> \<open>normalise (lenient cfg)\<close>, OF assms(4)] normalise_append[OF assms(1,2)]])
  have pr: \<open>parses_request (normalise (lenient cfg) raw @ ext) req'\<close> by (subst ne[symmetric], rule h2)
  have eq: \<open>req' = req\<lparr>req_body := req_body req @ ext\<rparr>\<close> by (rule parses_request_extend_unique[OF assms(3) pr])
  show ?thesis by (rule that[OF h2 eq h4])
qed

lemma head_only_update:
  assumes \<open>head_only p\<close>
  shows \<open>p cfg (req\<lparr>req_body := b\<rparr>) = p cfg req\<close>
proof -
  have h: \<open>\<forall>cfg req body. p cfg (req\<lparr>req_body := body\<rparr>) = p cfg req\<close> by (rule iffD1[OF head_only_def[of p] assms])
  have h1: \<open>\<forall>req body. p cfg (req\<lparr>req_body := body\<rparr>) = p cfg req\<close> by (rule spec[OF h])
  have h2: \<open>\<forall>body. p cfg (req\<lparr>req_body := body\<rparr>) = p cfg req\<close> by (rule spec[OF h1])
  show ?thesis by (rule spec[OF h2])
qed

lemma entry_ok_semantic:
  assumes \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg msg req e\<close> \<open>(r, Semantic p) \<in> set requirement_table\<close> \<open>sel r\<close>
  shows \<open>\<not> p cfg req\<close>
proof -
  have s: \<open>sel (fst (r, Semantic p))\<close> unfolding fst_conv by (rule assms(3))
  have \<open>entry_ok cfg msg req (r, Semantic p)\<close> by (rule mp[OF bspec[OF assms(1) assms(2)] s])
  then show ?thesis unfolding entry_ok_def snd_conv rq_check.case .
qed

text \<open>
  If the header section of the stream is terminated and a head-only semantic requirement is violated by the request that it decomposes into (with whatever follows as its
  body), then no prefix of the stream and no extension of it is a complete request: the stream is malformed rather than incomplete.
\<close>

lemma semantic_violation_stream_malformed:
  assumes \<open>\<not> skip_leading_CRLF (lenient cfg)\<close> \<open>(r, Semantic p) \<in> set requirement_table\<close> \<open>sel r\<close> \<open>head_only p\<close>
    \<open>head_lines (lenient cfg) raw = Some (ls, after)\<close> \<open>parses_request (normalise (lenient cfg) raw) req\<close> \<open>p cfg req\<close>
  shows \<open>stream_malformed cfg sel raw\<close>
proof -
  have key: \<open>\<not> complete_request cfg sel msg\<close> if rel: \<open>(\<exists>rest. raw = msg @ rest) \<or> (\<exists>ext. msg = raw @ ext)\<close> for msg
  proof
    assume cr: \<open>complete_request cfg sel msg\<close>
    from rel show False
    proof
      assume \<open>\<exists>rest. raw = msg @ rest\<close>
      then obtain rest where rm: \<open>raw = msg @ rest\<close> by (rule exE)
      show False
      proof (rule complete_request_prefix[OF assms(1,5,6) rm cr])
        fix req'
        assume \<open>parses_request (normalise (lenient cfg) msg) req'\<close> and eq: \<open>req = req'\<lparr>req_body := req_body req' @ rest\<rparr>\<close>
          and \<open>body_complete (body_framing cfg req') (req_body req')\<close>
          and ent: \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg msg req' e\<close>
        have np: \<open>\<not> p cfg req'\<close> by (rule entry_ok_semantic[OF ent assms(2,3)])
        have e1: \<open>p cfg req = p cfg (req'\<lparr>req_body := req_body req' @ rest\<rparr>)\<close> by (rule arg_cong[of req _ \<open>p cfg\<close>, OF eq])
        have e2: \<open>p cfg (req'\<lparr>req_body := req_body req' @ rest\<rparr>) = p cfg req'\<close> by (rule head_only_update[OF assms(4)])
        have pp: \<open>p cfg req'\<close> by (rule iffD1[OF e2 iffD1[OF e1 assms(7)]])
        show False by (rule notE[OF np pp])
      qed
    next
      assume \<open>\<exists>ext. msg = raw @ ext\<close>
      then obtain ext where em: \<open>msg = raw @ ext\<close> by (rule exE)
      show False
      proof (rule complete_request_extension[OF assms(1,5,6) em cr])
        fix req'
        assume \<open>parses_request (normalise (lenient cfg) msg) req'\<close> and eq: \<open>req' = req\<lparr>req_body := req_body req @ ext\<rparr>\<close>
          and ent: \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg msg req' e\<close>
        have np: \<open>\<not> p cfg req'\<close> by (rule entry_ok_semantic[OF ent assms(2,3)])
        have e1: \<open>p cfg req' = p cfg (req\<lparr>req_body := req_body req @ ext\<rparr>)\<close> by (rule arg_cong[of req' _ \<open>p cfg\<close>, OF eq])
        have e2: \<open>p cfg (req\<lparr>req_body := req_body req @ ext\<rparr>) = p cfg req\<close> by (rule head_only_update[OF assms(4)])
        have pp: \<open>p cfg req'\<close> by (rule iffD2[OF e1 iffD2[OF e2 assms(7)]])
        show False by (rule notE[OF np pp])
      qed
    qed
  qed
  have nw: \<open>\<not> stream_well_formed cfg sel raw\<close>
  proof (rule notI)
    assume sw: \<open>stream_well_formed cfg sel raw\<close>
    have ex: \<open>\<exists>msg rest. raw = msg @ rest \<and> complete_request cfg sel msg\<close> using sw unfolding stream_well_formed_def .
    show False
    proof (rule exE[OF ex])
      fix msg assume ex2: \<open>\<exists>rest. raw = msg @ rest \<and> complete_request cfg sel msg\<close>
      show False
      proof (rule exE[OF ex2])
        fix rest assume pr: \<open>raw = msg @ rest \<and> complete_request cfg sel msg\<close>
        have rel: \<open>(\<exists>rest. raw = msg @ rest) \<or> (\<exists>ext. msg = raw @ ext)\<close>
          by (rule disjI1, rule exI[of _ rest], rule conjunct1[OF pr])
        show False by (rule notE[OF key[OF rel] conjunct2[OF pr]])
      qed
    qed
  qed
  have ni: \<open>\<not> stream_incomplete cfg sel raw\<close>
  proof (rule notI)
    assume si: \<open>stream_incomplete cfg sel raw\<close>
    have ex: \<open>\<exists>ext. ext \<noteq> [] \<and> complete_request cfg sel (raw @ ext)\<close> using si unfolding stream_incomplete_def by (rule conjunct2)
    show False
    proof (rule exE[OF ex])
      fix ext assume pr: \<open>ext \<noteq> [] \<and> complete_request cfg sel (raw @ ext)\<close>
      have rel: \<open>(\<exists>rest. raw = (raw @ ext) @ rest) \<or> (\<exists>e. raw @ ext = raw @ e)\<close>
        by (rule disjI2, rule exI[of _ ext], rule refl)
      show False by (rule notE[OF key[OF rel] conjunct2[OF pr]])
    qed
  qed
  show ?thesis unfolding stream_malformed_def by (rule conjI[OF nw ni])
qed

text \<open>
  A body that is shorter than its Content-Length is not complete, so a stream that ends there is not well-formed (it is incomplete: more octets can still arrive). The decomposition
  of the stream puts all octets after the header section into the body, and by uniqueness a complete prefix would have to decompose the same way with a shorter body.
  Chunked framing is covered by @{text body_no_complete_prefix_not_well_formed} below.
\<close>

lemma body_cut_short_not_well_formed:
  assumes \<open>\<not> skip_leading_CRLF (lenient cfg)\<close> \<open>head_lines (lenient cfg) raw = Some (ls, after)\<close> \<open>parses_request (normalise (lenient cfg) raw) req\<close>
    \<open>body_framing cfg req = Content_length n\<close> \<open>length (req_body req) < n\<close>
  shows \<open>\<not> stream_well_formed cfg sel raw\<close>
proof (rule notI)
  assume sw: \<open>stream_well_formed cfg sel raw\<close>
  have ex: \<open>\<exists>msg rest. raw = msg @ rest \<and> complete_request cfg sel msg\<close> by (rule iffD1[OF stream_well_formed_def sw])
  show False
  proof (rule exE[OF ex])
    fix msg assume ex2: \<open>\<exists>rest. raw = msg @ rest \<and> complete_request cfg sel msg\<close>
    show False
    proof (rule exE[OF ex2])
      fix rest assume pr: \<open>raw = msg @ rest \<and> complete_request cfg sel msg\<close>
      have rm: \<open>raw = msg @ rest\<close> by (rule conjunct1[OF pr])
      have cm: \<open>complete_request cfg sel msg\<close> by (rule conjunct2[OF pr])
      show False
      proof (rule complete_request_prefix[OF assms(1-3) rm cm])
    fix req'
    assume r0: \<open>parses_request (normalise (lenient cfg) msg) req'\<close> and r1: \<open>req = req'\<lparr>req_body := req_body req' @ rest\<rparr>\<close>
      and r2: \<open>body_complete (body_framing cfg req') (req_body req')\<close>
      and r3: \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg msg req' e\<close>
    have bfe: \<open>body_framing cfg req = body_framing cfg req'\<close> by (subst r1, rule body_framing_body_update)
    have bf': \<open>body_framing cfg req' = Content_length n\<close> by (rule trans[OF bfe[symmetric] assms(4)])
    have l: \<open>length (req_body req') = n\<close>
      using r2 unfolding bf' body_complete_def by (simp only: body_length.case)
    have b: \<open>req_body req = req_body req' @ rest\<close> by (simp add: r1)
    have ln: \<open>length (req_body req) = n + length rest\<close> by (subst b, subst length_append, subst l, rule refl)
    from ln assms(5) show False by arith
      qed
    qed
  qed
qed

text \<open>
  The general form, which also covers chunked framing: if no prefix of the body that the stream decomposes into is a complete body for the framing, then the stream is not
  well-formed. For a chunked body this is checked on a concrete stream by evaluating @{const chunked_decode_exec} on each prefix (see @{text chunked_cut_short_example}).
\<close>

lemma body_no_complete_prefix_not_well_formed:
  assumes \<open>\<not> skip_leading_CRLF (lenient cfg)\<close> \<open>head_lines (lenient cfg) raw \<noteq> None\<close> \<open>parses_request (normalise (lenient cfg) raw) req\<close>
    \<open>\<And>pre rest. req_body req = pre @ rest \<Longrightarrow> \<not> body_complete (body_framing cfg req) pre\<close>
  shows \<open>\<not> stream_well_formed cfg sel raw\<close>
proof (rule notI)
  assume sw: \<open>stream_well_formed cfg sel raw\<close>
  have hex: \<open>\<exists>pr. head_lines (lenient cfg) raw = Some pr\<close> by (rule iffD1[OF not_None_eq assms(2)])
  from hex obtain pr where hp: \<open>head_lines (lenient cfg) raw = Some pr\<close> by (rule exE)
  have h: \<open>head_lines (lenient cfg) raw = Some (fst pr, snd pr)\<close> by (subst surjective_pairing[symmetric], rule hp)
  have ex: \<open>\<exists>msg rest. raw = msg @ rest \<and> complete_request cfg sel msg\<close> by (rule iffD1[OF stream_well_formed_def sw])
  show False
  proof (rule exE[OF ex])
    fix msg assume ex2: \<open>\<exists>rest. raw = msg @ rest \<and> complete_request cfg sel msg\<close>
    show False
    proof (rule exE[OF ex2])
      fix rest assume pr: \<open>raw = msg @ rest \<and> complete_request cfg sel msg\<close>
      have rm: \<open>raw = msg @ rest\<close> by (rule conjunct1[OF pr])
      have cm: \<open>complete_request cfg sel msg\<close> by (rule conjunct2[OF pr])
      show False
      proof (rule complete_request_prefix[OF assms(1) h assms(3) rm cm])
        fix req'
        assume r0: \<open>parses_request (normalise (lenient cfg) msg) req'\<close> and r1: \<open>req = req'\<lparr>req_body := req_body req' @ rest\<rparr>\<close>
          and r2: \<open>body_complete (body_framing cfg req') (req_body req')\<close>
          and r3: \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg msg req' e\<close>
        have bfe: \<open>body_framing cfg req = body_framing cfg req'\<close> by (subst r1, rule body_framing_body_update)
        have b: \<open>req_body req = req_body req' @ rest\<close> by (simp add: r1)
        have nc: \<open>\<not> body_complete (body_framing cfg req) (req_body req')\<close> by (rule assms(4)[OF b])
        show False by (rule notE[OF nc], subst bfe, rule r2)
      qed
    qed
  qed
qed

subsection \<open>Examples: request smuggling vectors with a lexical violation\<close>

text \<open>
  Whitespace before the colon, obs-fold, a bare CR and a bare LF in a header line are all violations that are visible in the head: once the head is terminated, the stream is
  malformed whatever follows it, so that a second (smuggled) request in the same stream cannot make the first acceptable.
\<close>

lemma no_skip_default: \<open>\<not> skip_leading_CRLF (lenient default_config)\<close>
  by (simp add: default_config_def no_leniency_def)

abbreviation smuggled :: \<open>octet list\<close> where
  \<open>smuggled \<equiv> ''GET /admin HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ crlf_s\<close>

lemmas lexical_default = lexical_violation_stream_malformed[where cfg = default_config and sel = enabled_default, OF no_skip_default]

lemma malformed_stream_lexical_examples:
  \<open>malformed_stream_default (''POST / HTTP/1.1'' @ crlf_s @ ''Host : a'' @ crlf_s @ ''Content-Length: 0'' @ crlf_s @ crlf_s @ smuggled)\<close>
  \<open>malformed_stream_default (''POST / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ '' Transfer-Encoding: chunked'' @ crlf_s @ crlf_s)\<close>
  \<open>malformed_stream_default (''POST / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ ''A: b'' @ [cr_octet] @ ''c'' @ crlf_s @ crlf_s)\<close>
  \<open>malformed_stream_default (''POST / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ ''A: b'' @ [lf_octet] @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s)\<close>
proof -
  have t1: \<open>(rq_R9112_5_1_01, Lexical pred_R9112_5_1_01) \<in> set requirement_table\<close>
    and t2: \<open>(rq_R9112_5_2_02, Lexical pred_R9112_5_2_02) \<in> set requirement_table\<close>
    and t3: \<open>(rq_R9112_2_2_04, Lexical pred_R9112_2_2_04) \<in> set requirement_table\<close>
    and t4: \<open>(rq_R9110_5_5_04, Lexical pred_R9110_5_5_04) \<in> set requirement_table\<close>
    by (simp_all add: requirement_table_def)
  have e1: \<open>enabled_default rq_R9112_5_1_01\<close> and e2: \<open>enabled_default rq_R9112_5_2_02\<close>
    and e3: \<open>enabled_default rq_R9112_2_2_04\<close> and e4: \<open>enabled_default rq_R9110_5_5_04\<close>
    by (simp_all add: enabled_default_def rq_R9112_5_1_01_def rq_R9112_5_2_02_def rq_R9112_2_2_04_def rq_R9110_5_5_04_def mkreq_def requirement_template_def)
  show \<open>malformed_stream_default (''POST / HTTP/1.1'' @ crlf_s @ ''Host : a'' @ crlf_s @ ''Content-Length: 0'' @ crlf_s @ crlf_s @ smuggled)\<close>
    by (rule lexical_default[OF t1 e1]) (simp only: fires.simps, eval)
  show \<open>malformed_stream_default (''POST / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ '' Transfer-Encoding: chunked'' @ crlf_s @ crlf_s)\<close>
    by (rule lexical_default[OF t2 e2]) (simp only: fires.simps, eval)
  show \<open>malformed_stream_default (''POST / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ ''A: b'' @ [cr_octet] @ ''c'' @ crlf_s @ crlf_s)\<close>
    by (rule lexical_default[OF t3 e3]) (simp only: fires.simps, eval)
  show \<open>malformed_stream_default (''POST / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ ''A: b'' @ [lf_octet] @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s)\<close>
    by (rule lexical_default[OF t4 e4]) (simp only: fires.simps, eval)
qed

subsection \<open>Examples: complete requests followed by further octets\<close>

lemma lang_OWS_sp: \<open>[sp_octet] \<in> lang OWS\<close> \<open>[] \<in> lang OWS\<close>
  by eval+

lemma parses_field_line_sp:
  assumes \<open>n \<in> lang field_name\<close> \<open>v \<in> lang field_value\<close>
  shows \<open>parses_field_line (n @ [colon_octet, sp_octet] @ v) (n, v)\<close>
  unfolding parses_field_line_def fst_conv snd_conv
  by (rule exI[of _ \<open>[sp_octet]\<close>], rule exI[of _ \<open>[]\<close>], intro conjI, rule assms(1), rule lang_OWS_sp(1), rule assms(2),
      rule lang_OWS_sp(2), simp)

definition body_complete_ex :: \<open>body_length \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>body_complete_ex fr body =
    (case fr of
       No_body \<Rightarrow> body = []
     | Content_length n \<Rightarrow> length body = n
     | Chunked_framing \<Rightarrow> chunked_decode_exec (length body) body \<noteq> []
     | Unframed \<Rightarrow> False)\<close>

lemma body_complete_eq_ex: \<open>body_complete fr body \<longleftrightarrow> body_complete_ex fr body\<close>
  by (simp only: body_complete_exec body_complete_ex_def)

definition render :: \<open>octet list \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> (octet list \<times> octet list) list \<Rightarrow> octet list \<Rightarrow> octet list\<close> where
  \<open>render m t v fs b =
    m @ [sp_octet] @ t @ [sp_octet] @ v @ crlf_s @ concat (map (\<lambda>(n, x). n @ [colon_octet, sp_octet] @ x @ crlf_s) fs) @ crlf_s @ b\<close>

lemma field_lines_parse:
  assumes \<open>\<forall>(n, x) \<in> set fs. n \<in> lang field_name \<and> x \<in> lang field_value\<close>
  shows \<open>list_all2 parses_field_line (map (\<lambda>(n, x). n @ [colon_octet, sp_octet] @ x) fs) fs\<close>
  using assms
proof (induction fs)
  case Nil
  show ?case unfolding list.map by simp
next
  case (Cons p fs)
  have pe0: \<open>\<exists>n x. p = (n, x)\<close> by (rule exI[of _ \<open>fst p\<close>], rule exI[of _ \<open>snd p\<close>], rule surjective_pairing)
  from pe0 obtain n where pe1: \<open>\<exists>x. p = (n, x)\<close> by (rule exE)
  from pe1 obtain x where pe: \<open>p = (n, x)\<close> by (rule exE)
  have pin: \<open>p \<in> set (p # fs)\<close> by (rule list.set_intros(1))
  have nv: \<open>n \<in> lang field_name \<and> x \<in> lang field_value\<close>
    using bspec[OF Cons.prems pin] unfolding pe by (simp only: split_conv)
  have tl: \<open>\<forall>(n, x) \<in> set fs. n \<in> lang field_name \<and> x \<in> lang field_value\<close>
    by (rule ballI, rule bspec[OF Cons.prems], rule list.set_intros(2), assumption)
  show ?case
    unfolding pe list.map split_conv list_all2_Cons
    by (rule conjI[OF parses_field_line_sp[OF conjunct1[OF nv] conjunct2[OF nv]] Cons.IH[OF tl]])
qed

lemma render_parses:
  assumes \<open>m \<in> lang method\<close> \<open>t \<in> lang request_target\<close> \<open>v \<in> lang HTTP_version\<close> \<open>\<forall>(n, x) \<in> set fs. n \<in> lang field_name \<and> x \<in> lang field_value\<close>
  shows \<open>parses_request (render m t v fs b) (mk_req m t v fs b)\<close>
proof -
  define L where \<open>L = map (\<lambda>(n, x). n @ [colon_octet, sp_octet] @ x) fs\<close>
  have h1: \<open>list_all2 parses_field_line L fs\<close> unfolding L_def by (rule field_lines_parse[OF assms(4)])
  have h2: \<open>concat (map (\<lambda>line. line @ crlf_octets) L) = concat (map (\<lambda>(n, x). n @ [colon_octet, sp_octet] @ x @ crlf_s) fs)\<close>
    unfolding L_def by (induction fs) (simp_all split: prod.split)
  have s1: \<open>req_method (mk_req m t v fs b) = m\<close> and s2: \<open>req_target (mk_req m t v fs b) = t\<close>
    and s3: \<open>req_version (mk_req m t v fs b) = v\<close> and s4: \<open>req_fields (mk_req m t v fs b) = fs\<close>
    and s5: \<open>req_body (mk_req m t v fs b) = b\<close>
    unfolding mk_req_def by (simp_all only: http_request.select_convs)
  show ?thesis
    unfolding parses_request_def s1 s2 s3 s4 s5 render_def
    by (rule exI[of _ L]) (intro conjI, rule assms(1), rule assms(2), rule assms(3), rule h1, subst h2, rule refl)
qed

lemma complete_request_render:
  assumes \<open>m \<in> lang method\<close> \<open>t \<in> lang request_target\<close> \<open>v \<in> lang HTTP_version\<close> \<open>\<forall>(n, x) \<in> set fs. n \<in> lang field_name \<and> x \<in> lang field_value\<close>
    \<open>normalise (lenient cfg) (render m t v fs b) = render m t v fs b\<close>
    \<open>head_lines (lenient cfg) (render m t v fs b) \<noteq> None\<close>
    \<open>body_complete_ex (body_framing cfg (mk_req m t v fs b)) b\<close>
    \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg (render m t v fs b) (mk_req m t v fs b) e\<close>
  shows \<open>complete_request cfg sel (render m t v fs b)\<close>
proof -
  have ex: \<open>\<exists>pr. head_lines (lenient cfg) (render m t v fs b) = Some pr\<close> by (rule iffD1[OF not_None_eq assms(6)])
  from ex obtain pr where hp: \<open>head_lines (lenient cfg) (render m t v fs b) = Some pr\<close> by (rule exE)
  have h: \<open>head_lines (lenient cfg) (render m t v fs b) = Some (fst pr, snd pr)\<close> by (subst surjective_pairing[symmetric], rule hp)
  have rb: \<open>req_body (mk_req m t v fs b) = b\<close> unfolding mk_req_def by (rule http_request.select_convs(5))
  have p: \<open>parses_request (normalise (lenient cfg) (render m t v fs b)) (mk_req m t v fs b)\<close>
    by (subst assms(5), rule render_parses[OF assms(1-4)])
  have bc0: \<open>body_complete_ex (body_framing cfg (mk_req m t v fs b)) (req_body (mk_req m t v fs b))\<close>
    by (subst rb, rule assms(7))
  have bc: \<open>body_complete (body_framing cfg (mk_req m t v fs b)) (req_body (mk_req m t v fs b))\<close>
    by (rule iffD2[OF body_complete_eq_ex bc0])
  have c4: \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg (render m t v fs b) (mk_req m t v fs b) e\<close> by (rule assms(8))
  have cj: \<open>head_lines (lenient cfg) (render m t v fs b) = Some (fst pr, snd pr) \<and>
      parses_request (normalise (lenient cfg) (render m t v fs b)) (mk_req m t v fs b) \<and>
      body_complete (body_framing cfg (mk_req m t v fs b)) (req_body (mk_req m t v fs b)) \<and>
      (\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg (render m t v fs b) (mk_req m t v fs b) e)\<close>
    by (rule conjI[OF h conjI[OF p conjI[OF bc c4]]])
  have ex3: \<open>\<exists>ls after req. head_lines (lenient cfg) (render m t v fs b) = Some (ls, after) \<and>
      parses_request (normalise (lenient cfg) (render m t v fs b)) req \<and>
      body_complete (body_framing cfg req) (req_body req) \<and>
      (\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg (render m t v fs b) req e)\<close>
    by (rule exI[of _ \<open>fst pr\<close>], rule exI[of _ \<open>snd pr\<close>], rule exI[of _ \<open>mk_req m t v fs b\<close>], rule cj)
  show ?thesis by (rule iffD2[OF complete_request_def ex3])
qed

lemma complete_request_head: \<open>complete_request cfg sel msg \<Longrightarrow> \<exists>ls a. head_lines (lenient cfg) msg = Some (ls, a)\<close>
  unfolding complete_request_def by (erule exE)+ (erule conjE, rule exI, rule exI, assumption)

lemma stream_not_well_formed_unterminated:
  assumes \<open>\<not> skip_leading_CRLF (lenient cfg)\<close> \<open>head_lines (lenient cfg) raw = None\<close>
  shows \<open>\<not> stream_well_formed cfg sel raw\<close>
proof
  assume \<open>stream_well_formed cfg sel raw\<close>
  then obtain msg rest where r: \<open>raw = msg @ rest\<close> and c: \<open>complete_request cfg sel msg\<close> unfolding stream_well_formed_def by blast
  from complete_request_head[OF c] obtain ls a where h: \<open>head_lines (lenient cfg) msg = Some (ls, a)\<close> by blast
  from head_lines_append[OF assms(1) h, of rest] r assms(2)
  show False by simp
qed

text \<open>
  A request cut off inside its header section is incomplete: it has no terminated head, so it is not well-formed, and the remaining octets complete it.
  A request whose body is cut short is extendable in the same way; that it is also not well-formed follows from the uniqueness of the parse
  (@{text body_cut_short_not_well_formed}, Content-Length framing only).
\<close>

lemma stream_incomplete_example_head:
  \<open>stream_incomplete default_config enabled_default (''POST /p HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ ''Content-Length: 3'')\<close>
  unfolding stream_incomplete_def
proof (intro conjI exI)
  show \<open>\<not> stream_well_formed default_config enabled_default (''POST /p HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ ''Content-Length: 3'')\<close>
    by (rule stream_not_well_formed_unterminated[OF no_skip_default]) eval
  show \<open>crlf_s @ crlf_s @ ''abc'' \<noteq> []\<close> by eval
  have eq: \<open>(''POST /p HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ ''Content-Length: 3'') @ (crlf_s @ crlf_s @ ''abc'') =
    render ''POST'' ''/p'' ''HTTP/1.1'' [(''Host'', ''a''), (''Content-Length'', ''3'')] ''abc''\<close>
    by eval
  show \<open>complete_request default_config enabled_default ((''POST /p HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ ''Content-Length: 3'') @ (crlf_s @ crlf_s @ ''abc''))\<close>
    unfolding eq by (rule complete_request_render, eval+)
qed

lemma extendable_example_body:
  \<open>complete_request default_config enabled_default
    (render ''POST'' ''/p'' ''HTTP/1.1'' [(''Host'', ''a''), (''Content-Length'', ''3'')] ''ab'' @ ''c'')\<close>
proof -
  have eq: \<open>render ''POST'' ''/p'' ''HTTP/1.1'' [(''Host'', ''a''), (''Content-Length'', ''3'')] ''ab'' @ ''c'' =
    render ''POST'' ''/p'' ''HTTP/1.1'' [(''Host'', ''a''), (''Content-Length'', ''3'')] ''abc''\<close>
    by eval
  show ?thesis unfolding eq by (rule complete_request_render, eval+)
qed

subsection \<open>Examples: Content-Length and Transfer-Encoding conflicts\<close>

text \<open>
  CL.TE: a request with both Content-Length and Transfer-Encoding. By RFC 9112 \<section>6.3 item 3 the Transfer-Encoding wins, so the body ends at the last chunk and what follows is the next request.
  By default the conflict is only an OUGHT (R9112-6.3-02), so the stream is well-formed with the smuggled request as @{text rest}; when all requirements are selected the request is malformed.
  TE.CL: a Transfer-Encoding value that does not end in @{text chunked} makes the framing unreliable (R9112-6.3-04, MUST), so the request is malformed by default.
\<close>

abbreviation cl_te_msg :: \<open>octet list\<close> where
  \<open>cl_te_msg \<equiv> render ''POST'' ''/'' ''HTTP/1.1'' [(''Host'', ''a''), (''Content-Length'', ''4''), (''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s)\<close>

abbreviation te_cl_msg :: \<open>octet list\<close> where
  \<open>te_cl_msg \<equiv> render ''POST'' ''/'' ''HTTP/1.1'' [(''Host'', ''a''), (''Transfer-Encoding'', ''xchunked''), (''Content-Length'', ''4'')] ''0123''\<close>

lemma cl_te_examples:
  \<open>body_framing default_config (mk_req ''POST'' ''/'' ''HTTP/1.1'' [(''Host'', ''a''), (''Content-Length'', ''4''), (''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s)) = Chunked_framing\<close>
  \<open>stream_well_formed default_config enabled_default (cl_te_msg @ smuggled)\<close>
  \<open>malformed_request default_config enabled_all cl_te_msg\<close>
proof -
  show \<open>body_framing default_config (mk_req ''POST'' ''/'' ''HTTP/1.1'' [(''Host'', ''a''), (''Content-Length'', ''4''), (''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s)) = Chunked_framing\<close>
    by eval
  show \<open>stream_well_formed default_config enabled_default (cl_te_msg @ smuggled)\<close>
    by (rule complete_request_well_formed, rule complete_request_render, (eval+)[8])
  have e: \<open>(rq_R9112_6_3_02, Semantic pred_R9112_6_3_02) \<in> set requirement_table\<close>
    by (simp add: requirement_table_def)
  have p: \<open>parses_request cl_te_msg (mk_req ''POST'' ''/'' ''HTTP/1.1'' [(''Host'', ''a''), (''Content-Length'', ''4''), (''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s))\<close>
    by (rule render_parses, eval+)
  have n: \<open>normalise (lenient default_config) cl_te_msg = cl_te_msg\<close>
    by eval
  show \<open>malformed_request default_config enabled_all cl_te_msg\<close>
    by (rule malformed_request_I[OF e, where sel = enabled_all]) (simp_all only: fires.simps n enabled_all_def, rule exI[of _ \<open>mk_req ''POST'' ''/'' ''HTTP/1.1'' [(''Host'', ''a''), (''Content-Length'', ''4''), (''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s)\<close>], rule conjI[OF p], eval)
qed

lemma te_cl_examples:
  \<open>body_framing default_config (mk_req ''POST'' ''/'' ''HTTP/1.1'' [(''Host'', ''a''), (''Transfer-Encoding'', ''xchunked''), (''Content-Length'', ''4'')] ''0123'') = Unframed\<close>
  \<open>malformed_default te_cl_msg\<close>
proof -
  show \<open>body_framing default_config (mk_req ''POST'' ''/'' ''HTTP/1.1'' [(''Host'', ''a''), (''Transfer-Encoding'', ''xchunked''), (''Content-Length'', ''4'')] ''0123'') = Unframed\<close>
    by eval
  have e: \<open>(rq_R9112_6_3_04, Semantic pred_R9112_6_3_04) \<in> set requirement_table\<close> \<open>enabled_default rq_R9112_6_3_04\<close>
    by (simp_all add: requirement_table_def enabled_default_def rq_R9112_6_3_04_def mkreq_def requirement_template_def)
  have p: \<open>parses_request te_cl_msg (mk_req ''POST'' ''/'' ''HTTP/1.1'' [(''Host'', ''a''), (''Transfer-Encoding'', ''xchunked''), (''Content-Length'', ''4'')] ''0123'')\<close>
    by (rule render_parses, eval+)
  have n: \<open>normalise (lenient default_config) te_cl_msg = te_cl_msg\<close>
    by eval
  show \<open>malformed_default te_cl_msg\<close>
    by (rule malformed_default_I[OF e]) (simp only: fires.simps n, rule exI[of _ \<open>mk_req ''POST'' ''/'' ''HTTP/1.1'' [(''Host'', ''a''), (''Transfer-Encoding'', ''xchunked''), (''Content-Length'', ''4'')] ''0123''\<close>], rule conjI[OF p], eval)
qed

subsection \<open>Examples: chunked body cut short\<close>

lemma chunked_no_prefix_complete:
  assumes \<open>\<forall>n \<in> set [0..<Suc (length B)]. chunked_decode_exec n (take n B) = []\<close> \<open>B = pre @ rest\<close>
  shows \<open>\<not> body_complete Chunked_framing pre\<close>
proof -
  have n: \<open>length pre \<in> set [0..<Suc (length B)]\<close> using assms(2) by simp
  have t: \<open>take (length pre) B = pre\<close> using assms(2) by simp
  have e: \<open>chunked_decode_exec (length pre) pre = []\<close> using bspec[OF assms(1) n] unfolding t .
  show ?thesis unfolding body_complete_exec by (simp add: e)
qed

text \<open>
  A chunked body that is cut short: the stream ends in the middle of the first chunk, so it is not well-formed (it is a prefix of a well-formed request).
\<close>

abbreviation cut_chunk_body :: \<open>octet list\<close> where \<open>cut_chunk_body \<equiv> ''5'' @ crlf_s @ ''hel''\<close>

abbreviation cut_chunk_fields :: \<open>(octet list \<times> octet list) list\<close> where
  \<open>cut_chunk_fields \<equiv> [(''Host'', ''a''), (''Transfer-Encoding'', ''chunked'')]\<close>

lemma chunked_cut_short_example:
  \<open>\<not> stream_well_formed default_config enabled_default (render ''POST'' ''/'' ''HTTP/1.1'' cut_chunk_fields cut_chunk_body)\<close>
proof -
  have h: \<open>head_lines (lenient default_config) (render ''POST'' ''/'' ''HTTP/1.1'' cut_chunk_fields cut_chunk_body) \<noteq> None\<close> by eval
  have n: \<open>normalise (lenient default_config) (render ''POST'' ''/'' ''HTTP/1.1'' cut_chunk_fields cut_chunk_body) = render ''POST'' ''/'' ''HTTP/1.1'' cut_chunk_fields cut_chunk_body\<close> by eval
  have m1: \<open>''POST'' \<in> lang method\<close> by (subst lang_iff_rm, eval)
  have m2: \<open>''/'' \<in> lang request_target\<close> by (subst lang_iff_rm, eval)
  have m3: \<open>''HTTP/1.1'' \<in> lang HTTP_version\<close> by (subst lang_iff_rm, eval)
  have m4: \<open>\<forall>(n, x) \<in> set cut_chunk_fields. n \<in> lang field_name \<and> x \<in> lang field_value\<close> by (subst lang_iff_rm, eval)
  have p: \<open>parses_request (normalise (lenient default_config) (render ''POST'' ''/'' ''HTTP/1.1'' cut_chunk_fields cut_chunk_body)) (mk_req ''POST'' ''/'' ''HTTP/1.1'' cut_chunk_fields cut_chunk_body)\<close>
    by (subst n, rule render_parses[OF m1 m2 m3 m4])
  have bf: \<open>body_framing default_config (mk_req ''POST'' ''/'' ''HTTP/1.1'' cut_chunk_fields cut_chunk_body) = Chunked_framing\<close> by eval
  have al: \<open>\<forall>n \<in> set [0..<Suc (length cut_chunk_body)]. chunked_decode_exec n (take n cut_chunk_body) = []\<close> by eval
  have last: \<open>\<And>pre rest. req_body (mk_req ''POST'' ''/'' ''HTTP/1.1'' cut_chunk_fields cut_chunk_body) = pre @ rest \<Longrightarrow>
      \<not> body_complete (body_framing default_config (mk_req ''POST'' ''/'' ''HTTP/1.1'' cut_chunk_fields cut_chunk_body)) pre\<close>
  proof -
    fix pre rest
    assume eq: \<open>req_body (mk_req ''POST'' ''/'' ''HTTP/1.1'' cut_chunk_fields cut_chunk_body) = pre @ rest\<close>
    have eq': \<open>cut_chunk_body = pre @ rest\<close> using eq unfolding mk_req_def by simp
    show \<open>\<not> body_complete (body_framing default_config (mk_req ''POST'' ''/'' ''HTTP/1.1'' cut_chunk_fields cut_chunk_body)) pre\<close>
      unfolding bf by (rule chunked_no_prefix_complete[OF al eq'])
  qed
  show ?thesis by (rule body_no_complete_prefix_not_well_formed[OF no_skip_default h p last])
qed


end
