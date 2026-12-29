theory Expected_Outcome
  imports Profile_Choices
begin

text \<open>
  Front door of HTTP_Profile. Defines what the profile expects of a stream (@{text expected_outcome}). Previous: Profile_Choices. Next: Peer_Reading. The proofs about permitted peers are in Proofs/ (Lexical, Head, Body) and need not be read.
\<close>

section \<open>The expected outcome of a request stream under the profile\<close>

text \<open>
  This theory turns the profile of theory @{text Profile_Choices} into a function from a stream of octets to an outcome.

  \<^enum> @{text outcome} says what a server of the profile does with the beginning of a stream: it rejects it (@{text Outcome_malformed}), it needs more octets
    (@{text Outcome_incomplete}), or it has read exactly one request (@{text Outcome_complete}). The three outcomes are the ones a streaming decoder distinguishes.
  \<^enum> @{text \<open>Outcome_complete n req\<close>}: @{text n} is the number of raw octets consumed by the first request, \<^emph>\<open>including\<close> any leading empty lines that were skipped,
    so the rest of the stream starts at offset @{text n}. @{text req} is the request after the lenient repairs of the profile (obs-fold replaced, request-line whitespace
    collapsed, \<dots>), that is the unique parse of the normalised message.
  \<^enum> The profile has two parts: the spec classes @{const complete_request} for @{const es_profile_config} and @{const es_profile_selection}, and profile-level conjuncts
    (@{text es_profile_request_ok}, @{text es_profile_head_ok}) that the spec cannot express as rows: the HTTP version is exactly 1.0 or 1.1 (AF-06), a Transfer-Encoding with
    @{text chunked} twice is rejected (as Netty does), and a Content-Length of 2^63 or more is rejected (Netty parses with @{verbatim \<open>Long.parseLong\<close>}); further, CONNECT has no content (AF-26), chunk sizes are at most 2^31-1 (AF-29), and the raw request line has no trailing
    SP/HT (AF-27) and no control octet before the method (AF-28).
  \<^enum> Main results: the three outcomes are exhaustive and exclusive and agree with the profile classes (@{text expected_outcome_cases}); the profile classes are related
    to the spec classes (@{text profile_well_formed_spec}, @{text profile_incomplete_spec}, @{text profile_malformed_of_spec_malformed},
    @{text profile_malformed_of_spec_well_formed}); a complete result is characterised by the unique parse (@{text expected_outcome_complete_iff}); and it is stable under appending
    octets (@{text expected_outcome_complete_extension}).

  The leniency @{text skip_leading_CRLF} is on in the profile, and the spec lemmas about appending octets (theory @{text Framing}) assume it is off. The first part of this theory
  re-proves them without that assumption. The only fact needed is that if the head is terminated then the stripped leading empty lines are a stable prefix of the stream.
\<close>

subsection \<open>Appending octets with leading empty lines skipped\<close>

lemma strip_leading_append:
  assumes \<open>strip_leading lf w \<noteq> []\<close> \<open>strip_leading lf w \<noteq> [cr_octet]\<close>
  shows \<open>strip_leading lf (w @ e) = strip_leading lf w @ e\<close>
  using assms
proof (induction w rule: length_induct)
  case (1 w)
  show ?case
  proof (cases w)
    case Nil
    with 1 show ?thesis by simp
  next
    case (Cons c r)
    show ?thesis
    proof (cases \<open>lf \<and> c = lf_octet\<close>)
      case True
      have e1: \<open>strip_leading lf w = strip_leading lf r\<close> by (simp only: Cons strip_leading.simps(2) if_P[OF True])
      have e2: \<open>strip_leading lf (w @ e) = strip_leading lf (r @ e)\<close> by (simp only: Cons append_Cons strip_leading.simps(2) if_P[OF True])
      have l: \<open>length r < length w\<close> using Cons by simp
      show ?thesis unfolding e1 e2 by (rule 1(1)[rule_format, OF l]) (use 1(2,3) e1 in simp_all)
    next
      case nolf: False
      show ?thesis
      proof (cases \<open>c = cr_octet\<close>)
        case False
        have e1: \<open>strip_leading lf w = w\<close> by (simp only: Cons strip_leading.simps(2) if_not_P[OF nolf] if_not_P[OF False])
        have e2: \<open>strip_leading lf (w @ e) = w @ e\<close> by (simp only: Cons append_Cons strip_leading.simps(2) if_not_P[OF nolf] if_not_P[OF False])
        show ?thesis unfolding e1 e2 by (rule refl)
      next
        case crc: True
        note Cw = Cons
        show ?thesis
        proof (cases r)
          case Nil
          with crc Cons 1(3) show ?thesis by simp
        next
          case (Cons d r')
          note Cr = Cons
          show ?thesis
          proof (cases \<open>d = lf_octet\<close>)
            case True
            have e1: \<open>strip_leading lf w = strip_leading lf r'\<close> by (simp only: Cw Cr strip_leading.simps(2) if_not_P[OF nolf] if_P[OF crc] list.case if_P[OF True])
            have e2: \<open>strip_leading lf (w @ e) = strip_leading lf (r' @ e)\<close> by (simp only: Cw Cr append_Cons strip_leading.simps(2) if_not_P[OF nolf] if_P[OF crc] list.case if_P[OF True])
            have l: \<open>length r' < length w\<close> using Cw Cr by simp
            show ?thesis unfolding e1 e2 by (rule 1(1)[rule_format, OF l]) (use 1(2,3) e1 in simp_all)
          next
            case False
            have e1: \<open>strip_leading lf w = w\<close> by (simp only: Cw Cr strip_leading.simps(2) if_not_P[OF nolf] if_P[OF crc] list.case if_not_P[OF False])
            have e2: \<open>strip_leading lf (w @ e) = w @ e\<close> by (simp only: Cw Cr append_Cons strip_leading.simps(2) if_not_P[OF nolf] if_P[OF crc] list.case if_not_P[OF False])
            show ?thesis unfolding e1 e2 by (rule refl)
          qed
        qed
      qed
    qed
  qed
qed

lemma split_head_n_some_not_short:
  assumes \<open>split_head_n n lf s = Some x\<close>
  shows \<open>s \<noteq> []\<close> \<open>s \<noteq> [cr_octet]\<close>
proof -
  obtain m where m: \<open>n = Suc m\<close> using assms by (cases n) simp_all
  show \<open>s \<noteq> []\<close>
  proof
    assume \<open>s = []\<close>
    with assms m show False by simp
  qed
  show \<open>s \<noteq> [cr_octet]\<close>
  proof
    assume \<open>s = [cr_octet]\<close>
    with assms m show False by simp
  qed
qed

lemma head_lines_append_gen:
  assumes \<open>head_lines cfg w = Some (ls, a)\<close>
  shows \<open>head_lines cfg (w @ e) = Some (ls, a @ e)\<close>
proof (cases \<open>skip_leading_CRLF cfg\<close>)
  case False
  from head_lines_append[OF False assms] show ?thesis .
next
  case True
  define s where \<open>s = strip_leading (bare_LF_terminator cfg) w\<close>
  have h: \<open>head_lines cfg v = split_head_n (length (strip_leading (bare_LF_terminator cfg) v) + 1) (bare_LF_terminator cfg) (strip_leading (bare_LF_terminator cfg) v)\<close> for v
    using True unfolding head_lines_def Let_def by simp
  from assms have a1: \<open>split_head_n (length s + 1) (bare_LF_terminator cfg) s = Some (ls, a)\<close>
    unfolding h s_def by simp
  have s1: \<open>strip_leading (bare_LF_terminator cfg) w \<noteq> []\<close> \<open>strip_leading (bare_LF_terminator cfg) w \<noteq> [cr_octet]\<close>
    using split_head_n_some_not_short[OF a1] unfolding s_def by simp_all
  have st: \<open>strip_leading (bare_LF_terminator cfg) (w @ e) = s @ e\<close>
    unfolding s_def by (rule strip_leading_append[OF s1])
  from split_head_n_append[OF a1, of e] have a2: \<open>split_head_n (length s + 1) (bare_LF_terminator cfg) (s @ e) = Some (ls, a @ e)\<close> .
  from split_head_n_mono[OF a2, of \<open>length (s @ e) + 1\<close>]
  show ?thesis
    unfolding h st by simp
qed

lemma normalise_append_gen:
  assumes \<open>head_lines cfg w = Some (ls, a)\<close>
  shows \<open>normalise cfg (w @ e) = normalise cfg w @ e\<close>
  using head_lines_append_gen[OF assms] assms by (simp add: normalise_def)

subsection \<open>A complete request is never followed by octets that also complete it\<close>

lemma body_complete_prefix_free:
  assumes \<open>body_complete fr b\<close> \<open>body_complete fr (b @ e)\<close>
  shows \<open>e = []\<close>
proof (cases fr)
  case No_body
  with assms show ?thesis by (simp add: body_complete_def)
next
  case (Content_length n)
  with assms show ?thesis by (simp add: body_complete_def)
next
  case Chunked_framing
  from assms Chunked_framing obtain c t where c1: \<open>chunked_body_decodes b c t\<close> by (auto simp: body_complete_def)
  from assms Chunked_framing obtain c' t' where c2: \<open>chunked_body_decodes (b @ e) c' t'\<close> by (auto simp: body_complete_def)
  from chunked_body_decodes_prefix_free[OF c1 c2] show ?thesis by simp
next
  case Unframed
  with assms show ?thesis by (simp add: body_complete_def)
qed

lemma complete_request_prefix_free:
  assumes \<open>complete_request cfg sel m\<close> \<open>complete_request cfg sel (m @ e)\<close>
  shows \<open>e = []\<close>
proof (rule complete_request_obtain[OF assms(1)])
  fix ls a req
  assume h1: \<open>head_lines (lenient cfg) m = Some (ls, a)\<close> and p1: \<open>parses_request (normalise (lenient cfg) m) req\<close>
    and b1: \<open>body_complete (body_framing cfg req) (req_body req)\<close>
  show \<open>e = []\<close>
  proof (rule complete_request_obtain[OF assms(2)])
    fix ls' a' req'
    assume p2: \<open>parses_request (normalise (lenient cfg) (m @ e)) req'\<close>
      and b2: \<open>body_complete (body_framing cfg req') (req_body req')\<close>
    have p2': \<open>parses_request (normalise (lenient cfg) m @ e) req'\<close>
      using p2 normalise_append_gen[OF h1, of e] by simp
    have eq: \<open>req' = req\<lparr>req_body := req_body req @ e\<rparr>\<close> by (rule parses_request_extend_unique[OF p1 p2'])
    have \<open>body_complete (body_framing cfg req) (req_body req @ e)\<close>
      using b2 unfolding eq body_framing_body_update by simp
    from body_complete_prefix_free[OF b1 this] show \<open>e = []\<close> .
  qed
qed

lemma complete_request_prefix_unique:
  assumes \<open>complete_request cfg sel a\<close> \<open>complete_request cfg sel b\<close> \<open>length a \<le> length b\<close> \<open>a = take (length a) b\<close>
  shows \<open>a = b\<close>
proof -
  have \<open>b = a @ drop (length a) b\<close> using assms(4) by (metis append_take_drop_id)
  from complete_request_prefix_free[OF assms(1)] assms(2) this
  have \<open>drop (length a) b = []\<close> by metis
  with \<open>b = a @ drop (length a) b\<close> show ?thesis by simp
qed

subsection \<open>The profile-level conjuncts\<close>

text \<open>
  Four conditions on the parsed request that the rows of the requirement table do not express. Each is a place where Netty is stricter than the spec classes, and since the profile
  is the set of streams Netty accepts (restricted to what the RFC permits) the profile adopts it:

  \<^item> \<^bold>\<open>Version.\<close> Exactly @{verbatim \<open>HTTP/1.0\<close>} or @{verbatim \<open>HTTP/1.1\<close>} (decision of the owner, AF-06). The spec grammar admits any @{verbatim \<open>HTTP/d.d\<close>}.
    Netty accepts any @{verbatim \<open>HTTP/d.d\<close>} and also a lower-case @{verbatim \<open>http\<close>}; ES then fails in @{verbatim \<open>Netty4HttpRequest.protocolVersion\<close>}
    for versions other than 1.0 and 1.1, so those requests are never dispatched. A lower-case name is not in the spec grammar, so it is already excluded by the Grammar row.
  \<^item> \<^bold>\<open>At most one chunked coding.\<close> Netty (@{verbatim \<open>isLastTransferEncodingChunked\<close>}, HttpObjectDecoder.java L897-931) throws when @{verbatim \<open>chunked\<close>} occurs
    twice in the Transfer-Encoding list. R9112-6.1-02 forbids a sender to apply chunked twice and states no recipient behaviour, so rejecting is permitted (and it removes an ambiguity about the body).
  \<^item> \<^bold>\<open>Content-Length below 2^63.\<close> Netty reads the value with @{verbatim \<open>Long.parseLong\<close>} (HttpUtil.java L656-698), which fails for larger values. The spec accepts any number of digits.
    No row covers this: RFC 9112 section 6.3 only asks that an unreliable length leads to an error, and a length that does not fit a 64-bit integer cannot be a body that was ever sent; the profile rejects it (see the open questions in PROFILE.md).
  \<^item> \<^bold>\<open>No content on CONNECT (AF-26, anti-smuggling).\<close> RFC 9110 section 9.3.6: ``A CONNECT request message does not have content. The interpretation of data sent after the header
    section of the CONNECT request message is specific to the version of HTTP in use.'' A peer may therefore treat the octets after the head of a CONNECT request as tunnel data and not as a body
    (the tunnel starts after the head), whatever Content-Length or Transfer-Encoding says. The profile accepts a CONNECT request only if it declares no content: no Transfer-Encoding field and no
    Content-Length above zero (@{const declares_content}). Without this conjunct a peer that frames CONNECT as bodiless would disagree with Elasticsearch about the boundary.
  \<^item> \<^bold>\<open>Chunk sizes below 2^31 (AF-29).\<close> Netty reads a chunk size into a long and fails as soon as it exceeds Integer.MAX_VALUE
    (@{verbatim \<open>getChunkSize\<close>}, HttpObjectDecoder.java L1073-1107: a NumberFormatException ``Chunk size overflow''). The spec accepts any number of hex digits. The profile
    rejects a chunked body with a chunk size above 2^31-1 (@{text chunk_sizes_bounded}); like the Content-Length bound, no row covers it, and a size that cannot be a chunk that was sent is rejected.
    The decomposition of a chunked body into chunks is unique (theory @{text Chunked_Prefix_Freeness}), so the bound does not depend on how the body is cut.

  Two further conditions look at the \<^emph>\<open>raw\<close> request line, before the lenient repairs, and so are a separate conjunct of @{text profile_complete} (@{text es_profile_head_ok}):

  \<^item> \<^bold>\<open>No control or whitespace octet ends the request line (AF-27).\<close> Netty (@{verbatim \<open>splitInitialLine\<close>}, HttpObjectDecoder.java L1121-1129) throws an IllegalArgumentException
    when the last octet of the request line satisfies isControlOrWhitespaceAsciiChar. That table (L1427-1446) is Character.isISOControl(b) || Character.isWhitespace(b) for the Java
    (signed) byte b, the loop stopping before 127: exactly the octets 0x00 to 0x20 (no octet above 0x7F, not DEL). The profile's lenient request-line whitespace (R9112-3-01, a MAY) would accept
    a request line with trailing SP or HTAB; Netty does not.
  \<^item> \<^bold>\<open>No control octet starts the request line (AF-28).\<close> After the leading CR and LF octets (AF-25) Netty looks at the first other octet b and fails if Character.isISOControl(b)
    (HttpObjectDecoder.java L1400-1416; b is the unsigned value getByte(i) & 0xFF, so the octets are 0x00-0x1F and 0x7F-0x9F). The profile's lenient request-line whitespace would skip a
    leading HTAB, VT or FF; Netty rejects them. A leading SP is not an ISO control and stays accepted.
\<close>

inductive chunk_sizes_bounded :: \<open>octet list \<Rightarrow> bool\<close> where
  bounded_last:
    \<open>\<lbrakk> digits \<in> lang chunk_size; hex_value digits = 0; ext \<in> lang chunk_ext; trailer \<in> lang trailer_section \<rbrakk> \<Longrightarrow>
     chunk_sizes_bounded (digits @ ext @ crlf_octets @ trailer @ crlf_octets)\<close>
| bounded_chunk:
    \<open>\<lbrakk> digits \<in> lang chunk_size; ext \<in> lang chunk_ext; data \<in> lang chunk_data; length data = hex_value digits;
       hex_value digits \<le> 2 ^ 31 - 1; chunk_sizes_bounded rest \<rbrakk> \<Longrightarrow>
     chunk_sizes_bounded (digits @ ext @ crlf_octets @ data @ crlf_octets @ rest)\<close>
text \<open>The predicate is not executable; the chunked examples are proved by the introduction rules.\<close>

declare [[code abort: chunk_sizes_bounded]]


definition es_profile_request_ok :: \<open>http_request \<Rightarrow> bool\<close> where
  \<open>es_profile_request_ok req \<longleftrightarrow>
    (req_version req = ''HTTP/1.0'' \<or> req_version req = ''HTTP/1.1'') \<and>
    length (filter (\<lambda>m. ci_equal (coding_name m) ''chunked'') (te_codings req)) \<le> 1 \<and>
    (case body_framing es_profile_config req of Content_length n \<Rightarrow> n < 2 ^ 63 | Chunked_framing \<Rightarrow> chunk_sizes_bounded (req_body req) | _ \<Rightarrow> True) \<and>
    \<not> (req_method req = ''CONNECT'' \<and> declares_content es_profile_config req)\<close>

definition netty_control_or_whitespace :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>netty_control_or_whitespace c \<longleftrightarrow> octet_code c \<le> 32\<close>

definition netty_iso_control :: \<open>octet \<Rightarrow> bool\<close> where
  \<open>netty_iso_control c \<longleftrightarrow> octet_code c \<le> 31 \<or> (127 \<le> octet_code c \<and> octet_code c \<le> 159)\<close>

text \<open>
  @{text \<open>es_profile_head_ok msg\<close>}: the raw request line of @{text msg} (the first line after the skipped leading empty lines, as @{const head_lines} cuts it) neither starts with an ISO control
  octet (AF-28) nor ends with a control or whitespace octet (AF-27). A message without a request line is not restricted here (the grammar rejects it).
\<close>

definition es_profile_head_ok :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>es_profile_head_ok msg \<longleftrightarrow>
    (case head_lines (lenient es_profile_config) msg of
       Some (sl # _, _) \<Rightarrow> sl = [] \<or> (\<not> netty_iso_control (hd sl) \<and> \<not> netty_control_or_whitespace (last sl))
     | _ \<Rightarrow> True)\<close>

subsection \<open>The outcome and the profile classes\<close>

datatype outcome =
  Outcome_malformed
| Outcome_incomplete
| Outcome_complete nat http_request

definition profile_complete :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>profile_complete msg \<longleftrightarrow>
    complete_request es_profile_config es_profile_selection msg \<and> es_profile_head_ok msg \<and>
    (\<exists>req. parses_request (normalise (lenient es_profile_config) msg) req \<and> es_profile_request_ok req)\<close>

definition profile_well_formed :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>profile_well_formed raw \<longleftrightarrow> (\<exists>msg rest. raw = msg @ rest \<and> profile_complete msg)\<close>

definition profile_incomplete :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>profile_incomplete raw \<longleftrightarrow> \<not> profile_well_formed raw \<and> (\<exists>ext. ext \<noteq> [] \<and> profile_complete (raw @ ext))\<close>

definition profile_malformed :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>profile_malformed raw \<longleftrightarrow> \<not> profile_well_formed raw \<and> \<not> profile_incomplete raw\<close>

text \<open>
  @{text profile_cut}: the number of raw octets of the first request (the unique prefix that is a profile-complete request, see @{text profile_cut_unique}).
  @{text profile_request}: the unique parse of the normalised message (@{text parses_request_unique}).
\<close>

definition profile_cut :: \<open>octet list \<Rightarrow> nat\<close> where
  \<open>profile_cut raw = (THE n. n \<le> length raw \<and> profile_complete (take n raw))\<close>

definition profile_request :: \<open>octet list \<Rightarrow> http_request\<close> where
  \<open>profile_request msg = (THE req. parses_request (normalise (lenient es_profile_config) msg) req)\<close>

definition expected_outcome :: \<open>octet list \<Rightarrow> outcome\<close> where
  \<open>expected_outcome raw =
    (if profile_well_formed raw then Outcome_complete (profile_cut raw) (profile_request (take (profile_cut raw) raw))
     else if profile_incomplete raw then Outcome_incomplete
     else Outcome_malformed)\<close>

lemma profile_complete_complete: \<open>profile_complete msg \<Longrightarrow> complete_request es_profile_config es_profile_selection msg\<close>
  unfolding profile_complete_def by (rule conjunct1)

lemma profile_complete_prefix_unique:
  assumes \<open>profile_complete a\<close> \<open>profile_complete b\<close> \<open>length a \<le> length b\<close> \<open>a = take (length a) b\<close>
  shows \<open>a = b\<close>
  by (rule complete_request_prefix_unique[OF profile_complete_complete[OF assms(1)] profile_complete_complete[OF assms(2)] assms(3,4)])

lemma profile_cut_unique:
  assumes \<open>n \<le> length raw\<close> \<open>profile_complete (take n raw)\<close> \<open>m \<le> length raw\<close> \<open>profile_complete (take m raw)\<close>
  shows \<open>n = m\<close>
proof -
  have key: \<open>n' \<le> m' \<Longrightarrow> m' \<le> length raw \<Longrightarrow> profile_complete (take n' raw) \<Longrightarrow> profile_complete (take m' raw) \<Longrightarrow> n' = m'\<close> for n' m'
  proof -
    assume le: \<open>n' \<le> m'\<close> and ml: \<open>m' \<le> length raw\<close> and c1: \<open>profile_complete (take n' raw)\<close> and c2: \<open>profile_complete (take m' raw)\<close>
    have l1: \<open>length (take n' raw) = n'\<close> using le ml by simp
    have l2: \<open>length (take m' raw) = m'\<close> using ml by simp
    have t: \<open>take n' raw = take (length (take n' raw)) (take m' raw)\<close> unfolding l1 by (simp only: take_take min_absorb1[OF le])
    have \<open>take n' raw = take m' raw\<close> by (rule profile_complete_prefix_unique[OF c1 c2 _ t]) (unfold l1 l2, rule le)
    then show \<open>n' = m'\<close> using l1 l2 by metis
  qed
  show ?thesis
  proof (cases \<open>n \<le> m\<close>)
    case True
    from key[OF True assms(3,2,4)] show ?thesis .
  next
    case False
    then have \<open>m \<le> n\<close> by simp
    from key[OF this assms(1,4,2)] show ?thesis by simp
  qed
qed

lemma profile_cut_eq:
  assumes \<open>n \<le> length raw\<close> \<open>profile_complete (take n raw)\<close>
  shows \<open>profile_cut raw = n\<close>
  unfolding profile_cut_def
proof (rule the_equality)
  show \<open>n \<le> length raw \<and> profile_complete (take n raw)\<close> using assms by simp
next
  fix m
  assume \<open>m \<le> length raw \<and> profile_complete (take m raw)\<close>
  then show \<open>m = n\<close> using profile_cut_unique[OF _ _ assms(1,2)] by blast
qed

lemma profile_well_formed_iff: \<open>profile_well_formed raw \<longleftrightarrow> (\<exists>n. n \<le> length raw \<and> profile_complete (take n raw))\<close>
proof
  assume \<open>profile_well_formed raw\<close>
  then obtain msg rest where r: \<open>raw = msg @ rest\<close> and c: \<open>profile_complete msg\<close> unfolding profile_well_formed_def by blast
  have \<open>length msg \<le> length raw\<close> using r by simp
  moreover have \<open>take (length msg) raw = msg\<close> using r by simp
  ultimately show \<open>\<exists>n. n \<le> length raw \<and> profile_complete (take n raw)\<close> using c by metis
next
  assume \<open>\<exists>n. n \<le> length raw \<and> profile_complete (take n raw)\<close>
  then obtain n where \<open>profile_complete (take n raw)\<close> by blast
  moreover have \<open>raw = take n raw @ drop n raw\<close> by simp
  ultimately show \<open>profile_well_formed raw\<close> unfolding profile_well_formed_def by metis
qed

lemma profile_request_eq:
  assumes \<open>parses_request (normalise (lenient es_profile_config) msg) req\<close>
  shows \<open>profile_request msg = req\<close>
  unfolding profile_request_def
proof (rule the_equality)
  show \<open>parses_request (normalise (lenient es_profile_config) msg) req\<close> by (rule assms)
next
  fix r
  assume \<open>parses_request (normalise (lenient es_profile_config) msg) r\<close>
  from parses_request_unique[OF this assms] show \<open>r = req\<close> .
qed

lemma expected_outcome_wf:
  \<open>profile_well_formed raw \<Longrightarrow> expected_outcome raw = Outcome_complete (profile_cut raw) (profile_request (take (profile_cut raw) raw))\<close>
  unfolding expected_outcome_def by simp

lemma expected_outcome_complete_iff:
  \<open>expected_outcome raw = Outcome_complete n req \<longleftrightarrow>
    n \<le> length raw \<and> profile_complete (take n raw) \<and> parses_request (normalise (lenient es_profile_config) (take n raw)) req\<close>
proof
  assume e: \<open>expected_outcome raw = Outcome_complete n req\<close>
  have wf: \<open>profile_well_formed raw\<close>
  proof (rule ccontr)
    assume nwf: \<open>\<not> profile_well_formed raw\<close>
    have \<open>expected_outcome raw \<noteq> Outcome_complete n req\<close>
      unfolding expected_outcome_def by (simp only: if_not_P[OF nwf]) (cases \<open>profile_incomplete raw\<close>; simp)
    with e show False by contradiction
  qed
  from wf obtain n0 where n0: \<open>n0 \<le> length raw\<close> \<open>profile_complete (take n0 raw)\<close> unfolding profile_well_formed_iff by blast
  have cut: \<open>profile_cut raw = n0\<close> by (rule profile_cut_eq[OF n0])
  note e2 = expected_outcome_wf[OF wf, unfolded cut]
  have inj: \<open>Outcome_complete n0 (profile_request (take n0 raw)) = Outcome_complete n req\<close> by (rule trans[OF sym[OF e2] e])
  have en: \<open>n0 = n\<close> by (rule conjunct1[OF iffD1[OF outcome.inject inj]])
  have er: \<open>profile_request (take n0 raw) = req\<close> by (rule conjunct2[OF iffD1[OF outcome.inject inj]])
  from profile_complete_complete[OF n0(2)] obtain r where r: \<open>parses_request (normalise (lenient es_profile_config) (take n0 raw)) r\<close>
    unfolding complete_request_def by blast
  have rr: \<open>profile_request (take n0 raw) = r\<close> by (rule profile_request_eq[OF r])
  have rq: \<open>req = r\<close> by (rule trans[OF sym[OF er] rr])
  show \<open>n \<le> length raw \<and> profile_complete (take n raw) \<and> parses_request (normalise (lenient es_profile_config) (take n raw)) req\<close>
    unfolding rq by (rule subst[OF en, of \<open>\<lambda>k. k \<le> length raw \<and> profile_complete (take k raw) \<and> parses_request (normalise (lenient es_profile_config) (take k raw)) r\<close>])
      (rule conjI[OF n0(1) conjI[OF n0(2) r]])
next
  assume h: \<open>n \<le> length raw \<and> profile_complete (take n raw) \<and> parses_request (normalise (lenient es_profile_config) (take n raw)) req\<close>
  then have wf: \<open>profile_well_formed raw\<close> unfolding profile_well_formed_iff by blast
  have cut: \<open>profile_cut raw = n\<close> by (rule profile_cut_eq) (use h in simp_all)
  have prq: \<open>profile_request (take n raw) = req\<close> by (rule profile_request_eq) (use h in simp)
  note e3 = expected_outcome_wf[OF wf, unfolded cut]
  show \<open>expected_outcome raw = Outcome_complete n req\<close> by (rule trans[OF e3 arg_cong[where f = \<open>Outcome_complete n\<close>, OF prq]])
qed

lemma expected_outcome_incomplete_iff: \<open>expected_outcome raw = Outcome_incomplete \<longleftrightarrow> profile_incomplete raw\<close>
  unfolding expected_outcome_def profile_incomplete_def by simp

lemma expected_outcome_malformed_iff: \<open>expected_outcome raw = Outcome_malformed \<longleftrightarrow> profile_malformed raw\<close>
  unfolding expected_outcome_def profile_malformed_def profile_incomplete_def by simp

lemma expected_outcome_well_formed_iff: \<open>profile_well_formed raw \<longleftrightarrow> (\<exists>n req. expected_outcome raw = Outcome_complete n req)\<close>
  unfolding expected_outcome_def by (cases \<open>profile_well_formed raw\<close>) simp_all

theorem expected_outcome_cases:
  \<open>profile_well_formed raw \<or> profile_incomplete raw \<or> profile_malformed raw\<close>
  \<open>\<not> (profile_well_formed raw \<and> profile_incomplete raw)\<close>
  \<open>\<not> (profile_well_formed raw \<and> profile_malformed raw)\<close>
  \<open>\<not> (profile_incomplete raw \<and> profile_malformed raw)\<close>
  \<open>profile_well_formed raw \<longleftrightarrow> (\<exists>n req. expected_outcome raw = Outcome_complete n req)\<close>
  \<open>profile_incomplete raw \<longleftrightarrow> expected_outcome raw = Outcome_incomplete\<close>
  \<open>profile_malformed raw \<longleftrightarrow> expected_outcome raw = Outcome_malformed\<close>
proof -
  show \<open>profile_well_formed raw \<or> profile_incomplete raw \<or> profile_malformed raw\<close> unfolding profile_malformed_def by blast
  show \<open>\<not> (profile_well_formed raw \<and> profile_incomplete raw)\<close> unfolding profile_incomplete_def by blast
  show \<open>\<not> (profile_well_formed raw \<and> profile_malformed raw)\<close> unfolding profile_malformed_def by blast
  show \<open>\<not> (profile_incomplete raw \<and> profile_malformed raw)\<close> unfolding profile_malformed_def by blast
  show \<open>profile_well_formed raw \<longleftrightarrow> (\<exists>n req. expected_outcome raw = Outcome_complete n req)\<close> by (rule expected_outcome_well_formed_iff)
  show \<open>profile_incomplete raw \<longleftrightarrow> expected_outcome raw = Outcome_incomplete\<close> by (rule sym[OF expected_outcome_incomplete_iff])
  show \<open>profile_malformed raw \<longleftrightarrow> expected_outcome raw = Outcome_malformed\<close> by (rule sym[OF expected_outcome_malformed_iff])
qed

subsection \<open>Stability under appending octets\<close>

text \<open>
  If the first request of a stream is complete, then appending octets does not change the outcome; this is what lets a prefix decision of a streaming decoder stand.
  It uses that a complete request is not extendable to another complete request (@{text complete_request_prefix_free}).
  The converse, that a complete request followed by anything is read as exactly that request, is @{text expected_outcome_of_complete}.
\<close>

theorem expected_outcome_complete_extension:
  assumes \<open>expected_outcome raw = Outcome_complete n req\<close>
  shows \<open>expected_outcome (raw @ ext) = Outcome_complete n req\<close>
proof -
  from assms[unfolded expected_outcome_complete_iff]
  have h: \<open>n \<le> length raw\<close> \<open>profile_complete (take n raw)\<close>
    \<open>parses_request (normalise (lenient es_profile_config) (take n raw)) req\<close> by simp_all
  have t: \<open>take n (raw @ ext) = take n raw\<close> using h(1) by simp
  show ?thesis unfolding expected_outcome_complete_iff t using h by simp
qed

theorem expected_outcome_of_complete:
  assumes \<open>profile_complete msg\<close> \<open>parses_request (normalise (lenient es_profile_config) msg) req\<close>
  shows \<open>expected_outcome (msg @ rest) = Outcome_complete (length msg) req\<close>
  unfolding expected_outcome_complete_iff using assms by simp

subsection \<open>Relation to the classes of the spec\<close>

text \<open>
  The profile classes refine the spec classes for @{const es_profile_config} and @{const es_profile_selection}: whatever the profile accepts, the spec accepts, and the profile
  rejects some streams that the spec classes call well-formed (those with another HTTP version, a repeated chunked or an oversized Content-Length).
  A stream that the spec calls well-formed but the profile does not is malformed in the profile, never incomplete (@{text profile_malformed_of_spec_well_formed}):
  no extension turns it into an accepted request, because the spec-complete prefix cannot be extended to another complete request.
\<close>

lemma profile_well_formed_spec: \<open>profile_well_formed raw \<Longrightarrow> stream_well_formed es_profile_config es_profile_selection raw\<close>
  unfolding profile_well_formed_def stream_well_formed_def using profile_complete_complete by blast

lemma profile_incomplete_not_spec_well_formed:
  assumes \<open>profile_incomplete raw\<close>
  shows \<open>\<not> stream_well_formed es_profile_config es_profile_selection raw\<close>
proof
  assume \<open>stream_well_formed es_profile_config es_profile_selection raw\<close>
  then obtain msg rest where r: \<open>raw = msg @ rest\<close> and c: \<open>complete_request es_profile_config es_profile_selection msg\<close>
    unfolding stream_well_formed_def by blast
  from assms obtain ext where e: \<open>ext \<noteq> []\<close> and pe: \<open>profile_complete (raw @ ext)\<close> unfolding profile_incomplete_def by blast
  have \<open>complete_request es_profile_config es_profile_selection (msg @ (rest @ ext))\<close>
    using profile_complete_complete[OF pe] r by simp
  from complete_request_prefix_free[OF c this] e show False by simp
qed

lemma profile_incomplete_spec: \<open>profile_incomplete raw \<Longrightarrow> stream_incomplete es_profile_config es_profile_selection raw\<close>
  unfolding stream_incomplete_def
  using profile_incomplete_not_spec_well_formed profile_complete_complete unfolding profile_incomplete_def by blast

lemma profile_malformed_of_spec_malformed:
  \<open>stream_malformed es_profile_config es_profile_selection raw \<Longrightarrow> profile_malformed raw\<close>
  unfolding profile_malformed_def stream_malformed_def
  using profile_well_formed_spec profile_incomplete_spec by blast

lemma profile_malformed_of_spec_well_formed:
  assumes \<open>stream_well_formed es_profile_config es_profile_selection raw\<close> \<open>\<not> profile_well_formed raw\<close>
  shows \<open>profile_malformed raw\<close>
  using assms profile_incomplete_not_spec_well_formed unfolding profile_malformed_def by blast

subsection \<open>A bad version is conclusive\<close>

text \<open>
  The HTTP version is part of the head, so once the head of a stream is terminated and the version is not accepted, no prefix and no extension of the stream is a request of the profile:
  the stream is malformed, not incomplete. (The same holds for every head-only reason for rejection; the version is the one that is not a row of the requirement table.)
\<close>

lemma version_conclusive:
  assumes \<open>head_lines (lenient es_profile_config) raw = Some (ls, a)\<close> \<open>parses_request (normalise (lenient es_profile_config) raw) req\<close>
    \<open>complete_request es_profile_config es_profile_selection msg\<close> \<open>(\<exists>rest. raw = msg @ rest) \<or> (\<exists>ext. msg = raw @ ext)\<close>
  obtains req' where \<open>parses_request (normalise (lenient es_profile_config) msg) req'\<close> \<open>req_version req' = req_version req\<close>
proof (rule complete_request_obtain[OF assms(3)])
  fix ls' a' req0
  assume h': \<open>head_lines (lenient es_profile_config) msg = Some (ls', a')\<close> and p0: \<open>parses_request (normalise (lenient es_profile_config) msg) req0\<close>
  from assms(4) show thesis
  proof
    assume \<open>\<exists>rest. raw = msg @ rest\<close>
    then obtain rest where r: \<open>raw = msg @ rest\<close> by blast
    have pr: \<open>parses_request (normalise (lenient es_profile_config) msg @ rest) req\<close>
      using assms(2) r normalise_append_gen[OF h', of rest] by simp
    have eq: \<open>req = req0\<lparr>req_body := req_body req0 @ rest\<rparr>\<close> by (rule parses_request_unique[OF pr parses_request_append[OF p0]])
    show thesis by (rule that[OF p0]) (simp add: eq)
  next
    assume \<open>\<exists>ext. msg = raw @ ext\<close>
    then obtain ext where r: \<open>msg = raw @ ext\<close> by blast
    have p0': \<open>parses_request (normalise (lenient es_profile_config) raw @ ext) req0\<close>
      using p0 r normalise_append_gen[OF assms(1), of ext] by simp
    have eq: \<open>req0 = req\<lparr>req_body := req_body req @ ext\<rparr>\<close> by (rule parses_request_extend_unique[OF assms(2) p0'])
    show thesis by (rule that[OF p0]) (simp add: eq)
  qed
qed

lemma not_profile_complete_related_bad_version:
  assumes \<open>head_lines (lenient es_profile_config) raw = Some (ls, a)\<close> \<open>parses_request (normalise (lenient es_profile_config) raw) req\<close>
    \<open>req_version req \<noteq> ''HTTP/1.0''\<close> \<open>req_version req \<noteq> ''HTTP/1.1''\<close> \<open>(\<exists>rest. raw = msg @ rest) \<or> (\<exists>ext. msg = raw @ ext)\<close>
  shows \<open>\<not> profile_complete msg\<close>
proof
  assume pc: \<open>profile_complete msg\<close>
  from version_conclusive[OF assms(1,2) profile_complete_complete[OF pc] assms(5)]
  obtain req' where
    p': \<open>parses_request (normalise (lenient es_profile_config) msg) req'\<close> and v: \<open>req_version req' = req_version req\<close> .
  from pc obtain r where \<open>parses_request (normalise (lenient es_profile_config) msg) r\<close> \<open>es_profile_request_ok r\<close>
    unfolding profile_complete_def by blast
  with parses_request_unique[OF p'] have \<open>es_profile_request_ok req'\<close> by blast
  then show False using v assms(3,4) unfolding es_profile_request_ok_def by simp
qed

theorem profile_malformed_of_bad_version:
  assumes \<open>head_lines (lenient es_profile_config) raw = Some (ls, a)\<close> \<open>parses_request (normalise (lenient es_profile_config) raw) req\<close>
    \<open>req_version req \<noteq> ''HTTP/1.0''\<close> \<open>req_version req \<noteq> ''HTTP/1.1''\<close>
  shows \<open>profile_malformed raw\<close>
proof -
  have n1: \<open>\<not> profile_well_formed raw\<close>
    unfolding profile_well_formed_def using not_profile_complete_related_bad_version[OF assms] by blast
  have n2: \<open>\<not> profile_incomplete raw\<close>
    unfolding profile_incomplete_def using not_profile_complete_related_bad_version[OF assms] by blast
  show ?thesis unfolding profile_malformed_def using n1 n2 by blast
qed

subsection \<open>Examples\<close>

text \<open>
  Short streams, one or two per feature of the profile (the features are listed in @{text PROFILE.md}). Accepted streams are shown with @{const expected_outcome} (the number of consumed
  octets includes skipped leading empty lines); rejected streams are shown to be no profile-complete request.
\<close>

lemma complete_request_via_normal:
  assumes \<open>head_lines (lenient cfg) msg \<noteq> None\<close> \<open>normalise (lenient cfg) msg = render m t v fs b\<close>
    \<open>m \<in> lang method\<close> \<open>t \<in> lang request_target\<close> \<open>v \<in> lang HTTP_version\<close> \<open>\<forall>(n, x) \<in> set fs. n \<in> lang field_name \<and> x \<in> lang field_value\<close>
    \<open>body_complete_ex (body_framing cfg (mk_req m t v fs b)) b\<close>
    \<open>\<forall>e \<in> set requirement_table. sel (fst e) \<longrightarrow> entry_ok cfg msg (mk_req m t v fs b) e\<close>
  shows \<open>complete_request cfg sel msg\<close>
proof -
  from assms(1) obtain pr where hp: \<open>head_lines (lenient cfg) msg = Some pr\<close> by blast
  have rb: \<open>req_body (mk_req m t v fs b) = b\<close> unfolding mk_req_def by simp
  have p: \<open>parses_request (normalise (lenient cfg) msg) (mk_req m t v fs b)\<close>
    by (subst assms(2), rule render_parses[OF assms(3-6)])
  have bc: \<open>body_complete (body_framing cfg (mk_req m t v fs b)) (req_body (mk_req m t v fs b))\<close>
    unfolding rb by (rule iffD2[OF body_complete_eq_ex assms(7)])
  show ?thesis unfolding complete_request_def
    by (rule exI[of _ \<open>fst pr\<close>], rule exI[of _ \<open>snd pr\<close>], rule exI[of _ \<open>mk_req m t v fs b\<close>])
       (use hp p bc assms(8) in simp)
qed

lemma profile_complete_via_normal:
  assumes \<open>head_lines (lenient es_profile_config) msg \<noteq> None\<close> \<open>normalise (lenient es_profile_config) msg = render m t v fs b\<close>
    \<open>m \<in> lang method\<close> \<open>t \<in> lang request_target\<close> \<open>v \<in> lang HTTP_version\<close> \<open>\<forall>(n, x) \<in> set fs. n \<in> lang field_name \<and> x \<in> lang field_value\<close>
    \<open>body_complete_ex (body_framing es_profile_config (mk_req m t v fs b)) b\<close>
    \<open>\<forall>e \<in> set requirement_table. es_profile_selection (fst e) \<longrightarrow> entry_ok es_profile_config msg (mk_req m t v fs b) e\<close>
    \<open>es_profile_request_ok (mk_req m t v fs b)\<close> \<open>es_profile_head_ok msg\<close>
  shows \<open>profile_complete msg\<close>
proof -
  have c: \<open>complete_request es_profile_config es_profile_selection msg\<close> by (rule complete_request_via_normal[OF assms(1-8)])
  have p: \<open>parses_request (normalise (lenient es_profile_config) msg) (mk_req m t v fs b)\<close>
    by (subst assms(2), rule render_parses[OF assms(3-6)])
  show ?thesis unfolding profile_complete_def by (rule conjI[OF c], rule conjI[OF assms(10)], rule exI[of _ \<open>mk_req m t v fs b\<close>], rule conjI[OF p assms(9)])
qed

lemma not_profile_complete_not_ok:
  assumes \<open>parses_request (normalise (lenient es_profile_config) msg) req\<close> \<open>\<not> es_profile_request_ok req\<close>
  shows \<open>\<not> profile_complete msg\<close>
  using assms parses_request_unique unfolding profile_complete_def by blast

lemma not_profile_complete_unframed:
  assumes \<open>parses_request (normalise (lenient es_profile_config) msg) req\<close> \<open>body_framing es_profile_config req = Unframed\<close>
  shows \<open>\<not> profile_complete msg\<close>
proof
  assume \<open>profile_complete msg\<close>
  from profile_complete_complete[OF this] obtain r where \<open>parses_request (normalise (lenient es_profile_config) msg) r\<close>
    \<open>body_complete (body_framing es_profile_config r) (req_body r)\<close> unfolding complete_request_def by blast
  with parses_request_unique[OF assms(1)] assms(2)
  show False by (simp add: body_complete_def)
qed

lemma not_profile_complete_grammar:
  assumes \<open>normalise (lenient es_profile_config) msg \<notin> lang HTTP_message_request\<close>
  shows \<open>\<not> profile_complete msg\<close>
proof
  assume \<open>profile_complete msg\<close>
  from complete_request_obtain[OF profile_complete_complete[OF this]]
  have
    \<open>\<forall>e \<in> set requirement_table. es_profile_selection (fst e) \<longrightarrow> (\<exists>req. entry_ok es_profile_config msg req e)\<close> by blast
  moreover have t: \<open>(rq_R9112_2_2_10, Grammar) \<in> set requirement_table\<close> by (simp add: requirement_table_def)
  moreover have sl: \<open>es_profile_selection rq_R9112_2_2_10\<close> by (rule es_profile_selection_enforces_framing_rows(7))
  ultimately have \<open>\<exists>req. entry_ok es_profile_config msg req (rq_R9112_2_2_10, Grammar)\<close> using bspec by fastforce
  then show False using assms unfolding entry_ok_def by simp
qed

lemma not_profile_complete_semantic:
  assumes \<open>(r, Semantic p) \<in> set requirement_table\<close> \<open>es_profile_selection r\<close> \<open>parses_request (normalise (lenient es_profile_config) msg) req\<close> \<open>p es_profile_config req\<close>
  shows \<open>\<not> profile_complete msg\<close>
proof
  assume \<open>profile_complete msg\<close>
  from complete_request_obtain[OF profile_complete_complete[OF this]]
  obtain r' where
    \<open>parses_request (normalise (lenient es_profile_config) msg) r'\<close> \<open>\<forall>e \<in> set requirement_table. es_profile_selection (fst e) \<longrightarrow> entry_ok es_profile_config msg r' e\<close> by blast
  with parses_request_unique[OF assms(3)] assms(1,2,4)
  show False unfolding entry_ok_def by fastforce
qed

lemma outcome_via_normal:
  assumes \<open>head_lines (lenient es_profile_config) msg \<noteq> None\<close> \<open>normalise (lenient es_profile_config) msg = render m t v fs b\<close>
    \<open>m \<in> lang method\<close> \<open>t \<in> lang request_target\<close> \<open>v \<in> lang HTTP_version\<close> \<open>\<forall>(n, x) \<in> set fs. n \<in> lang field_name \<and> x \<in> lang field_value\<close>
    \<open>body_complete_ex (body_framing es_profile_config (mk_req m t v fs b)) b\<close>
    \<open>\<forall>e \<in> set requirement_table. es_profile_selection (fst e) \<longrightarrow> entry_ok es_profile_config msg (mk_req m t v fs b) e\<close>
    \<open>es_profile_request_ok (mk_req m t v fs b)\<close> \<open>es_profile_head_ok msg\<close>
  shows \<open>expected_outcome (msg @ rest) = Outcome_complete (length msg) (mk_req m t v fs b)\<close>
proof (rule expected_outcome_of_complete[OF profile_complete_via_normal[OF assms]])
  show \<open>parses_request (normalise (lenient es_profile_config) msg) (mk_req m t v fs b)\<close>
    by (subst assms(2), rule render_parses[OF assms(3-6)])
qed

subsubsection \<open>Accepted streams\<close>

text \<open>
  The basic request; an HTTP/1.0 request; a request without Host (known deviation O-2: ES does not enforce Host, a MUST-level rejection of the RFC that the profile accepts); and what follows a request is not read.
  The consumed octets (@{text length}) are exactly the first request.
\<close>

abbreviation example_next_request :: \<open>octet list\<close> where \<open>example_next_request \<equiv> ''GET /next HTTP/1.1'' @ crlf_s @ crlf_s\<close>

lemma example_basic:
  \<open>expected_outcome ((''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ crlf_s) @ example_next_request) =
    Outcome_complete (length (''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ crlf_s)) (mk_req ''GET'' ''/'' ''HTTP/1.1'' [(''Host'', ''a'')] [])\<close>
  by (rule outcome_via_normal[where m = \<open>''GET''\<close> and t = \<open>''/''\<close> and v = \<open>''HTTP/1.1''\<close> and fs = \<open>[(''Host'', ''a'')]\<close> and b = \<open>[]\<close>]) eval+

lemma example_http10:
  \<open>expected_outcome ((''GET / HTTP/1.0'' @ crlf_s @ crlf_s) @ example_next_request) =
    Outcome_complete (length (''GET / HTTP/1.0'' @ crlf_s @ crlf_s)) (mk_req ''GET'' ''/'' ''HTTP/1.0'' [] [])\<close>
  by (rule outcome_via_normal[where m = \<open>''GET''\<close> and t = \<open>''/''\<close> and v = \<open>''HTTP/1.0''\<close> and fs = \<open>[]\<close> and b = \<open>[]\<close>]) eval+

lemma example_no_host:
  \<open>expected_outcome ((''GET /x HTTP/1.1'' @ crlf_s @ crlf_s) @ example_next_request) =
    Outcome_complete (length (''GET /x HTTP/1.1'' @ crlf_s @ crlf_s)) (mk_req ''GET'' ''/x'' ''HTTP/1.1'' [] [])\<close>
  by (rule outcome_via_normal[where m = \<open>''GET''\<close> and t = \<open>''/x''\<close> and v = \<open>''HTTP/1.1''\<close> and fs = \<open>[]\<close> and b = \<open>[]\<close>]) eval+

lemma example_content_length:
  \<open>expected_outcome ((''POST /p HTTP/1.1'' @ crlf_s @ ''Content-Length: 3'' @ crlf_s @ crlf_s @ ''abc'') @ example_next_request) =
    Outcome_complete (length (''POST /p HTTP/1.1'' @ crlf_s @ ''Content-Length: 3'' @ crlf_s @ crlf_s @ ''abc''))
      (mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Content-Length'', ''3'')] ''abc'')\<close>
  apply (rule outcome_via_normal[where m = \<open>''POST''\<close> and t = \<open>''/p''\<close> and v = \<open>''HTTP/1.1''\<close> and fs = \<open>[(''Content-Length'', ''3'')]\<close> and b = \<open>''abc''\<close>])
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal
  proof -
    have bf: \<open>body_framing es_profile_config (mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Content-Length'', ''3'')] ''abc'') = Content_length 3\<close> by eval
    have te: \<open>te_codings (mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Content-Length'', ''3'')] ''abc'') = []\<close> by eval
    show ?thesis unfolding es_profile_request_ok_def by (simp only: bf te) (simp add: mk_req_def)
  qed
  subgoal by eval
  done

lemma example_chunked_profile_ok:
  \<open>es_profile_request_ok (mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s))\<close>
proof -
  have bf: \<open>body_framing es_profile_config (mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s)) = Chunked_framing\<close> by eval
  have m: \<open>''0'' \<in> lang chunk_size \<and> hex_value ''0'' = 0 \<and> ([] :: octet list) \<in> lang chunk_ext \<and> ([] :: octet list) \<in> lang trailer_section\<close> by eval
  have bnd: \<open>chunk_sizes_bounded (''0'' @ crlf_s @ crlf_s)\<close>
    using bounded_last[of \<open>''0''\<close> \<open>[]\<close> \<open>[]\<close>] m by simp
  have rest: \<open>(req_version (mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s)) = ''HTTP/1.0'' \<or> req_version (mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s)) = ''HTTP/1.1'') \<and>
    length (filter (\<lambda>m. ci_equal (coding_name m) ''chunked'') (te_codings (mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s)))) \<le> 1 \<and>
    \<not> (req_method (mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s)) = ''CONNECT'' \<and>
       declares_content es_profile_config (mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s)))\<close> by eval
  have bd: \<open>req_body (mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s)) = ''0'' @ crlf_s @ crlf_s\<close> by (simp add: mk_req_def)
  show ?thesis unfolding es_profile_request_ok_def by (simp only: bf bd) (use bnd rest in simp)
qed

lemma example_chunked:
  \<open>expected_outcome ((''POST /p HTTP/1.1'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''0'' @ crlf_s @ crlf_s) @ example_next_request) =
    Outcome_complete (length (''POST /p HTTP/1.1'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''0'' @ crlf_s @ crlf_s))
      (mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s))\<close>
  apply (rule outcome_via_normal[where m = \<open>''POST''\<close> and t = \<open>''/p''\<close> and v = \<open>''HTTP/1.1''\<close> and fs = \<open>[(''Transfer-Encoding'', ''chunked'')]\<close> and b = \<open>''0'' @ crlf_s @ crlf_s\<close>])
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by eval
  subgoal by (rule example_chunked_profile_ok)
  subgoal by eval
  done

text \<open>
  Leniencies of the profile. Leading empty lines are skipped and counted in the consumed octets (skip_leading_CRLF); runs of spaces in the request line are collapsed
  (lenient_request_line_ws); an obs-fold continuation is replaced by one space (obs_fold_to_SP). In each case the request is the one after the repair.
\<close>

lemma example_leading_empty_lines:
  \<open>expected_outcome ((crlf_s @ crlf_s @ ''GET / HTTP/1.1'' @ crlf_s @ crlf_s) @ example_next_request) =
    Outcome_complete (length (crlf_s @ crlf_s @ ''GET / HTTP/1.1'' @ crlf_s @ crlf_s)) (mk_req ''GET'' ''/'' ''HTTP/1.1'' [] [])\<close>
  by (rule outcome_via_normal[where m = \<open>''GET''\<close> and t = \<open>''/''\<close> and v = \<open>''HTTP/1.1''\<close> and fs = \<open>[]\<close> and b = \<open>[]\<close>]) eval+

lemma example_request_line_whitespace:
  \<open>expected_outcome ((''GET  /x   HTTP/1.1'' @ crlf_s @ crlf_s) @ example_next_request) =
    Outcome_complete (length (''GET  /x   HTTP/1.1'' @ crlf_s @ crlf_s)) (mk_req ''GET'' ''/x'' ''HTTP/1.1'' [] [])\<close>
  by (rule outcome_via_normal[where m = \<open>''GET''\<close> and t = \<open>''/x''\<close> and v = \<open>''HTTP/1.1''\<close> and fs = \<open>[]\<close> and b = \<open>[]\<close>]) eval+

lemma example_obs_fold:
  \<open>expected_outcome ((''GET / HTTP/1.1'' @ crlf_s @ ''X: a'' @ crlf_s @ ''  b'' @ crlf_s @ crlf_s) @ example_next_request) =
    Outcome_complete (length (''GET / HTTP/1.1'' @ crlf_s @ ''X: a'' @ crlf_s @ ''  b'' @ crlf_s @ crlf_s)) (mk_req ''GET'' ''/'' ''HTTP/1.1'' [(''X'', ''a b'')] [])\<close>
  by (rule outcome_via_normal[where m = \<open>''GET''\<close> and t = \<open>''/''\<close> and v = \<open>''HTTP/1.1''\<close> and fs = \<open>[(''X'', ''a b'')]\<close> and b = \<open>[]\<close>]) eval+

text \<open>
  Rejected streams. HTTP/1.2 is grammatical for the spec but outside the profile (profile-level version conjunct); a Transfer-Encoding header in an HTTP/1.0 request has
  no framing (Unframed), so the request is never complete.
\<close>

lemma example_version_1_2_not_complete:
  \<open>\<not> profile_complete (''GET / HTTP/1.2'' @ crlf_s @ crlf_s)\<close>
proof (rule not_profile_complete_not_ok[where req = \<open>mk_req ''GET'' ''/'' ''HTTP/1.2'' [] []\<close>])
  have n: \<open>normalise (lenient es_profile_config) (''GET / HTTP/1.2'' @ crlf_s @ crlf_s) = render ''GET'' ''/'' ''HTTP/1.2'' [] []\<close> by eval
  show \<open>parses_request (normalise (lenient es_profile_config) (''GET / HTTP/1.2'' @ crlf_s @ crlf_s)) (mk_req ''GET'' ''/'' ''HTTP/1.2'' [] [])\<close>
    by (subst n, rule render_parses; eval)
  show \<open>\<not> es_profile_request_ok (mk_req ''GET'' ''/'' ''HTTP/1.2'' [] [])\<close>
    by (simp add: es_profile_request_ok_def mk_req_def)
qed

lemma example_te_in_http10_not_complete:
  \<open>\<not> profile_complete (''POST /p HTTP/1.0'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''0'' @ crlf_s @ crlf_s)\<close>
proof (rule not_profile_complete_unframed[where req = \<open>mk_req ''POST'' ''/p'' ''HTTP/1.0'' [(''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s)\<close>])
  have n: \<open>normalise (lenient es_profile_config) (''POST /p HTTP/1.0'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''0'' @ crlf_s @ crlf_s) =
    render ''POST'' ''/p'' ''HTTP/1.0'' [(''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s)\<close> by eval
  show \<open>parses_request (normalise (lenient es_profile_config) (''POST /p HTTP/1.0'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''0'' @ crlf_s @ crlf_s))
    (mk_req ''POST'' ''/p'' ''HTTP/1.0'' [(''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s))\<close>
    by (subst n, rule render_parses; eval)
  show \<open>body_framing es_profile_config (mk_req ''POST'' ''/p'' ''HTTP/1.0'' [(''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s)) = Unframed\<close> by eval
qed

text \<open>
  Rejections added by AF-27 (request line ends in SP or HT), AF-28 (control octet before the method) and AF-29 (chunk size above 2^31-1), and the accepted neighbours
  (leading SP is not rejected by Netty's skipLineChars; a size of 2^31-1 is within the bound).
\<close>

lemma example_request_line_trailing_sp_rejected:
  \<open>\<not> profile_complete (''GET / HTTP/1.1 '' @ crlf_s @ crlf_s)\<close>
proof -
  have \<open>\<not> es_profile_head_ok (''GET / HTTP/1.1 '' @ crlf_s @ crlf_s)\<close> by eval
  then show ?thesis unfolding profile_complete_def by blast
qed

lemma example_request_line_trailing_ht_rejected:
  \<open>\<not> profile_complete (''GET / HTTP/1.1'' @ [CHR 0x09] @ crlf_s @ crlf_s)\<close>
proof -
  have \<open>\<not> es_profile_head_ok (''GET / HTTP/1.1'' @ [CHR 0x09] @ crlf_s @ crlf_s)\<close> by eval
  then show ?thesis unfolding profile_complete_def by blast
qed

lemma example_leading_ht_rejected:
  \<open>\<not> profile_complete ([CHR 0x09] @ ''GET / HTTP/1.1'' @ crlf_s @ crlf_s)\<close>
proof -
  have \<open>\<not> es_profile_head_ok ([CHR 0x09] @ ''GET / HTTP/1.1'' @ crlf_s @ crlf_s)\<close> by eval
  then show ?thesis unfolding profile_complete_def by blast
qed

lemma example_leading_vt_ff_rejected:
  \<open>\<not> es_profile_head_ok ([CHR 0x0B] @ ''GET / HTTP/1.1'' @ crlf_s @ crlf_s)\<close>
  \<open>\<not> es_profile_head_ok ([CHR 0x0C] @ ''GET / HTTP/1.1'' @ crlf_s @ crlf_s)\<close>
  by eval+

lemma example_leading_sp_head_ok:
  \<open>es_profile_head_ok ('' GET / HTTP/1.1'' @ crlf_s @ crlf_s)\<close>
  by eval

lemma hexdig_val_examples:
  \<open>hexdig_val (CHR ''0'') = 0\<close> \<open>hexdig_val (CHR ''7'') = 7\<close> \<open>hexdig_val (CHR ''8'') = 8\<close> \<open>hexdig_val (CHR ''f'') = 15\<close>
  by (simp_all add: hexdig_val_def octet_code_def)

lemma example_chunk_size_above_int_max_rejected:
  \<open>\<not> chunk_sizes_bounded (''80000000'' @ crlf_octets @ crlf_octets)\<close>
proof
  have size: \<open>hex_value ''80000000'' = 2147483648\<close> by (simp add: hex_value_def hexdig_val_examples)
  have digits: \<open>''80000000'' \<in> lang chunk_size\<close> by eval
  have ext: \<open>([] :: octet list) \<in> lang chunk_ext\<close> by eval
  assume \<open>chunk_sizes_bounded (''80000000'' @ crlf_octets @ crlf_octets)\<close>
  then show False
  proof (cases rule: chunk_sizes_bounded.cases)
    case (bounded_last digits' ext' trailer)
    have \<open>digits' @ ext' @ crlf_octets @ (trailer @ crlf_octets) = ''80000000'' @ [] @ crlf_octets @ crlf_octets\<close>
      using bounded_last(1) by simp
    from chunk_head_unique[OF bounded_last(2) digits bounded_last(4) ext this]
    show False using bounded_last(3) size by simp
  next
    case (bounded_chunk digits' ext' data rest)
    have \<open>digits' @ ext' @ crlf_octets @ (data @ crlf_octets @ rest) = ''80000000'' @ [] @ crlf_octets @ crlf_octets\<close>
      using bounded_chunk(1) by simp
    from chunk_head_unique[OF bounded_chunk(2) digits bounded_chunk(3) ext this]
    show False using bounded_chunk(6) size by simp
  qed
qed

lemma example_chunk_size_int_max_accepted:
  \<open>hex_value ''7fffffff'' \<le> 2147483647\<close>
  by (simp add: hex_value_def hexdig_val_examples)

end
