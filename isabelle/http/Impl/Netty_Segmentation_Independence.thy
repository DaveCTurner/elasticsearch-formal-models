theory Netty_Segmentation_Independence
  imports Netty_Http_Object_Decoder
begin

text \<open>
  \<^bold>\<open>Segmentation independence of the decoder model (plan step C4).\<close>

  \<^bold>\<open>The claim.\<close> Netty reads from the socket in pieces of arbitrary size, and the decoder (@{text netty_channel_read}) is run after
  every piece. The conformance argument treats the input as one whole buffer (@{text netty_decode_whole_buffer}). This theory
  states what makes that legitimate: for every way of cutting the input into segments (@{text netty_decode_segments}), the
  emitted objects are the same as for the whole buffer, up to the granularity of the content objects.

  \<^bold>\<open>What is NOT claimed, and why.\<close> Two things differ with the segmentation, and one of them is a genuine behaviour of Netty.
  \<^enum> \<^emph>\<open>Granularity of content.\<close> Partial content is emitted as soon as it arrives, so byte-by-byte delivery of a 3-byte body gives three
    content objects where the whole buffer gives one (and the final bytes of a fixed-length body travel in the last content). The
    comparison is therefore made after @{text netty_coalesce}, an explicit normal form (Section 1).
  \<^enum> \<^emph>\<open>Limit effects.\<close> The length limits are checked against the bytes that are \<^emph>\<open>readable\<close>, not against the bytes of the line. For a line
    of exactly the limit followed by CR LF, delivery in one piece accepts it, but delivery that ends between CR and LF throws
    @{text Too_long_http_line_exception} (the parser sees @{text "limit + 1"} readable bytes and no LF). Likewise a run of more than
    the limit of leading control characters (CR, LF, space...) is rejected when it arrives in one piece and skipped when it
    arrives byte by byte. Both are shown by executable counterexamples (Section 2). These are findings about Netty (the verdict of
    a request that is near a limit can depend on TCP segmentation) and they are the reason for the precondition
    @{text netty_limits_ok} (Section 3): the whole input is shorter than both limits, so no limit can bind in any segmentation.

  \<^bold>\<open>What is proved and what is not.\<close>
  \<^item> \<^bold>\<open>Proved\<close> (Section 1): @{text netty_coalesce} is a congruence for append, so equality modulo coalescing can be chained over
    segments (@{text netty_coalesce_append_left}, @{text netty_coalesce_append_right}).
  \<^item> \<^bold>\<open>Proved\<close> (Section 4): the \<^emph>\<open>reduction theorem\<close>. If the single step of the model is resumable (@{text netty_read_two_ok}: reading
    @{text "s1 @ s2"} in one go is, modulo coalescing, the same as reading @{text s1} and then @{text s2}, with the same resulting
    state) for the states of an invariant @{text P} that is preserved by reads, then every segmentation of the input, with or
    without the end of the input, agrees modulo coalescing with the whole buffer
    (@{text netty_decode_segments_coalesce}, @{text netty_decode_segments_whole_buffer}). The induction over the segments and
    the handling of @{text netty_channel_input_closed} are fully proved.
  \<^item> \<^bold>\<open>Not proved\<close>: that @{text netty_read_two_ok} holds in the states of @{text netty_limits_ok} for the actual
    @{text netty_decode} (the per-state resumption lemmas). It is argued, per state, in Section 5, and tested in Section 6 by
    executable checks over every two-way split and the byte-by-byte split of representative inputs (requests with a fixed-length
    body, a chunked body with trailers, a multi-line header, failures at each state, both variants). The proof is by strong
    induction on the buffer length with, for each decoder state, a lemma saying that decoding the buffer extended by one byte equals
    decoding the buffer and then the byte; no part of it is hidden in the proved theorems, the dependence is the explicit
    hypothesis of Section 4.

  \<^bold>\<open>Use.\<close> C5 (the equivalence with the formal definition of a well-formed request) is stated for the whole buffer
  (@{text netty_decode_whole_buffer}); the theorems of Section 4 transfer the result to every segmentation once the hypothesis of
  @{text netty_read_two_ok} is discharged, modulo coalescing, and under @{text netty_limits_ok}.
\<close>

section \<open>1. Coalescing of content objects\<close>

text \<open>
  \<^bold>\<open>The normal form.\<close> @{text netty_coalesce} turns a list of emitted objects into a canonical list in three steps, read from the
  right:
  \<^enum> @{text netty_coalesce_expand}: a last content carrying data @{text "Last d trailers result"} is split into the content
    @{text "Content d"} and the data-free @{text "Last [] trailers result"}; empty content objects are dropped;
  \<^enum> adjacent content objects are merged by concatenating their data (@{text netty_coalesce_cons}, applied with @{text foldr}).

  The result has no empty content, no two adjacent contents, and a last content never carries data. Two runs are equivalent when
  they have the same normal form: the same requests, the same body bytes between them, the same trailers and decoder results.
\<close>

definition netty_coalesce_expand :: \<open>netty_http_object \<Rightarrow> netty_http_object list\<close> where
  \<open>netty_coalesce_expand obj =
    (case obj of
       Netty_http_request_object r \<Rightarrow> [obj]
     | Netty_http_content_object d \<Rightarrow> [obj]
     | Netty_last_http_content_object d trailers res \<Rightarrow>
         [Netty_http_content_object d, Netty_last_http_content_object [] trailers res])\<close>

definition netty_coalesce_cons :: \<open>netty_http_object \<Rightarrow> netty_http_object list \<Rightarrow> netty_http_object list\<close> where
  \<open>netty_coalesce_cons obj acc =
    (case obj of
       Netty_http_content_object d \<Rightarrow>
         (if d = [] then acc
          else
            (case acc of
               Netty_http_content_object e # rest \<Rightarrow> Netty_http_content_object (d @ e) # rest
             | _ \<Rightarrow> obj # acc))
     | _ \<Rightarrow> obj # acc)\<close>

definition netty_coalesce :: \<open>netty_http_object list \<Rightarrow> netty_http_object list\<close> where
  \<open>netty_coalesce objs = foldr netty_coalesce_cons (concat (map netty_coalesce_expand objs)) []\<close>

text \<open>Examples: contents merge across the split of a body, a last content with data is the same as a content followed by an empty one.\<close>

lemma \<open>netty_coalesce
      [Netty_http_content_object ''a'', Netty_http_content_object ''b'', Netty_last_http_content_object ''c'' [] Netty_decoder_success]
    = [Netty_http_content_object ''abc'', Netty_last_http_content_object [] [] Netty_decoder_success]\<close>
  by eval

lemma \<open>netty_coalesce [Netty_http_content_object '''', Netty_last_http_content_object [] [] Netty_decoder_success]
    = [Netty_last_http_content_object [] [] Netty_decoder_success]\<close>
  by eval

subsection \<open>Coalescing is a congruence for append\<close>

lemma netty_foldr_Nil [simp]: \<open>foldr f [] z = z\<close>
  by simp

lemma netty_foldr_Cons [simp]: \<open>foldr f (x # xs) z = f x (foldr f xs z)\<close>
  by simp

lemma netty_coalesce_cons_merge:
  \<open>netty_coalesce_cons (Netty_http_content_object a) (netty_coalesce_cons (Netty_http_content_object b) w) =
    netty_coalesce_cons (Netty_http_content_object (a @ b)) w\<close>
proof (cases \<open>a = []\<close>)
  case True
  then show ?thesis by (simp add: netty_coalesce_cons_def)
next
  case a_nonempty: False
  show ?thesis
  proof (cases \<open>b = []\<close>)
    case True
    then show ?thesis by (simp add: netty_coalesce_cons_def)
  next
    case b_nonempty: False
    show ?thesis
    proof (cases w)
      case Nil
      then show ?thesis using a_nonempty b_nonempty by (simp add: netty_coalesce_cons_def)
    next
      case (Cons y ys)
      show ?thesis
      proof (cases y)
        case (Netty_http_request_object r)
        then show ?thesis using Cons a_nonempty b_nonempty by (simp add: netty_coalesce_cons_def)
      next
        case (Netty_http_content_object e)
        then show ?thesis using Cons a_nonempty b_nonempty by (simp add: netty_coalesce_cons_def)
      next
        case (Netty_last_http_content_object e t r)
        then show ?thesis using Cons a_nonempty b_nonempty by (simp add: netty_coalesce_cons_def)
      qed
    qed
  qed
qed

lemma netty_coalesce_foldr_cons:
  \<open>foldr netty_coalesce_cons (netty_coalesce_cons x c) z = netty_coalesce_cons x (foldr netty_coalesce_cons c z)\<close>
proof (cases x)
  case (Netty_http_request_object r)
  then show ?thesis by (simp add: netty_coalesce_cons_def)
next
  case (Netty_last_http_content_object d t res)
  then show ?thesis by (simp add: netty_coalesce_cons_def)
next
  case (Netty_http_content_object a)
  show ?thesis
  proof (cases \<open>a = []\<close>)
    case True
    then show ?thesis using Netty_http_content_object by (simp add: netty_coalesce_cons_def)
  next
    case a_nonempty: False
    show ?thesis
    proof (cases c)
      case Nil
      then show ?thesis using Netty_http_content_object a_nonempty by (simp add: netty_coalesce_cons_def)
    next
      case (Cons y ys)
      show ?thesis
      proof (cases y)
        case (Netty_http_request_object r)
        then show ?thesis using Cons Netty_http_content_object a_nonempty by (simp add: netty_coalesce_cons_def)
      next
        case (Netty_last_http_content_object d t res)
        then show ?thesis using Cons Netty_http_content_object a_nonempty by (simp add: netty_coalesce_cons_def)
      next
        case (Netty_http_content_object b)
        then show ?thesis
          using Cons \<open>x = Netty_http_content_object a\<close> a_nonempty netty_coalesce_cons_merge[of a b \<open>foldr netty_coalesce_cons ys z\<close>]
          by (simp add: netty_coalesce_cons_def)
      qed
    qed
  qed
qed

text \<open>Folding the normal form of a list is the same as folding the list: the normal form loses nothing that the fold can see.\<close>

lemma netty_coalesce_foldr_normal:
  \<open>foldr netty_coalesce_cons (foldr netty_coalesce_cons xs []) z = foldr netty_coalesce_cons xs z\<close>
  by (induction xs) (simp_all add: netty_coalesce_foldr_cons)

lemma netty_coalesce_append_left:
  \<open>netty_coalesce (xs @ ys) = foldr netty_coalesce_cons (concat (map netty_coalesce_expand xs)) (netty_coalesce ys)\<close>
  by (simp add: netty_coalesce_def)

lemma netty_coalesce_append_right_aux:
  \<open>netty_coalesce (xs @ ys) = foldr netty_coalesce_cons (foldr netty_coalesce_cons (concat (map netty_coalesce_expand xs)) []) (netty_coalesce ys)\<close>
  by (simp add: netty_coalesce_append_left netty_coalesce_foldr_normal)

lemma netty_coalesce_append_normal:
  \<open>netty_coalesce (xs @ ys) = foldr netty_coalesce_cons (netty_coalesce xs) (netty_coalesce ys)\<close>
  using netty_coalesce_append_right_aux[of xs ys] unfolding netty_coalesce_def by simp

text \<open>
  The two forms of the congruence that the induction over segments uses: equivalent lists stay equivalent when they are followed by,
  or preceded by, the same list.
\<close>

lemma netty_coalesce_append_right:
  assumes \<open>netty_coalesce xs = netty_coalesce ys\<close>
  shows \<open>netty_coalesce (xs @ zs) = netty_coalesce (ys @ zs)\<close>
proof -
  have \<open>netty_coalesce (xs @ zs) = foldr netty_coalesce_cons (netty_coalesce xs) (netty_coalesce zs)\<close>
    by (rule netty_coalesce_append_normal)
  also have \<open>\<dots> = foldr netty_coalesce_cons (netty_coalesce ys) (netty_coalesce zs)\<close>
    using assms by simp
  also have \<open>\<dots> = netty_coalesce (ys @ zs)\<close>
    by (rule netty_coalesce_append_normal[symmetric])
  finally show ?thesis .
qed

lemma netty_coalesce_append_left':
  assumes \<open>netty_coalesce xs = netty_coalesce ys\<close>
  shows \<open>netty_coalesce (zs @ xs) = netty_coalesce (zs @ ys)\<close>
  using assms by (simp add: netty_coalesce_append_left)

section \<open>2. Limit effects: where segmentation does matter\<close>

text \<open>
  Two executable counterexamples to segmentation independence without a length precondition (Netty tag 4.1.142.Final, the model as
  shipped). The limit of the request line is 14 (the length of @{text "GET / HTTP/1.1"}) in the first example and 20 in the second.

  \<^enum> The line of exactly the limit followed by CR LF: accepted when CR LF arrive together; when the first read ends after the CR,
    @{text HeaderParser.parse} sees @{text "limit + 1"} readable bytes without an LF and throws @{text TooLongFrameException}
    (@{text netty_header_parser_parse}).
  \<^enum> More leading control characters than the limit (@{text skipControlChars}, @{text netty_line_parser_skip_line_chars}): one read
    with all of them throws, reading them one at a time skips each of them.
\<close>

definition netty_ex_small_config :: netty_decoder_config where
  \<open>netty_ex_small_config = netty_default_decoder_config\<lparr> netty_config_max_initial_line_length := 14 \<rparr>\<close>

definition netty_ex_skip_config :: netty_decoder_config where
  \<open>netty_ex_skip_config = netty_default_decoder_config\<lparr> netty_config_max_initial_line_length := 20 \<rparr>\<close>

abbreviation netty_ex_limit_line :: string where
  \<open>netty_ex_limit_line \<equiv> ''GET / HTTP/1.1''\<close>

lemma netty_exact_limit_line_split_between_cr_and_lf:
  \<open>netty_decode_segments netty_variant_as_shipped netty_ex_small_config [netty_ex_limit_line @ netty_ex_crlf @ netty_ex_crlf] False
    \<noteq> netty_decode_segments netty_variant_as_shipped netty_ex_small_config
        [netty_ex_limit_line @ [CHR 13], [CHR 10] @ netty_ex_crlf] False\<close>
  by eval

lemma netty_exact_limit_line_in_one_piece_is_accepted:
  \<open>netty_decode_segments netty_variant_as_shipped netty_ex_small_config [netty_ex_limit_line @ netty_ex_crlf @ netty_ex_crlf] False =
    [netty_ex_request ''GET'' ''/'' netty_http_1_1 [], netty_empty_last_content]\<close>
  by eval

lemma netty_skipped_control_characters_beyond_the_limit:
  \<open>netty_decode_segments netty_variant_as_shipped netty_ex_skip_config
      [replicate 30 (CHR 10) @ netty_ex_limit_line @ netty_ex_crlf @ netty_ex_crlf] False
    \<noteq> netty_decode_segments netty_variant_as_shipped netty_ex_skip_config
        (map (\<lambda>c. [c]) (replicate 30 (CHR 10) @ netty_ex_limit_line @ netty_ex_crlf @ netty_ex_crlf)) False\<close>
  by eval

section \<open>2b. AF-18 fixed: the limit-exact examples are accepted for every cut (netty/netty#19194)\<close>

text \<open>
  With @{const netty_fix_cr_at_limit} (in @{const netty_variant_assumed_fixes}) @{text HeaderParser.parse} waits for the byte after a CR that is exactly one byte beyond the budget.
  @{text netty_ex_all_cuts_accept} states the examples of AF-18 (a) and (c) as: for \<^emph>\<open>every\<close> cut of the input into two reads, and for the segmentation into single bytes,
  the decoder emits a request whose decoder result is a success. The request-line example has the limit 14 (@{text "GET / HTTP/1.1"} is 14 octets);
  the header example has the header section limit 9 (@{text "Host: a.b"} is 9 octets), as in the tests of the pull request (@{verbatim \<open>testInitialLineLimitIndependentOfCrLfSplit\<close>}, @{verbatim \<open>testHeaderLimitIndependentOfCrLfSplit\<close>}).
\<close>

definition netty_ex_header_limit_config :: netty_decoder_config where
  \<open>netty_ex_header_limit_config = netty_default_decoder_config\<lparr> netty_config_max_header_size := 9 \<rparr>\<close>

definition netty_ex_accepts :: \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> string list \<Rightarrow> bool\<close> where
  \<open>netty_ex_accepts variant config segments =
    (case netty_decode_segments variant config segments False of
       Netty_http_request_object r # _ \<Rightarrow> netty_req_result r = Netty_decoder_success
     | _ \<Rightarrow> False)\<close>

definition netty_ex_all_cuts_accept :: \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> string \<Rightarrow> bool\<close> where
  \<open>netty_ex_all_cuts_accept variant config input =
    (list_all (\<lambda>i. netty_ex_accepts variant config [take i input, drop i input]) [0..<Suc (length input)] \<and>
     netty_ex_accepts variant config (map (\<lambda>c. [c]) input))\<close>

lemma netty_ex_request_line_at_limit_all_cuts_fixed:
  \<open>netty_ex_all_cuts_accept netty_variant_assumed_fixes netty_ex_small_config (netty_ex_limit_line @ netty_ex_crlf @ ''Host: a.b'' @ netty_ex_crlf @ netty_ex_crlf)\<close>
  by eval

lemma netty_ex_header_line_at_limit_all_cuts_fixed:
  \<open>netty_ex_all_cuts_accept netty_variant_assumed_fixes netty_ex_header_limit_config (''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a.b'' @ netty_ex_crlf @ netty_ex_crlf)\<close>
  by eval

text \<open>As shipped, the same inputs are rejected for the cuts between the CR and the LF of the limit-exact line.\<close>

lemma netty_ex_request_line_at_limit_cut_as_shipped:
  \<open>\<not> netty_ex_accepts netty_variant_as_shipped netty_ex_small_config
      [netty_ex_limit_line @ [CHR 13], [CHR 10] @ ''Host: a.b'' @ netty_ex_crlf @ netty_ex_crlf]\<close>
  by eval

lemma netty_ex_header_line_at_limit_cut_as_shipped:
  \<open>\<not> netty_ex_accepts netty_variant_as_shipped netty_ex_header_limit_config
      [''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a.b'' @ [CHR 13], [CHR 10] @ netty_ex_crlf]\<close>
  by eval

text \<open>
  One byte too many is still rejected under the fix (the byte after the CR is not an LF, or the line is longer than the limit), for every cut:
  the fix moves the boundary of the budget from "bytes seen" to "bytes of the line", it does not remove the limit.
\<close>

lemma netty_ex_line_over_limit_still_rejected_fixed:
  \<open>\<not> netty_ex_accepts netty_variant_assumed_fixes netty_ex_small_config [''GET /x HTTP/1.1'' @ netty_ex_crlf @ netty_ex_crlf]\<close>
  \<open>\<not> netty_ex_accepts netty_variant_assumed_fixes netty_ex_small_config [netty_ex_limit_line @ [CHR 13], ''x'' @ netty_ex_crlf]\<close>
  by eval+

text \<open>
  \<^bold>\<open>AF-18 (b), leading CR/LF skipped per call.\<close> This part is in the default configuration (@{const netty_default_decoder_config} has strict line parsing, which only
  changes which bytes are skipped), and the pull request does not address it. It is moot under AF-20 (@{const netty_fix_leading_crlf}): leading CR/LF is rejected
  whatever the cutting, so there is nothing to count. As shipped, 30 LF (limit 20) are rejected when read together and skipped when read byte by byte
  (@{thm netty_skipped_control_characters_beyond_the_limit}); with the assumed fixes both are rejected.
\<close>

lemma netty_ex_leading_lf_rejected_for_all_cuts_fixed:
  \<open>list_all (\<lambda>segments. \<not> netty_ex_accepts netty_variant_assumed_fixes netty_ex_skip_config segments)
     [[replicate 30 (CHR 10) @ netty_ex_limit_line @ netty_ex_crlf @ netty_ex_crlf],
      map (\<lambda>c. [c]) (replicate 30 (CHR 10) @ netty_ex_limit_line @ netty_ex_crlf @ netty_ex_crlf)]\<close>
  by eval

lemma netty_ex_leading_lf_skipped_byte_by_byte_as_shipped:
  \<open>netty_ex_accepts netty_variant_as_shipped netty_ex_skip_config
      (map (\<lambda>c. [c]) (replicate 30 (CHR 10) @ netty_ex_limit_line @ netty_ex_crlf @ netty_ex_crlf))\<close>
  \<open>\<not> netty_ex_accepts netty_variant_as_shipped netty_ex_skip_config
      [replicate 30 (CHR 10) @ netty_ex_limit_line @ netty_ex_crlf @ netty_ex_crlf]\<close>
  by eval+

section \<open>3. The precondition: no limit can bind\<close>

text \<open>
  @{text "netty_limits_ok config st rest"}: with @{text rest} the bytes that are still to be read, the header-section bytes already
  counted plus everything in the cumulation and in @{text rest} stays below the maximum header size, and the cumulation plus
  @{text rest} stays below the maximum line length. Both parsers then see strictly fewer readable bytes than their limit whatever
  the segmentation, so neither @{text TooLongFrameException} nor the control-character effect can occur. For the initial state it
  says that the input is shorter than both limits.
\<close>

definition netty_limits_ok :: \<open>netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> string \<Rightarrow> bool\<close> where
  \<open>netty_limits_ok config st rest =
    (netty_hp_size (netty_ds_header_parser st) + length (netty_ds_buffer st) + length rest < netty_config_max_header_size config \<and>
     length (netty_ds_buffer st) + length rest < netty_config_max_initial_line_length config)\<close>

lemma netty_limits_ok_initial:
  \<open>netty_limits_ok config (netty_initial_decoder_state variant config) input =
    (length input < netty_config_max_header_size config \<and> length input < netty_config_max_initial_line_length config)\<close>
  by (simp add: netty_limits_ok_def netty_initial_decoder_state_def)

text \<open>The counterexamples above violate the precondition (the control characters, or the limit line plus its CR LF, are not shorter than the limit).\<close>

lemma \<open>\<not> netty_limits_ok netty_ex_small_config (netty_initial_decoder_state netty_variant_as_shipped netty_ex_small_config)
    (netty_ex_limit_line @ netty_ex_crlf @ netty_ex_crlf)\<close>
  by eval

section \<open>4. The reduction theorem\<close>

text \<open>
  \<^bold>\<open>Resumability of one read.\<close> @{text "netty_read_two_ok variant config st s1 s2"}: reading @{text s1} and then @{text s2}
  gives the same final state as reading @{text "s1 @ s2"}, and the same objects modulo coalescing. The invariant @{text P} (a
  predicate of the unread input @{text rest} and the decoder state) is the set of states for which this is claimed;
  @{text netty_limits_ok} is the intended instance.
\<close>

definition netty_read_two_ok ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> string \<Rightarrow> string \<Rightarrow> bool\<close> where
  \<open>netty_read_two_ok variant config st s1 s2 =
    (fst (netty_channel_read variant config (fst (netty_channel_read variant config st s1)) s2) =
       fst (netty_channel_read variant config st (s1 @ s2)) \<and>
     netty_coalesce (snd (netty_channel_read variant config st s1) @
                     snd (netty_channel_read variant config (fst (netty_channel_read variant config st s1)) s2)) =
       netty_coalesce (snd (netty_channel_read variant config st (s1 @ s2))))\<close>

definition netty_resumable ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> (string \<Rightarrow> netty_decoder_state \<Rightarrow> bool) \<Rightarrow> bool\<close> where
  \<open>netty_resumable variant config P =
    ((\<forall>st s rest. P (s @ rest) st \<longrightarrow> P rest (fst (netty_channel_read variant config st s))) \<and>
     (\<forall>st s1 s2. P (s1 @ s2) st \<longrightarrow> netty_read_two_ok variant config st s1 s2))\<close>

lemma netty_channel_read_all_coalesce:
  assumes \<open>netty_resumable variant config P\<close>
  shows \<open>\<forall>st. segs \<noteq> [] \<longrightarrow> P (concat segs) st \<longrightarrow>
    fst (netty_channel_read_all variant config segs st) = fst (netty_channel_read variant config st (concat segs)) \<and>
    netty_coalesce (snd (netty_channel_read_all variant config segs st)) =
      netty_coalesce (snd (netty_channel_read variant config st (concat segs)))\<close>
proof (induction segs)
  case Nil
  show ?case by simp
next
  case (Cons seg segs)
  show ?case
  proof (intro allI impI)
    fix st
    assume P: \<open>P (concat (seg # segs)) st\<close>
    obtain st1 o1 where r1: \<open>netty_channel_read variant config st seg = (st1, o1)\<close> by (cases \<open>netty_channel_read variant config st seg\<close>)
    show \<open>fst (netty_channel_read_all variant config (seg # segs) st) = fst (netty_channel_read variant config st (concat (seg # segs))) \<and>
        netty_coalesce (snd (netty_channel_read_all variant config (seg # segs) st)) =
          netty_coalesce (snd (netty_channel_read variant config st (concat (seg # segs))))\<close>
    proof (cases \<open>segs = []\<close>)
      case True
      then show ?thesis using r1 by simp
    next
      case False
      have pres: \<open>P (concat segs) st1\<close>
        using assms P r1 unfolding netty_resumable_def by (metis concat.simps(2) fst_conv)
      have two: \<open>netty_read_two_ok variant config st seg (concat segs)\<close>
        using assms P unfolding netty_resumable_def by simp
      have ih: \<open>fst (netty_channel_read_all variant config segs st1) = fst (netty_channel_read variant config st1 (concat segs)) \<and>
          netty_coalesce (snd (netty_channel_read_all variant config segs st1)) =
            netty_coalesce (snd (netty_channel_read variant config st1 (concat segs)))\<close>
        using Cons.IH False pres by blast
      obtain st2 o2 where r2: \<open>netty_channel_read_all variant config segs st1 = (st2, o2)\<close>
        by (cases \<open>netty_channel_read_all variant config segs st1\<close>)
      have all_eq: \<open>netty_channel_read_all variant config (seg # segs) st = (st2, o1 @ o2)\<close> using r1 r2 by simp
      show ?thesis
      proof
        show \<open>fst (netty_channel_read_all variant config (seg # segs) st) = fst (netty_channel_read variant config st (concat (seg # segs)))\<close>
          using all_eq r1 r2 ih two unfolding netty_read_two_ok_def by simp
      next
        have \<open>netty_coalesce (o1 @ o2) = netty_coalesce (o1 @ snd (netty_channel_read variant config st1 (concat segs)))\<close>
          using ih r2 by (intro netty_coalesce_append_left') simp
        also have \<open>\<dots> = netty_coalesce (snd (netty_channel_read variant config st (seg @ concat segs)))\<close>
          using two r1 unfolding netty_read_two_ok_def by simp
        finally show \<open>netty_coalesce (snd (netty_channel_read_all variant config (seg # segs) st)) =
            netty_coalesce (snd (netty_channel_read variant config st (concat (seg # segs))))\<close>
          using all_eq by simp
      qed
    qed
  qed
qed

text \<open>
  The end of the input. The decoder state after the segments is the same as after the whole buffer, so
  @{text netty_channel_input_closed} emits the same objects, and the congruence of @{text netty_coalesce} finishes the argument.
\<close>

theorem netty_decode_segments_coalesce:
  assumes \<open>netty_resumable variant config P\<close> \<open>segs \<noteq> []\<close> \<open>P (concat segs) (netty_initial_decoder_state variant config)\<close>
  shows \<open>netty_coalesce (netty_decode_segments variant config segs input_ended) =
    netty_coalesce (netty_decode_segments variant config [concat segs] input_ended)\<close>
proof -
  let ?initial = \<open>netty_initial_decoder_state variant config\<close>
  have key: \<open>fst (netty_channel_read_all variant config segs ?initial) =
        fst (netty_channel_read variant config ?initial (concat segs)) \<and>
      netty_coalesce (snd (netty_channel_read_all variant config segs ?initial)) =
        netty_coalesce (snd (netty_channel_read variant config ?initial (concat segs)))\<close>
    using netty_channel_read_all_coalesce[OF assms(1)] assms(2,3) by blast
  obtain sta oa where ra: \<open>netty_channel_read_all variant config segs ?initial = (sta, oa)\<close>
    by (cases \<open>netty_channel_read_all variant config segs ?initial\<close>)
  obtain stb ob where rb: \<open>netty_channel_read variant config ?initial (concat segs) = (stb, ob)\<close>
    by (cases \<open>netty_channel_read variant config ?initial (concat segs)\<close>)
  have st_eq: \<open>sta = stb\<close> and out_eq: \<open>netty_coalesce oa = netty_coalesce ob\<close>
    using key ra rb by simp_all
  have whole: \<open>netty_channel_read_all variant config [concat segs] ?initial = (stb, ob @ [])\<close>
    using rb by simp
  show ?thesis
  proof (cases input_ended)
    case False
    then show ?thesis using ra whole out_eq by (simp add: netty_decode_segments_def)
  next
    case True
    have \<open>netty_coalesce (oa @ snd (netty_channel_input_closed variant config sta)) =
        netty_coalesce (ob @ snd (netty_channel_input_closed variant config sta))\<close>
      using out_eq by (rule netty_coalesce_append_right)
    then show ?thesis using True ra whole st_eq by (simp add: netty_decode_segments_def)
  qed
qed

text \<open>The statement in the terms of the claim: the whole-buffer function is representative of every segmentation of the same bytes.\<close>

corollary netty_decode_segments_whole_buffer:
  assumes \<open>netty_resumable variant config P\<close> \<open>segs \<noteq> []\<close> \<open>concat segs = input\<close> \<open>P input (netty_initial_decoder_state variant config)\<close>
  shows \<open>netty_coalesce (netty_decode_segments variant config segs input_ended) =
    netty_coalesce (netty_decode_whole_buffer variant config input input_ended)\<close>
  using netty_decode_segments_coalesce[OF assms(1,2)] assms(3,4) by (simp add: netty_decode_whole_buffer_def)

section \<open>5. The per-state resumption argument (not proved)\<close>

text \<open>
  The hypothesis @{text "netty_resumable variant config netty_limits_ok"} is not proved here. The plan of its proof, which the Java
  structure suggests, is the following; each item is a statement about one definition of the model that would be a named lemma
  of the proof.

  \<^enum> \<^bold>\<open>Unfolding of the loop.\<close> @{text netty_call_decode} on a non-empty buffer is @{text netty_decode} followed, if the buffer shrank, by
    @{text netty_call_decode} on the new state (the fuel @{text "length buffer + 1"} is never exhausted because @{text netty_decode}
    never grows the buffer). If the buffer did not shrink, the call is stuck and returns the state and objects of that step.
  \<^enum> \<^bold>\<open>Stuck steps are idempotent and transparent to appended input.\<close> A step that consumes nothing emits nothing, and changes the state only
    by resetting the size of the line parser (@{text netty_line_parser_parse}) or by leaving @{text Netty_skip_initial_line_chars} for
    @{text Netty_read_initial}; decoding the state after it, with any bytes appended, equals decoding the state before it with the
    same bytes appended. This is the case for every state: the parsers (@{text netty_header_parser_parse},
    @{text netty_line_parser_parse}) do not consume on an incomplete line and an LF-terminated line in the buffer is parsed
    identically whatever follows it; the content states return when @{text "toRead = 0"} (the guards @{text "toRead > 0"}).
  \<^enum> \<^bold>\<open>Single-byte resumption (RES1).\<close> For every state @{text st}, byte @{text c} and @{text "(st1, out) = netty_decode st"}:
    either decoding the extended buffer is the extension of the step (@{text "(extended st1, out)"}), or it equals the
    step followed by the step on the extended state, up to coalescing of the objects. The cases are the states of
    @{text netty_decode}: @{text netty_decode_read_initial} (with the skip of the control characters and the fall-through to
    @{text netty_decode_read_header}), @{text netty_decode_read_header} (the loop @{text netty_read_headers_loop}, by induction on
    the number of lines), @{text netty_decode_read_variable_length_content} and
    @{text netty_decode_read_fixed_length_content} (the content is cut at the available bytes, and these cuts are what the
    coalescing absorbs, including the data of the last content), @{text netty_decode_read_chunk_size},
    @{text netty_decode_read_chunked_content}, @{text netty_decode_read_chunk_delimiter},
    @{text netty_decode_read_chunk_footer} (@{text netty_read_trailing_headers_loop}) and @{text netty_decode_bad_message}
    (which discards everything, so any extension is discarded).
  \<^enum> \<^bold>\<open>From RES1 to @{text netty_read_two_ok}\<close> by induction on the second segment, one byte at a time, using the unfolding of the
    loop and the congruence lemmas of Section 1 (the objects of a read are @{text "o @ o'"} in the step case, and
    @{text netty_coalesce} is a congruence). The decoder variant only selects the transcribed checks, which are all decided
    from the bytes of a complete line, so it does not enter this argument.
  \<^enum> \<^bold>\<open>The limits\<close>: @{text netty_limits_ok} is preserved by a read (the bytes of the segment move from @{text rest} to the buffer,
    and a decoder step never increases the sum of the counted header bytes and the buffer), and it is what makes the two limit effects
    of Section 2 impossible (@{text "readable <= limit"} at every parse).

  This argument has been checked by evaluation (Section 6) but the formal proof is outstanding.
\<close>

section \<open>6. Executable checks of the resumability\<close>

text \<open>
  @{text netty_split_ok} compares, for one input, the whole buffer with the delivery in two segments at every position and with
  the byte-by-byte delivery, modulo coalescing, with and without the end of the input.
\<close>

definition netty_split_ok ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> string \<Rightarrow> bool \<Rightarrow> bool\<close> where
  \<open>netty_split_ok variant config input ended =
    (list_all (\<lambda>k. netty_coalesce (netty_decode_segments variant config [take k input, drop k input] ended) =
                    netty_coalesce (netty_decode_whole_buffer variant config input ended))
        [0 ..< Suc (length input)] \<and>
     netty_coalesce (netty_decode_segments variant config (map (\<lambda>c. [c]) input) ended) =
       netty_coalesce (netty_decode_whole_buffer variant config input ended))\<close>

definition netty_split_ok_both ::
  \<open>netty_decoder_config \<Rightarrow> string \<Rightarrow> bool\<close> where
  \<open>netty_split_ok_both config input =
    (netty_split_ok netty_variant_as_shipped config input False \<and> netty_split_ok netty_variant_as_shipped config input True \<and>
     netty_split_ok netty_variant_assumed_fixes config input False \<and> netty_split_ok netty_variant_assumed_fixes config input True)\<close>

text \<open>A request without a body, with a multi-line header (testMultiLineHeader).\<close>

lemma \<open>netty_split_ok_both netty_default_decoder_config
    (''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Foo: a'' @ netty_ex_crlf @ '' b'' @ netty_ex_crlf @ ''Host: x'' @ netty_ex_crlf @ netty_ex_crlf)\<close>
  by eval

text \<open>A fixed-length body, whose data the last content carries (testFixedLengthBody...).\<close>

lemma \<open>netty_split_ok_both netty_default_decoder_config
    (''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Content-Length: 3'' @ netty_ex_crlf @ netty_ex_crlf @ ''abc'')\<close>
  by eval

text \<open>The chunked request with a trailer, as in testSingleTrailingHeader.\<close>

lemma \<open>netty_split_ok_both netty_default_decoder_config netty_ex_chunked_request\<close>
  by eval

text \<open>Leading control characters before the request line (within the limit) and a following request on the same connection.\<close>

lemma \<open>netty_split_ok_both netty_default_decoder_config
    (netty_ex_crlf @ netty_ex_crlf @ ''GET / HTTP/1.1'' @ netty_ex_crlf @ netty_ex_crlf @ ''GET /b HTTP/1.1'' @ netty_ex_crlf @ netty_ex_crlf)\<close>
  by eval

text \<open>Failures at several states: an invalid request line, an invalid header, an invalid chunk size and an invalid chunk delimiter.\<close>

lemma \<open>netty_split_ok_both netty_default_decoder_config (''GET'' @ netty_ex_crlf @ netty_ex_crlf @ ''more'')\<close>
  by eval

lemma \<open>netty_split_ok_both netty_default_decoder_config
    (''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Foo bar'' @ netty_ex_crlf @ netty_ex_crlf @ ''GET / HTTP/1.1'' @ netty_ex_crlf)\<close>
  by eval

lemma \<open>netty_split_ok_both netty_default_decoder_config
    (''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf @ ''zz'' @ netty_ex_crlf @ ''abc'')\<close>
  by eval

lemma \<open>netty_split_ok_both netty_default_decoder_config
    (''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf @ ''3'' @ netty_ex_crlf @ ''abcXY'')\<close>
  by eval

text \<open>A chunk with an extension, and a truncated request at the end of the input.\<close>

lemma \<open>netty_split_ok_both netty_default_decoder_config
    (''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf
      @ ''3;ext=1'' @ netty_ex_crlf @ ''abc'' @ netty_ex_crlf @ ''0'' @ netty_ex_crlf @ netty_ex_crlf)\<close>
  by eval

lemma \<open>netty_split_ok_both netty_default_decoder_config
    (''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Content-Length: 10'' @ netty_ex_crlf @ netty_ex_crlf @ ''abc'')\<close>
  by eval

end
