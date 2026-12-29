theory Segmentation_Reduction
  imports Contract_Statement
begin

text \<open>
  \<^bold>\<open>Segmentation independence, part 1: the reduction.\<close> This theory proves that segmentation independence of the whole decoder follows from
  the resumability of one read (@{text segmentation_read_two_ok}) in the states of an invariant @{text P}. The decoder is parameterised by the named assumed fixes.
  The per-state resumption lemmas that discharge the hypothesis are in the theories that follow.

  Overview:
  \<^enum> Section 1: the normal form @{text segmentation_coalesce} of an object stream (content cuts absorbed), a congruence for append.
  \<^enum> Section 2: the reduction theorem @{text netty_decode_segments_coalesce}, and the corollary @{text netty_decode_segments_whole_buffer}.
\<close>

section \<open>1. Coalescing of content objects\<close>

text \<open>
  \<^bold>\<open>The normal form.\<close> @{text segmentation_coalesce} turns a list of emitted objects into a canonical list in three steps, read from the
  right:
  \<^enum> @{text segmentation_coalesce_expand}: a last content carrying data @{text "Last d trailers result"} is split into the content
    @{text "Content d"} and the data-free @{text "Last [] trailers result"}; empty content objects are dropped;
  \<^enum> adjacent content objects are merged by concatenating their data (@{text segmentation_coalesce_cons}, applied with @{text foldr}).

  The result has no empty content, no two adjacent contents, and a last content never carries data. Two runs are equivalent when
  they have the same normal form: the same requests, the same body bytes between them, the same trailers and decoder results.
\<close>

definition segmentation_coalesce_expand :: \<open>netty_http_object \<Rightarrow> netty_http_object list\<close> where
  \<open>segmentation_coalesce_expand obj =
    (case obj of
       Netty_http_request_object r \<Rightarrow> [obj]
     | Netty_http_content_object d \<Rightarrow> [obj]
     | Netty_last_http_content_object d trailers res \<Rightarrow>
         [Netty_http_content_object d, Netty_last_http_content_object [] trailers res])\<close>

definition segmentation_coalesce_cons :: \<open>netty_http_object \<Rightarrow> netty_http_object list \<Rightarrow> netty_http_object list\<close> where
  \<open>segmentation_coalesce_cons obj acc =
    (case obj of
       Netty_http_content_object d \<Rightarrow>
         (if d = [] then acc
          else
            (case acc of
               Netty_http_content_object e # rest \<Rightarrow> Netty_http_content_object (d @ e) # rest
             | _ \<Rightarrow> obj # acc))
     | _ \<Rightarrow> obj # acc)\<close>

definition segmentation_coalesce :: \<open>netty_http_object list \<Rightarrow> netty_http_object list\<close> where
  \<open>segmentation_coalesce objs = foldr segmentation_coalesce_cons (concat (map segmentation_coalesce_expand objs)) []\<close>

text \<open>Examples: contents merge across the split of a body, a last content with data is the same as a content followed by an empty one.\<close>

lemma \<open>segmentation_coalesce
      [Netty_http_content_object ''a'', Netty_http_content_object ''b'', Netty_last_http_content_object ''c'' [] Netty_decoder_success]
    = [Netty_http_content_object ''abc'', Netty_last_http_content_object [] [] Netty_decoder_success]\<close>
  by eval

lemma \<open>segmentation_coalesce [Netty_http_content_object '''', Netty_last_http_content_object [] [] Netty_decoder_success]
    = [Netty_last_http_content_object [] [] Netty_decoder_success]\<close>
  by eval

subsection \<open>Coalescing is a congruence for append\<close>

lemma netty_foldr_Nil [simp]: \<open>foldr f [] z = z\<close>
  by simp

lemma netty_foldr_Cons [simp]: \<open>foldr f (x # xs) z = f x (foldr f xs z)\<close>
  by simp

lemma segmentation_coalesce_cons_merge:
  \<open>segmentation_coalesce_cons (Netty_http_content_object a) (segmentation_coalesce_cons (Netty_http_content_object b) w) =
    segmentation_coalesce_cons (Netty_http_content_object (a @ b)) w\<close>
proof (cases \<open>a = []\<close>)
  case True
  then show ?thesis by (simp add: segmentation_coalesce_cons_def)
next
  case a_nonempty: False
  show ?thesis
  proof (cases \<open>b = []\<close>)
    case True
    then show ?thesis by (simp add: segmentation_coalesce_cons_def)
  next
    case b_nonempty: False
    show ?thesis
    proof (cases w)
      case Nil
      then show ?thesis using a_nonempty b_nonempty by (simp add: segmentation_coalesce_cons_def)
    next
      case (Cons y ys)
      show ?thesis
      proof (cases y)
        case (Netty_http_request_object r)
        then show ?thesis using Cons a_nonempty b_nonempty by (simp add: segmentation_coalesce_cons_def)
      next
        case (Netty_http_content_object e)
        then show ?thesis using Cons a_nonempty b_nonempty by (simp add: segmentation_coalesce_cons_def)
      next
        case (Netty_last_http_content_object e t r)
        then show ?thesis using Cons a_nonempty b_nonempty by (simp add: segmentation_coalesce_cons_def)
      qed
    qed
  qed
qed

lemma segmentation_coalesce_foldr_cons:
  \<open>foldr segmentation_coalesce_cons (segmentation_coalesce_cons x c) z = segmentation_coalesce_cons x (foldr segmentation_coalesce_cons c z)\<close>
proof (cases x)
  case (Netty_http_request_object r)
  then show ?thesis by (simp add: segmentation_coalesce_cons_def)
next
  case (Netty_last_http_content_object d t res)
  then show ?thesis by (simp add: segmentation_coalesce_cons_def)
next
  case (Netty_http_content_object a)
  show ?thesis
  proof (cases \<open>a = []\<close>)
    case True
    then show ?thesis using Netty_http_content_object by (simp add: segmentation_coalesce_cons_def)
  next
    case a_nonempty: False
    show ?thesis
    proof (cases c)
      case Nil
      then show ?thesis using Netty_http_content_object a_nonempty by (simp add: segmentation_coalesce_cons_def)
    next
      case (Cons y ys)
      show ?thesis
      proof (cases y)
        case (Netty_http_request_object r)
        then show ?thesis using Cons Netty_http_content_object a_nonempty by (simp add: segmentation_coalesce_cons_def)
      next
        case (Netty_last_http_content_object d t res)
        then show ?thesis using Cons Netty_http_content_object a_nonempty by (simp add: segmentation_coalesce_cons_def)
      next
        case (Netty_http_content_object b)
        then show ?thesis
          using Cons \<open>x = Netty_http_content_object a\<close> a_nonempty segmentation_coalesce_cons_merge[of a b \<open>foldr segmentation_coalesce_cons ys z\<close>]
          by (simp add: segmentation_coalesce_cons_def)
      qed
    qed
  qed
qed

text \<open>Folding the normal form of a list is the same as folding the list: the normal form loses nothing that the fold can see.\<close>

lemma segmentation_coalesce_foldr_normal:
  \<open>foldr segmentation_coalesce_cons (foldr segmentation_coalesce_cons xs []) z = foldr segmentation_coalesce_cons xs z\<close>
  by (induction xs) (simp_all add: segmentation_coalesce_foldr_cons)

lemma segmentation_coalesce_append_left:
  \<open>segmentation_coalesce (xs @ ys) = foldr segmentation_coalesce_cons (concat (map segmentation_coalesce_expand xs)) (segmentation_coalesce ys)\<close>
  by (simp add: segmentation_coalesce_def)

lemma segmentation_coalesce_append_expand:
  \<open>segmentation_coalesce (xs @ ys) = foldr segmentation_coalesce_cons (foldr segmentation_coalesce_cons (concat (map segmentation_coalesce_expand xs)) []) (segmentation_coalesce ys)\<close>
  by (simp add: segmentation_coalesce_append_left segmentation_coalesce_foldr_normal)

lemma segmentation_coalesce_append_normal:
  \<open>segmentation_coalesce (xs @ ys) = foldr segmentation_coalesce_cons (segmentation_coalesce xs) (segmentation_coalesce ys)\<close>
  using segmentation_coalesce_append_expand[of xs ys] unfolding segmentation_coalesce_def by simp

text \<open>
  The two forms of the congruence that the induction over segments uses: equivalent lists stay equivalent when they are followed by,
  or preceded by, the same list.
\<close>

lemma segmentation_coalesce_append_right:
  assumes \<open>segmentation_coalesce xs = segmentation_coalesce ys\<close>
  shows \<open>segmentation_coalesce (xs @ zs) = segmentation_coalesce (ys @ zs)\<close>
proof -
  have \<open>segmentation_coalesce (xs @ zs) = foldr segmentation_coalesce_cons (segmentation_coalesce xs) (segmentation_coalesce zs)\<close>
    by (rule segmentation_coalesce_append_normal)
  also have \<open>\<dots> = foldr segmentation_coalesce_cons (segmentation_coalesce ys) (segmentation_coalesce zs)\<close>
    using assms by simp
  also have \<open>\<dots> = segmentation_coalesce (ys @ zs)\<close>
    by (rule segmentation_coalesce_append_normal[symmetric])
  finally show ?thesis .
qed

lemma segmentation_coalesce_append_left':
  assumes \<open>segmentation_coalesce xs = segmentation_coalesce ys\<close>
  shows \<open>segmentation_coalesce (zs @ xs) = segmentation_coalesce (zs @ ys)\<close>
  using assms by (simp add: segmentation_coalesce_append_left)


section \<open>2. The reduction theorem\<close>

text \<open>
  \<^bold>\<open>Resumability of one read.\<close> @{text "segmentation_read_two_ok fixes config st s1 s2"}: reading @{text s1} and then @{text s2}
  gives the same final state as reading @{text "s1 @ s2"}, and the same objects modulo coalescing. The infixes @{text P} (a
  predicate of the unread input @{text rest} and the decoder state) is the set of states for which this is claimed;
  @{text netty_limits_ok} is the intended instance.
\<close>

definition segmentation_read_two_ok ::
  \<open>netty_assumed_fixes \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> string \<Rightarrow> string \<Rightarrow> bool\<close> where
  \<open>segmentation_read_two_ok fixes config st s1 s2 =
    (fst (netty_channel_read fixes config (fst (netty_channel_read fixes config st s1)) s2) =
       fst (netty_channel_read fixes config st (s1 @ s2)) \<and>
     segmentation_coalesce (snd (netty_channel_read fixes config st s1) @
                     snd (netty_channel_read fixes config (fst (netty_channel_read fixes config st s1)) s2)) =
       segmentation_coalesce (snd (netty_channel_read fixes config st (s1 @ s2))))\<close>

definition segmentation_resumable ::
  \<open>netty_assumed_fixes \<Rightarrow> netty_decoder_config \<Rightarrow> (string \<Rightarrow> netty_decoder_state \<Rightarrow> bool) \<Rightarrow> bool\<close> where
  \<open>segmentation_resumable fixes config P =
    ((\<forall>st s rest. P (s @ rest) st \<longrightarrow> P rest (fst (netty_channel_read fixes config st s))) \<and>
     (\<forall>st s1 s2. P (s1 @ s2) st \<longrightarrow> segmentation_read_two_ok fixes config st s1 s2))\<close>

lemma netty_channel_read_all_coalesce:
  assumes \<open>segmentation_resumable fixes config P\<close>
  shows \<open>\<forall>st. segs \<noteq> [] \<longrightarrow> P (concat segs) st \<longrightarrow>
    fst (netty_channel_read_all fixes config segs st) = fst (netty_channel_read fixes config st (concat segs)) \<and>
    segmentation_coalesce (snd (netty_channel_read_all fixes config segs st)) =
      segmentation_coalesce (snd (netty_channel_read fixes config st (concat segs)))\<close>
proof (induction segs)
  case Nil
  show ?case by simp
next
  case (Cons seg segs)
  show ?case
  proof (intro allI impI)
    fix st
    assume P: \<open>P (concat (seg # segs)) st\<close>
    obtain st1 o1 where r1: \<open>netty_channel_read fixes config st seg = (st1, o1)\<close> by (cases \<open>netty_channel_read fixes config st seg\<close>)
    show \<open>fst (netty_channel_read_all fixes config (seg # segs) st) = fst (netty_channel_read fixes config st (concat (seg # segs))) \<and>
        segmentation_coalesce (snd (netty_channel_read_all fixes config (seg # segs) st)) =
          segmentation_coalesce (snd (netty_channel_read fixes config st (concat (seg # segs))))\<close>
    proof (cases \<open>segs = []\<close>)
      case True
      then show ?thesis using r1 by simp
    next
      case False
      have pres: \<open>P (concat segs) st1\<close>
        using assms P r1 unfolding segmentation_resumable_def by (metis concat.simps(2) fst_conv)
      have two: \<open>segmentation_read_two_ok fixes config st seg (concat segs)\<close>
        using assms P unfolding segmentation_resumable_def by simp
      have ih: \<open>fst (netty_channel_read_all fixes config segs st1) = fst (netty_channel_read fixes config st1 (concat segs)) \<and>
          segmentation_coalesce (snd (netty_channel_read_all fixes config segs st1)) =
            segmentation_coalesce (snd (netty_channel_read fixes config st1 (concat segs)))\<close>
        using Cons.IH False pres by blast
      obtain st2 o2 where r2: \<open>netty_channel_read_all fixes config segs st1 = (st2, o2)\<close>
        by (cases \<open>netty_channel_read_all fixes config segs st1\<close>)
      have all_eq: \<open>netty_channel_read_all fixes config (seg # segs) st = (st2, o1 @ o2)\<close> using r1 r2 by simp
      show ?thesis
      proof
        show \<open>fst (netty_channel_read_all fixes config (seg # segs) st) = fst (netty_channel_read fixes config st (concat (seg # segs)))\<close>
          using all_eq r1 r2 ih two unfolding segmentation_read_two_ok_def by simp
      next
        have \<open>segmentation_coalesce (o1 @ o2) = segmentation_coalesce (o1 @ snd (netty_channel_read fixes config st1 (concat segs)))\<close>
          using ih r2 by (intro segmentation_coalesce_append_left') simp
        also have \<open>\<dots> = segmentation_coalesce (snd (netty_channel_read fixes config st (seg @ concat segs)))\<close>
          using two r1 unfolding segmentation_read_two_ok_def by simp
        finally show \<open>segmentation_coalesce (snd (netty_channel_read_all fixes config (seg # segs) st)) =
            segmentation_coalesce (snd (netty_channel_read fixes config st (concat (seg # segs))))\<close>
          using all_eq by simp
      qed
    qed
  qed
qed

text \<open>
  The end of the input. The decoder state after the segments is the same as after the whole buffer, so
  @{text netty_channel_input_closed} emits the same objects, and the congruence of @{text segmentation_coalesce} finishes the argument.
\<close>

theorem netty_decode_segments_coalesce:
  assumes \<open>segmentation_resumable fixes config P\<close> \<open>segs \<noteq> []\<close> \<open>P (concat segs) (netty_initial_decoder_state fixes config)\<close>
  shows \<open>segmentation_coalesce (netty_decode_segments fixes config segs input_ended) =
    segmentation_coalesce (netty_decode_segments fixes config [concat segs] input_ended)\<close>
proof -
  let ?initial = \<open>netty_initial_decoder_state fixes config\<close>
  have key: \<open>fst (netty_channel_read_all fixes config segs ?initial) =
        fst (netty_channel_read fixes config ?initial (concat segs)) \<and>
      segmentation_coalesce (snd (netty_channel_read_all fixes config segs ?initial)) =
        segmentation_coalesce (snd (netty_channel_read fixes config ?initial (concat segs)))\<close>
    using netty_channel_read_all_coalesce[OF assms(1)] assms(2,3) by blast
  obtain sta oa where ra: \<open>netty_channel_read_all fixes config segs ?initial = (sta, oa)\<close>
    by (cases \<open>netty_channel_read_all fixes config segs ?initial\<close>)
  obtain stb ob where rb: \<open>netty_channel_read fixes config ?initial (concat segs) = (stb, ob)\<close>
    by (cases \<open>netty_channel_read fixes config ?initial (concat segs)\<close>)
  have st_eq: \<open>sta = stb\<close> and out_eq: \<open>segmentation_coalesce oa = segmentation_coalesce ob\<close>
    using key ra rb by simp_all
  have whole: \<open>netty_channel_read_all fixes config [concat segs] ?initial = (stb, ob @ [])\<close>
    using rb by simp
  show ?thesis
  proof (cases input_ended)
    case False
    then show ?thesis using ra whole out_eq by (simp add: netty_decode_segments_def)
  next
    case True
    have \<open>segmentation_coalesce (oa @ snd (netty_channel_input_closed fixes config sta)) =
        segmentation_coalesce (ob @ snd (netty_channel_input_closed fixes config sta))\<close>
      using out_eq by (rule segmentation_coalesce_append_right)
    then show ?thesis using True ra whole st_eq by (simp add: netty_decode_segments_def)
  qed
qed

text \<open>The statement in the terms of the claim: the whole-buffer function is representative of every segmentation of the same bytes.\<close>

corollary netty_decode_segments_whole_buffer:
  assumes \<open>segmentation_resumable fixes config P\<close> \<open>segs \<noteq> []\<close> \<open>concat segs = input\<close> \<open>P input (netty_initial_decoder_state fixes config)\<close>
  shows \<open>segmentation_coalesce (netty_decode_segments fixes config segs input_ended) =
    segmentation_coalesce (netty_decode_whole_buffer fixes config input input_ended)\<close>
  using netty_decode_segments_coalesce[OF assms(1,2)] assms(3,4) by (simp add: netty_decode_whole_buffer_def)

definition segmentation_two_ok_exec :: \<open>netty_decoder_state \<Rightarrow> string \<Rightarrow> string \<Rightarrow> bool \<times> bool\<close> where
  \<open>segmentation_two_ok_exec st s1 s2 =
    (case netty_channel_read netty_all_assumed_fixes netty_elasticsearch_decoder_config st s1 of (st1, o1) \<Rightarrow>
     case netty_channel_read netty_all_assumed_fixes netty_elasticsearch_decoder_config st1 s2 of (st2, o2) \<Rightarrow>
     case netty_channel_read netty_all_assumed_fixes netty_elasticsearch_decoder_config st (s1 @ s2) of (st3, o3) \<Rightarrow>
       (st2 = st3, segmentation_coalesce (o1 @ o2) = segmentation_coalesce o3))\<close>

definition segmentation_probe_all :: \<open>string \<Rightarrow> (nat \<times> bool \<times> bool) list\<close> where
  \<open>segmentation_probe_all s = filter (\<lambda>x. \<not> (fst (snd x) \<and> snd (snd x)))
     (map (\<lambda>k. (k, segmentation_two_ok_exec (netty_initial_decoder_state netty_all_assumed_fixes netty_elasticsearch_decoder_config) (take k s) (drop k s))) [1 ..< length s])\<close>

definition segmentation_probe_inputs :: \<open>string list\<close> where
  \<open>segmentation_probe_inputs =
    [''POST /p HTTP/1.1'' @ crlf_s @ ''Content-Length: 3'' @ crlf_s @ crlf_s @ ''abc'' @ ''GET / HTTP/1.1'' @ crlf_s @ crlf_s,
     ''POST /p HTTP/1.1'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''2;a=b'' @ crlf_s @ ''hi'' @ crlf_s @ ''0'' @ crlf_s @ ''X: y'' @ crlf_s @ crlf_s,
     ''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ '' b'' @ crlf_s @ ''X: y'' @ crlf_s @ crlf_s,
     crlf_s @ crlf_s @ ''GET / HTTP/1.1'' @ crlf_s @ crlf_s,
     ''GET / HTTP/1.2'' @ crlf_s @ crlf_s @ ''GET / HTTP/1.1'' @ crlf_s @ crlf_s,
     ''POST /p HTTP/1.1'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''zz'' @ crlf_s @ ''abc'']\<close>

text \<open>
  Executable evidence for the hypothesis (not a proof): for each probe input, every two-way cut gives the same final decoder state (the whole record) and the
  same objects modulo coalescing as the whole buffer.
\<close>

lemma two_way_cuts_resumable_on_probes: \<open>map segmentation_probe_all segmentation_probe_inputs = replicate (length segmentation_probe_inputs) []\<close>
  by eval

end
