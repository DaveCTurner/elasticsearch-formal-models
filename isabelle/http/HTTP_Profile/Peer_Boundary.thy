theory Peer_Boundary
  imports Peer_Body
begin

text \<open>
  Front door of HTTP_Profile: the anti-smuggling theorems. Read the overview below; the proofs rest on the theories in Proofs/ (Lexical, Head, Body). Next session: Netty_Model, then Netty_Contract.
\<close>

section \<open>The anti-smuggling theorems\<close>

text \<open>
  The statements are for every
  script @{text s} (every permitted peer, including choices that differ at every occurrence) and for every stream @{text raw} that the profile accepts.

  \<^item> T1 (@{text boundary_unambiguous}): if Elasticsearch reads a request of @{text n} octets from @{text raw}, and a permitted peer reads a complete request of @{text n'} octets, then
    @{text \<open>n' = n\<close>} and the two requests have the same body.
  \<^item> T1b (@{text head_agrees}): the requests also agree on method, target and version, and on every field line up to runs of SP in a field value (the obs-fold replacement of a peer
    may use more than one SP).
  \<^item> T2 (@{text no_desync_by_waiting}): the peer never waits for more octets: it rejects or has the same boundary.
  \<^item> T2' (@{text no_early_completion}): if Elasticsearch needs more octets, a peer cannot have a complete request already.
  \<^item> T3 (@{text sequence_boundaries_agree} and its companions): for a sequence of requests, the peer's i-th request is Elasticsearch's i-th request, with scripts chosen anew for every request.
  \<^item> Corollary (@{text framing_disagreement_implies_es_rejects}): if two permitted peers read the same stream and disagree about its framing (both complete with a different boundary or body, or
    one complete and the other waiting), then Elasticsearch classifies the stream as malformed, i.e. it rejects it. A rejection by one peer against a completion by the other is not a disagreement.
    The sequence versions (@{text chain_disagreement_implies_es_rejects}, @{text chain_wait_disagreement_implies_es_rejects}): if two peers' chains of requests differ at some position, or one has a request
    where the other waits, then Elasticsearch reaches, after reading the requests @{text rs0} that all agree on, a point where it classifies the rest as malformed.
  \<^item> @{text peer_instance_of_config}: every reading of a fixed leniency (global flags) is a peer reading.

  A rejection by the peer is always allowed; nothing is claimed about a stream that Elasticsearch rejects (it closes the connection, and nothing after the rejected octets is read). That the statements
  are restricted to streams the profile accepts is essential: the stream @{text mixed_stream} of theory @{text Peer_Reading} is a stream that two permitted peers read with different heads, and that the profile
  does not accept (see theory @{text Peer_Reading}).

  Proof overview, top down.
  \<^enum> Everything rests on @{text Peer_Body.peer_complete_agrees}: if @{text q} is profile-complete and a peer reads a message @{text p} completely, and @{text p} and @{text q} are comparable
    (one a prefix of the other), then @{text \<open>p = q\<close>} with the same body and the same head up to SP runs. Its parts: the head repairs never change the boundary of a profile-complete head
    (@{text Peer_Head_Profile.peer_head_exact}), the framing only looks at things the repairs keep (@{text Peer_Body.framing_invariant}), and the chunked trailer repairs never change the end of a
    profile-accepted chunked body (@{text Peer_Chunked.peer_chunked_agrees}).
  \<^enum> T1/T1b: the peer's message @{text \<open>take n' raw\<close>} and Elasticsearch's @{text \<open>take n raw\<close>} are comparable; hence equal; hence @{text \<open>n' = n\<close>} (@{text peer_first_request}).
  \<^enum> T2: a waiting peer would complete an extension of @{text raw}, which extends Elasticsearch's message, so it would be equal to it, but it is longer.
  \<^enum> T2': Elasticsearch's completion @{text \<open>raw @ ext\<close>} extends the peer's @{text \<open>take n' raw\<close>}, so they are equal, but the first is longer.
  \<^enum> Corollary: case split on Elasticsearch's outcome; complete: T1 and T2 make every complete peer agree with Elasticsearch and no peer wait; incomplete: T2' leaves no complete peer;
    only malformed remains. The chain versions are inductions on the first chain, using the single-step agreement @{text es_first_step_agreement}.
  \<^enum> T3: induction on the peer's chain; at each step T1 gives the same @{text n}, hence the same rest of the stream, and the scripts are chosen afresh.
\<close>

subsection \<open>First request\<close>

lemma peer_first_request:
  assumes eo: \<open>expected_outcome raw = Outcome_complete n req\<close> and le: \<open>n' \<le> length raw\<close> and pc: \<open>peer_complete s (take n' raw) req'\<close>
  shows \<open>n' = n \<and> request_heads_agree req' req \<and> req_body req' = req_body req\<close>
proof -
  from eo have h: \<open>n \<le> length raw\<close> \<open>profile_complete (take n raw)\<close> \<open>parses_request (normalise (lenient es_profile_config) (take n raw)) req\<close>
    unfolding expected_outcome_complete_iff by simp_all
  have cmp: \<open>(\<exists>e. take n' raw = take n raw @ e) \<or> (\<exists>e. take n raw = take n' raw @ e)\<close>
  proof (cases \<open>n \<le> n'\<close>)
    case True
    have a: \<open>take n (take n' raw) = take n raw\<close> using True by (simp add: min_absorb1)
    show ?thesis by (rule disjI1, rule exI[of _ \<open>drop n (take n' raw)\<close>], rule sym, rule append_take_drop_id[of n \<open>take n' raw\<close>, unfolded a])
  next
    case False
    have a: \<open>take n' (take n raw) = take n' raw\<close> using False by (simp add: min_absorb2)
    show ?thesis by (rule disjI2, rule exI[of _ \<open>drop n' (take n raw)\<close>], rule sym, rule append_take_drop_id[of n' \<open>take n raw\<close>, unfolded a])
  qed
  from peer_complete_agrees[OF h(2) h(3) pc cmp] have eq: \<open>take n' raw = take n raw\<close> and ha: \<open>request_heads_agree req' req\<close> and bd: \<open>req_body req' = req_body req\<close> by simp_all
  have \<open>length (take n' raw) = length (take n raw)\<close> by (rule arg_cong[OF eq])
  then have \<open>n' = n\<close> using le h(1) by simp
  with ha bd show ?thesis by simp
qed

theorem boundary_unambiguous:
  assumes \<open>expected_outcome raw = Outcome_complete n req\<close> \<open>peer_reads s raw (Peer_complete n' req')\<close>
  shows \<open>n' = n \<and> req_body req' = req_body req\<close>
proof -
  from assms(2) have \<open>n' \<le> length raw\<close> \<open>peer_complete s (take n' raw) req'\<close> unfolding peer_reads_def by simp_all
  from peer_first_request[OF assms(1) this] show ?thesis by simp
qed

theorem head_agrees:
  assumes \<open>expected_outcome raw = Outcome_complete n req\<close> \<open>peer_reads s raw (Peer_complete n' req')\<close>
  shows \<open>request_heads_agree req' req\<close>
proof -
  from assms(2) have \<open>n' \<le> length raw\<close> \<open>peer_complete s (take n' raw) req'\<close> unfolding peer_reads_def by simp_all
  from peer_first_request[OF assms(1) this] show ?thesis by simp
qed

theorem no_desync_by_waiting:
  assumes eo: \<open>expected_outcome raw = Outcome_complete n req\<close>
  shows \<open>\<not> peer_reads s raw Peer_wait\<close>
proof
  assume w: \<open>peer_reads s raw Peer_wait\<close>
  then obtain ext req' where ne: \<open>ext \<noteq> []\<close> and pc: \<open>peer_complete s (raw @ ext) req'\<close> unfolding peer_reads_def by auto
  from eo have h: \<open>n \<le> length raw\<close> \<open>profile_complete (take n raw)\<close> \<open>parses_request (normalise (lenient es_profile_config) (take n raw)) req\<close>
    unfolding expected_outcome_complete_iff by simp_all
  have cmp: \<open>\<exists>e. raw @ ext = take n raw @ e\<close> by (rule exI[of _ \<open>drop n raw @ ext\<close>]) simp
  from peer_complete_agrees[OF h(2) h(3) pc disjI1[OF cmp]]
  have \<open>raw @ ext = take n raw\<close> by simp
  then have \<open>length (raw @ ext) = length (take n raw)\<close> by (rule arg_cong)
  moreover have \<open>0 < length ext\<close> using ne by simp
  ultimately show False using h(1) by simp
qed

theorem no_early_completion:
  assumes inc: \<open>expected_outcome raw = Outcome_incomplete\<close>
  shows \<open>\<not> peer_reads s raw (Peer_complete n' req')\<close>
proof
  assume pr: \<open>peer_reads s raw (Peer_complete n' req')\<close>
  then have le: \<open>n' \<le> length raw\<close> and pc: \<open>peer_complete s (take n' raw) req'\<close> unfolding peer_reads_def by simp_all
  from inc have \<open>profile_incomplete raw\<close> unfolding expected_outcome_incomplete_iff .
  then obtain ext where ne: \<open>ext \<noteq> []\<close> and pe: \<open>profile_complete (raw @ ext)\<close> unfolding profile_incomplete_def by blast
  from profile_complete_complete[OF pe] obtain req where pq: \<open>parses_request (normalise (lenient es_profile_config) (raw @ ext)) req\<close>
    unfolding complete_request_def by blast
  have cmp: \<open>\<exists>e. raw @ ext = take n' raw @ e\<close> by (rule exI[of _ \<open>drop n' raw @ ext\<close>]) simp
  from peer_complete_agrees[OF pe pq pc disjI2[OF cmp]]
  have \<open>take n' raw = raw @ ext\<close> by simp
  then have \<open>length (take n' raw) = length (raw @ ext)\<close> by (rule arg_cong)
  with le ne show False by simp
qed

subsection \<open>Sequences of requests\<close>

text \<open>
  @{text \<open>es_chain rs raw\<close>}: Elasticsearch reads the requests @{text rs} one after the other; @{text \<open>peer_chain ps rs' raw\<close>}: a peer, with a script @{text \<open>ps i\<close>} for the @{text i}-th request, reads the
  requests @{text \<open>rs'\<close>}. The statements say that the peer's requests are Elasticsearch's, as far as both go, that the peer cannot wait at the point where Elasticsearch has a request, and that it cannot
  complete a request where Elasticsearch needs more octets.
\<close>

theorem sequence_boundaries_agree:
  assumes \<open>es_chain rs raw\<close> \<open>peer_chain ps rs' raw\<close> \<open>i < length rs\<close> \<open>i < length rs'\<close>
  shows \<open>request_agree (rs ! i) (rs' ! i)\<close>
  using assms
proof (induction rs' arbitrary: rs ps raw i)
  case Nil
  then show ?case by simp
next
  case (Cons r1 rs'')
  obtain n1 q1 where r1: \<open>r1 = (n1, q1)\<close> by (cases r1)
  from Cons.prems(1) obtain n0 q0 rs0 where rs: \<open>rs = (n0, q0) # rs0\<close> and eo: \<open>expected_outcome raw = Outcome_complete n0 q0\<close> and ec: \<open>es_chain rs0 (drop n0 raw)\<close>
    using Cons.prems(3) by (cases rs; auto elim: es_chain.cases)
  from Cons.prems(2) r1 have pr: \<open>peer_reads (ps 0) raw (Peer_complete n1 q1)\<close> and pc: \<open>peer_chain (\<lambda>k. ps (Suc k)) rs'' (drop n1 raw)\<close>
    by (auto elim: peer_chain.cases)
  from boundary_unambiguous[OF eo pr] have n: \<open>n1 = n0\<close> and b: \<open>req_body q1 = req_body q0\<close> by simp_all
  show ?case
  proof (cases i)
    case 0
    with rs r1 n b show ?thesis unfolding request_agree_def by simp
  next
    case (Suc j)
    have \<open>request_agree (rs0 ! j) (rs'' ! j)\<close>
      by (rule Cons.IH[OF ec _ _ _], use pc n Cons.prems(3,4) Suc rs in simp_all)
    with rs r1 Suc show ?thesis by simp
  qed
qed

theorem sequence_no_wait:
  assumes \<open>es_chain rs raw\<close> \<open>peer_chain ps rs' raw\<close> \<open>length rs' < length rs\<close>
  shows \<open>\<not> peer_reads (ps (length rs')) (drop (sum_list (map fst rs')) raw) Peer_wait\<close>
  using assms
proof (induction rs' arbitrary: rs ps raw)
  case Nil
  from Nil.prems(3) obtain n0 q0 rs0 where rs: \<open>rs = (n0, q0) # rs0\<close> by (cases rs) auto
  with Nil.prems(1) have \<open>expected_outcome raw = Outcome_complete n0 q0\<close> by (auto elim: es_chain.cases)
  from no_desync_by_waiting[OF this] show ?case by simp
next
  case (Cons r1 rs'')
  obtain n1 q1 where r1: \<open>r1 = (n1, q1)\<close> by (cases r1)
  from Cons.prems(1) obtain n0 q0 rs0 where rs: \<open>rs = (n0, q0) # rs0\<close> and eo: \<open>expected_outcome raw = Outcome_complete n0 q0\<close> and ec: \<open>es_chain rs0 (drop n0 raw)\<close>
    using Cons.prems(3) by (cases rs; auto elim: es_chain.cases)
  from Cons.prems(2) r1 have pr: \<open>peer_reads (ps 0) raw (Peer_complete n1 q1)\<close> and pc: \<open>peer_chain (\<lambda>k. ps (Suc k)) rs'' (drop n1 raw)\<close>
    by (auto elim: peer_chain.cases)
  from boundary_unambiguous[OF eo pr] have n: \<open>n1 = n0\<close> by simp
  have len: \<open>length rs'' < length rs0\<close> using Cons.prems(3) rs by simp
  from Cons.IH[OF ec pc[unfolded n] len] show ?case using r1 n by (simp add: drop_drop add.commute)
qed

theorem sequence_no_early_completion:
  assumes \<open>es_chain rs raw\<close> \<open>expected_outcome (drop (sum_list (map fst rs)) raw) = Outcome_incomplete\<close> \<open>peer_chain ps rs' raw\<close>
  shows \<open>length rs' \<le> length rs\<close>
  using assms
proof (induction rs arbitrary: rs' ps raw)
  case Nil
  show ?case
  proof (cases rs')
    case Nil
    then show ?thesis by simp
  next
    case (Cons r1 rs'')
    obtain n1 q1 where r1: \<open>r1 = (n1, q1)\<close> by (cases r1)
    from Nil.prems(3) Cons r1 have \<open>peer_reads (ps 0) raw (Peer_complete n1 q1)\<close> by (auto elim: peer_chain.cases)
    moreover have \<open>expected_outcome raw = Outcome_incomplete\<close> using Nil.prems(2) by simp
    ultimately show ?thesis using no_early_completion by blast
  qed
next
  case (Cons r0 rs0)
  obtain n0 q0 where r0: \<open>r0 = (n0, q0)\<close> by (cases r0)
  from Cons.prems(1) r0 have eo: \<open>expected_outcome raw = Outcome_complete n0 q0\<close> and ec: \<open>es_chain rs0 (drop n0 raw)\<close>
    by (auto elim: es_chain.cases)
  show ?case
  proof (cases rs')
    case Nil
    then show ?thesis by simp
  next
    case (Cons r1 rs'')
    obtain n1 q1 where r1: \<open>r1 = (n1, q1)\<close> by (cases r1)
    from Cons.prems(3) Cons r1 have pr: \<open>peer_reads (ps 0) raw (Peer_complete n1 q1)\<close> and pc: \<open>peer_chain (\<lambda>k. ps (Suc k)) rs'' (drop n1 raw)\<close>
      by (auto elim: peer_chain.cases)
    from boundary_unambiguous[OF eo pr] have n: \<open>n1 = n0\<close> by simp
    have inc: \<open>expected_outcome (drop (sum_list (map fst rs0)) (drop n0 raw)) = Outcome_incomplete\<close>
      using Cons.prems(2) r0 by (simp add: drop_drop add.commute)
    from Cons.IH[OF ec inc pc[unfolded n]] show ?thesis using Cons by simp
  qed
qed

subsection \<open>Disagreement between two peers implies that Elasticsearch rejects\<close>

text \<open>
  The corollary of T1, T2 and T2': two permitted peers can only disagree about the framing of a stream that Elasticsearch classifies as malformed (that it rejects, and never forwards or acts upon).
  Two outcomes @{text \<open>framing_disagree\<close>} when
  \<^item> both are complete, with a different number of raw octets or a different body (the body is what framing decides; the heads agree with Elasticsearch's up to runs of SP by T1b, so they need not be
    compared here), or
  \<^item> one is complete and the other waits for more octets (the second would then pair the next octets with the wrong request).
  A rejection against a completion is NOT a disagreement: a rejecting peer closes the connection (or answers with an error and stops reading the stream), so it never takes a different request boundary;
  what a peer that rejects does with the octets it has already consumed is outside the model, which is about requests that are read. Two rejections, or two waits, do not disagree either.
\<close>

definition framing_disagree :: \<open>peer_outcome \<Rightarrow> peer_outcome \<Rightarrow> bool\<close> where
  \<open>framing_disagree o1 o2 \<longleftrightarrow>
    (case (o1, o2) of
       (Peer_complete n1 q1, Peer_complete n2 q2) \<Rightarrow> \<not> request_agree (n1, q1) (n2, q2)
     | (Peer_complete _ _, Peer_wait) \<Rightarrow> True
     | (Peer_wait, Peer_complete _ _) \<Rightarrow> True
     | _ \<Rightarrow> False)\<close>

theorem framing_disagreement_implies_es_rejects:
  assumes \<open>peer_reads s1 raw o1\<close> \<open>peer_reads s2 raw o2\<close> \<open>framing_disagree o1 o2\<close>
  shows \<open>expected_outcome raw = Outcome_malformed\<close>
proof (cases \<open>expected_outcome raw\<close>)
  case (Outcome_complete n req)
  have w: \<open>\<And>s. \<not> peer_reads s raw Peer_wait\<close> by (rule no_desync_by_waiting[OF Outcome_complete])
  have c: \<open>\<And>s n' q'. peer_reads s raw (Peer_complete n' q') \<Longrightarrow> n' = n \<and> req_body q' = req_body req\<close> by (rule boundary_unambiguous[OF Outcome_complete])
  show ?thesis using assms(1,2,3) w c by (cases o1; cases o2) (auto simp: framing_disagree_def request_agree_def dest: c)
next
  case Outcome_incomplete
  have nc: \<open>\<And>s n' q'. \<not> peer_reads s raw (Peer_complete n' q')\<close> by (rule no_early_completion[OF Outcome_incomplete])
  show ?thesis using assms(1,2,3) nc by (cases o1; cases o2) (auto simp: framing_disagree_def)
next
  case Outcome_malformed
  then show ?thesis .
qed

text \<open>
  The sequence version. Two peers, with arbitrary and independent scripts at every request, read chains of requests from the same stream. If they disagree at some position, or if one has a request
  where the other waits, then Elasticsearch, reading the same stream request by request (@{text es_chain}), reaches a point at which it classifies the rest of the stream as malformed.
  The point is reached after Elasticsearch has read the requests @{text rs0}: before it, all three agree.
\<close>

lemma es_first_step_agreement:
  assumes \<open>peer_reads s1 raw (Peer_complete n1 q1)\<close> \<open>peer_reads s2 raw (Peer_complete n2 q2)\<close>
  shows \<open>expected_outcome raw = Outcome_malformed \<or> (\<exists>q0. expected_outcome raw = Outcome_complete n1 q0 \<and> n2 = n1 \<and> req_body q1 = req_body q0 \<and> req_body q2 = req_body q0)\<close>
proof (cases \<open>expected_outcome raw\<close>)
  case (Outcome_complete n req)
  from boundary_unambiguous[OF Outcome_complete assms(1)] boundary_unambiguous[OF Outcome_complete assms(2)]
  show ?thesis using Outcome_complete by auto
next
  case Outcome_incomplete
  with no_early_completion[OF this] assms(1) show ?thesis by blast
next
  case Outcome_malformed
  then show ?thesis by simp
qed

theorem chain_disagreement_implies_es_rejects:
  assumes \<open>peer_chain ps1 rs1 raw\<close> \<open>peer_chain ps2 rs2 raw\<close> \<open>i < length rs1\<close> \<open>i < length rs2\<close> \<open>\<not> request_agree (rs1 ! i) (rs2 ! i)\<close>
  shows \<open>\<exists>rs0. es_chain rs0 raw \<and> expected_outcome (drop (sum_list (map fst rs0)) raw) = Outcome_malformed\<close>
  using assms
proof (induction rs1 arbitrary: rs2 ps1 ps2 raw i)
  case Nil
  then show ?case by simp
next
  case (Cons r1 rs1')
  obtain n1 q1 where r1: \<open>r1 = (n1, q1)\<close> by (cases r1)
  from Cons.prems(4) obtain r2 rs2' where rs2: \<open>rs2 = r2 # rs2'\<close> by (cases rs2) auto
  obtain n2 q2 where r2: \<open>r2 = (n2, q2)\<close> by (cases r2)
  from Cons.prems(1) r1 have p1: \<open>peer_reads (ps1 0) raw (Peer_complete n1 q1)\<close> and c1: \<open>peer_chain (\<lambda>k. ps1 (Suc k)) rs1' (drop n1 raw)\<close>
    by (auto elim: peer_chain.cases)
  from Cons.prems(2) rs2 r2 have p2: \<open>peer_reads (ps2 0) raw (Peer_complete n2 q2)\<close> and c2: \<open>peer_chain (\<lambda>k. ps2 (Suc k)) rs2' (drop n2 raw)\<close>
    by (auto elim: peer_chain.cases)
  from es_first_step_agreement[OF p1 p2] show ?case
  proof
    assume \<open>expected_outcome raw = Outcome_malformed\<close>
    then show ?thesis by (intro exI[of _ \<open>[]\<close>]) (simp add: es_chain.intros)
  next
    assume \<open>\<exists>q0. expected_outcome raw = Outcome_complete n1 q0 \<and> n2 = n1 \<and> req_body q1 = req_body q0 \<and> req_body q2 = req_body q0\<close>
    then obtain q0 where eo: \<open>expected_outcome raw = Outcome_complete n1 q0\<close> and n: \<open>n2 = n1\<close> and b1: \<open>req_body q1 = req_body q0\<close> and b2: \<open>req_body q2 = req_body q0\<close> by blast
    show ?thesis
    proof (cases i)
      case 0
      with Cons.prems(5) r1 rs2 r2 n b1 b2 show ?thesis unfolding request_agree_def by simp
    next
      case (Suc j)
      from Cons.IH[OF c1 c2[unfolded n] _ _ _, of j] Cons.prems(3,4,5) Suc rs2 r1 r2 n
      obtain rs0
        where \<open>es_chain rs0 (drop n1 raw)\<close> \<open>expected_outcome (drop (sum_list (map fst rs0)) (drop n1 raw)) = Outcome_malformed\<close> by auto
      then show ?thesis
        by (intro exI[of _ \<open>(n1, q0) # rs0\<close>]) (simp add: es_chain.intros(2)[OF eo] drop_drop add.commute)
    qed
  qed
qed

theorem chain_wait_disagreement_implies_es_rejects:
  assumes \<open>peer_chain ps1 rs1 raw\<close> \<open>peer_chain ps2 rs2 raw\<close> \<open>length rs2 < length rs1\<close>
    \<open>peer_reads (ps2 (length rs2)) (drop (sum_list (map fst rs2)) raw) Peer_wait\<close>
  shows \<open>\<exists>rs0. es_chain rs0 raw \<and> expected_outcome (drop (sum_list (map fst rs0)) raw) = Outcome_malformed\<close>
  using assms
proof (induction rs2 arbitrary: rs1 ps1 ps2 raw)
  case Nil
  from Nil.prems(3) obtain r1 rs1' where rs1: \<open>rs1 = r1 # rs1'\<close> by (cases rs1) auto
  obtain n1 q1 where r1: \<open>r1 = (n1, q1)\<close> by (cases r1)
  from Nil.prems(1) rs1 r1 have \<open>peer_reads (ps1 0) raw (Peer_complete n1 q1)\<close> by (auto elim: peer_chain.cases)
  from framing_disagreement_implies_es_rejects[OF this, of \<open>ps2 0\<close> Peer_wait] Nil.prems(4)
  show ?case
    by (intro exI[of _ \<open>[]\<close>]) (simp add: es_chain.intros framing_disagree_def)
next
  case (Cons r2 rs2')
  obtain n2 q2 where r2: \<open>r2 = (n2, q2)\<close> by (cases r2)
  from Cons.prems(3) obtain r1 rs1' where rs1: \<open>rs1 = r1 # rs1'\<close> by (cases rs1) auto
  obtain n1 q1 where r1: \<open>r1 = (n1, q1)\<close> by (cases r1)
  from Cons.prems(1) rs1 r1 have p1: \<open>peer_reads (ps1 0) raw (Peer_complete n1 q1)\<close> and c1: \<open>peer_chain (\<lambda>k. ps1 (Suc k)) rs1' (drop n1 raw)\<close>
    by (auto elim: peer_chain.cases)
  from Cons.prems(2) r2 have p2: \<open>peer_reads (ps2 0) raw (Peer_complete n2 q2)\<close> and c2: \<open>peer_chain (\<lambda>k. ps2 (Suc k)) rs2' (drop n2 raw)\<close>
    by (auto elim: peer_chain.cases)
  from es_first_step_agreement[OF p1 p2] show ?case
  proof
    assume \<open>expected_outcome raw = Outcome_malformed\<close>
    then show ?thesis by (intro exI[of _ \<open>[]\<close>]) (simp add: es_chain.intros)
  next
    assume \<open>\<exists>q0. expected_outcome raw = Outcome_complete n1 q0 \<and> n2 = n1 \<and> req_body q1 = req_body q0 \<and> req_body q2 = req_body q0\<close>
    then obtain q0 where eo: \<open>expected_outcome raw = Outcome_complete n1 q0\<close> and n: \<open>n2 = n1\<close> by blast
    have len: \<open>length rs2' < length rs1'\<close> using Cons.prems(3) rs1 by simp
    have w: \<open>peer_reads (ps2 (Suc (length rs2'))) (drop (sum_list (map fst rs2')) (drop n1 raw)) Peer_wait\<close>
      using Cons.prems(4) r2 n by (simp add: drop_drop add.commute)
    from Cons.IH[OF c1 c2[unfolded n] len w] obtain rs0
      where \<open>es_chain rs0 (drop n1 raw)\<close> \<open>expected_outcome (drop (sum_list (map fst rs0)) (drop n1 raw)) = Outcome_malformed\<close> by auto
    then show ?thesis
      by (intro exI[of _ \<open>(n1, q0) # rs0\<close>]) (simp add: es_chain.intros(2)[OF eo] drop_drop add.commute)
  qed
qed

subsection \<open>The fixed-leniency readings are peer readings (not proved)\<close>

text \<open>
  A fixed leniency (the flags of a fixed leniency, no limits) gives a script with constant choices (@{text script_of_config}). Every request that is complete for the flags
  (with only the MUST rows forced) is read by that peer. This statement is closed with @{command oops}: it is about all messages, and needs the equivalence of the @{text normalise} pipeline with @{text peer_head} for constant scripts and a transfer of every forced row from the raw to the repaired lines (see PEERS.md section 6). T1-T3 do not use it.
\<close>

theorem peer_instance_of_config:
  assumes \<open>cfg = default_config\<lparr>lenient := L, CL_list_of_equal_values := b\<rparr>\<close>
    \<open>complete_request cfg peer_forced msg\<close> \<open>parses_request (normalise (lenient cfg) msg) req\<close>
  shows \<open>peer_complete (script_of_config cfg) msg req\<close>
  oops

end
