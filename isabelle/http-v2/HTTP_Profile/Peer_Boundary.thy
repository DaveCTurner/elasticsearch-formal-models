theory Peer_Boundary
  imports Peer_Body
begin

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
  \<^item> @{text peer_instance_of_config}: every reading of a fixed leniency of the archived development is a peer reading.

  A rejection by the peer is always allowed; nothing is claimed about a stream that Elasticsearch rejects (it closes the connection, and nothing after the rejected octets is read). That the statements
  are restricted to streams the profile accepts is essential: the archived @{text mixed_acceptance_example} is a stream that two permitted peers read with different heads, and that the profile
  does not accept (see theory @{text Peer_Reading}).

  Proof overview, top down.
  \<^enum> Everything rests on @{text Peer_Body.peer_complete_agrees}: if @{text q} is profile-complete and a peer reads a message @{text p} completely, and @{text p} and @{text q} are comparable
    (one a prefix of the other), then @{text \<open>p = q\<close>} with the same body and the same head up to SP runs. Its parts: the head repairs never change the boundary of a profile-complete head
    (@{text Peer_Head_Profile.peer_head_exact}), the framing only looks at things the repairs keep (@{text Peer_Body.framing_invariant}), and the chunked trailer repairs never change the end of a
    profile-accepted chunked body (@{text Peer_Chunked.peer_chunked_agrees}).
  \<^enum> T1/T1b: the peer's message @{text \<open>take n' raw\<close>} and Elasticsearch's @{text \<open>take n raw\<close>} are comparable; hence equal; hence @{text \<open>n' = n\<close>} (@{text peer_first_request}).
  \<^enum> T2: a waiting peer would complete an extension of @{text raw}, which extends Elasticsearch's message, so it would be equal to it, but it is longer.
  \<^enum> T2': Elasticsearch's completion @{text \<open>raw @ ext\<close>} extends the peer's @{text \<open>take n' raw\<close>}, so they are equal, but the first is longer.
  \<^enum> T3: induction on the peer's chain; at each step T1 gives the same @{text n}, hence the same rest of the stream, and the scripts are chosen afresh.
\<close>

subsection \<open>First request\<close>

lemma peer_first_request:
  assumes eo: \<open>expected_outcome raw = Outcome_complete n req\<close> and le: \<open>n' \<le> length raw\<close> and pc: \<open>peer_complete s (take n' raw) req'\<close>
  shows \<open>n' = n \<and> head_agree req' req \<and> req_body req' = req_body req\<close>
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
  from peer_complete_agrees[OF h(2) h(3) pc cmp] have eq: \<open>take n' raw = take n raw\<close> and ha: \<open>head_agree req' req\<close> and bd: \<open>req_body req' = req_body req\<close> by simp_all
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
  shows \<open>head_agree req' req\<close>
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

subsection \<open>The fixed-leniency readings are peer readings (not proved)\<close>

text \<open>
  A fixed leniency (the flags of the archived development, no limits) gives a script with constant choices (@{text script_of_config}). Every request that is complete for the flags
  (with only the MUST rows forced) is read by that peer. This statement is closed with @{command oops}: it is about all messages, and needs the equivalence of the archived
  @{text normalise} pipeline with @{text peer_head} for constant scripts and a transfer of every forced row from the raw to the repaired lines (see PEERS.md section 6). T1-T3 do not use it.
\<close>

theorem peer_instance_of_config:
  assumes \<open>cfg = default_config\<lparr>lenient := L, CL_list_of_equal_values := b\<rparr>\<close>
    \<open>complete_request cfg peer_forced msg\<close> \<open>parses_request (normalise (lenient cfg) msg) req\<close>
  shows \<open>peer_complete (script_of_config cfg) msg req\<close>
  oops

end
