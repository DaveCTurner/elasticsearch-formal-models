theory Peer_Boundary_Statements
  imports Peer_Reading
begin

section \<open>The anti-smuggling statements (stated, not yet proved)\<close>

text \<open>
  Every statement of this theory is closed with @{command oops}: it is checked for syntax and types and is \<^emph>\<open>not proved\<close> (the proofs are stage S3, phase 2). The statements are for every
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
\<close>

subsection \<open>Heads agree up to runs of spaces\<close>

fun sp_squash :: \<open>octet list \<Rightarrow> octet list\<close> where
  \<open>sp_squash (a # b # r) = (if a = sp_octet \<and> b = sp_octet then sp_squash (b # r) else a # sp_squash (b # r))\<close>
| \<open>sp_squash r = r\<close>

definition head_agree :: \<open>http_request \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>head_agree a b \<longleftrightarrow>
    req_method a = req_method b \<and> req_target a = req_target b \<and> req_version a = req_version b \<and>
    list_all2 (\<lambda>x y. fst x = fst y \<and> sp_squash (snd x) = sp_squash (snd y)) (req_fields a) (req_fields b)\<close>

subsection \<open>First request\<close>

theorem boundary_unambiguous:
  assumes \<open>expected_outcome raw = Outcome_complete n req\<close> \<open>peer_reads s raw (Peer_complete n' req')\<close>
  shows \<open>n' = n \<and> req_body req' = req_body req\<close>
  oops

theorem head_agrees:
  assumes \<open>expected_outcome raw = Outcome_complete n req\<close> \<open>peer_reads s raw (Peer_complete n' req')\<close>
  shows \<open>head_agree req req'\<close>
  oops

theorem no_desync_by_waiting:
  assumes \<open>expected_outcome raw = Outcome_complete n req\<close>
  shows \<open>\<not> peer_reads s raw Peer_wait\<close>
  oops

theorem no_early_completion:
  assumes \<open>expected_outcome raw = Outcome_incomplete\<close>
  shows \<open>\<not> peer_reads s raw (Peer_complete n' req')\<close>
  oops

subsection \<open>Sequences of requests\<close>

text \<open>
  @{text \<open>es_chain rs raw\<close>}: Elasticsearch reads the requests @{text rs} one after the other; @{text \<open>peer_chain ps rs' raw\<close>}: a peer, with a script @{text \<open>ps i\<close>} for the @{text i}-th request, reads the
  requests @{text \<open>rs'\<close>}. The statements say that the peer's requests are Elasticsearch's, as far as both go, that the peer cannot wait at the point where Elasticsearch has a request, and that it cannot
  complete a request where Elasticsearch needs more octets.
\<close>

theorem sequence_boundaries_agree:
  assumes \<open>es_chain rs raw\<close> \<open>peer_chain ps rs' raw\<close> \<open>i < length rs\<close> \<open>i < length rs'\<close>
  shows \<open>request_agree (rs ! i) (rs' ! i)\<close>
  oops

theorem sequence_no_wait:
  assumes \<open>es_chain rs raw\<close> \<open>peer_chain ps rs' raw\<close> \<open>length rs' < length rs\<close>
  shows \<open>\<not> peer_reads (ps (length rs')) (drop (sum_list (map fst rs')) raw) Peer_wait\<close>
  oops

theorem sequence_no_early_completion:
  assumes \<open>es_chain rs raw\<close> \<open>expected_outcome (drop (sum_list (map fst rs)) raw) = Outcome_incomplete\<close> \<open>peer_chain ps rs' raw\<close>
  shows \<open>length rs' \<le> length rs\<close>
  oops

subsection \<open>The fixed-leniency readings are peer readings\<close>

text \<open>
  A fixed leniency (the flags of the archived development, no limits) gives a script with constant choices (@{text script_of_config}). Every request that is complete for the flags
  (with only the MUST rows forced) is read by that peer.
\<close>

theorem peer_instance_of_config:
  assumes \<open>cfg = default_config\<lparr>lenient := L, CL_list_of_equal_values := b\<rparr>\<close>
    \<open>complete_request cfg peer_forced msg\<close> \<open>parses_request (normalise (lenient cfg) msg) req\<close>
  shows \<open>peer_complete (script_of_config cfg) msg req\<close>
  oops

end
