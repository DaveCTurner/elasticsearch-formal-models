theory Contract_Statement
  imports Netty_Model.Netty_Http_Object_Decoder HTTP_Profile.Expected_Outcome HTTP_Profile.Peer_Reading
begin

section \<open>The decoder contract (stage S5, statements only)\<close>

text \<open>
  \<^bold>\<open>What is stated.\<close> Elasticsearch feeds the bytes it reads from a socket, in arbitrary pieces (``reads''), to Netty's
  @{verbatim \<open>HttpRequestDecoder\<close>}. The profile (theory @{text Expected_Outcome}) says, for a stream of octets, whether it starts
  with a complete request, is the prefix of one, or is malformed: @{const expected_outcome}. The \<^emph>\<open>contract\<close> says that, for every way to cut the
  stream into reads, the objects the decoder emits are exactly what the profile says, so that Netty and any other profile-conforming
  peer agree on where each request starts and ends and on what it says (the anti-smuggling theorem of stage S3 is about the profile only).

  \<^bold>\<open>Nothing is proved here.\<close> Every statement is closed with @{command oops}. The sanity lemmas at the end that do have proofs
  show the statements are not vacuous. See CONTRACT.md for a reviewer's guide and theory @{text Assumptions} for the premises.

  \<^bold>\<open>Layout.\<close>
  \<^enum> The decoder as used (fixes, configuration), segmentations, @{text within_limits}.
  \<^enum> The abstraction from netty objects to profile requests: @{text group_objects}, @{text decoded_request}.
  \<^enum> The profile side: @{text profile_stream} (the requests of a pipelined stream and how it ends), @{text message_matches}.
  \<^enum> The contract for one request (@{text contract_first}) and for a stream of requests (@{text decoder_agrees}).
  \<^enum> Per-class sub-statements, segmentation independence, restart, and the implication.
  \<^enum> The leading-CRLF caveat.
  \<^enum> Sanity instances, and the divergence streams found while stating the contract (D1-D3 resolved by narrowing the profile, AF-27 to AF-29; D4 is the safety/liveness split).
\<close>

subsection \<open>The decoder as used\<close>

text \<open>
  \<^bold>\<open>Fixes.\<close> The contract is about the decoder with all twelve assumed fixes switched on (AF-03, 06, 07, 08, 09, 18, 19, 22, 24, 25, 26, 31):
  each repairs a place where Netty as shipped accepts something the profile rejects, or reads it differently
  (see Netty_Model/NETTY_DIFFS.md and HTTP_Profile/PROFILE.md). AF-18(a), the CR at the length limit, only matters at the limits, which are out of scope;
  it is on so that the decoder equals the unfixed one except for the other ten. Which Netty features stay as shipped (e.g. AF-18(b),
  the cumulative skip of leading control octets, is not modelled as fixed) is listed in CONTRACT.md.

  \<^bold>\<open>Configuration.\<close> ES builds @{verbatim \<open>new HttpRequestDecoder(maxInitialLine, maxHeader, maxChunk)\<close>}
  (Netty4HttpServerTransport.java L394-398): every other option has Netty's default (HttpDecoderConfig.java L28-38).
\<close>

definition contract_fixes :: netty_assumed_fixes where
  \<open>contract_fixes = netty_all_assumed_fixes\<close>

definition es_decoder_config :: netty_decoder_config where
  \<open>es_decoder_config = netty_elasticsearch_decoder_config\<close>

text \<open>
  A \<^emph>\<open>read\<close> is a non-empty piece of the stream (Netty is never called with an empty buffer: a read of zero bytes does not reach @{verbatim \<open>decode\<close>});
  a \<^emph>\<open>segmentation\<close> of a stream is a list of reads that concatenates to it. @{text \<open>input_ended\<close>} says whether the
  peer has closed its sending side after the last read (@{verbatim \<open>channelInactive\<close>} / @{verbatim \<open>channelInputClosed\<close>}, @{const netty_channel_input_closed},
  which runs @{verbatim \<open>decodeLast\<close>}). End of input is part of the contract: both values are quantified over.
\<close>

definition is_segmentation :: \<open>string list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>is_segmentation segs raw \<longleftrightarrow> concat segs = raw \<and> [] \<notin> set segs\<close>

definition decode_reads :: \<open>netty_decoder_config \<Rightarrow> string list \<Rightarrow> bool \<Rightarrow> netty_http_object list\<close> where
  \<open>decode_reads cfg reads input_ended = netty_decode_segments contract_fixes cfg reads input_ended\<close>

subsection \<open>Limits\<close>

text \<open>
  \<^bold>\<open>within_limits.\<close> The profile has no length limits; Netty has three (maxInitialLineLength 4096, maxHeaderSize 16384, maxChunkSize 8192 for ES).
  The contract is claimed only for streams on which the limits have no effect. Stated precisely and semantically: a stream is within limits when,
  for every segmentation and either end-of-input flag, the decoder with ES's limits and the decoder with the two \<^emph>\<open>failing\<close> limits (initial line, header size) removed
  emit the same objects. The chunk limit is kept in both: it never fails a message, it only splits content objects
  (HttpObjectDecoder.java, READ_CHUNKED_CONTENT, @{verbatim \<open>int toRead = Math.min(chunkSize, maxChunkSize)\<close>}), and the abstraction below merges those objects.
  A purely syntactic sufficient condition (every line within 4096, the head within 16384) is an open item (CONTRACT.md).
\<close>

definition unlimited_config :: netty_decoder_config where
  \<open>unlimited_config = es_decoder_config\<lparr> netty_config_max_initial_line_length := 2 ^ 64, netty_config_max_header_size := 2 ^ 64 \<rparr>\<close>

definition within_limits :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>within_limits raw \<longleftrightarrow>
    (\<forall>segs ended. is_segmentation segs raw \<longrightarrow> decode_reads es_decoder_config segs ended = decode_reads unlimited_config segs ended)\<close>

subsection \<open>From netty objects to requests\<close>

text \<open>
  The decoder emits a stream of objects: a request object (@{typ netty_http_request}: method, uri, version, headers, decoder result), then zero or more content objects,
  then a last-content object (data, trailers, decoder result) (HttpObjectDecoder.java: @{verbatim \<open>invalidMessage\<close>}, @{verbatim \<open>invalidChunk\<close>}).
  Where the content is cut into objects depends on the reads (a Content-Length body is delivered per read; the last bytes may travel in the last-content object;
  chunks are cut at maxChunkSize), so contract and independence are stated on \<^emph>\<open>decoded messages\<close>: a request object together with all its data, merged,
  and the trailers and result of its last-content object (this is the archive's @{text netty_coalesce} idea).
  A \<^emph>\<open>failure\<close> is a request object with a failure result (a bad head), or a last-content object with a failure result (a bad chunk or trailer): in both the
  decoder enters BAD_MESSAGE and discards everything after (HttpObjectDecoder.java L553-557), so nothing follows a failure.
  A message is \<^emph>\<open>complete\<close> when its head did not fail and its last-content object is a success: it is the one marker of a finished request
  (@{verbatim \<open>LastHttpContent\<close>}; a failed chunk also produces a @{verbatim \<open>LastHttpContent\<close>} object but with a failure result, so the result must be looked at).
\<close>

record decoded_message =
  dm_head :: netty_http_request
  dm_data :: \<open>octet list\<close>
  dm_trailers :: netty_headers
  dm_last :: \<open>netty_decoder_result option\<close>

primrec group_aux :: \<open>decoded_message option \<Rightarrow> netty_http_object list \<Rightarrow> decoded_message list\<close> where
  \<open>group_aux cur [] = (case cur of None \<Rightarrow> [] | Some m \<Rightarrow> [m])\<close>
| \<open>group_aux cur (obj # r) =
    (case obj of
       Netty_http_request_object h \<Rightarrow>
         (case cur of None \<Rightarrow> [] | Some m \<Rightarrow> [m]) @
           group_aux (Some \<lparr> dm_head = h, dm_data = [], dm_trailers = [], dm_last = None \<rparr>) r
     | Netty_http_content_object d \<Rightarrow> group_aux (map_option (\<lambda>m. m\<lparr> dm_data := dm_data m @ d \<rparr>) cur) r
     | Netty_last_http_content_object d t res \<Rightarrow>
         (case cur of
            None \<Rightarrow> group_aux None r
          | Some m \<Rightarrow> m\<lparr> dm_data := dm_data m @ d, dm_trailers := t, dm_last := Some res \<rparr> # group_aux None r))\<close>

definition group_objects :: \<open>netty_http_object list \<Rightarrow> decoded_message list\<close> where
  \<open>group_objects objs = group_aux None objs\<close>

text \<open>An object stream is well shaped if it does not start with content (data is only ever emitted after a request object).\<close>

definition objects_well_shaped :: \<open>netty_http_object list \<Rightarrow> bool\<close> where
  \<open>objects_well_shaped objs = (case objs of Netty_http_request_object _ # _ \<Rightarrow> True | [] \<Rightarrow> True | _ \<Rightarrow> False)\<close>

text \<open>
  \<^bold>\<open>decoded_request.\<close> The profile's request record @{typ http_request} (method, target, version, field lines, body) read off a decoded message:
  method, uri and version text from the request line, the header list with names turned from bytes to octets, and the merged data as body.
  For a chunked request the data is the \<^emph>\<open>decoded\<close> content, whereas the profile's @{const req_body} is the raw chunk-encoded body; @{text message_matches} below accounts for that.
\<close>

definition decoded_fields :: \<open>netty_headers \<Rightarrow> (octet list \<times> octet list) list\<close> where
  \<open>decoded_fields hs = map (\<lambda>(n, v). (map netty_octet_of_byte n, v)) hs\<close>

definition decoded_request :: \<open>decoded_message \<Rightarrow> http_request\<close> where
  \<open>decoded_request dm =
    \<lparr> req_method = netty_rl_method (netty_req_line (dm_head dm)), req_target = netty_rl_uri (netty_req_line (dm_head dm)),
      req_version = netty_hv_text (netty_rl_version (netty_req_line (dm_head dm))),
      req_fields = decoded_fields (netty_req_headers (dm_head dm)), req_body = dm_data dm \<rparr>\<close>

definition dm_failure :: \<open>decoded_message \<Rightarrow> netty_exception option\<close> where
  \<open>dm_failure dm =
    (case netty_req_result (dm_head dm) of
       Netty_decoder_failure e \<Rightarrow> Some e
     | Netty_decoder_success \<Rightarrow> (case dm_last dm of Some (Netty_decoder_failure e) \<Rightarrow> Some e | _ \<Rightarrow> None))\<close>

definition dm_complete :: \<open>decoded_message \<Rightarrow> bool\<close> where
  \<open>dm_complete dm \<longleftrightarrow> netty_req_result (dm_head dm) = Netty_decoder_success \<and> dm_last dm = Some Netty_decoder_success\<close>

definition msgs_of :: \<open>string list \<Rightarrow> bool \<Rightarrow> decoded_message list\<close> where
  \<open>msgs_of segs ended = group_objects (decode_reads es_decoder_config segs ended)\<close>

text \<open>Examples of the abstraction (each computed with the real decoder).\<close>

lemma decoded_request_example_get:
  \<open>map decoded_request (msgs_of [''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ crlf_s] False) = [mk_req ''GET'' ''/'' ''HTTP/1.1'' [(''Host'', ''a'')] []]\<close>
  by eval

lemma decoded_request_example_content_length_split:
  \<open>map decoded_request (msgs_of [''POST /p HTTP/1.1'' @ crlf_s @ ''Content-Length: 3'' @ crlf_s @ crlf_s @ ''a'', ''bc''] False) =
    [mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Content-Length'', ''3'')] ''abc'']\<close>
  by eval

lemma decoded_request_example_chunked_is_decoded_content:
  \<open>map decoded_request (msgs_of [''POST /p HTTP/1.1'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''3'' @ crlf_s @ ''abc'' @ crlf_s @ ''0'' @ crlf_s @ crlf_s] False) =
    [mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Transfer-Encoding'', ''chunked'')] ''abc'']\<close>
  by eval

lemma decoded_request_example_failure:
  \<open>map dm_failure (msgs_of [''GET / HTTP/1.2'' @ crlf_s @ crlf_s] False) \<noteq> [None]\<close>
  by eval

subsection \<open>The profile side\<close>

text \<open>
  \<^bold>\<open>Pipelined streams.\<close> @{text profile_stream} iterates @{const expected_outcome}: the requests the profile reads from the start of the stream, one after the other
  (each @{text \<open>Outcome_complete n req\<close>} consumes @{text n} raw octets, leading empty lines included), and how the stream ends: with an
  incomplete request (or nothing: the empty stream is incomplete), or with a malformed one. (HTTP_Profile.Peer_Reading has the equivalent chain @{text es_chain};
  it is not importable into this session at the moment, see CONTRACT.md.) The fuel is the number of octets plus one: every request consumes an octet.
\<close>

primrec profile_messages :: \<open>nat \<Rightarrow> octet list \<Rightarrow> http_request list \<times> outcome\<close> where
  \<open>profile_messages 0 raw = ([], Outcome_incomplete)\<close>
| \<open>profile_messages (Suc n) raw =
    (case expected_outcome raw of
       Outcome_complete k req \<Rightarrow> (case profile_messages n (drop k raw) of (reqs, term) \<Rightarrow> (req # reqs, term))
     | other \<Rightarrow> ([], other))\<close>

definition profile_stream :: \<open>octet list \<Rightarrow> http_request list \<times> outcome\<close> where
  \<open>profile_stream raw = profile_messages (length raw + 1) raw\<close>

text \<open>
  \<^bold>\<open>message_matches\<close> relates a decoded message to the request the profile read. RFC 9112 section 6.3 (message body length), 7.1 (chunked coding):
  \<^item> the message is complete and not failed (@{const dm_complete});
  \<^item> method, target, version and field lines are equal (@{const decoded_fields} turns Netty's byte names into octets);
  \<^item> the body: for Content-Length framing, no body, the data equals the profile's body (for no body, both are empty). For chunked framing, the profile's body is the raw chunked body and the
    data is its decoding (@{const chunked_body_decodes}, RFC 9112 section 7.1);
  \<^item> trailers: for chunked framing the netty trailers are the profile's trailer fields (@{text trailer_agrees}) except those that Netty drops
    (Content-Length, Transfer-Encoding, Trailer: HttpObjectDecoder.java, @{verbatim \<open>isPermittedTrailingHeader\<close>}); otherwise there are none.
\<close>

definition trailer_agrees :: \<open>octet list \<Rightarrow> netty_headers \<Rightarrow> bool\<close> where
  \<open>trailer_agrees raw nt \<longleftrightarrow>
    (\<exists>lines fields.
       raw = concat (map (\<lambda>l. l @ crlf_s) lines) \<and> list_all2 parses_field_line lines fields \<and>
       decoded_fields nt =
         filter (\<lambda>f. \<not> (ci_equal (fst f) ''Content-Length'' \<or> ci_equal (fst f) ''Transfer-Encoding'' \<or> ci_equal (fst f) ''Trailer'')) fields)\<close>

definition message_matches :: \<open>decoded_message \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>message_matches dm req \<longleftrightarrow>
    dm_complete dm \<and>
    req_method (decoded_request dm) = req_method req \<and> req_target (decoded_request dm) = req_target req \<and>
    req_version (decoded_request dm) = req_version req \<and> req_fields (decoded_request dm) = req_fields req \<and>
    (case body_framing es_profile_config req of
       Chunked_framing \<Rightarrow> (\<exists>trailer. chunked_body_decodes (req_body req) (dm_data dm) trailer \<and> trailer_agrees trailer (dm_trailers dm))
     | _ \<Rightarrow> dm_data dm = req_body req \<and> dm_trailers dm = [])\<close>

subsection \<open>The contract\<close>

text \<open>
  \<^bold>\<open>How the stream ends, per case.\<close> Let @{text \<open>(reqs, term) = profile_stream raw\<close>} and @{text msgs} the decoded messages.
  \<^enum> \<^bold>\<open>(a) complete.\<close> The first @{text \<open>length reqs\<close>} messages exist, each @{const message_matches} the corresponding profile request, in order.
  \<^enum> \<^bold>\<open>(b) malformed.\<close> What follows the complete messages is at most one message, and it is not complete: no request is delivered whole that the profile
    calls malformed (safety; this is what the boundary theorem needs). Whether the failure is \<^emph>\<open>reported\<close> is a liveness question: Netty only validates
    a line once its terminator arrives, whereas the profile calls a stream malformed as soon as no extension can repair it. For that see @{text contract_malformed_reported}.
    If the decoder does report a failure then it is the last object (BAD_MESSAGE discards the rest): this is in the grouping (a failed message has no successor, see @{text failure_is_last}).
  \<^enum> \<^bold>\<open>(c) incomplete.\<close> What follows is at most one message, it has no last-content object (so no completion marker, not even a failed one) and no failure,
    except that when the input has ended the head of a pending request may fail with @{const Premature_channel_closure_exception}
    (@{verbatim \<open>decodeLast\<close>}: state READ_HEADER emits an invalid message; body states emit nothing, HttpObjectDecoder.java L1573-1598 in the model).
\<close>

definition no_early_failure :: \<open>bool \<Rightarrow> decoded_message \<Rightarrow> bool\<close> where
  \<open>no_early_failure ended dm \<longleftrightarrow>
    dm_last dm = None \<and>
    (dm_failure dm = None \<or> (ended \<and> dm_failure dm = Some Premature_channel_closure_exception))\<close>

fun pending_ok :: \<open>bool \<Rightarrow> outcome \<Rightarrow> decoded_message list \<Rightarrow> bool\<close> where
  \<open>pending_ok ended Outcome_malformed rest = (length rest \<le> 1 \<and> (\<forall>dm \<in> set rest. \<not> dm_complete dm))\<close>
| \<open>pending_ok ended Outcome_incomplete rest = (length rest \<le> 1 \<and> (\<forall>dm \<in> set rest. no_early_failure ended dm))\<close>
| \<open>pending_ok ended (Outcome_complete _ _) rest = False\<close>

text \<open>The contract for a stream of requests, for one segmentation and one end-of-input flag.\<close>

definition decoder_agrees :: \<open>string list \<Rightarrow> bool \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>decoder_agrees segs ended raw =
    (case profile_stream raw of
       (reqs, term) \<Rightarrow>
         objects_well_shaped (decode_reads es_decoder_config segs ended) \<and>
         list_all2 message_matches (take (length reqs) (msgs_of segs ended)) reqs \<and>
         pending_ok ended term (drop (length reqs) (msgs_of segs ended)))\<close>

text \<open>
  \<^bold>\<open>The two directions.\<close> @{const decoder_agrees} is the conjunction of
  \<^item> \<^bold>\<open>soundness\<close> (@{text decoder_sound}): whatever the decoder hands over as a complete, unfailed request is the profile's request at that position, in order, and nothing is complete beyond the profile's
    requests. This is the half used for dispatch safety and the anti-smuggling composition;
  \<^item> \<^bold>\<open>completeness\<close> (@{text decoder_complete}): every request the profile reads is delivered by the decoder, and what follows is a pending message of the shape the profile's termination requires.
\<close>

definition decoder_sound :: \<open>string list \<Rightarrow> bool \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>decoder_sound segs ended raw =
    (case profile_stream raw of
       (reqs, term) \<Rightarrow>
         objects_well_shaped (decode_reads es_decoder_config segs ended) \<and>
         (\<forall>i < length (msgs_of segs ended). dm_complete (msgs_of segs ended ! i) \<longrightarrow>
            i < length reqs \<and> message_matches (msgs_of segs ended ! i) (reqs ! i)))\<close>

definition decoder_complete :: \<open>string list \<Rightarrow> bool \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>decoder_complete segs ended raw =
    (case profile_stream raw of
       (reqs, term) \<Rightarrow>
         list_all2 message_matches (take (length reqs) (msgs_of segs ended)) reqs \<and>
         pending_ok ended term (drop (length reqs) (msgs_of segs ended)))\<close>

lemma decoder_agrees_if_sound_and_complete: \<open>decoder_sound segs ended raw \<Longrightarrow> decoder_complete segs ended raw \<Longrightarrow> decoder_agrees segs ended raw\<close>
  unfolding decoder_agrees_def decoder_sound_def decoder_complete_def by (auto split: prod.splits)

lemma decoder_agrees_imp_complete: \<open>decoder_agrees segs ended raw \<Longrightarrow> decoder_complete segs ended raw\<close>
  unfolding decoder_agrees_def decoder_complete_def by (auto split: prod.splits)

lemma decoder_agrees_imp_sound: \<open>decoder_agrees segs ended raw \<Longrightarrow> decoder_sound segs ended raw\<close>
proof -
  assume ag: \<open>decoder_agrees segs ended raw\<close>
  obtain reqs trm where ps: \<open>profile_stream raw = (reqs, trm)\<close> by fastforce
  let ?ms = \<open>msgs_of segs ended\<close>
  from ag ps have wf: \<open>objects_well_shaped (decode_reads es_decoder_config segs ended)\<close>
    and la: \<open>list_all2 message_matches (take (length reqs) ?ms) reqs\<close>
    and po: \<open>pending_ok ended trm (drop (length reqs) ?ms)\<close> by (auto simp: decoder_agrees_def)
  have \<open>\<forall>i < length ?ms. dm_complete (?ms ! i) \<longrightarrow> i < length reqs \<and> message_matches (?ms ! i) (reqs ! i)\<close>
  proof (intro allI impI)
    fix i assume i: \<open>i < length ?ms\<close> and c: \<open>dm_complete (?ms ! i)\<close>
    show \<open>i < length reqs \<and> message_matches (?ms ! i) (reqs ! i)\<close>
    proof (cases \<open>i < length reqs\<close>)
      case True
      from list_all2_nthD[OF la, of i] True i have \<open>message_matches (take (length reqs) ?ms ! i) (reqs ! i)\<close>
        by (simp add: list_all2_lengthD[OF la])
      then show ?thesis using True by simp
    next
      case False
      then obtain d where d: \<open>i = length reqs + d\<close> by (auto simp: not_less dest!: le_Suc_ex)
      with i have \<open>d < length (drop (length reqs) ?ms)\<close> by simp
      then have mem: \<open>?ms ! i \<in> set (drop (length reqs) ?ms)\<close>
        using d nth_mem[of d \<open>drop (length reqs) ?ms\<close>] by simp
      have nc: \<open>\<not> dm_complete (?ms ! i)\<close>
        using po mem by (cases trm) (auto simp: no_early_failure_def dm_complete_def)
      with c show ?thesis by simp
    qed
  qed
  then show ?thesis using wf ps unfolding decoder_sound_def by simp
qed

text \<open>
  \<^bold>\<open>The contract.\<close> For a stream within limits, for every segmentation, with the assumed fixes on, whether or not the input has ended: the decoder agrees with the profile.
\<close>

definition decoder_sound_contract :: bool where
  \<open>decoder_sound_contract \<longleftrightarrow>
    (\<forall>raw segs ended. within_limits raw \<and> is_segmentation segs raw \<longrightarrow> decoder_sound segs ended raw)\<close>

definition decoder_complete_contract :: bool where
  \<open>decoder_complete_contract \<longleftrightarrow>
    (\<forall>raw segs ended. within_limits raw \<and> is_segmentation segs raw \<longrightarrow> decoder_complete segs ended raw)\<close>

definition decoder_contract :: bool where
  \<open>decoder_contract \<longleftrightarrow> decoder_sound_contract \<and> decoder_complete_contract\<close>

text \<open>The soundness theorem @{text decoder_sound_contract} is proved as @{text decoder_sound_proved} in theory Decoder_Sound (after the invariants it needs).\<close>

theorem decoder_complete_holds: \<open>decoder_complete_contract\<close>
  oops

theorem decoder_contract_holds: \<open>decoder_contract\<close>
  oops

text \<open>
  \<^bold>\<open>The single-request form\<close> (only the first request matters, as in the S3 theorem: ``the first request the profile reads is the one Netty reads''):
  @{const expected_outcome} on the stream, then the first decoded message. Used for the sanity instances; @{text decoder_agrees} implies it.
\<close>

definition contract_first :: \<open>string list \<Rightarrow> bool \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>contract_first segs ended raw =
    (case expected_outcome raw of
       Outcome_complete n req \<Rightarrow> (\<exists>dm rest. msgs_of segs ended = dm # rest \<and> message_matches dm req)
     | Outcome_malformed \<Rightarrow> (\<forall>dm \<in> set (take 1 (msgs_of segs ended)). \<not> dm_complete dm)
     | Outcome_incomplete \<Rightarrow> (\<forall>dm \<in> set (take 1 (msgs_of segs ended)). no_early_failure ended dm))\<close>

theorem decoder_contract_first:
  \<open>within_limits raw \<Longrightarrow> is_segmentation segs raw \<Longrightarrow> contract_first segs ended raw\<close>
  oops

subsubsection \<open>The two further halves of (b): the failure is last, and (liveness) it is reported\<close>

text \<open>After a failure object there is nothing more: the grouping has no message after a failed one.\<close>

theorem failure_is_last:
  \<open>msgs_of segs ended = pre @ dm # post \<Longrightarrow> dm_failure dm \<noteq> None \<Longrightarrow> post = []\<close>
  oops

text \<open>
  \<^bold>\<open>Liveness (conjecture, checked on examples only).\<close> A malformed stream whose last two octets are CRLF CRLF
  (every line is then terminated) is reported as a failure, not merely left pending. Without the padding it is false: @{text counter_malformed_not_yet_reported}
  below ( a chunk size line @{verbatim \<open>zz\<close>} without its CRLF is profile-malformed but Netty waits for the terminator).
\<close>

theorem contract_malformed_reported:
  assumes \<open>within_limits raw\<close> \<open>is_segmentation segs raw\<close> \<open>snd (profile_stream raw) = Outcome_malformed\<close>
    \<open>drop (length raw - 4) raw = crlf_s @ crlf_s\<close>
  shows \<open>\<exists>dm \<in> set (drop (length (fst (profile_stream raw))) (msgs_of segs False)). dm_failure dm \<noteq> None\<close>
  oops

subsection \<open>Per-class sub-statements\<close>

text \<open>
  Each class says: for streams of one shape (one family of lines varies, all else is fixed to a plain valid message), with the whole stream in one read, within limits,
  the decoder agrees with the profile for both end-of-input flags. Together with segmentation independence they give the contract.
  @{text \<open>no_crlf l\<close>} says @{text l} is one line (no CR, no LF octet). The profile rows cited are those of HTTP_Spec/Requirements (requirement_table) and
  the choices of Profile_Choices; the Netty methods are those of HttpObjectDecoder.java (line numbers of the source in Netty_Http_Object_Decoder.thy).
\<close>

definition no_crlf :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>no_crlf l \<longleftrightarrow> cr_octet \<notin> set l \<and> lf_octet \<notin> set l\<close>

definition crlf_rep :: \<open>nat \<Rightarrow> octet list\<close> where
  \<open>crlf_rep n = concat (replicate n crlf_s)\<close>

definition lines_crlf :: \<open>octet list list \<Rightarrow> octet list\<close> where
  \<open>lines_crlf ls = concat (map (\<lambda>l. l @ crlf_s) ls)\<close>

definition head_raw :: \<open>octet list \<Rightarrow> octet list list \<Rightarrow> octet list\<close> where
  \<open>head_raw line flds = line @ crlf_s @ lines_crlf flds @ crlf_s\<close>

definition agrees_whole :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>agrees_whole raw \<longleftrightarrow> within_limits raw \<longrightarrow> (\<forall>ended. decoder_agrees [raw] ended raw)\<close>

definition framing_name :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>framing_name l = (let n = takeWhile (\<lambda>c. c \<noteq> colon_octet) l in ci_equal n ''Content-Length'' \<or> ci_equal n ''Transfer-Encoding'')\<close>

text \<open>A header section is framing-free when no field line (after obs-fold repair, so that a fold cannot continue a framing field) names Content-Length or Transfer-Encoding.\<close>

definition framing_free :: \<open>octet list list \<Rightarrow> bool\<close> where
  \<open>framing_free fs \<longleftrightarrow> (\<forall>l \<in> set (fold_obs fs). \<not> framing_name l)\<close>

abbreviation get_line :: \<open>octet list\<close> where \<open>get_line \<equiv> ''GET / HTTP/1.1''\<close>
abbreviation post_line :: \<open>octet list\<close> where \<open>post_line \<equiv> ''POST / HTTP/1.1''\<close>
abbreviation te_chunked_field :: \<open>octet list\<close> where \<open>te_chunked_field \<equiv> ''Transfer-Encoding: chunked''\<close>

text \<open>
  \<^bold>\<open>K1 leading lines.\<close> RFC 9112 section 2.2 (R9112-2.2-07): a server SHOULD ignore at least one empty line before the request line; the profile skips any number of CRLF pairs
  (flag skip_leading_CRLF, counted in the consumed octets). Netty: @{verbatim \<open>skipControlChars\<close>} / @{verbatim \<open>LineParser.skipLineChars\<close>}, state SKIP_INITIAL_LINE_CHARS (L1395-1416), repaired by AF-25.
  A leading bare LF or CR is profile-malformed and rejected (second conjunct).
\<close>

definition class_leading_lines :: bool where
  \<open>class_leading_lines \<longleftrightarrow>
    (\<forall>n. agrees_whole (crlf_rep n @ head_raw get_line [])) \<and>
    (\<forall>n c rest. c = lf_octet \<or> (c = cr_octet \<and> rest \<noteq> [] \<and> hd rest \<noteq> lf_octet) \<longrightarrow> agrees_whole (crlf_rep n @ [c] @ rest @ head_raw get_line []))\<close>

text \<open>
  \<^bold>\<open>K2 request line.\<close> RFC 9112 section 3 (request-line = method SP request-target SP HTTP-version; recipients MAY parse on whitespace-delimited word boundaries), 3.2 (request-target), 9.1 (method token).
  Profile: Grammar row R9112-2.2-10, lenient_request_line_ws, version exactly 1.0/1.1 (es_profile_request_ok), AF-03 (target), AF-06 (version).
  Netty: @{verbatim \<open>splitInitialLine\<close>} (L1133-1165), @{verbatim \<open>createMessage\<close>}, @{verbatim \<open>HttpVersion.valueOf\<close>}.
  Divergences D1 and D2 (trailing whitespace on the request line, a control octet before the method) were resolved by narrowing the profile (AF-27, AF-28);
  the discovery cases are kept at the end of this theory as history.
\<close>

definition class_request_line :: bool where
  \<open>class_request_line \<longleftrightarrow> (\<forall>l. no_crlf l \<longrightarrow> agrees_whole (head_raw l []))\<close>

text \<open>
  \<^bold>\<open>K3 header lines and field validation.\<close> RFC 9110 section 5.1, 5.5 (field name token; field value; reject or replace NUL/CR/LF in values), RFC 9112 section 5 (field-line; no whitespace
  between name and colon, R9112-5.1), 5.2 (obs-fold: reject or replace by SP). Profile: Grammar row, R9110-5.5-04, obs_fold_to_SP, AF-19 (control octets in fold lines).
  Netty: @{verbatim \<open>readHeaders\<close>} (L772-840), @{verbatim \<open>splitHeader\<close>}, header validator of DefaultHttpHeadersFactory (HttpHeaderValidationUtil).
\<close>

definition class_header_fields :: bool where
  \<open>class_header_fields \<longleftrightarrow> (\<forall>fs. (\<forall>l \<in> set fs. no_crlf l) \<and> framing_free fs \<longrightarrow> agrees_whole (head_raw get_line fs))\<close>

text \<open>
  \<^bold>\<open>K4 framing selection.\<close> RFC 9112 section 6.1 (Transfer-Encoding; chunked last; HTTP/1.0), 6.3 (message body length: TE overrides CL; CL list or repeat is an error), 9110 section 9.3.6 (CONNECT).
  Profile: es_profile_request_ok (chunked at most once, CL below 2^63, CONNECT without content), the CL and TE requirement rows, AF-24 (quote-aware list), AF-26.
  Netty: @{verbatim \<open>readHeaders\<close>} end, @{verbatim \<open>HttpUtil.getContentLength\<close>}, @{verbatim \<open>isTransferEncodingChunked\<close>} (L897-931), @{verbatim \<open>isContentAlwaysEmpty\<close>}.
  Here only the head is given (no body), so the outcome is the decision of the framing: a bodiless request is complete, a body announced is awaited.
\<close>

definition class_framing_selection :: bool where
  \<open>class_framing_selection \<longleftrightarrow>
    (\<forall>l fs. no_crlf l \<and> (\<forall>x \<in> set fs. no_crlf x) \<longrightarrow> agrees_whole (head_raw l fs))\<close>

text \<open>
  \<^bold>\<open>K5 Content-Length body.\<close> RFC 9112 section 6.3 items 5-7: a valid Content-Length is the body length; the body is the next that many octets.
  Netty: state READ_FIXED_LENGTH_CONTENT (L493-527 in the model), @{verbatim \<open>contentLength\<close>} with @{verbatim \<open>Long.parseLong\<close>}.
  The data can be cut into several content objects and a last-content object by the reads; the stream after the body belongs to the next request.
\<close>

definition class_content_length_body :: bool where
  \<open>class_content_length_body \<longleftrightarrow>
    (\<forall>digits ows b. digits \<noteq> [] \<and> (\<forall>c \<in> set digits. 0x30 \<le> octet_code c \<and> octet_code c \<le> 0x39) \<and> ows \<in> {[], '' ''} \<longrightarrow>
       agrees_whole (head_raw post_line [''Content-Length:'' @ ows @ digits] @ b))\<close>

text \<open>
  \<^bold>\<open>K6 chunked body, including extensions.\<close> RFC 9112 section 7.1 (chunked-body, chunk = chunk-size [chunk-ext] CRLF chunk-data CRLF), 7.1.1 (chunk-ext = *( BWS ";" BWS name [ BWS "=" BWS value ] )).
  Profile: the chunked branch of @{const complete_request} (@{const chunked_body_decodes}); the extension grammar (AF-08 for Netty's checker); chunk size within what Netty reads as an int (D3).
  Netty: states READ_CHUNK_SIZE, READ_CHUNKED_CONTENT, READ_CHUNK_DELIMITER (L440-540), @{verbatim \<open>getChunkSize\<close>}, @{verbatim \<open>checkChunkExtensions\<close>}.
  The body @{text b} is arbitrary octets (so malformed and truncated chunk framing are included).
\<close>

definition class_chunked_body :: bool where
  \<open>class_chunked_body \<longleftrightarrow> (\<forall>b. agrees_whole (head_raw post_line [te_chunked_field] @ b))\<close>

definition class_chunk_extensions :: bool where
  \<open>class_chunk_extensions \<longleftrightarrow>
    (\<forall>ext. no_crlf ext \<longrightarrow> agrees_whole (head_raw post_line [te_chunked_field] @ ''3'' @ ext @ crlf_s @ ''abc'' @ crlf_s @ ''0'' @ ext @ crlf_s @ crlf_s))\<close>

text \<open>
  \<^bold>\<open>K7 trailers.\<close> RFC 9112 section 7.1.2 (trailer section = *( field-line CRLF )), 6.5 (trailer fields; a recipient MUST NOT merge into header fields what it may not trust).
  Profile: the trailer grammar (field-line, no obs-fold), AF-22, AF-09 (dropped trailer fields are still validated). Netty: state READ_CHUNK_FOOTER (@{verbatim \<open>readTrailingHeaders\<close>}, L1010-1040),
  @{verbatim \<open>isPermittedTrailingHeader\<close>} drops Content-Length, Transfer-Encoding, Trailer from the trailer object.
\<close>

definition class_trailers :: bool where
  \<open>class_trailers \<longleftrightarrow>
    (\<forall>ts. (\<forall>t \<in> set ts. no_crlf t) \<longrightarrow>
       agrees_whole (head_raw post_line [te_chunked_field] @ ''3'' @ crlf_s @ ''abc'' @ crlf_s @ ''0'' @ crlf_s @ lines_crlf ts @ crlf_s))\<close>

subsection \<open>Segmentation independence, restart, and the phase decomposition\<close>

text \<open>
  \<^bold>\<open>Segmentation independence\<close> (the archive's @{text netty_decode_segments_whole_buffer}): within limits, the decoded messages (merged data, trailers, results)
  are the same for every segmentation as for the whole buffer, for either end-of-input flag. The decoder does not look at read boundaries, apart from where it cuts content objects
  and (in the unfixed Netty) the leading-line skip, which AF-25 repairs.
\<close>

definition segmentation_independence :: bool where
  \<open>segmentation_independence \<longleftrightarrow>
    (\<forall>raw segs ended. within_limits raw \<and> is_segmentation segs raw \<longrightarrow> msgs_of segs ended = msgs_of [raw] ended \<and>
       objects_well_shaped (decode_reads es_decoder_config segs ended) = objects_well_shaped (decode_reads es_decoder_config [raw] ended))\<close>

theorem segmentation_independence_holds: \<open>segmentation_independence\<close>
  oops

text \<open>
  \<^bold>\<open>Restart after a complete request.\<close> After a last-content object with success, the decoder is back in its initial state (@{const netty_reset_now}, AF-25 aside, HttpObjectDecoder.java @{verbatim \<open>resetNow\<close>}),
  so a stream that continues after a complete request decodes as the first request followed by the decoding of the rest. Stated with the profile's cut @{text n}.
\<close>

definition restart_after_complete :: bool where
  \<open>restart_after_complete \<longleftrightarrow>
    (\<forall>raw n req. expected_outcome raw = Outcome_complete n req \<and> within_limits raw \<longrightarrow>
       (\<forall>ended. msgs_of [raw] ended = msgs_of [take n raw] False @ msgs_of (if drop n raw = [] then [] else [drop n raw]) ended))\<close>

theorem restart_after_complete_holds: \<open>restart_after_complete\<close>
  oops

text \<open>
  \<^bold>\<open>Phase decomposition.\<close> The class statements fix all but one part of a message. They add up to the whole because the decoder is a state machine whose phases do not look
  back: (i) the head decision depends only on the head (up to and including the empty line), so appending a body does not change the head object; (ii) the body
  decision depends on the head only through the framing it selected. Both are statements about the decoder alone; (ii) is about two heads that the profile accepts with the same framing.
\<close>

definition head_framing :: \<open>octet list \<Rightarrow> body_length \<Rightarrow> bool\<close> where
  \<open>head_framing h f \<longleftrightarrow>
    (\<exists>req. parses_request (normalise (lenient es_profile_config) h) req \<and> es_profile_request_ok req \<and> body_framing es_profile_config req = f)\<close>

definition body_view :: \<open>decoded_message list \<Rightarrow> (octet list \<times> netty_headers \<times> netty_decoder_result option) list\<close> where
  \<open>body_view ms = map (\<lambda>dm. (dm_data dm, dm_trailers dm, dm_last dm)) ms\<close>

definition phase_decomposition :: bool where
  \<open>phase_decomposition \<longleftrightarrow>
    (\<forall>l fs b ended. no_crlf l \<and> (\<forall>x \<in> set fs. no_crlf x) \<and> within_limits (head_raw l fs @ b) \<longrightarrow>
       map (dm_head) (take 1 (msgs_of [head_raw l fs @ b] ended)) = map dm_head (take 1 (msgs_of [head_raw l fs] ended))) \<and>
    (\<forall>h1 h2 f b ended. head_framing h1 f \<and> head_framing h2 f \<and> f \<noteq> No_body \<and> within_limits (h1 @ b) \<and> within_limits (h2 @ b) \<longrightarrow>
       body_view (take 1 (msgs_of [h1 @ b] ended)) = body_view (take 1 (msgs_of [h2 @ b] ended)))\<close>

theorem phase_decomposition_holds: \<open>phase_decomposition\<close>
  oops

subsection \<open>The implication\<close>

text \<open>
  The contract follows from: the seven classes, segmentation independence (reduces every segmentation to the whole buffer), restart (reduces a pipelined stream to its first request
  followed by the rest, by induction on the number of requests of @{const profile_stream}), and the phase decomposition (reduces an arbitrary request to the classes).
  For a single request: head by K1-K4, body by K5-K7; the failure-is-last and pending parts come from BAD_MESSAGE and from the end-of-input handling of @{const netty_decode_last}.
\<close>

theorem contract_from_classes:
  assumes class_leading_lines class_request_line class_header_fields class_framing_selection
    class_content_length_body class_chunked_body class_chunk_extensions class_trailers
    segmentation_independence restart_after_complete phase_decomposition
  shows decoder_contract
  oops

subsection \<open>The leading-CRLF caveat\<close>

text \<open>
  The profile accepts any number of leading CRLF pairs and counts them in the consumed octets (AF-25 and R9112-2.2-07); a leading bare LF, or a CR that is not followed by LF, is malformed.
  The unfixed Netty skips any run of CR and LF octets in any order, and charges them to maxInitialLineLength, so it is segmentation-dependent at the limit (archive finding);
  with AF-25 the skip happens before the line parser, one CRLF pair at a time, and a lone CR at the end of a read waits for the next read.
  Findings in the model with AF-25 (examples below): any number of leading pairs, even 4100 pairs (above maxInitialLineLength) is accepted identically for the whole buffer and byte-by-byte.
  The exact caveat: (1) the contract is quantified over streams whose first octets are CRLF pairs followed by a non-CR/LF octet, or rejected as malformed otherwise (K1);
  (2) the fix AF-25 is an assumption about Netty, not Java behaviour: shipped Netty skips bare LF/CR and ES would then disagree with the profile. See Assumptions.
\<close>

lemma leading_crlf_examples:
  \<open>\<forall>pre \<in> {crlf_rep 1, crlf_rep 2, crlf_rep 4100}. map dm_complete (msgs_of [pre @ head_raw get_line []] False) = [True]\<close>
  by eval

lemma leading_crlf_bytewise_example:
  \<open>msgs_of (map (\<lambda>c. [c]) (crlf_rep 4100 @ head_raw get_line [])) False = msgs_of [crlf_rep 4100 @ head_raw get_line []] False\<close>
  by eval

lemma leading_bare_lf_rejected_example:
  \<open>map dm_failure (msgs_of [[lf_octet] @ head_raw get_line []] False) \<noteq> [None]\<close>
  by eval

subsection \<open>Sanity: the statements are not vacuous\<close>

text \<open>
  Concrete instances of @{const contract_first} and of its parts, under several segmentations, using the real decoder and the real profile.
  A complete request is followed by a second one (@{text ex_rest}), so the profile cut and the decoder's pipelining are exercised.
\<close>

lemma trailer_agrees_empty: \<open>trailer_agrees [] nt \<longleftrightarrow> nt = []\<close>
  unfolding trailer_agrees_def decoded_fields_def by (auto simp: list_all2_Nil2)

lemma message_matches_unchunked:
  assumes \<open>body_framing es_profile_config req \<noteq> Chunked_framing\<close>
  shows \<open>message_matches dm req \<longleftrightarrow>
    dm_complete dm \<and> req_method (decoded_request dm) = req_method req \<and> req_target (decoded_request dm) = req_target req \<and>
    req_version (decoded_request dm) = req_version req \<and> req_fields (decoded_request dm) = req_fields req \<and> dm_data dm = req_body req \<and> dm_trailers dm = []\<close>
  using assms unfolding message_matches_def by (cases \<open>body_framing es_profile_config req\<close>) auto

lemma message_matches_chunked_no_trailer:
  assumes \<open>body_framing es_profile_config req = Chunked_framing\<close> \<open>chunked_decode_exec (length (req_body req)) (req_body req) = [(c, [])]\<close>
  shows \<open>message_matches dm req \<longleftrightarrow>
    dm_complete dm \<and> req_method (decoded_request dm) = req_method req \<and> req_target (decoded_request dm) = req_target req \<and>
    req_version (decoded_request dm) = req_version req \<and> req_fields (decoded_request dm) = req_fields req \<and> dm_data dm = c \<and> dm_trailers dm = []\<close>
  using assms by (auto simp: message_matches_def chunked_body_decodes_iff_exec trailer_agrees_empty)

text \<open>
  Bridging lemmas: the single-request contract for a profile-complete first request reduces to a computation on the decoder's output.
\<close>

lemma contract_first_complete_unchunked:
  assumes \<open>expected_outcome raw = Outcome_complete n req\<close> \<open>body_framing es_profile_config req \<noteq> Chunked_framing\<close>
    \<open>case msgs_of segs ended of dm # _ \<Rightarrow> dm_complete dm \<and> decoded_request dm = req \<and> dm_trailers dm = [] | [] \<Rightarrow> False\<close>
  shows \<open>contract_first segs ended raw\<close>
proof (cases \<open>msgs_of segs ended\<close>)
  case Nil with assms(3) show ?thesis by simp
next
  case (Cons dm rest)
  with assms(3) have dm: \<open>dm_complete dm\<close> \<open>decoded_request dm = req\<close> \<open>dm_trailers dm = []\<close> by simp_all
  have \<open>message_matches dm req\<close>
    unfolding message_matches_unchunked[OF assms(2)]
    using dm assms(2) arg_cong[OF dm(2), of req_body, unfolded decoded_request_def, simplified] by (simp add: dm(2))
  with Cons assms(1) show ?thesis by (auto simp: contract_first_def)
qed

lemma contract_first_complete_chunked:
  assumes \<open>expected_outcome raw = Outcome_complete n req\<close> \<open>body_framing es_profile_config req = Chunked_framing\<close>
    \<open>chunked_decode_exec (length (req_body req)) (req_body req) = [(c, [])]\<close>
    \<open>case msgs_of segs ended of dm # _ \<Rightarrow> dm_complete dm \<and> decoded_request dm = (req\<lparr> req_body := c \<rparr>) \<and> dm_trailers dm = [] | [] \<Rightarrow> False\<close>
  shows \<open>contract_first segs ended raw\<close>
proof (cases \<open>msgs_of segs ended\<close>)
  case Nil with assms(4) show ?thesis by simp
next
  case (Cons dm rest)
  with assms(4) have dm: \<open>dm_complete dm\<close> \<open>decoded_request dm = req\<lparr> req_body := c \<rparr>\<close> \<open>dm_trailers dm = []\<close> by simp_all
  have \<open>message_matches dm req\<close>
    unfolding message_matches_chunked_no_trailer[OF assms(2,3)]
    using dm arg_cong[OF dm(2), of req_body, unfolded decoded_request_def, simplified] by (simp add: dm(2))
  with Cons assms(1) show ?thesis by (auto simp: contract_first_def)
qed

definition get_msg :: \<open>octet list\<close> where
  \<open>get_msg = ''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ crlf_s\<close>

definition post_cl_msg :: \<open>octet list\<close> where
  \<open>post_cl_msg = ''POST /p HTTP/1.1'' @ crlf_s @ ''Content-Length: 3'' @ crlf_s @ crlf_s @ ''abc''\<close>

definition post_chunked_msg :: \<open>octet list\<close> where
  \<open>post_chunked_msg = ''POST /p HTTP/1.1'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''0'' @ crlf_s @ crlf_s\<close>

subsubsection \<open>A GET request followed by another request\<close>

lemma sanity_get_expected:
  \<open>expected_outcome (get_msg @ ex_rest) = Outcome_complete (length get_msg) (mk_req ''GET'' ''/'' ''HTTP/1.1'' [(''Host'', ''a'')] [])\<close>
  unfolding get_msg_def by (rule example_basic)

lemma sanity_get:
  \<open>segs \<in> {[get_msg @ ex_rest], map (\<lambda>c. [c]) (get_msg @ ex_rest), [take 20 (get_msg @ ex_rest), drop 20 (get_msg @ ex_rest)]} \<Longrightarrow>
    contract_first segs ended (get_msg @ ex_rest)\<close>
  apply (rule contract_first_complete_unchunked[OF sanity_get_expected])
   apply eval
  unfolding get_msg_def
  apply (cases ended; simp only: insert_iff empty_iff; elim disjE; simp only:; eval)
  done

subsubsection \<open>A POST with Content-Length, cut inside the body\<close>

lemma sanity_post_cl_expected:
  \<open>expected_outcome (post_cl_msg @ ex_rest) =
    Outcome_complete (length post_cl_msg) (mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Content-Length'', ''3'')] ''abc'')\<close>
  unfolding post_cl_msg_def by (rule example_content_length)

lemma sanity_post_cl:
  \<open>segs \<in> {[post_cl_msg @ ex_rest], map (\<lambda>c. [c]) (post_cl_msg @ ex_rest), [take 44 (post_cl_msg @ ex_rest), drop 44 (post_cl_msg @ ex_rest)]} \<Longrightarrow>
    contract_first segs ended (post_cl_msg @ ex_rest)\<close>
  apply (rule contract_first_complete_unchunked[OF sanity_post_cl_expected])
   apply eval
  unfolding post_cl_msg_def
  apply (cases ended; simp only: insert_iff empty_iff; elim disjE; simp only:; eval)
  done

subsubsection \<open>A chunked POST\<close>

lemma sanity_post_chunked_expected:
  \<open>expected_outcome (post_chunked_msg @ ex_rest) =
    Outcome_complete (length post_chunked_msg) (mk_req ''POST'' ''/p'' ''HTTP/1.1'' [(''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s))\<close>
  unfolding post_chunked_msg_def by (rule example_chunked)

lemma sanity_post_chunked:
  \<open>segs \<in> {[post_chunked_msg @ ex_rest], map (\<lambda>c. [c]) (post_chunked_msg @ ex_rest), [take 70 (post_chunked_msg @ ex_rest), drop 70 (post_chunked_msg @ ex_rest)]} \<Longrightarrow>
    contract_first segs ended (post_chunked_msg @ ex_rest)\<close>
  apply (rule contract_first_complete_chunked[OF sanity_post_chunked_expected _ _, where c = \<open>[]\<close>])
    apply eval
   apply eval
  unfolding post_chunked_msg_def
  apply (cases ended; simp only: insert_iff empty_iff; elim disjE; simp only:; eval)
  done

subsubsection \<open>A malformed request line (HTTP/1.2) and an incomplete request\<close>

text \<open>
  HTTP/1.2 is grammatical, but outside the profile (R9112-2.5 plus the profile conjunct on versions) and rejected by Netty (AF-06): the profile says malformed, the decoder emits a failed message.
\<close>

lemma sanity_malformed_expected:
  \<open>expected_outcome (''GET / HTTP/1.2'' @ crlf_s @ crlf_s) = Outcome_malformed\<close>
  unfolding expected_outcome_malformed_iff
proof (rule profile_malformed_of_bad_version[where req = \<open>mk_req ''GET'' ''/'' ''HTTP/1.2'' [] []\<close> and ls = \<open>[''GET / HTTP/1.2'']\<close> and a = \<open>[]\<close>])
  have n: \<open>normalise (lenient es_profile_config) (''GET / HTTP/1.2'' @ crlf_s @ crlf_s) = render ''GET'' ''/'' ''HTTP/1.2'' [] []\<close> by eval
  show \<open>head_lines (lenient es_profile_config) (''GET / HTTP/1.2'' @ crlf_s @ crlf_s) = Some ([''GET / HTTP/1.2''], [])\<close> by eval
  show \<open>parses_request (normalise (lenient es_profile_config) (''GET / HTTP/1.2'' @ crlf_s @ crlf_s)) (mk_req ''GET'' ''/'' ''HTTP/1.2'' [] [])\<close>
    by (subst n, rule render_parses; eval)
  show \<open>req_version (mk_req ''GET'' ''/'' ''HTTP/1.2'' [] []) \<noteq> ''HTTP/1.0''\<close> \<open>req_version (mk_req ''GET'' ''/'' ''HTTP/1.2'' [] []) \<noteq> ''HTTP/1.1''\<close>
    by (simp_all add: mk_req_def)
qed

lemma sanity_malformed:
  \<open>segs \<in> {[''GET / HTTP/1.2'' @ crlf_s @ crlf_s], map (\<lambda>c. [c]) (''GET / HTTP/1.2'' @ crlf_s @ crlf_s)} \<Longrightarrow>
    contract_first segs ended (''GET / HTTP/1.2'' @ crlf_s @ crlf_s)\<close>
  unfolding contract_first_def sanity_malformed_expected outcome.case
  by (cases ended; simp only: insert_iff empty_iff; elim disjE; simp only:; eval)

lemma sanity_incomplete_expected:
  \<open>expected_outcome (''GET / HTTP/1.1'' @ crlf_s) = Outcome_incomplete\<close>
  unfolding expected_outcome_incomplete_iff profile_incomplete_def
proof (intro conjI)
  let ?raw = \<open>''GET / HTTP/1.1'' @ crlf_s\<close>
  have c: \<open>profile_complete (?raw @ crlf_s)\<close>
    by (rule profile_complete_via_normal[where m = \<open>''GET''\<close> and t = \<open>''/''\<close> and v = \<open>''HTTP/1.1''\<close> and fs = \<open>[]\<close> and b = \<open>[]\<close>]) eval+
  show \<open>\<not> profile_well_formed ?raw\<close>
  proof
    assume \<open>profile_well_formed ?raw\<close>
    then obtain k where k: \<open>k \<le> length ?raw\<close> \<open>profile_complete (take k ?raw)\<close> by (auto simp: profile_well_formed_iff)
    have gen: \<open>\<And>xs ys k. k \<le> length xs \<Longrightarrow> take k (xs @ ys) = take k xs\<close> by (simp add: take_append)
    have lk: \<open>length (take k ?raw) = k\<close> using k(1) by simp
    have \<open>take k ?raw = ?raw @ crlf_s\<close>
      by (rule profile_complete_prefix_unique[OF k(2) c]) (use k(1) lk gen[OF k(1), of crlf_s] in \<open>auto\<close>)
    from arg_cong[OF this, of length] lk k(1) show False by simp
  qed
  show \<open>\<exists>ext. ext \<noteq> [] \<and> profile_complete (?raw @ ext)\<close> by (rule exI[of _ crlf_s]) (use c in simp)
qed

lemma sanity_incomplete:
  \<open>segs \<in> {[''GET / HTTP/1.1'' @ crlf_s], map (\<lambda>c. [c]) (''GET / HTTP/1.1'' @ crlf_s)} \<Longrightarrow>
    contract_first segs ended (''GET / HTTP/1.1'' @ crlf_s)\<close>
  unfolding contract_first_def sanity_incomplete_expected outcome.case no_early_failure_def
  by (cases ended; simp only: insert_iff empty_iff; elim disjE; simp only:; eval)

text \<open>
  Non-vacuity of the contract itself: the statement distinguishes outcomes. A decoder that emitted nothing, or a failure for a profile-complete request, or a complete request
  for a malformed or incomplete one, does not satisfy @{const contract_first}. The following shows that three wrong decoder outputs are rejected on the streams above.
\<close>

lemma contract_first_rejects_silence:
  \<open>expected_outcome raw = Outcome_complete n req \<Longrightarrow> msgs_of segs ended = [] \<Longrightarrow> \<not> contract_first segs ended raw\<close>
  by (simp add: contract_first_def)

lemma contract_first_rejects_complete_for_malformed:
  \<open>expected_outcome raw = Outcome_malformed \<Longrightarrow> msgs_of segs ended = dm # rest \<Longrightarrow> dm_complete dm \<Longrightarrow> \<not> contract_first segs ended raw\<close>
  by (simp add: contract_first_def)

lemma contract_first_rejects_complete_for_incomplete:
  \<open>expected_outcome raw = Outcome_incomplete \<Longrightarrow> msgs_of segs ended = dm # rest \<Longrightarrow> dm_last dm \<noteq> None \<Longrightarrow> \<not> contract_first segs ended raw\<close>
  by (simp add: contract_first_def no_early_failure_def)

subsection \<open>Divergences found in phase 1 and their resolution\<close>

text \<open>
  Phase 1 found three streams on which contract part (a) was false because the profile accepted something that Netty (with all assumed fixes) rejects.
  The profile has since been narrowed (AF-27: a request line ending in an octet 0x00-0x20, AF-28: an ISO control octet before the method, AF-29: a chunk size above 2^31-1;
  @{const es_profile_head_ok}, @{const chunk_sizes_bounded}). Each lemma below pairs the profile side (the stream is no longer a complete request) with the decoder
  side (a failed message, by evaluation), so the divergence is closed and no longer a counterexample.
\<close>

definition d1_stream :: \<open>octet list\<close> where \<open>d1_stream = ''GET / HTTP/1.1 '' @ crlf_s @ crlf_s\<close>

text \<open>
  \<^bold>\<open>D1: request line with trailing whitespace\<close> (a space before the CRLF). Netty: HttpObjectDecoder.java L1121-1129, a request line ending in whitespace throws
  IllegalArgumentException, a failed request object. Profile (AF-27): not complete.
\<close>

lemma d1_profile: \<open>\<not> profile_complete d1_stream\<close>
  unfolding d1_stream_def by (rule example_request_line_trailing_sp_rejected)

lemma d1_netty: \<open>map dm_complete (msgs_of [d1_stream] False) = [False]\<close> \<open>map (\<lambda>dm. dm_failure dm \<noteq> None) (msgs_of [d1_stream] False) = [True]\<close>
  unfolding d1_stream_def by eval+

definition d2_stream :: \<open>octet list\<close> where \<open>d2_stream = [CHR 0x09] @ ''GET / HTTP/1.1'' @ crlf_s @ crlf_s\<close>

text \<open>
  \<^bold>\<open>D2: request line beginning with HT (also VT, FF).\<close> Netty: a control octet at the start of the request line is rejected (HttpObjectDecoder.java L1412-1413, strict mode).
  Profile (AF-28): not complete.
\<close>

lemma d2_profile: \<open>\<not> profile_complete d2_stream\<close>
  unfolding d2_stream_def by (rule example_leading_ht_rejected)

lemma d2_netty: \<open>map dm_complete (msgs_of [d2_stream] False) = [False]\<close> \<open>map (\<lambda>dm. dm_failure dm \<noteq> None) (msgs_of [d2_stream] False) = [True]\<close>
  unfolding d2_stream_def by eval+

text \<open>
  \<^bold>\<open>D3: chunk size above 2^31-1.\<close> @{verbatim \<open>POST ... Transfer-Encoding: chunked CRLF CRLF 80000000 CRLF\<close>}. Before AF-29 the profile allowed any hex number (RFC 9112 section 7.1). Netty reads the size with @{verbatim \<open>Integer.parseInt(hex, 16)\<close>} (HttpObjectDecoder.getChunkSize): NumberFormatException, a failed last-content object.
  Resolved by AF-29 (@{const chunk_sizes_bounded}, @{thm example_chunk_size_above_int_max_rejected}); the decoder side is proved here.
\<close>

lemma d3_netty_fails:
  \<open>map (\<lambda>dm. dm_failure dm \<noteq> None) (msgs_of [''POST / HTTP/1.1'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''80000000'' @ crlf_s] False) = [True]\<close>
  by eval

text \<open>
  \<^bold>\<open>The converse (Netty waits, profile says malformed).\<close> Not a violation of the safety parts, but the reason why the liveness statement needs padding:
  a chunk-size line @{verbatim \<open>zz\<close>} without its CRLF.
\<close>

lemma counter_malformed_not_yet_reported:
  \<open>msgs_of [''POST / HTTP/1.1'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''zz''] False \<noteq> [] \<and>
   map dm_failure (msgs_of [''POST / HTTP/1.1'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''zz''] False) = [None]\<close>
  by eval

end

