theory Assumptions
  imports Segmentation_Reduction
begin

text \<open>
  Front door of Netty_Contract. Collects the premises (the assumed fixes) of the headline theorems. Previous: Contract_Statement. Next: Decoder_Sound. The full table is docs/ASSUMED_FIXES.md.
\<close>

section \<open>Premises of the decoder contract\<close>

text \<open>
  Every premise under which @{const decoder_contract} is claimed, by name. Nothing is assumed silently: the contract statement
  mentions only @{const within_limits}, the fixes (inside @{const decode_reads}) and the configuration; the rest are properties of
  the environment, listed here with their sources.
\<close>

subsection \<open>A1. Input within limits\<close>

text \<open>
  @{const within_limits}: the decoder's behaviour on the input does not depend on the initial-line and header-size limits
  (Java: HttpObjectDecoder.java, @{verbatim \<open>HeaderParser\<close>} / @{verbatim \<open>LineParser\<close>} @{verbatim \<open>maxLength\<close>}, TooLongHttpLineException / TooLongHttpHeaderException).
  The chunk-size limit is not a failure limit (partial chunks, @{verbatim \<open>allowPartialChunks\<close>} = true): content is split, not rejected.
  Out of scope: what is reported for input that exceeds a limit (the profile has no counterpart).
\<close>

subsection \<open>A2. The assumed fixes\<close>

text \<open>
  All twelve fixes are on (@{const contract_fixes}). Each is a deviation of the model from shipped Netty, listed in NETTY_DIFFS.md
  with the reason the shipped behaviour disagrees with the profile (RFC 9112 grammar sections 3, 5, 6.1, 7.1).
\<close>

lemma all_twelve_fixes_on:
  \<open>netty_fix_request_target contract_fixes\<close> \<open>netty_fix_http_version contract_fixes\<close>
  \<open>netty_fix_websocket_content_length contract_fixes\<close> \<open>netty_fix_chunk_extension contract_fixes\<close>
  \<open>netty_fix_trailer_validation contract_fixes\<close> \<open>netty_fix_cr_at_limit contract_fixes\<close>
  \<open>netty_fix_obs_fold_control_octets contract_fixes\<close> \<open>netty_fix_trailer_obs_fold contract_fixes\<close>
  \<open>netty_fix_quoted_transfer_coding contract_fixes\<close> \<open>netty_fix_leading_empty_lines contract_fixes\<close>
  \<open>netty_fix_connect_with_body contract_fixes\<close>
  \<open>netty_fix_transfer_encoding_chunked_parameters contract_fixes\<close>
  by (simp_all add: contract_fixes_def netty_all_assumed_fixes_def)

text \<open>
  AF-19 has two parts: (a) a continuation line (obs-fold) with a control octet is rejected, not trimmed; (b) a continuation line that trims to empty is
  rejected. Without (b) the Java (@{verbatim \<open>value = valueStr + ' ' + trimmedLine\<close>}, HttpObjectDecoder.java L795-800) appends a SP for an empty
  @{verbatim \<open>trimmedLine\<close>}: @{text \<open>X: a\<close>} followed by a blank line decodes to @{text \<open>"a "\<close>} where the profile (RFC 9112 section 5.2: obs-fold
  becomes SP, section 5.1: no trailing whitespace) has @{text \<open>"a"\<close>}. See @{text netty_ex_blank_cont_1} to @{text netty_ex_blank_cont_3} in Netty_Examples.thy.
\<close>

subsection \<open>A3. Leading empty lines (AF-25)\<close>

text \<open>
  RFC 9112 section 2.2: a server SHOULD ignore at least one empty line (CRLF) before the request line; the profile accepts any number.
  Shipped Netty skips any run of CR and LF octets, counting them against the initial-line limit; the fix restricts the skip to CRLF pairs.
  The caveat of the contract is that the skip is performed read by read: it is quantified over all segmentations (see
  @{const contract_part_leading_lines}) and the effect of a read boundary inside the run is checked there, not assumed away.
\<close>

subsection \<open>A4. Netty only decodes\<close>

text \<open>
  The decoder never writes a response and never closes the channel: failures are passed on as objects whose @{verbatim \<open>decoderResult\<close>} is a failure
  (HttpObjectDecoder.java, @{verbatim \<open>invalidMessage\<close>}, @{verbatim \<open>invalidChunk\<close>}), after which the state is BAD_MESSAGE and the remaining
  bytes are discarded. Responding (400) and closing are the business of the layers above (Elasticsearch's Netty4HttpRequestHandler).
  This is a property of the model's output type (a list of objects, no write or close action), not an extra hypothesis.
\<close>

subsection \<open>A5. Elasticsearch uses the three-argument decoder\<close>

text \<open>
  Netty4HttpServerTransport.java L394-398 constructs @{verbatim \<open>new HttpRequestDecoder(maxInitialLineLength, maxHeaderSize, maxChunkSize)\<close>};
  HttpRequestDecoder.java L146-152 delegates to @{verbatim \<open>HttpDecoderConfig\<close>} (HttpDecoderConfig.java L28-38), whose remaining options keep their defaults.
  The model's @{const netty_elasticsearch_decoder_config} differs from the default only in the header size (16384).
\<close>

lemma es_config_is_default_except_header_size:
  \<open>es_decoder_config = netty_default_decoder_config\<lparr> netty_config_max_header_size := 16384 \<rparr>\<close>
  by (simp add: es_decoder_config_def netty_elasticsearch_decoder_config_def)

lemma es_config_options:
  \<open>netty_config_max_initial_line_length es_decoder_config = 4096\<close> \<open>netty_config_max_chunk_size es_decoder_config = 8192\<close>
  \<open>\<not> netty_config_allow_duplicate_content_lengths es_decoder_config\<close> \<open>netty_config_strict_line_parsing es_decoder_config\<close>
  \<open>netty_config_use_rfc9112_transfer_encoding es_decoder_config\<close> \<open>netty_config_chunked_supported es_decoder_config\<close>
  \<open>netty_config_allow_partial_chunks es_decoder_config\<close>
  by (simp_all add: es_decoder_config_def netty_elasticsearch_decoder_config_def netty_default_decoder_config_def)

subsection \<open>A6. Reads\<close>

text \<open>
  A read is a non-empty byte string (a zero-length read does not reach @{verbatim \<open>decode\<close>}); every segmentation of the input into reads is
  possible (TCP, TLS records, the allocator). Channel inactivity (@{verbatim \<open>channelInactive\<close>} then @{verbatim \<open>decodeLast\<close>}) is the Boolean @{text ended} and
  occurs after the last read; the contract holds for both values.
\<close>

subsection \<open>A7. Resumability of one read (named hypothesis, general proof outstanding)\<close>

text \<open>
  @{const segmentation_resumable} @{text \<open>contract_fixes es_decoder_config P\<close>} for the limits invariant @{text P}: reading @{text \<open>s1 @ s2\<close>} in one go equals, modulo coalescing of content objects,
  reading @{text s1} then @{text s2}, with the same decoder state. Given it, @{thm netty_decode_segments_whole_buffer} (proved in Segmentation_Reduction) yields
  @{const segmentation_independence}. Status: evaluated, not proved (needed only for completeness / segmentation independence; soundness (@{text decoder_sound_proved}) does not use it) (@{text two_way_cuts_resumable_on_probes}: full-state equality for every two-way cut of six probe inputs);
  the general proof needs the parser and per-state resumption lemmas described in CONTRACT.md.
\<close>

end
