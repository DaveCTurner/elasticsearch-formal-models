theory Profile_Choices
  imports HTTP_Spec.Chunked_Prefix_Freeness
begin

text \<open>
  Front door of HTTP_Profile (read in order: Profile_Choices, Expected_Outcome, Peer_Reading, Peer_Boundary). This theory fixes the profile: for each optional construct, whether Elasticsearch accepts it. Next: Expected_Outcome. Prose version: PROFILE.md.
\<close>

section \<open>The opinionated profile: what Elasticsearch/Netty accepts\<close>

text \<open>
  \<^bold>\<open>Overview.\<close>
  The specification theories (HTTP_Spec) describe every request stream that RFC 9112/9110 can be read to accept, as a family
  indexed by a @{typ server_config} (which robustness exceptions of the RFC are taken) and a @{typ selection} (which requirement rows are enforced).
  This theory fixes ONE member of that family: the \<^emph>\<open>profile\<close>, the set of request streams that Elasticsearch, through Netty 4.1.142.Final,
  is to accept. The anti-smuggling theorems (theory Peer_Boundary) are proved for the streams of the profile only.

  The profile is built top-down from three ingredients, defined below.

  \<^enum> @{text es_profile_leniency}: which of the seven leniency flags are on (the RFC's ``recipient MAY'' allowances that Netty takes).
  \<^enum> @{text es_profile_config}: the @{typ server_config}: the leniency flags, how a Content-Length list is treated, and the (absent) length limits.
  \<^enum> @{text es_profile_selection}: which requirement rows of @{const requirement_table} are enforced.

  On top of these spec-level choices, theory Expected_Outcome adds three profile-level conjuncts that the spec classes do not express
  (HTTP version is exactly 1.0 or 1.1; chunked at most once; Content-Length below 2^63).

  \<^bold>\<open>Principles.\<close>
  \<^enum> Fidelity: where the RFC \<^emph>\<open>permits\<close> a behaviour (MAY, ``reject or replace'', robustness allowance) and Netty/ES does it as shipped, the profile accepts it,
    with the exact reading Netty gives it.
  \<^enum> Where Netty accepts something the RFC forbids, or something that makes the message boundary ambiguous, the profile does \<^emph>\<open>not\<close> accept it. Each such place is an
    \<^emph>\<open>assumed fix\<close> (AF-nn, see docs/ASSUMED_FIXES.md and HTTP_Profile/PROFILE.md): the Netty model must reject it, or the decoder contract does not hold.
  \<^enum> A requirement row may be left out of the selection only if Netty/ES does not enforce it, it cannot influence message boundaries,
    and the row is listed as an \<^emph>\<open>observation\<close> or \<^emph>\<open>known deviation\<close> (an RFC deviation of ES that the profile accepts; some of these, O-2, O-5 and O-6,
    are MUST-level rejections that affect resource routing, a deliberate scope limit, see PROFILE.md section 4).
  \<^enum> Length limits are out of scope for the contract: every length limit (the fields @{text max_method_length} and so on) is @{const None}.
  \<^enum> Request-target syntax is not modelled leniently: the Grammar row (R9112-2.2-10) stays selected, so a target outside RFC 3986/9112 is outside the profile
    (AF-03), although Netty accepts it.

  \<^bold>\<open>Where Netty is configured.\<close>
  Elasticsearch builds the decoder in
  @{verbatim \<open>modules/transport-netty4/src/main/java/org/elasticsearch/http/netty4/Netty4HttpServerTransport.java\<close>} lines 394-398:
  @{verbatim \<open>decoder = new HttpRequestDecoder(handlingSettings.maxInitialLineLength(), handlingSettings.maxHeaderSize(), handlingSettings.maxChunkSize());\<close>}
  (lines 383-387 is the same call with a subclass that wraps the message for authentication). This three-argument constructor builds
  @{verbatim \<open>new HttpDecoderConfig().setMaxInitialLineLength(maxInitialLineLength).setMaxHeaderSize(maxHeaderSize).setMaxChunkSize(maxChunkSize)\<close>}
  (@{verbatim \<open>HttpRequestDecoder.java\<close>} L146-152), so every other option has the Netty default of @{verbatim \<open>HttpDecoderConfig.java\<close>} L28-38:
  @{verbatim \<open>strictLineParsing = HttpObjectDecoder.DEFAULT_STRICT_LINE_PARSING\<close>} (true, @{verbatim \<open>HttpObjectDecoder.java\<close>} L155-156),
  @{verbatim \<open>allowDuplicateContentLengths = HttpObjectDecoder.DEFAULT_ALLOW_DUPLICATE_CONTENT_LENGTHS\<close>} (false, L154),
  @{verbatim \<open>useRfc9112TransferEncoding = HttpObjectDecoder.RFC9112_TRANSFER_ENCODING\<close>} (true, L158-159) and header validation on
  (@{verbatim \<open>headersFactory = DefaultHttpHeadersFactory.headersFactory()\<close>}, L31).

  \<^bold>\<open>Feature table\<close> (details with every Java quote next to the definition that implements the choice):

  \<^item> leading empty lines: CRLF accepted, any number (flag @{text skip_leading_CRLF}); bare LF/CR before the request line: AF-25.
  \<^item> bare LF as line terminator: rejected, as shipped (flag @{text bare_LF_terminator} off).
  \<^item> request-line whitespace: runs of SP/HT/VT/FF/CR accepted as separators (flag @{text lenient_request_line_ws}); bare CR elsewhere: rejected.
  \<^item> whitespace lines after the start-line, whitespace before the colon, NUL: rejected as shipped.
  \<^item> obs-fold: accepted, replaced by SP (flag @{text obs_fold_to_SP}); control characters dropped by the Netty trim: AF-19; folding in trailers: AF-22.
  \<^item> HTTP version: exactly HTTP/1.0 and HTTP/1.1 (profile conjunct); lowercase and other HTTP/d.d: AF-06.
  \<^item> Content-Length: single value only (@{text CL_list_of_equal_values} off); Netty and the profile agree; the legacy WebSocket body: AF-07.
  \<^item> Transfer-Encoding: HTTP/1.1 only, chunked must be final, comma list split ignoring quotes (AF-24), together with Content-Length rejected.
  \<^item> chunk size, extension, trailers: spec grammar; Netty's extension checker (AF-08) and the dropped trailer fields (AF-09) are assumed fixed.
  \<^item> Host rows and four more rows: observations and known deviations (O-2, O-5, O-6 are MUST-level rejections that the profile accepts; see PROFILE.md section 4).
\<close>

subsection \<open>The leniency flags\<close>

text \<open>
  \<^bold>\<open>skip_leading_CRLF = True.\<close> RFC 9112 section 2.2 (R9112-2.2-07): ``a server that is expecting to receive and parse a request-line SHOULD ignore at least one empty line (CRLF)
  received prior to the request-line''. Netty skips them in state @{text SKIP_INITIAL_LINE_CHARS}, @{verbatim \<open>HttpObjectDecoder.java\<close>} L1395-1416
  (@{verbatim \<open>LineParser.skipLineChars\<close>}), strict mode:
  @{verbatim \<open>strictCRLFCheck == null ? SKIP_CONTROL_CHARS_BYTES : ByteProcessor.FIND_NON_CRLF\<close>} (L1402).
  So Netty skips a run of CR and LF octets in \<^emph>\<open>any\<close> order, including a bare LF and a bare CR, whereas the flag @{text skip_leading_CRLF} (with @{text bare_LF_terminator} off)
  skips CRLF pairs only. Decision (narrower reading): the profile accepts any number of leading CRLF pairs. The remaining octets Netty skips are an assumed fix, AF-25 (leading bare LF or bare CR).
  Not modelled: the skipped run is limited by @{text maxInitialLineLength} (length limits are out of scope). Netty additionally rejects a request line that starts with a control octet
  right after the skipped run, @{verbatim \<open>if (Character.isISOControl(b)) { strictCRLFCheck.run(); }\<close>} (L1412-1413); the profile rejects these too since AF-27/AF-28, so it is not wider there
  (see below).

  \<^bold>\<open>bare_LF_terminator = False.\<close> RFC 9112 section 2.2 (R9112-2.2-02): a recipient MAY recognise a single LF as a line terminator. Netty does not: in
  @{verbatim \<open>HeaderParser.parse\<close>} (L1319-1360) an LF not preceded by CR calls the strict check,
  @{verbatim \<open>if (strictCRLFCheck != null) { strictCRLFCheck.run(); }\<close>} (L1346-1348), which throws (@{verbatim \<open>THROW_INVALID_LINE_SEPARATOR\<close>}, L168).
  The same check covers the request line, header lines and trailer lines; chunk-size lines use @{verbatim \<open>THROW_INVALID_CHUNK_EXTENSION\<close>} (L161, L489)
  and the chunk delimiter must be exactly CRLF (L528-537). So the profile equals Netty as shipped: no bare LF.

  \<^bold>\<open>bare_CR_to_SP = False, lenient_request_line_ws = True.\<close> RFC 9112 section 3: ``recipients MAY instead parse on whitespace-delimited word boundaries and, aside from the CRLF
  terminator, treat any form of whitespace as the SP separator while ignoring preceding or trailing whitespace''; section 2.2 (R9112-2.2-04) lets a recipient replace a bare CR by SP.
  Netty splits the request line at runs of SP, HT, VT, FF and CR, @{verbatim \<open>SP_LENIENT_BYTES[128 + 0x0D] = true;\<close>} (L1255-1265) via @{verbatim \<open>findNonSPLenient\<close>}
  and @{verbatim \<open>findSPLenient\<close>} in @{verbatim \<open>splitInitialLine\<close>} (L1133-1165). That is what @{const lenient_start_line} does: it accepts the line when it consists of exactly three words.
  In header lines Netty does \<^emph>\<open>not\<close> treat a bare CR as whitespace: it stays in the line and fails the name validator (@{verbatim \<open>DefaultHttpHeadersFactory.java\<close>} L36,
  @{verbatim \<open>HttpHeaderValidationUtil.validateToken\<close>}) or the value validator (@{verbatim \<open>if (b < 0x20 && b != 0x09 || b == 0x7F) { return i; }\<close>}, @{verbatim \<open>HttpHeaderValidationUtil.java\<close>} L133-135).
  The flag @{text bare_CR_to_SP} replaces a CR in \<^emph>\<open>every\<close> line, so it would accept more than Netty and is off. The request-line CR is covered by @{text lenient_request_line_ws}, and the
  requirement R9112-2.2-04 (which fires on any CR in any line) is left out of the selection for that reason (observation O-1); a CR in a header line is still rejected through R9110-5.5-04 and the Grammar row.
  Narrowing: the flag @{text lenient_request_line_ws} alone would accept whitespace-only differences that Netty rejects, namely a request line that ends in whitespace
  (@{verbatim \<open>if (isControlOrWhitespaceAsciiChar(lastByte)) { if (isDecodingRequest() || !isOWS(lastByte)) { throw new IllegalArgumentException(\<close>}, L1121-1129) and a request line that begins with HT, VT or FF.
  Netty rejects these, and so does the profile (AF-27, AF-28), so it is not wider than Netty there.

  \<^bold>\<open>NUL_to_SP = False.\<close> R9110-5.5-04: NUL in a field value must be rejected or replaced; Netty rejects it (value validator, @{verbatim \<open>HttpHeaderValidationUtil.java\<close>} L133-135).

  \<^bold>\<open>ignore_ws_lines_after_start_line = False.\<close> R9112-2.2-09: whitespace between the start-line and the first header field is rejected or ignored; Netty rejects it. With no
  previous header, @{verbatim \<open>if (name != null && (firstChar == ' ' || firstChar == '\t'))\<close>} (@{verbatim \<open>HttpObjectDecoder.java\<close>} L796) is false, the line goes to
  @{verbatim \<open>splitHeader\<close>}, which takes the whole line as the name (@{verbatim \<open>final int nameStart = start;\<close>}, L1181) and the name validator rejects the leading whitespace.

  \<^bold>\<open>obs_fold_to_SP = True.\<close> RFC 9112 section 5.2 (R9112-5.2-02): obs-fold is rejected \<^emph>\<open>or replaced by SP\<close>. Netty replaces it:
  @{verbatim \<open>String trimmedLine = langAsciiString(lineContent, startLine, lineLength).trim();\<close>} and @{verbatim \<open>value = valueStr + ' ' + trimmedLine;\<close>} (L798-800).
  This is the reading of @{const fold_obs} (previous value, one SP, continuation without leading whitespace). Differences, all on the side of the profile being narrower or equal:
  Netty's @{verbatim \<open>String.trim()\<close>} drops every octet up to 0x20 at both ends of the continuation (NUL, CR, other C0 controls); the profile rejects such a line, because the
  spec rows R9110-5.5-04 and the grammar see the control character (assumed fix AF-19). Folding is applied by Netty also in the trailer section (L1030-1032); the profile's chunked trailer
  grammar has no obs-fold, so a folded trailer is outside the profile (AF-22).
\<close>

definition es_profile_leniency :: leniency where
  \<open>es_profile_leniency =
    \<lparr>bare_LF_terminator = False,
     skip_leading_CRLF = True,
     bare_CR_to_SP = False,
     NUL_to_SP = False,
     ignore_ws_lines_after_start_line = False,
     lenient_request_line_ws = True,
     obs_fold_to_SP = True\<rparr>\<close>

subsection \<open>The server configuration\<close>

text \<open>
  \<^bold>\<open>CL_list_of_equal_values = False.\<close> R9112-6.3-05/-06: a Content-Length list of equal values may be accepted or rejected. Netty (with the default
  @{text "allowDuplicateContentLengths = false"}) rejects it, @{verbatim \<open>HttpUtil.java\<close>} L656-698:
  @{verbatim \<open>boolean multipleContentLengths = contentLengthFields.size() > 1 || firstField.indexOf(COMMA) >= 0;\<close>}, and in the branch without @{text allowDuplicateContentLengths}
  @{verbatim \<open>throw new IllegalArgumentException("Multiple Content-Length values found: " + contentLengthFields);\<close>}. ES does not change the default (see the overview).
  Sign, empty and non-digit values are rejected too: @{verbatim \<open>if (firstField.isEmpty() || !Character.isDigit(firstField.charAt(0)))\<close>} ... @{verbatim \<open>throw new IllegalArgumentException("Content-Length value is not a number: " + firstField);\<close>}.
  Netty parses with @{verbatim \<open>Long.parseLong(firstField)\<close>}, so a value of 2^63 or more is rejected; that is a profile-level conjunct, see theory Expected_Outcome.

  \<^bold>\<open>known_codings = None, known_methods = None.\<close> Netty accepts any method token (@{verbatim \<open>HttpMethod.valueOf\<close>}: @{verbatim \<open>return new HttpMethod(name);\<close>}, whose constructor only checks
  @{verbatim \<open>HttpHeaderValidationUtil.validateToken(name)\<close>}, i.e. the spec @{text method} rule) and any coding before the final @{text chunked}
  (@{verbatim \<open>isLastTransferEncodingChunked\<close>}, HttpObjectDecoder.java L897-931, looks only at the last list member). R9112-6.1-09 (501 for an unknown coding) and R9110-9.1-02 (501 for an unknown method)
  are SHOULDs about the response status; with @{const None} they never fire. This is AF-16/AF-17, not a framing matter.

  \<^bold>\<open>All length limits None.\<close> The limits (@{verbatim \<open>maxInitialLineLength\<close>}, @{verbatim \<open>maxHeaderSize\<close>}, @{verbatim \<open>maxChunkSize\<close>}, Netty defaults 4096, 8192, 8192; ES settings @{verbatim \<open>http.max_initial_line_length\<close>},
  @{verbatim \<open>http.max_header_size\<close>}) are outside the contract. The profile therefore describes the traffic below the limits; the dependence of the verdict on segmentation at the limits is AF-18.
\<close>

definition es_profile_config :: server_config where
  \<open>es_profile_config =
    \<lparr>lenient = es_profile_leniency,
     CL_list_of_equal_values = False,
     max_method_length = None,
     max_target_length = None,
     known_codings = None,
     known_methods = None,
     max_chunk_ext_length = None,
     max_field_line_length = None,
     max_field_value_length = None,
     max_field_section_length = None\<rparr>\<close>

subsection \<open>The selection of requirement rows\<close>

text \<open>
  The selection starts from the default (MUST, MUST NOT, SHOULD, SHOULD NOT rows), removes the rows that are \<^emph>\<open>observations\<close> and adds the rows of lower level that
  Netty does enforce.

  \<^bold>\<open>Added (Netty enforces them).\<close>
  \<^item> R9112-6.3-02 (OUGHT) and R9112-6.1-12 (MAY): a request with both Transfer-Encoding and Content-Length. Netty rejects it for HTTP/1.1:
    @{verbatim \<open>throw new ContentLengthNotAllowedException("Content-Length are not allowed in HTTP/1.1 messages that contains a Transfer-Encoding header.");\<close>}
    (@{verbatim \<open>HttpObjectDecoder.java\<close>} L989-995, called from L886), and for HTTP/1.0 any Transfer-Encoding is rejected, L858-864:
    @{verbatim \<open>message.protocolVersion() != HttpVersion.HTTP_1_1 && useRfc9112TransferEncoding\<close>} then @{verbatim \<open>throw TRANSFER_ENCODING_NOT_ALLOWED;\<close>}.
    The row affects the message boundary, so it is enforced.

  \<^bold>\<open>Already in the default and enforced by Netty\<close> (kept): R9112-2.2-09 (whitespace line after the start-line), R9112-2.2-10 (Grammar), R9112-5.1-01 (whitespace before the colon:
  the name validator rejects a name with a trailing space, @{verbatim \<open>DefaultHttpHeadersFactory.java\<close>} L30-43), R9112-5.2-02 (obs-fold: replaced, so it never fires with @{text obs_fold_to_SP}),
  R9110-5.5-04 (CR, LF, NUL in a value), R9112-6.3-04 (Transfer-Encoding without final chunked: @{verbatim \<open>throw new IllegalArgumentException("The final transfer coding must be chunked for HTTP requests");\<close>}, L868-870),
  R9112-6.3-05/-06 (invalid Content-Length), R9112-7.1-02 (chunk framing), R9112-7.1-04 (chunked with parameters: @{verbatim \<open>HttpUtil.isTransferEncodingChunked\<close>} does not see @{text "chunked;x=y"}, so L868 rejects it).
  Rows with a limit or a known-list parameter (R9112-3-02, -3-03, R9112-6.1-09, R9110-5.4-02, R9110-9.1-02, R9112-7.1.1-02) are kept; with @{const None} they never fire.

  \<^bold>\<open>Left out (observations and known deviations).\<close> For each, Netty/ES does not enforce it and it cannot change the message boundary; the effect is on routing or response status.
  O-2, O-5 and O-6 are MUST-level rejections of the RFC that the profile ACCEPTS: a deliberate scope limit, not harmless, and candidates for narrowing the profile in future (PROFILE.md section 4).
  \<^item> O-1 R9112-2.2-04 (bare CR): see the discussion of the flags. In the request line the CR is replaced (the RFC option), elsewhere it is rejected by other rows. Nothing is tolerated.
  \<^item> O-2 R9112-3.2-06 (Host missing, repeated or invalid): ES never checks Host (AF-04). Known deviation: a MUST-level rejection that the profile accepts; Host does not delimit the message but it affects routing.
  \<^item> O-3 R9112-7.2-01 (parameters on a compression coding such as @{text "gzip;q=1"}): accepted by Netty as an unknown coding before @{text chunked}; framing is decided by @{text chunked} alone.
  \<^item> O-4 R9110-7.1-01 (@{text "*"} or authority form with the wrong method): Netty checks nothing but the characters of the target (@{verbatim \<open>HttpUtil.java\<close>} L105-117, @{verbatim \<open>ch <= ' ' || ch == 0x7F\<close>}).
  \<^item> O-5 R9110-9.3.6-02 (CONNECT target port) and O-6 R9110-4.2.1-02 / R9110-4.2.2-02 (empty host in an http/https URI) / O-7 R9110-4.2.4-02 (userinfo in the authority): these constrain the content of the target;
    Netty does not look at it. O-5 and O-6 are known deviations (MUST-level rejections that the profile accepts; they affect routing, not framing); O-7 is SHOULD-level. The Grammar row still requires the target to be in the RFC 3986/9112 forms.

  The MAY rows that only describe an optional \<^emph>\<open>reject\<close> that Netty does not take (R9112-3.3-01, R9112-6.3-11, R9110-6.2-06, R9110-9.3.1-01, R9110-9.3.2-03, R9110-9.3.5-01, R9110-10.1.1-04a) and the
  OUGHT rows R9112-7.1.1-02 and R9112-C.1-01 are not selected either. HTTP/0.9 (R9112-C.1-01) is outside the grammar anyway; a version other than 1.0/1.1 is outside the profile by the conjunct of
  theory Expected_Outcome (R9110-6.2-06).
\<close>

definition es_profile_observations :: \<open>string set\<close> where
  \<open>es_profile_observations =
    {''R9112-2.2-04'', ''R9112-3.2-06'', ''R9112-7.2-01'', ''R9110-7.1-01'', ''R9110-9.3.6-02'',
     ''R9110-4.2.1-02'', ''R9110-4.2.2-02'', ''R9110-4.2.4-02''}\<close>

definition es_profile_enforced_extra :: \<open>string set\<close> where
  \<open>es_profile_enforced_extra = {''R9112-6.3-02'', ''R9112-6.1-12''}\<close>

definition es_profile_selection :: selection where
  \<open>es_profile_selection =
    enabled_plus (enabled_except enabled_default es_profile_observations) es_profile_enforced_extra\<close>

subsection \<open>Checks of the choices\<close>

lemma es_profile_selection_iff:
  \<open>es_profile_selection r \<longleftrightarrow>
    (rq_level r \<in> {MUST, MUST_NOT, SHOULD, SHOULD_NOT} \<and> rq_id r \<notin> es_profile_observations) \<or> rq_id r \<in> es_profile_enforced_extra\<close>
  by (simp add: es_profile_selection_def enabled_plus_def enabled_except_def enabled_default_def)

lemma es_profile_selection_host_left_out: \<open>\<not> es_profile_selection rq_R9112_3_2_06\<close>
  by (simp add: es_profile_selection_iff rq_R9112_3_2_06_def mkreq_def es_profile_observations_def es_profile_enforced_extra_def)

lemma es_profile_selection_enforces_framing_rows:
  \<open>es_profile_selection rq_R9112_6_3_02\<close> \<open>es_profile_selection rq_R9112_6_1_12\<close> \<open>es_profile_selection rq_R9112_6_3_04\<close>
  \<open>es_profile_selection rq_R9112_6_3_05\<close> \<open>es_profile_selection rq_R9112_6_3_06\<close> \<open>es_profile_selection rq_R9112_7_1_02\<close>
  \<open>es_profile_selection rq_R9112_2_2_10\<close> \<open>es_profile_selection rq_R9112_5_1_01\<close> \<open>es_profile_selection rq_R9110_5_5_04\<close>
  by (simp_all add: es_profile_selection_iff rq_R9112_6_3_02_def rq_R9112_6_1_12_def rq_R9112_6_3_04_def
      rq_R9112_6_3_05_def rq_R9112_6_3_06_def rq_R9112_7_1_02_def rq_R9112_2_2_10_def rq_R9112_5_1_01_def
      rq_R9110_5_5_04_def mkreq_def es_profile_enforced_extra_def es_profile_observations_def)

lemma es_profile_config_leniency: \<open>lenient es_profile_config = es_profile_leniency\<close>
  by (simp add: es_profile_config_def)

lemma es_profile_skips_leading_CRLF: \<open>skip_leading_CRLF (lenient es_profile_config)\<close>
  by (simp add: es_profile_config_def es_profile_leniency_def)

end
