theory Netty_Http_Object_Decoder
  imports Netty_Decoder_Utilities
begin

section \<open>Overview\<close>

text \<open>
  A whole-buffer model of Netty's @{verbatim \<open>HttpObjectDecoder\<close>} (the request side, @{verbatim \<open>HttpRequestDecoder\<close>}), version
  4.1.142.Final, in the configuration that Elasticsearch uses (see @{verbatim \<open>conformance/IMPLEMENTATION_NOTES_ES.md\<close>}
  and @{verbatim \<open>conformance/IMPLEMENTATION_NOTES_DECODER.md\<close>}): @{text netty_elasticsearch_decoder_config}. This is step C2 of
  @{verbatim \<open>conformance/PLAN.md\<close>}. The helpers it uses (line and header parsers, @{verbatim \<open>splitInitialLine\<close>},
  @{verbatim \<open>splitHeader\<close>}, header validators, Content-Length and Transfer-Encoding handling, chunk size and chunk extension checks)
  are transcribed in theory @{text Netty_Decoder_Utilities} (step C1).

  \<^bold>\<open>Design.\<close> The model is a small-step state machine that follows the Java code at the level of the Netty classes:

  \<^item> @{text netty_decoder_state} holds every field of @{verbatim \<open>HttpObjectDecoder\<close>} that influences the decoded objects
    (@{verbatim \<open>currentState\<close>}, @{verbatim \<open>message\<close>}, @{verbatim \<open>name\<close>}, @{verbatim \<open>value\<close>}, @{verbatim \<open>contentLength\<close>},
    @{verbatim \<open>chunkSize\<close>}, @{verbatim \<open>chunked\<close>}, the two parsers, @{verbatim \<open>trailer\<close>}) and, as its last field, the cumulation
    buffer of @{verbatim \<open>ByteToMessageDecoder\<close>} (the bytes received and not yet consumed).
  \<^item> One definition per Java method or per @{verbatim \<open>case\<close>} label of @{verbatim \<open>decode\<close>}: @{text netty_decode_read_initial},
    @{text netty_decode_read_header} (with @{text netty_read_headers}), @{text netty_decode_read_variable_length_content},
    @{text netty_decode_read_fixed_length_content}, @{text netty_decode_read_chunk_size}, @{text netty_decode_read_chunked_content},
    @{text netty_decode_read_chunk_delimiter}, @{text netty_decode_read_chunk_footer} (with @{text netty_read_trailing_headers}) and
    @{text netty_decode_bad_message}. Java's @{verbatim \<open>switch\<close>} fall-through is modelled by @{text netty_decode_then}.
    @{text netty_decode} is @{verbatim \<open>decode\<close>}: one call, it returns the new state and the objects emitted by this call.
  \<^item> @{text netty_decode_last} is @{verbatim \<open>decodeLast\<close>}. @{text netty_call_decode} is @{verbatim \<open>ByteToMessageDecoder.callDecode\<close>}: the
    loop calling @{text netty_decode} while the buffer is readable. @{text netty_channel_read} is
    @{verbatim \<open>channelRead\<close>} (append the received bytes to the cumulation, then @{text netty_call_decode}), and
    @{text netty_channel_input_closed} is @{verbatim \<open>channelInputClosed\<close>} (@{text netty_call_decode}, then @{text netty_decode_last}).
  \<^item> @{text netty_decode_whole_buffer} runs a complete input: one @{text netty_channel_read} with all the bytes, followed by
    @{text netty_channel_input_closed} if the input ended. @{text netty_decode_segments} is the same for an input delivered
    in several reads.

  \<^bold>\<open>Why a cumulation-based small-step model.\<close> Netty processes the input incrementally: the parsers return @{verbatim \<open>null\<close>} when a line
  is incomplete (leaving the bytes in the cumulation, the parsers' sizes and partly parsed header fields in the decoder fields), and
  some states emit different chunks depending on how many bytes are available. A function from the complete input to the objects
  written in "one go" would have to re-derive this behaviour and could not state that it is the same as the incremental one.
  Mirroring @{verbatim \<open>channelRead\<close>}/@{verbatim \<open>callDecode\<close>}/@{verbatim \<open>decode\<close>} makes the model literally the Java, and the later
  step C4 (independence of how the input is segmented) is a statement about @{text netty_decode_segments}: the segmentation only
  determines when @{text netty_channel_read} is called.

  \<^bold>\<open>Output.\<close> The objects (@{text netty_http_object}) are the decoded @{verbatim \<open>HttpRequest\<close>} (a @{verbatim \<open>DefaultHttpRequest\<close>}, or the
  @{verbatim \<open>DefaultFullHttpRequest\<close>} @{verbatim \<open>GET /bad-request HTTP/1.0\<close>} of @{verbatim \<open>createInvalidMessage\<close>}), the
  @{verbatim \<open>HttpContent\<close>} chunks and the @{verbatim \<open>LastHttpContent\<close>} (with the trailing headers). A decoder failure is the
  @{text netty_decoder_result} of the object (@{verbatim \<open>DecoderResult.failure(cause)\<close>}); it carries the exception kind. After a failure the state is
  @{text Netty_bad_message}, which discards all further input.

  \<^bold>\<open>Variants.\<close> Every function takes a @{text netty_decoder_variant}: @{text netty_variant_as_shipped} is Netty as it behaves, and
  @{text netty_variant_assumed_fixes} adds the assumed fixes of @{verbatim \<open>conformance/ASSUMED_FIXES.md\<close>} used by the plan: AF-03
  (request-target syntax), AF-04 (@{verbatim \<open>Host\<close>}), AF-06 (HTTP version), AF-07 (WebSocket length), AF-08 (chunk extensions),
  AF-09 (trailer validation), AF-16 (unknown transfer coding) and, for the policy "strict parser, no leniency", AF-20 (leading CR/LF), AF-21 (request-line separators) and AF-22 (obs-fold). The definitions of the fixes are tagged with their ids.

  \<^bold>\<open>Omissions\<close> (see the section "Approximations in the model" of @{verbatim \<open>conformance/IMPLEMENTATION_NOTES_DECODER.md\<close>}):
  the state @{verbatim \<open>UPGRADED\<close>} and @{verbatim \<open>isSwitchingToNonHttp1Protocol\<close>} (responses only), @{verbatim \<open>resetRequested\<close>} and
  @{verbatim \<open>contentConsumed\<close>} (user events), @{verbatim \<open>isContentAlwaysEmpty\<close>} (constant @{term False} for requests), the sizes of
  @{verbatim \<open>HttpMessageDecoderResult\<close>}, and the zero-copy slices of @{verbatim \<open>ByteBuf\<close>} (the content is copied).
\<close>

section \<open>Types\<close>

subsection \<open>States and decoded objects\<close>

text \<open>
  The enumeration @{verbatim \<open>State\<close>} (@{verbatim \<open>HttpObjectDecoder.java:224-237\<close>}), without @{verbatim \<open>UPGRADED\<close>}, which is only entered when a
  response switches protocol.

  [HttpObjectDecoder.java:224-237]
  @{verbatim \<open>    private enum State {
        SKIP_INITIAL_LINE_CHARS,
        SKIP_CONTROL_CHARS,
        READ_INITIAL,
        READ_HEADER,
        READ_VARIABLE_LENGTH_CONTENT,
        READ_FIXED_LENGTH_CONTENT,
        READ_CHUNK_SIZE,
        READ_CHUNKED_CONTENT,
        READ_CHUNK_DELIMITER,
        READ_CHUNK_FOOTER,
        BAD_MESSAGE,
        UPGRADED
    }\<close>}
\<close>

datatype netty_state =
    Netty_skip_control_chars
  | Netty_skip_initial_line_chars
  | Netty_read_initial
  | Netty_read_header
  | Netty_read_variable_length_content
  | Netty_read_fixed_length_content
  | Netty_read_chunk_size
  | Netty_read_chunked_content
  | Netty_read_chunk_delimiter
  | Netty_read_chunk_footer
  | Netty_bad_message

text \<open>
  @{verbatim \<open>DecoderResult\<close>}: success, or failure with the cause. Only the kind of the exception is kept.
\<close>

datatype netty_decoder_result = Netty_decoder_success | Netty_decoder_failure netty_exception

text \<open>
  An @{verbatim \<open>HttpRequest\<close>}: the request line (method, URI, version), the headers, the decoder result, and whether it is a
  @{verbatim \<open>FullHttpRequest\<close>} (only the @{verbatim \<open>createInvalidMessage\<close>} message is).
\<close>

record netty_http_request =
  netty_req_line :: netty_request_line
  netty_req_headers :: netty_headers
  netty_req_result :: netty_decoder_result
  netty_req_full :: bool

text \<open>
  The objects added to the output list. @{text Netty_http_content_object} is a @{verbatim \<open>DefaultHttpContent\<close>} (its bytes are an octet
  string). @{text Netty_last_http_content_object} is a @{verbatim \<open>LastHttpContent\<close>}: the last bytes of the content (empty except for the last
  piece of fixed-length content), the trailing headers and the decoder result. In particular
  @{verbatim \<open>LastHttpContent.EMPTY_LAST_CONTENT\<close>} is @{term \<open>Netty_last_http_content_object [] [] Netty_decoder_success\<close>}.
\<close>

datatype netty_http_object =
    Netty_http_request_object netty_http_request
  | Netty_http_content_object string
  | Netty_last_http_content_object string netty_headers netty_decoder_result

definition netty_empty_last_content :: netty_http_object where
  \<open>netty_empty_last_content = Netty_last_http_content_object [] [] Netty_decoder_success\<close>

subsection \<open>The decoder state\<close>

text \<open>
  The fields of @{verbatim \<open>HttpObjectDecoder\<close>} (and of the cumulation of @{verbatim \<open>ByteToMessageDecoder\<close>}).

  [HttpObjectDecoder.java:196-209]
  @{verbatim \<open>    private HttpMessage message;
    private long chunkSize;
    private long contentLength = Long.MIN_VALUE;
    private boolean chunked;
    // Whether any part of the body of the current message has been consumed from the input.
    private boolean contentConsumed;
    private boolean isSwitchingToNonHttp1Protocol;

    private final AtomicBoolean resetRequested = new AtomicBoolean();

    // These will be updated by splitHeader(...)
    private AsciiString name;
    private String value;
    private LastHttpContent trailer;\<close>}

  The Java @{verbatim \<open>name\<close>} is @{verbatim \<open>null\<close>} or a name (@{term None}/@{term Some}); @{verbatim \<open>value\<close>} is only meaningful when @{verbatim \<open>name\<close>} is not
  @{verbatim \<open>null\<close>}. The pending trailer is the list of trailing headers collected so far (@{verbatim \<open>null\<close>}: @{term None}). The Java
  @{verbatim \<open>lineParser\<close>} also remembers, through @{verbatim \<open>currentState == SKIP_INITIAL_LINE_CHARS\<close>}, whether it is still skipping leading line
  characters; the model reads this off @{text netty_ds_state}. @{verbatim \<open>Long.MIN_VALUE\<close>} marks an unknown content length.
\<close>

definition netty_long_min_value :: int where
  \<open>netty_long_min_value = -9223372036854775808\<close>

record netty_decoder_state =
  netty_ds_state :: netty_state
  netty_ds_message :: \<open>netty_http_request option\<close>
  netty_ds_name :: \<open>netty_header_name option\<close>
  netty_ds_value :: string
  netty_ds_content_length :: int
  netty_ds_chunk_size :: int
  netty_ds_chunked :: bool
  netty_ds_line_parser :: netty_header_parser
  netty_ds_header_parser :: netty_header_parser
  netty_ds_trailer :: \<open>netty_headers option\<close>
  netty_ds_buffer :: \<open>int list\<close>

text \<open>
  The state of a freshly created decoder (the constructor, @{verbatim \<open>HttpObjectDecoder(HttpDecoderConfig)\<close>}), with an empty cumulation.
\<close>

definition netty_initial_decoder_state :: \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state\<close> where
  \<open>netty_initial_decoder_state variant config =
    \<lparr> netty_ds_state = Netty_skip_initial_line_chars, netty_ds_message = None, netty_ds_name = None, netty_ds_value = [],
      netty_ds_content_length = netty_long_min_value, netty_ds_chunk_size = 0, netty_ds_chunked = False,
      netty_ds_line_parser = \<lparr> netty_hp_max_length = netty_config_max_initial_line_length config, netty_hp_size = 0,
                               netty_hp_cr_at_limit_waits = netty_fix_cr_at_limit variant \<rparr>,
      netty_ds_header_parser = \<lparr> netty_hp_max_length = netty_config_max_header_size config, netty_hp_size = 0,
                                 netty_hp_cr_at_limit_waits = netty_fix_cr_at_limit variant \<rparr>,
      netty_ds_trailer = None, netty_ds_buffer = [] \<rparr>\<close>

definition netty_ds_headers :: \<open>netty_decoder_state \<Rightarrow> netty_headers\<close> where
  \<open>netty_ds_headers st = (case netty_ds_message st of Some m \<Rightarrow> netty_req_headers m | None \<Rightarrow> [])\<close>

definition netty_ds_set_headers :: \<open>netty_decoder_state \<Rightarrow> netty_headers \<Rightarrow> netty_decoder_state\<close> where
  \<open>netty_ds_set_headers st h =
    st\<lparr> netty_ds_message := (case netty_ds_message st of Some m \<Rightarrow> Some (m\<lparr> netty_req_headers := h \<rparr>) | None \<Rightarrow> None) \<rparr>\<close>

section \<open>Helpers: failures, resets and header updates\<close>

text \<open>
  The request decoder is the subclass that fixes @{verbatim \<open>isDecodingRequest\<close>}.

  [HttpRequestDecoder.java:384-386]
  @{verbatim \<open>    protected boolean isDecodingRequest() {
        return true;
    }\<close>}
\<close>

definition netty_is_decoding_request :: bool where
  \<open>netty_is_decoding_request = True\<close>

text \<open>
  Functions that update the state and may fail return a @{text netty_st_result}: the failure carries the state reached so far,
  because the invalid message made by @{verbatim \<open>invalidMessage\<close>} is the current @{verbatim \<open>message\<close>}, with the headers parsed so far.
\<close>

datatype netty_st_result = Netty_st_ok netty_decoder_state | Netty_st_fails netty_decoder_state netty_exception

definition netty_st_bind :: \<open>netty_st_result \<Rightarrow> (netty_decoder_state \<Rightarrow> netty_st_result) \<Rightarrow> netty_st_result\<close> where
  \<open>netty_st_bind r f = (case r of Netty_st_ok st \<Rightarrow> f st | Netty_st_fails st e \<Rightarrow> Netty_st_fails st e)\<close>

subsection \<open>Messages and resets\<close>

text \<open>
  @{verbatim \<open>createInvalidMessage\<close>}: the message that stands for a request that could not be decoded.

  [HttpRequestDecoder.java:377-381]
  @{verbatim \<open>    @Override
    protected HttpMessage createInvalidMessage() {
        return new DefaultFullHttpRequest(HttpVersion.HTTP_1_0, HttpMethod.GET, "/bad-request",
                Unpooled.buffer(0), headersFactory, trailersFactory);
    }\<close>}
\<close>

definition netty_create_invalid_message :: netty_http_request where
  \<open>netty_create_invalid_message =
    \<lparr> netty_req_line = \<lparr> netty_rl_method = ''GET'', netty_rl_uri = ''/bad-request'', netty_rl_version = netty_http_1_0 \<rparr>,
      netty_req_headers = [], netty_req_result = Netty_decoder_success, netty_req_full = True \<rparr>\<close>

text \<open>
  @{verbatim \<open>addCurrentMessage\<close>}: hand the message over to the output. The Java asserts that there is a message.

  [HttpObjectDecoder.java:662-667]
  @{verbatim \<open>    private void addCurrentMessage(List<Object> out) {
        HttpMessage message = this.message;
        assert message != null;
        this.message = null;
        out.add(message);
    }\<close>}
\<close>

definition netty_add_current_message :: \<open>netty_decoder_state \<Rightarrow> netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_add_current_message st =
    (case netty_ds_message st of
       Some m \<Rightarrow> (st\<lparr> netty_ds_message := None \<rparr>, [Netty_http_request_object m])
     | None \<Rightarrow> (st, []))\<close>

text \<open>
  @{verbatim \<open>clearContentLength\<close>} and @{verbatim \<open>resetNow\<close>}. The branch for @{verbatim \<open>isSwitchingToNonHttp1Protocol\<close>} (@{verbatim \<open>UPGRADED\<close>}) is
  not transcribed: the flag is only set for responses. @{verbatim \<open>resetRequested\<close>} and @{verbatim \<open>contentConsumed\<close>} are not modelled.

  [HttpObjectDecoder.java:1002-1004]
  @{verbatim \<open>    protected final void clearContentLength() {
        contentLength = Long.MIN_VALUE;
    }\<close>}

  [HttpObjectDecoder.java:719-737]
  @{verbatim \<open>    private void resetNow() {
        message = null;
        name = null;
        value = null;
        clearContentLength();
        chunked = false;
        contentConsumed = false;
        lineParser.reset();
        headerParser.reset();
        trailer = null;
        if (isSwitchingToNonHttp1Protocol) {
            isSwitchingToNonHttp1Protocol = false;
            currentState = State.UPGRADED;
            return;
        }

        resetRequested.lazySet(false);
        currentState = State.SKIP_INITIAL_LINE_CHARS;
    }\<close>}
\<close>

definition netty_clear_content_length :: \<open>netty_decoder_state \<Rightarrow> netty_decoder_state\<close> where
  \<open>netty_clear_content_length st = st\<lparr> netty_ds_content_length := netty_long_min_value \<rparr>\<close>

definition netty_reset_now :: \<open>netty_decoder_state \<Rightarrow> netty_decoder_state\<close> where
  \<open>netty_reset_now st =
    netty_clear_content_length
      (st\<lparr> netty_ds_message := None, netty_ds_name := None, netty_ds_value := [], netty_ds_chunked := False,
           netty_ds_line_parser := netty_header_parser_reset (netty_ds_line_parser st),
           netty_ds_header_parser := netty_header_parser_reset (netty_ds_header_parser st),
           netty_ds_trailer := None, netty_ds_state := Netty_skip_initial_line_chars \<rparr>)\<close>

text \<open>
  @{verbatim \<open>invalidMessage\<close>} and @{verbatim \<open>invalidChunk\<close>}. They enter @{text Netty_bad_message}, drop the pending message and trailer and skip the
  rest of the buffer. @{verbatim \<open>invalidMessage\<close>} returns the current message (or the synthetic invalid message) with a failure decoder result;
  @{verbatim \<open>invalidChunk\<close>} an empty @{verbatim \<open>LastHttpContent\<close>} with a failure decoder result.

  [HttpObjectDecoder.java:739-754]
  @{verbatim \<open>    private HttpMessage invalidMessage(HttpMessage current, ByteBuf in, Exception cause) {
        currentState = State.BAD_MESSAGE;
        message = null;
        trailer = null;

        // Advance the readerIndex so that ByteToMessageDecoder does not complain
        // when we produced an invalid message without consuming anything.
        in.skipBytes(in.readableBytes());

        if (current == null) {
            current = createInvalidMessage();
        }
        current.setDecoderResult(DecoderResult.failure(cause));

        return current;
    }\<close>}
\<close>

definition netty_invalid_message ::
  \<open>netty_decoder_state \<Rightarrow> netty_exception \<Rightarrow> netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_invalid_message st cause =
    (let current = (case netty_ds_message st of Some m \<Rightarrow> m | None \<Rightarrow> netty_create_invalid_message)
     in (st\<lparr> netty_ds_state := Netty_bad_message, netty_ds_message := None, netty_ds_trailer := None, netty_ds_buffer := [] \<rparr>,
         [Netty_http_request_object (current\<lparr> netty_req_result := Netty_decoder_failure cause \<rparr>)]))\<close>

text \<open>
  [HttpObjectDecoder.java:766-778]
  @{verbatim \<open>    private HttpContent invalidChunk(ByteBuf in, Exception cause) {
        currentState = State.BAD_MESSAGE;
        message = null;
        trailer = null;

        // Advance the readerIndex so that ByteToMessageDecoder does not complain
        // when we produced an invalid message without consuming anything.
        in.skipBytes(in.readableBytes());

        HttpContent chunk = new DefaultLastHttpContent(Unpooled.EMPTY_BUFFER);
        chunk.setDecoderResult(DecoderResult.failure(cause));
        return chunk;
    }\<close>}
\<close>

definition netty_invalid_chunk ::
  \<open>netty_decoder_state \<Rightarrow> netty_exception \<Rightarrow> netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_invalid_chunk st cause =
    (st\<lparr> netty_ds_state := Netty_bad_message, netty_ds_message := None, netty_ds_trailer := None, netty_ds_buffer := [] \<rparr>,
     [Netty_last_http_content_object [] [] (Netty_decoder_failure cause)])\<close>

subsection \<open>The request line: createMessage and AF-03\<close>

text \<open>
  The Java @{verbatim \<open>createMessage\<close>} (strict version checking, @{verbatim \<open>HttpMethod.valueOf\<close>}, and the token validation in the
  @{verbatim \<open>DefaultHttpRequest\<close>} constructor) is @{text netty_create_message} of theory @{text Netty_Decoder_Utilities}.

  [HttpRequestDecoder.java:217-223]
  @{verbatim \<open>    @Override
    protected HttpMessage createMessage(String[] initialLine) throws Exception {
        return new DefaultHttpRequest(
                // Do strict version checking
                HttpVersion.valueOf(initialLine[2], true),
                HttpMethod.valueOf(initialLine[0]), initialLine[1], headersFactory);
    }\<close>}

  AF-03 (assumed fix, no Java): the request-target must match the grammar @{term request_target} of RFC 9112 section 3.2;
  otherwise the decoder fails. @{text netty_octets_match} decides membership of an octet string in the language of a rule.
\<close>

definition netty_octets_match :: \<open>abnf \<Rightarrow> string \<Rightarrow> bool\<close> where
  \<open>netty_octets_match e w = ([] \<in> set (rm e w))\<close>

lemma netty_octets_match_iff: \<open>netty_octets_match e w \<longleftrightarrow> w \<in> lang e\<close>
  by (simp add: netty_octets_match_def lang_iff_rm)

definition netty_check_request_target_assumed_fix_af_03 :: \<open>string \<Rightarrow> unit netty_result\<close> where
  \<open>netty_check_request_target_assumed_fix_af_03 request_uri =
    (if netty_octets_match request_target request_uri then Netty_returns ()
     else Netty_throws (Illegal_argument_exception ''request-target does not match RFC 9112 request-target''))\<close>

definition netty_request_decoder_create_message ::
  \<open>netty_decoder_variant \<Rightarrow> string \<times> string \<times> string \<Rightarrow> netty_request_line netty_result\<close> where
  \<open>netty_request_decoder_create_message variant initial_line =
    netty_bind (netty_create_message variant initial_line) (\<lambda>request_line.
      if netty_fix_request_target variant
      then netty_bind (netty_check_request_target_assumed_fix_af_03 (netty_rl_uri request_line)) (\<lambda>_. Netty_returns request_line)
      else Netty_returns request_line)\<close>

subsection \<open>Header updates\<close>

text \<open>
  @{verbatim \<open>HttpHeaders.remove\<close>}, @{verbatim \<open>set\<close>} (remove all fields of the name, then add one at the end; @{verbatim \<open>DefaultHeaders.set\<close>},
  @{verbatim \<open>DefaultHeaders.java:468-477\<close>}) and the decimal rendering of a content length (@{verbatim \<open>String.valueOf(long)\<close>}).
\<close>

definition netty_headers_remove :: \<open>netty_headers \<Rightarrow> netty_header_name \<Rightarrow> netty_headers\<close> where
  \<open>netty_headers_remove headers name =
    filter (\<lambda>nv. \<not> netty_ascii_string_equals_ignore_case (fst nv) name) headers\<close>

definition netty_headers_set :: \<open>netty_headers \<Rightarrow> netty_header_name \<Rightarrow> netty_header_value \<Rightarrow> netty_headers\<close> where
  \<open>netty_headers_set headers name value = netty_headers_remove headers name @ [(name, value)]\<close>

function netty_decimal_of_nat :: \<open>nat \<Rightarrow> string\<close> where
  \<open>netty_decimal_of_nat n =
    (if n < 10 then [char_of (48 + n)] else netty_decimal_of_nat (n div 10) @ [char_of (48 + n mod 10)])\<close>
  by pat_completeness auto
termination
  by (relation \<open>measure id\<close>) auto

definition netty_header_name_connection :: netty_header_name where
  \<open>netty_header_name_connection = netty_bytes_of_string ''connection''\<close>

definition netty_header_name_host :: netty_header_name where
  \<open>netty_header_name_host = netty_bytes_of_string ''host''\<close>

text \<open>
  @{verbatim \<open>HttpUtil.setKeepAlive(HttpHeaders, HttpVersion, boolean)\<close>}.

  [HttpUtil.java:174-188]
  @{verbatim \<open>    public static void setKeepAlive(HttpHeaders h, HttpVersion httpVersion, boolean keepAlive) {
        if (httpVersion.isKeepAliveDefault()) {
            if (keepAlive) {
                h.remove(HttpHeaderNames.CONNECTION);
            } else {
                h.set(HttpHeaderNames.CONNECTION, HttpHeaderValues.CLOSE);
            }
        } else {
            if (keepAlive) {
                h.set(HttpHeaderNames.CONNECTION, HttpHeaderValues.KEEP_ALIVE);
            } else {
                h.remove(HttpHeaderNames.CONNECTION);
            }
        }
    }\<close>}
\<close>

definition netty_http_util_set_keep_alive ::
  \<open>netty_headers \<Rightarrow> netty_http_version \<Rightarrow> bool \<Rightarrow> netty_headers\<close> where
  \<open>netty_http_util_set_keep_alive h http_version keep_alive =
    (if netty_hv_keep_alive_default http_version
     then (if keep_alive then netty_headers_remove h netty_header_name_connection
           else netty_headers_set h netty_header_name_connection ''close'')
     else (if keep_alive then netty_headers_set h netty_header_name_connection ''keep-alive''
           else netty_headers_remove h netty_header_name_connection))\<close>

text \<open>
  @{verbatim \<open>isLengthEqual\<close>}: whether the trimmed Content-Length field is textually the number @{verbatim \<open>Long.parseLong\<close>} gives
  (used to avoid re-ordering headers).

  [HttpObjectDecoder.java:933-939]
  @{verbatim \<open>    private static boolean isLengthEqual(String lengthValue, long contentLength) {
        try {
            return Long.parseLong(lengthValue) == contentLength;
        } catch (NumberFormatException e) {
            return false;
        }
    }\<close>}
\<close>

definition netty_is_length_equal :: \<open>string \<Rightarrow> int \<Rightarrow> bool\<close> where
  \<open>netty_is_length_equal length_value content_length =
    (case netty_long_parse_long length_value of
       Netty_returns n \<Rightarrow> n = content_length
     | Netty_throws _ \<Rightarrow> False)\<close>

text \<open>
  @{verbatim \<open>handleTransferEncodingChunkedWithContentLength\<close>}: a request with both @{verbatim \<open>Transfer-Encoding: chunked\<close>} and
  @{verbatim \<open>Content-Length\<close>}. With @{verbatim \<open>useRfc9112TransferEncoding\<close>} (the default, and ES's configuration) it is rejected.

  [HttpObjectDecoder.java:989-1000]
  @{verbatim \<open>    protected void handleTransferEncodingChunkedWithContentLength(HttpMessage message) {
        clearContentLength();
        if (useRfc9112TransferEncoding) {
            throw new ContentLengthNotAllowedException(
                    "Content-Length are not allowed in HTTP/1.1 messages that contains a Transfer-Encoding header.");
        } else {
            message.headers().remove(HttpHeaderNames.CONTENT_LENGTH);
            if (isDecodingRequest()) {
                HttpUtil.setKeepAlive(message, false);
            }
        }
    }\<close>}
\<close>

definition netty_handle_transfer_encoding_chunked_with_content_length ::
  \<open>netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_st_result\<close> where
  \<open>netty_handle_transfer_encoding_chunked_with_content_length config st0 =
    (let st = netty_clear_content_length st0
     in if netty_config_use_rfc9112_transfer_encoding config
        then Netty_st_fails st Content_length_not_allowed_exception
        else
          (let st1 = netty_ds_set_headers st (netty_headers_remove (netty_ds_headers st) netty_header_name_content_length)
           in (case netty_ds_message st1 of
                 Some m \<Rightarrow>
                   (if netty_is_decoding_request
                    then Netty_st_ok (netty_ds_set_headers st1
                           (netty_http_util_set_keep_alive (netty_ds_headers st1) (netty_rl_version (netty_req_line m)) False))
                    else Netty_st_ok st1)
               | None \<Rightarrow> Netty_st_ok st1)))\<close>

section \<open>Reading the header section\<close>

text \<open>
  @{verbatim \<open>readHeaders\<close>} returns the next state, or @{verbatim \<open>null\<close>} when more bytes are needed, or throws.
  @{text netty_headers_outcome} is this result. Each parse of a line (@{verbatim \<open>headerParser.parse(buffer, defaultStrictCRLFCheck)\<close>}) consumes
  bytes of the cumulation and updates the size of the parser, also when it returns @{verbatim \<open>null\<close>} or throws: this is
  @{text netty_header_parser_step}.
\<close>

datatype netty_headers_outcome =
    Netty_headers_incomplete
  | Netty_headers_next netty_state
  | Netty_headers_throws netty_exception

definition netty_header_parser_step ::
  \<open>netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_decoder_state \<times> netty_parse_outcome\<close> where
  \<open>netty_header_parser_step config st =
    (let r = netty_header_parser_parse netty_header_parser_new_exception (netty_ds_header_parser st) (netty_ds_buffer st)
               (netty_default_strict_crlf_check config)
     in (st\<lparr> netty_ds_buffer := netty_pr_remaining r, netty_ds_header_parser := netty_pr_parser r \<rparr>, netty_pr_outcome r))\<close>

text \<open>
  The adding of the pending header (@{verbatim \<open>headers.add(name, value)\<close>}, which validates the name and the value) is used
  twice by @{verbatim \<open>readHeaders\<close>}.
\<close>

definition netty_add_pending_header :: \<open>netty_decoder_state \<Rightarrow> netty_st_result\<close> where
  \<open>netty_add_pending_header st =
    (case netty_ds_name st of
       None \<Rightarrow> Netty_st_ok st
     | Some name \<Rightarrow>
         (case netty_headers_add (netty_ds_headers st) name (netty_ds_value st) of
            Netty_returns h \<Rightarrow> Netty_st_ok (netty_ds_set_headers st h)
          | Netty_throws e \<Rightarrow> Netty_st_fails st e))\<close>

text \<open>
  The body of the loop of @{verbatim \<open>readHeaders\<close>} for a non-empty line: a continuation line (starting with SP or HTAB while a
  header is pending) extends the pending value, any other line adds the pending header and starts a new one with
  @{verbatim \<open>splitHeader\<close>} (@{text netty_split_header}).

  [HttpObjectDecoder.java:791-806]
  @{verbatim \<open>        while (lineLength > 0) {
            final byte[] lineContent = line.array();
            final int startLine = line.arrayOffset() + line.readerIndex();
            final byte firstChar = lineContent[startLine];
            if (name != null && (firstChar == ' ' || firstChar == '\t')) {
                //please do not make one line from below code
                //as it breaks +XX:OptimizeStringConcat optimization
                String trimmedLine = langAsciiString(lineContent, startLine, lineLength).trim();
                String valueStr = value;
                value = valueStr + ' ' + trimmedLine;
            } else {
                if (name != null) {
                    headers.add(name, value);
                }
                splitHeader(lineContent, startLine, lineLength);
            }\<close>}
\<close>

definition netty_read_headers_handle_line :: \<open>netty_decoder_state \<Rightarrow> int list \<Rightarrow> netty_st_result\<close> where
  \<open>netty_read_headers_handle_line st line =
    (if netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)
     then Netty_st_ok (st\<lparr> netty_ds_value := netty_append_continuation_line (netty_ds_value st) line \<rparr>)
     else
       netty_st_bind (netty_add_pending_header st) (\<lambda>st1.
         (case netty_split_header netty_is_decoding_request line of
            Netty_throws e \<Rightarrow> Netty_st_fails st1 e
          | Netty_returns (name, value) \<Rightarrow> Netty_st_ok (st1\<lparr> netty_ds_name := Some name, netty_ds_value := value \<rparr>))))\<close>

subsection \<open>After the empty line: Host (AF-04), Content-Length and Transfer-Encoding\<close>

text \<open>
  AF-04 (assumed fix, no Java): after the headers are parsed, an HTTP/1.1 request must have exactly one @{verbatim \<open>Host\<close>} field line, and
  every @{verbatim \<open>Host\<close>} value must match the grammar @{term Host} (RFC 9112 section 3.2, RFC 9110 section 7.2).
  Exact reading of RFC 9112 section 3.2: a @{verbatim \<open>Host\<close>} field line is \<^emph>\<open>required\<close> (exactly one) only for an "HTTP/1.1 request", which is
  read as major version 1 and minor version at least 1 (RFC 9110 section 6.2: a higher minor version is processed as the highest
  minor version of that major version; this agrees with AF-06). For any other version (HTTP/1.0 and earlier, other major
  versions) a missing @{verbatim \<open>Host\<close>} is accepted. For every version, more than one @{verbatim \<open>Host\<close>} field line, or a @{verbatim \<open>Host\<close>} value that
  does not match the grammar, is a failure. The failure is reported as an @{verbatim \<open>IllegalArgumentException\<close>} in @{verbatim \<open>readHeaders\<close>}, so the message
  is the partly parsed request with a failed decoder result.
\<close>

definition netty_check_host_header_assumed_fix_af_04 ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_state \<Rightarrow> netty_st_result\<close> where
  \<open>netty_check_host_header_assumed_fix_af_04 variant st =
    (case netty_ds_message st of
       None \<Rightarrow> Netty_st_ok st
     | Some m \<Rightarrow>
         (let hosts = netty_headers_get_all (netty_req_headers m) netty_header_name_host;
              http_version = netty_rl_version (netty_req_line m)
          in if netty_fix_host_header variant
                \<and> ((netty_hv_major http_version = 1 \<and> netty_hv_minor http_version \<ge> 1 \<and> length hosts \<noteq> 1)
                      \<or> (\<exists>h \<in> set hosts. \<not> netty_octets_match Host h))
             then Netty_st_fails st (Illegal_argument_exception ''missing, duplicate or invalid Host header'')
             else Netty_st_ok st))\<close>

text \<open>
  The Content-Length part of @{verbatim \<open>readHeaders\<close>}. @{verbatim \<open>HttpUtil.normalizeAndGetContentLength\<close>} is
  @{text netty_normalize_and_get_content_length} (the version argument is dropped there), @{verbatim \<open>getWebSocketContentLength\<close>} (AF-07) is
  @{text netty_get_web_socket_content_length_in}. The header is rewritten only if there are several fields or the text of the
  field is not the number.

  [HttpObjectDecoder.java:828-848]
  @{verbatim \<open>        List<String> contentLengthFields = headers.getAll(HttpHeaderNames.CONTENT_LENGTH);
        if (!contentLengthFields.isEmpty()) {
            HttpVersion version = message.protocolVersion();
            boolean isHttp10OrEarlier = version.majorVersion() < 1 || (version.majorVersion() == 1
                    && version.minorVersion() == 0);
            // Guard against multiple Content-Length headers as stated in
            // https://tools.ietf.org/html/rfc7230#section-3.3.2:
            contentLength = HttpUtil.normalizeAndGetContentLength(contentLengthFields,
                    isHttp10OrEarlier, allowDuplicateContentLengths);
            if (contentLength != -1) {
                String lengthValue = contentLengthFields.get(0).trim();
                if (contentLengthFields.size() > 1 || // don't unnecessarily re-order headers
                        !isLengthEqual(lengthValue, contentLength)) {
                    headers.set(HttpHeaderNames.CONTENT_LENGTH, contentLength);
                }
            }
        } else {
            // We know the content length if it's a Web Socket message even if
            // Content-Length header is missing.
            contentLength = HttpUtil.getWebSocketContentLength(message);
        }\<close>}
\<close>

definition netty_read_headers_content_length ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_st_result\<close> where
  \<open>netty_read_headers_content_length variant config st =
    (let headers = netty_ds_headers st;
         content_length_fields = netty_headers_get_all headers netty_header_name_content_length;
         method_name = (case netty_ds_message st of Some m \<Rightarrow> netty_rl_method (netty_req_line m) | None \<Rightarrow> [])
     in if content_length_fields \<noteq> []
        then
          (case netty_normalize_and_get_content_length content_length_fields (netty_config_allow_duplicate_content_lengths config) of
             Netty_throws e \<Rightarrow> Netty_st_fails st e
           | Netty_returns content_length \<Rightarrow>
               (let st1 = st\<lparr> netty_ds_content_length := content_length \<rparr>
                in if content_length \<noteq> - 1
                   then
                     (let length_value = netty_string_trim (hd content_length_fields)
                      in if length content_length_fields > 1 \<or> \<not> netty_is_length_equal length_value content_length
                         then Netty_st_ok (netty_ds_set_headers st1
                                (netty_headers_set headers netty_header_name_content_length (netty_decimal_of_nat (nat content_length))))
                         else Netty_st_ok st1)
                   else Netty_st_ok st1))
        else Netty_st_ok (st\<lparr> netty_ds_content_length :=
                 netty_get_web_socket_content_length_in variant headers (Netty_request_message method_name) \<rparr>))\<close>

text \<open>
  The Transfer-Encoding part of @{verbatim \<open>readHeaders\<close>} and the choice of the next state. @{verbatim \<open>isContentAlwaysEmpty\<close>} is
  false for a request (it only looks at @{verbatim \<open>HttpResponse\<close>}), so the branch that returns @{verbatim \<open>SKIP_CONTROL_CHARS\<close>} is not
  transcribed. @{verbatim \<open>message.protocolVersion() != HttpVersion.HTTP_1_1\<close>} compares object identities: @{text netty_hv_identity}
  tells whether the version is the constant @{verbatim \<open>HTTP_1_1\<close>}. The Java also tests @{verbatim \<open>contentLengthFields\<close>}, which is read before
  the headers are rewritten; rewriting does not change whether the list is empty.

  [HttpObjectDecoder.java:857-864]
  @{verbatim \<open>        boolean hasTransferEncoding = message.headers().contains(HttpHeaderNames.TRANSFER_ENCODING);
        if (hasTransferEncoding &&
                message.protocolVersion() != HttpVersion.HTTP_1_1 &&
                useRfc9112TransferEncoding) {
            // The Transfer-Encoding header is not permitted at all with HTTP protocols older than 1.1,
            // and such requests must be rejected.
            throw TRANSFER_ENCODING_NOT_ALLOWED;
        }\<close>}

  [HttpObjectDecoder.java:865-870]
  @{verbatim \<open>        boolean isTransferEncodingChunked = HttpUtil.isTransferEncodingChunked(message);
        // Unlike responses, requests without a final chunked coding cannot use connection close for framing.
        // See https://datatracker.ietf.org/doc/html/rfc9112#section-6.3-4
        if (hasTransferEncoding && !isTransferEncodingChunked && isDecodingRequest()) {
            throw new IllegalArgumentException("The final transfer coding must be chunked for HTTP requests");
        }\<close>}

  [HttpObjectDecoder.java:871-895]
  @{verbatim \<open>        if (isTransferEncodingChunked) {
            this.chunked = true;
            // The "chunked must be the last encoding" rule (RFC 9112 6.1) is not specific to
            // HTTP/1.1 -- it applies to any message that carries a Transfer-Encoding header at
            // all. This validation must not be gated on protocolVersion(), since a decoder
            // configured with useRfc9112TransferEncoding(false) (see HttpDecoderConfig) can
            // still reach this point for HTTP/1.0 and other non-1.1 messages, and the ordering
            // requirement applies to those just as much as it does to HTTP/1.1.
            // See https://datatracker.ietf.org/doc/html/rfc9112#name-message-body-length
            if (!isLastTransferEncodingChunked(headers.getAll(HttpHeaderNames.TRANSFER_ENCODING))) {
                throw new IllegalArgumentException(
                        "chunked must be the last encoding present in the Transfer-Encoding header");
            }
            if (message.protocolVersion() == HttpVersion.HTTP_1_1) {
                if (!contentLengthFields.isEmpty()) {
                    handleTransferEncodingChunkedWithContentLength(message);
                }
            }
            return State.READ_CHUNK_SIZE;
        }
        if (contentLength >= 0) {
            return State.READ_FIXED_LENGTH_CONTENT;
        }
        return State.READ_VARIABLE_LENGTH_CONTENT;
    }\<close>}

  The test @{verbatim \<open>isLastTransferEncodingChunked\<close>} is @{text netty_is_last_transfer_encoding_chunked_in} (it throws for a chunked
  coding applied twice, and with AF-16 for an unknown coding before the final chunked).
\<close>

definition netty_read_headers_transfer_encoding ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_st_result\<close> where
  \<open>netty_read_headers_transfer_encoding variant config st =
    (let headers = netty_ds_headers st;
         is_http_1_1 = (case netty_ds_message st of
                          Some m \<Rightarrow> netty_hv_identity (netty_rl_version (netty_req_line m)) = Netty_http_1_1_constant
                        | None \<Rightarrow> False);
         content_length_fields = netty_headers_get_all headers netty_header_name_content_length;
         has_transfer_encoding = netty_headers_contains headers netty_header_name_transfer_encoding
     in if has_transfer_encoding \<and> \<not> is_http_1_1 \<and> netty_config_use_rfc9112_transfer_encoding config
        then Netty_st_fails st Transfer_encoding_not_allowed_exception
        else
          (let is_transfer_encoding_chunked = netty_is_transfer_encoding_chunked_in variant headers
           in if has_transfer_encoding \<and> \<not> is_transfer_encoding_chunked \<and> netty_is_decoding_request
              then Netty_st_fails st (Illegal_argument_exception ''The final transfer coding must be chunked for HTTP requests'')
              else if is_transfer_encoding_chunked
              then
                (let st1 = st\<lparr> netty_ds_chunked := True \<rparr>
                 in (case netty_is_last_transfer_encoding_chunked_in variant
                           (netty_headers_get_all headers netty_header_name_transfer_encoding) of
                       Netty_throws e \<Rightarrow> Netty_st_fails st1 e
                     | Netty_returns last_chunked \<Rightarrow>
                         (if \<not> last_chunked
                          then Netty_st_fails st1
                                 (Illegal_argument_exception ''chunked must be the last encoding present in the Transfer-Encoding header'')
                          else
                            netty_st_bind
                              (if is_http_1_1 \<and> content_length_fields \<noteq> []
                               then netty_handle_transfer_encoding_chunked_with_content_length config st1
                               else Netty_st_ok st1)
                              (\<lambda>st2. Netty_st_ok (st2\<lparr> netty_ds_state := Netty_read_chunk_size \<rparr>)))))
              else if netty_ds_content_length st \<ge> 0
              then Netty_st_ok (st\<lparr> netty_ds_state := Netty_read_fixed_length_content \<rparr>)
              else Netty_st_ok (st\<lparr> netty_ds_state := Netty_read_variable_length_content \<rparr>)))\<close>

subsection \<open>readHeaders\<close>

text \<open>
  The loop of @{verbatim \<open>readHeaders\<close>}. The Java @{verbatim \<open>while\<close>} loop is a primitive recursion on a fuel counter: every line that
  the parser returns consumes at least its line feed, so the loop makes at most @{term \<open>length buffer + 1\<close>} iterations and the fuel
  (the length of the buffer plus one when the loop is entered) is never exhausted. The first line has been parsed by the caller.

  [HttpObjectDecoder.java:807-813]
  @{verbatim \<open>
            line = headerParser.parse(buffer, defaultStrictCRLFCheck);
            if (line == null) {
                return null;
            }
            lineLength = line.readableBytes();
        }\<close>}

  [HttpObjectDecoder.java:815-822]
  @{verbatim \<open>        // Add the last header.
        if (name != null) {
            headers.add(name, value);
        }

        // reset name and value fields
        name = null;
        value = null;\<close>}
\<close>

definition netty_read_headers_finish ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_st_result\<close> where
  \<open>netty_read_headers_finish variant config st =
    netty_st_bind (netty_add_pending_header st) (\<lambda>st1.
      netty_st_bind (netty_check_host_header_assumed_fix_af_04 variant
                       (st1\<lparr> netty_ds_name := None, netty_ds_value := [] \<rparr>)) (\<lambda>st2.
        netty_st_bind (netty_read_headers_content_length variant config st2) (\<lambda>st3.
          netty_read_headers_transfer_encoding variant config st3)))\<close>

text \<open>
  AF-22 (assumed fix, no Java; policy "strict parser, no leniency"): obs-fold, a header line that starts with SP or HTAB while a header is pending, is
  an error instead of being appended to the pending value (RFC 9112 section 5.2: a server that is not willing to replace it with SP MUST reject the message
  with 400; the strict parser never replaces). The check is made before the Java body of the loop iteration, so
  @{const netty_read_headers_handle_line} stays exactly the Java. The failure is an @{verbatim \<open>IllegalArgumentException\<close>} raised in @{verbatim \<open>readHeaders\<close>}.
\<close>

definition netty_read_headers_handle_line_checked :: \<open>netty_decoder_variant \<Rightarrow> netty_decoder_state \<Rightarrow> int list \<Rightarrow> netty_st_result\<close> where
  \<open>netty_read_headers_handle_line_checked variant st line =
    (if netty_fix_obs_fold variant \<and> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)
     then Netty_st_fails st (Illegal_argument_exception ''AF-22: obs-fold line'')
     else netty_read_headers_handle_line st line)\<close>

lemma netty_read_headers_handle_line_checked_cases:
  obtains (fails) st1 e where \<open>netty_read_headers_handle_line_checked variant st line = Netty_st_fails st1 e\<close>
    \<open>st1 = st \<or> netty_read_headers_handle_line st line = Netty_st_fails st1 e\<close>
  | (ok) st1 where \<open>netty_read_headers_handle_line_checked variant st line = Netty_st_ok st1\<close> \<open>netty_read_headers_handle_line st line = Netty_st_ok st1\<close>
proof (cases \<open>netty_fix_obs_fold variant \<and> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)\<close>)
  case True
  then have c: \<open>netty_read_headers_handle_line_checked variant st line = Netty_st_fails st (Illegal_argument_exception ''AF-22: obs-fold line'')\<close>
    by (simp add: netty_read_headers_handle_line_checked_def)
  show ?thesis by (rule fails[OF c]) simp
next
  case False
  then have same: \<open>netty_read_headers_handle_line_checked variant st line = netty_read_headers_handle_line st line\<close>
    unfolding netty_read_headers_handle_line_checked_def by (rule if_not_P)
  show ?thesis
  proof (cases \<open>netty_read_headers_handle_line st line\<close>)
    case (Netty_st_ok st1)
    show ?thesis by (rule ok[of st1]) (simp_all add: same Netty_st_ok)
  next
    case (Netty_st_fails st1 e)
    show ?thesis by (rule fails[of st1 e]) (simp_all add: same Netty_st_fails)
  qed
qed

primrec netty_read_headers_loop ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> nat \<Rightarrow> netty_decoder_state \<Rightarrow> int list \<Rightarrow>
    netty_decoder_state \<times> netty_headers_outcome\<close> where
  \<open>netty_read_headers_loop variant config 0 st line = (st, Netty_headers_incomplete)\<close>
| \<open>netty_read_headers_loop variant config (Suc fuel) st line =
    (if line = []
     then (case netty_read_headers_finish variant config st of
             Netty_st_ok st1 \<Rightarrow> (st1, Netty_headers_next (netty_ds_state st1))
           | Netty_st_fails st1 e \<Rightarrow> (st1, Netty_headers_throws e))
     else
       (case netty_read_headers_handle_line_checked variant st line of
          Netty_st_fails st1 e \<Rightarrow> (st1, Netty_headers_throws e)
        | Netty_st_ok st1 \<Rightarrow>
            (case netty_header_parser_step config st1 of
               (st2, Netty_parse_incomplete) \<Rightarrow> (st2, Netty_headers_incomplete)
             | (st2, Netty_parse_throws e) \<Rightarrow> (st2, Netty_headers_throws e)
             | (st2, Netty_parse_line next_line) \<Rightarrow> netty_read_headers_loop variant config fuel st2 next_line)))\<close>

text \<open>
  [HttpObjectDecoder.java:780-790]
  @{verbatim \<open>    private State readHeaders(ByteBuf buffer) {
        final HttpMessage message = this.message;
        final HttpHeaders headers = message.headers();

        final HeaderParser headerParser = this.headerParser;

        ByteBuf line = headerParser.parse(buffer, defaultStrictCRLFCheck);
        if (line == null) {
            return null;
        }
        int lineLength = line.readableBytes();\<close>}
\<close>

definition netty_read_headers ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_decoder_state \<times> netty_headers_outcome\<close> where
  \<open>netty_read_headers variant config st =
    (case netty_header_parser_step config st of
       (st1, Netty_parse_incomplete) \<Rightarrow> (st1, Netty_headers_incomplete)
     | (st1, Netty_parse_throws e) \<Rightarrow> (st1, Netty_headers_throws e)
     | (st1, Netty_parse_line line) \<Rightarrow> netty_read_headers_loop variant config (length (netty_ds_buffer st1) + 1) st1 line)\<close>

section \<open>Reading the trailing headers\<close>

text \<open>
  @{verbatim \<open>readTrailingHeaders\<close>} returns the @{verbatim \<open>LastHttpContent\<close>} when the empty line has been read, or @{verbatim \<open>null\<close>} when more bytes
  are needed. The trailing headers collected so far are kept in the decoder field @{verbatim \<open>trailer\<close>} (@{text netty_ds_trailer}) between calls.
  The empty trailer (@{verbatim \<open>LastHttpContent.EMPTY_LAST_CONTENT\<close>}) and a @{verbatim \<open>DefaultLastHttpContent\<close>} without trailing headers are the
  same object in the model.
\<close>

datatype netty_trailer_outcome =
    Netty_trailer_incomplete
  | Netty_trailer_last netty_headers
  | Netty_trailer_throws netty_exception

text \<open>
  @{verbatim \<open>isPermittedTrailingHeader\<close>}: the three names that are never accepted as trailing headers.

  [HttpObjectDecoder.java:1063-1067]
  @{verbatim \<open>    private static boolean isPermittedTrailingHeader(final AsciiString name) {
        return !HttpHeaderNames.CONTENT_LENGTH.contentEqualsIgnoreCase(name) &&
               !HttpHeaderNames.TRANSFER_ENCODING.contentEqualsIgnoreCase(name) &&
               !HttpHeaderNames.TRAILER.contentEqualsIgnoreCase(name);
    }\<close>}
\<close>

definition netty_is_permitted_trailing_header :: \<open>netty_header_name \<Rightarrow> bool\<close> where
  \<open>netty_is_permitted_trailing_header name =
    (\<not> netty_ascii_string_equals_ignore_case netty_header_name_content_length name
     \<and> \<not> netty_ascii_string_equals_ignore_case netty_header_name_transfer_encoding name
     \<and> \<not> netty_ascii_string_equals_ignore_case netty_header_name_trailer name)\<close>

text \<open>
  AF-09 (assumed fix, no Java): a trailer line whose name is not permitted is still validated as a field line (name and value
  validators, as for any header) before it is dropped.
\<close>

definition netty_validate_dropped_trailer_assumed_fix_af_09 ::
  \<open>netty_header_name \<Rightarrow> netty_header_value \<Rightarrow> unit netty_result\<close> where
  \<open>netty_validate_dropped_trailer_assumed_fix_af_09 name value =
    (case netty_default_name_validator name of
       Some e \<Rightarrow> Netty_throws e
     | None \<Rightarrow>
         (case netty_default_value_validator value of
            Some e \<Rightarrow> Netty_throws e
          | None \<Rightarrow> Netty_returns ()))\<close>

text \<open>
  The conditional add of the pending trailing header (@{verbatim \<open>if (name != null && isPermittedTrailingHeader(name)) {
  trailer.trailingHeaders().add(name, value); }\<close>}), which the Java writes twice.
\<close>

definition netty_add_pending_trailer ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_state \<Rightarrow> netty_headers \<Rightarrow> netty_headers netty_result\<close> where
  \<open>netty_add_pending_trailer variant st trailer =
    (case netty_ds_name st of
       None \<Rightarrow> Netty_returns trailer
     | Some name \<Rightarrow>
         (if netty_is_permitted_trailing_header name
          then netty_trailers_add trailer name (netty_ds_value st)
          else if netty_fix_trailer_validation variant
          then netty_bind (netty_validate_dropped_trailer_assumed_fix_af_09 name (netty_ds_value st)) (\<lambda>_. Netty_returns trailer)
          else Netty_returns trailer))\<close>

definition netty_trailer_so_far :: \<open>netty_decoder_state \<Rightarrow> netty_headers\<close> where
  \<open>netty_trailer_so_far st = (case netty_ds_trailer st of Some t \<Rightarrow> t | None \<Rightarrow> [])\<close>

text \<open>
  The body of the loop for a non-empty line.

  [HttpObjectDecoder.java:1023-1038]
  @{verbatim \<open>        while (lineLength > 0) {
            final byte[] lineContent = line.array();
            final int startLine = line.arrayOffset() + line.readerIndex();
            final byte firstChar = lineContent[startLine];
            if (name != null && (firstChar == ' ' || firstChar == '\t')) {
                //please do not make one line from below code
                //as it breaks +XX:OptimizeStringConcat optimization
                String trimmedLine = langAsciiString(lineContent, startLine, lineLength).trim();
                String valueStr = value;
                value = valueStr + ' ' + trimmedLine;
            } else {
                if (name != null && isPermittedTrailingHeader(name)) {
                    trailer.trailingHeaders().add(name, value);
                }
                splitHeader(lineContent, startLine, lineLength);
            }\<close>}
\<close>

definition netty_read_trailing_headers_handle_line ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_state \<Rightarrow> int list \<Rightarrow> netty_st_result\<close> where
  \<open>netty_read_trailing_headers_handle_line variant st line =
    (if netty_fix_obs_fold variant \<and> netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)
     then Netty_st_fails st (Illegal_argument_exception ''AF-22: obs-fold line'')
     else if netty_is_continuation_line (netty_ds_name st \<noteq> None) (hd line)
     then Netty_st_ok (st\<lparr> netty_ds_value := netty_append_continuation_line (netty_ds_value st) line \<rparr>)
     else
       (case netty_add_pending_trailer variant st (netty_trailer_so_far st) of
          Netty_throws e \<Rightarrow> Netty_st_fails st e
        | Netty_returns trailer \<Rightarrow>
            (let st1 = st\<lparr> netty_ds_trailer := Some trailer \<rparr>
             in (case netty_split_header netty_is_decoding_request line of
                   Netty_throws e \<Rightarrow> Netty_st_fails st1 e
                 | Netty_returns (name, value) \<Rightarrow> Netty_st_ok (st1\<lparr> netty_ds_name := Some name, netty_ds_value := value \<rparr>)))))\<close>

text \<open>
  The end of the loop. As for @{text netty_read_headers_loop}, the loop is a recursion on a fuel counter.

  [HttpObjectDecoder.java:1039-1045]
  @{verbatim \<open>
            line = headerParser.parse(buffer, defaultStrictCRLFCheck);
            if (line == null) {
                return null;
            }
            lineLength = line.readableBytes();
        }\<close>}

  [HttpObjectDecoder.java:1047-1058]
  @{verbatim \<open>        // Add the last trailer
        if (name != null && isPermittedTrailingHeader(name)) {
            trailer.trailingHeaders().add(name, value);
        }

        // reset name and value fields
        name = null;
        value = null;

        this.trailer = null;
        return trailer;
    }\<close>}
\<close>

primrec netty_read_trailing_headers_loop ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> nat \<Rightarrow> netty_decoder_state \<Rightarrow> int list \<Rightarrow>
    netty_decoder_state \<times> netty_trailer_outcome\<close> where
  \<open>netty_read_trailing_headers_loop variant config 0 st line = (st, Netty_trailer_incomplete)\<close>
| \<open>netty_read_trailing_headers_loop variant config (Suc fuel) st line =
    (if line = []
     then (case netty_add_pending_trailer variant st (netty_trailer_so_far st) of
             Netty_throws e \<Rightarrow> (st, Netty_trailer_throws e)
           | Netty_returns trailer \<Rightarrow>
               (st\<lparr> netty_ds_name := None, netty_ds_value := [], netty_ds_trailer := None \<rparr>, Netty_trailer_last trailer))
     else
       (case netty_read_trailing_headers_handle_line variant st line of
          Netty_st_fails st1 e \<Rightarrow> (st1, Netty_trailer_throws e)
        | Netty_st_ok st1 \<Rightarrow>
            (case netty_header_parser_step config st1 of
               (st2, Netty_parse_incomplete) \<Rightarrow> (st2, Netty_trailer_incomplete)
             | (st2, Netty_parse_throws e) \<Rightarrow> (st2, Netty_trailer_throws e)
             | (st2, Netty_parse_line next_line) \<Rightarrow> netty_read_trailing_headers_loop variant config fuel st2 next_line)))\<close>

text \<open>
  [HttpObjectDecoder.java:1006-1022]
  @{verbatim \<open>    private LastHttpContent readTrailingHeaders(ByteBuf buffer) {
        final HeaderParser headerParser = this.headerParser;
        ByteBuf line = headerParser.parse(buffer, defaultStrictCRLFCheck);
        if (line == null) {
            return null;
        }
        LastHttpContent trailer = this.trailer;
        int lineLength = line.readableBytes();
        if (lineLength == 0 && trailer == null) {
            // We have received the empty line which signals the trailer is complete and did not parse any trailers
            // before. Just return an empty last content to reduce allocations.
            return LastHttpContent.EMPTY_LAST_CONTENT;
        }

        if (trailer == null) {
            trailer = this.trailer = new DefaultLastHttpContent(Unpooled.EMPTY_BUFFER, trailersFactory);
        }\<close>}
\<close>

definition netty_read_trailing_headers ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_decoder_state \<times> netty_trailer_outcome\<close> where
  \<open>netty_read_trailing_headers variant config st =
    (case netty_header_parser_step config st of
       (st1, Netty_parse_incomplete) \<Rightarrow> (st1, Netty_trailer_incomplete)
     | (st1, Netty_parse_throws e) \<Rightarrow> (st1, Netty_trailer_throws e)
     | (st1, Netty_parse_line line) \<Rightarrow>
         (if line = [] \<and> netty_ds_trailer st1 = None
          then (st1, Netty_trailer_last [])
          else netty_read_trailing_headers_loop variant config (length (netty_ds_buffer st1) + 1)
                 (st1\<lparr> netty_ds_trailer := Some (netty_trailer_so_far st1) \<rparr>) line))\<close>

section \<open>The states of decode()\<close>

text \<open>
  Each @{verbatim \<open>case\<close>} of the @{verbatim \<open>switch\<close>} in @{verbatim \<open>decode\<close>} is a definition from the state to the new state and the objects added to
  @{verbatim \<open>out\<close>}. A case that falls through into the next one (@{verbatim \<open>READ_INITIAL\<close>} into @{verbatim \<open>READ_HEADER\<close>}, @{verbatim \<open>READ_CHUNK_SIZE\<close>} into
  @{verbatim \<open>READ_CHUNKED_CONTENT\<close>} into @{verbatim \<open>READ_CHUNK_DELIMITER\<close>}) returns @{text Netty_decode_falls_through}; @{text netty_decode_then}
  continues with the next case. A case that executes @{verbatim \<open>return\<close>} returns @{text Netty_decode_done}. The cumulation is part of the state.
\<close>

datatype netty_decode_outcome =
    Netty_decode_done netty_decoder_state \<open>netty_http_object list\<close>
  | Netty_decode_falls_through netty_decoder_state \<open>netty_http_object list\<close>

definition netty_decode_then ::
  \<open>netty_decode_outcome \<Rightarrow> (netty_decoder_state \<Rightarrow> netty_decoder_state \<times> netty_http_object list) \<Rightarrow>
    netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_decode_then r next_case =
    (case r of
       Netty_decode_done st out \<Rightarrow> (st, out)
     | Netty_decode_falls_through st out \<Rightarrow> (case next_case st of (st1, out1) \<Rightarrow> (st1, out @ out1)))\<close>

definition netty_decode_failed :: \<open>netty_decoder_state \<times> netty_http_object list \<Rightarrow> netty_decode_outcome\<close> where
  \<open>netty_decode_failed r = Netty_decode_done (fst r) (snd r)\<close>

subsection \<open>SKIP_INITIAL_LINE_CHARS and READ_INITIAL\<close>

text \<open>
  The line parser skips the leading CR, LF (and with lenient parsing other control characters) of the request line while
  the state is @{verbatim \<open>SKIP_INITIAL_LINE_CHARS\<close>} and then switches the state to @{verbatim \<open>READ_INITIAL\<close>}
  (@{verbatim \<open>LineParser.skipLineChars\<close>}, in @{text netty_line_parser_parse}). Any exception is caught and turned into an invalid
  message. When a request line has been read, the message is created, and the case falls through into @{verbatim \<open>READ_HEADER\<close>}.

  [HttpObjectDecoder.java:375-392]
  @{verbatim \<open>        switch (currentState) {
        case SKIP_INITIAL_LINE_CHARS:
            // Fall-through
        case READ_INITIAL: try {
            ByteBuf line = lineParser.parse(buffer, defaultStrictCRLFCheck);
            if (line == null) {
                return;
            }
            final String[] initialLine = splitInitialLine(line);
            assert initialLine.length == 3 : "initialLine::length must be 3";

            message = createMessage(initialLine);
            currentState = State.READ_HEADER;
            // fall-through
        } catch (Exception e) {
            out.add(invalidMessage(message, buffer, e));
            return;
        }\<close>}
\<close>

definition netty_new_request :: \<open>netty_request_line \<Rightarrow> netty_http_request\<close> where
  \<open>netty_new_request req_line =
    \<lparr> netty_req_line = req_line, netty_req_headers = [], netty_req_result = Netty_decoder_success, netty_req_full = False \<rparr>\<close>

text \<open>
  AF-20 (assumed fix, no Java; policy "strict parser, no leniency"): a request does not start with CR or LF. The Java skips any number of leading CR and LF
  (@{verbatim \<open>LineParser.skipLineChars\<close>}, state @{verbatim \<open>SKIP_INITIAL_LINE_CHARS\<close>}), a robustness rule that RFC 9112 section 2.2 allows for at least one empty line but which
  makes a lenient and a strict recipient disagree about where a request begins. The fix fails the decode when the first unread byte in that state is CR or LF.
\<close>

definition netty_leading_crlf_rejected_assumed_fix_af_20 :: \<open>netty_decoder_variant \<Rightarrow> netty_decoder_state \<Rightarrow> bool\<close> where
  \<open>netty_leading_crlf_rejected_assumed_fix_af_20 variant st =
    (netty_fix_leading_crlf variant \<and> netty_ds_state st = Netty_skip_initial_line_chars \<and>
     (case netty_ds_buffer st of [] \<Rightarrow> False | first_byte # _ \<Rightarrow> first_byte = 13 \<or> first_byte = 10))\<close>

text \<open>
  AF-21 (assumed fix, no Java; policy "strict parser, no leniency"): the request line is exactly @{text \<open>method SP request-target SP HTTP-version\<close>} (RFC 9112
  section 3: @{verbatim \<open>request-line = method SP request-target SP HTTP-version\<close>}), three non-empty words separated by single SP octets. The Java splits on any run of
  SP, HTAB, VT, FF and CR (@{verbatim \<open>isSPLenient\<close>}, RFC 9112 section 3 permits this as a MAY, and a bare CR as "replace with SP" under section 2.2) and ignores leading
  white space; a lenient and a strict recipient then read different requests. The shape is a computable test: the first word ends at the first SP, the second at the next SP, the third
  is the rest; none is empty, the third has no SP, and no octet of the line other than SP is a lenient separator.
\<close>

definition netty_strict_request_line_shape_assumed_fix_af_21 :: \<open>int list \<Rightarrow> bool\<close> where
  \<open>netty_strict_request_line_shape_assumed_fix_af_21 line =
    (let a = takeWhile (\<lambda>b. b \<noteq> 32) line;
         r1 = drop (length a) line;
         b = takeWhile (\<lambda>x. x \<noteq> 32) (drop 1 r1);
         r2 = drop (1 + length b) r1;
         c = drop 1 r2
     in a \<noteq> [] \<and> r1 \<noteq> [] \<and> b \<noteq> [] \<and> r2 \<noteq> [] \<and> c \<noteq> [] \<and> 32 \<notin> set c \<and> (\<forall>x \<in> set line. x = 32 \<or> \<not> netty_is_sp_lenient x))\<close>

definition netty_decode_read_initial ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_decode_outcome\<close> where
  \<open>netty_decode_read_initial variant config st =
    (if netty_leading_crlf_rejected_assumed_fix_af_20 variant st
     then netty_decode_failed (netty_invalid_message st (Illegal_argument_exception ''AF-20: leading CR or LF''))
     else
    (let skipping = (netty_ds_state st = Netty_skip_initial_line_chars);
         r = netty_line_parser_parse (netty_ds_line_parser st) skipping (netty_ds_buffer st) (netty_default_strict_crlf_check config);
         p = netty_lpr_parse r;
         st1 = st\<lparr> netty_ds_buffer := netty_pr_remaining p, netty_ds_line_parser := netty_pr_parser p,
                    netty_ds_state := (if skipping \<and> \<not> netty_lpr_skipping r then Netty_read_initial else netty_ds_state st) \<rparr>
     in (case netty_pr_outcome p of
           Netty_parse_incomplete \<Rightarrow> Netty_decode_done st1 []
         | Netty_parse_throws e \<Rightarrow> netty_decode_failed (netty_invalid_message st1 e)
         | Netty_parse_line line \<Rightarrow>
             if netty_fix_request_line_separators variant \<and> \<not> netty_strict_request_line_shape_assumed_fix_af_21 line
             then netty_decode_failed (netty_invalid_message st1 (Illegal_argument_exception ''AF-21: request line is not three words separated by single SP''))
             else
             (case netty_split_initial_line netty_is_decoding_request line of
                Netty_throws e \<Rightarrow> netty_decode_failed (netty_invalid_message st1 e)
              | Netty_returns initial_line \<Rightarrow>
                  (case netty_request_decoder_create_message variant initial_line of
                     Netty_throws e \<Rightarrow> netty_decode_failed (netty_invalid_message st1 e)
                   | Netty_returns req_line \<Rightarrow>
                       Netty_decode_falls_through
                         (st1\<lparr> netty_ds_message := Some (netty_new_request req_line),
                                netty_ds_state := Netty_read_header \<rparr>) [])))))\<close>

subsection \<open>READ_HEADER\<close>

text \<open>
  The headers are read with @{text netty_read_headers}. A request without a body (Content-Length 0, or none) is handed over
  followed by @{verbatim \<open>LastHttpContent.EMPTY_LAST_CONTENT\<close>}. The cases @{verbatim \<open>SKIP_CONTROL_CHARS\<close>} (only returned by
  @{verbatim \<open>readHeaders\<close>} when @{verbatim \<open>isContentAlwaysEmpty\<close>} holds, never for requests) and @{verbatim \<open>READ_CHUNK_SIZE\<close>} are as in the Java.

  [HttpObjectDecoder.java:393-444]
  @{verbatim \<open>        case READ_HEADER: try {
            State nextState = readHeaders(buffer);
            if (nextState == null) {
                return;
            }
            currentState = nextState;
            switch (nextState) {
            case SKIP_CONTROL_CHARS:
                // fast-path
                // No content is expected.
                addCurrentMessage(out);
                out.add(LastHttpContent.EMPTY_LAST_CONTENT);
                resetNow();
                return;
            case READ_CHUNK_SIZE:
                if (!chunkedSupported) {
                    throw new IllegalArgumentException("Chunked messages not supported");
                }
                // Chunked encoding - generate HttpMessage first.  HttpChunks will follow.
                addCurrentMessage(out);
                return;
            default:
                /*
                 * RFC 7230, 3.3.3 (https://tools.ietf.org/html/rfc7230#section-3.3.3) states that if a
                 * request does not have either a transfer-encoding or a content-length header then the message body
                 * length is 0. However, for a response the body length is the number of octets received prior to the
                 * server closing the connection. So we treat this as variable length chunked encoding.
                 */
                if (contentLength == 0 || contentLength == -1 && isDecodingRequest()) {
                    addCurrentMessage(out);
                    out.add(LastHttpContent.EMPTY_LAST_CONTENT);
                    resetNow();
                    return;
                }

                assert nextState == State.READ_FIXED_LENGTH_CONTENT ||
                        nextState == State.READ_VARIABLE_LENGTH_CONTENT;

                addCurrentMessage(out);

                if (nextState == State.READ_FIXED_LENGTH_CONTENT) {
                    // chunkSize will be decreased as the READ_FIXED_LENGTH_CONTENT state reads data chunk by chunk.
                    chunkSize = contentLength;
                }

                // We return here, this forces decode to be called again where we will decode the content
                return;
            }
        } catch (Exception e) {
            out.add(invalidMessage(message, buffer, e));
            return;
        }\<close>}
\<close>

definition netty_decode_read_header ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_decode_read_header variant config st =
    (case netty_read_headers variant config st of
       (st1, Netty_headers_incomplete) \<Rightarrow> (st1, [])
     | (st1, Netty_headers_throws e) \<Rightarrow> netty_invalid_message st1 e
     | (st1, Netty_headers_next next_state) \<Rightarrow>
         (let st2 = st1\<lparr> netty_ds_state := next_state \<rparr>
          in if next_state = Netty_skip_control_chars
             then (case netty_add_current_message st2 of
                     (st3, out) \<Rightarrow> (netty_reset_now st3, out @ [netty_empty_last_content]))
             else if next_state = Netty_read_chunk_size
             then (if \<not> netty_config_chunked_supported config
                   then netty_invalid_message st2 (Illegal_argument_exception ''Chunked messages not supported'')
                   else netty_add_current_message st2)
             else if netty_ds_content_length st2 = 0 \<or> (netty_ds_content_length st2 = - 1 \<and> netty_is_decoding_request)
             then (case netty_add_current_message st2 of
                     (st3, out) \<Rightarrow> (netty_reset_now st3, out @ [netty_empty_last_content]))
             else (case netty_add_current_message st2 of
                     (st3, out) \<Rightarrow>
                       (if next_state = Netty_read_fixed_length_content
                        then (st3\<lparr> netty_ds_chunk_size := netty_ds_content_length st3 \<rparr>, out)
                        else (st3, out)))))\<close>

subsection \<open>READ_VARIABLE_LENGTH_CONTENT and READ_FIXED_LENGTH_CONTENT\<close>

text \<open>
  The bytes of a message body are emitted in chunks of at most @{verbatim \<open>maxChunkSize\<close>} bytes, as many as are available. A request
  never enters the variable-length state (@{verbatim \<open>contentLength == -1\<close>} ends the request in @{verbatim \<open>READ_HEADER\<close>}); the case is
  transcribed nevertheless. The ByteBuf slice is the list of the bytes that are consumed, as octets.

  [HttpObjectDecoder.java:445-453]
  @{verbatim \<open>        case READ_VARIABLE_LENGTH_CONTENT: {
            // Keep reading data as a chunk until the end of connection is reached.
            int toRead = Math.min(buffer.readableBytes(), maxChunkSize);
            if (toRead > 0) {
                ByteBuf content = buffer.readRetainedSlice(toRead);
                out.add(new DefaultHttpContent(content));
            }
            return;
        }\<close>}
\<close>

definition netty_decode_read_variable_length_content ::
  \<open>netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_decode_read_variable_length_content config st =
    (let to_read = min (length (netty_ds_buffer st)) (netty_config_max_chunk_size config)
     in if to_read > 0
        then (st\<lparr> netty_ds_buffer := drop to_read (netty_ds_buffer st) \<rparr>,
              [Netty_http_content_object (map netty_octet_of_byte (take to_read (netty_ds_buffer st)))])
        else (st, []))\<close>

text \<open>
  [HttpObjectDecoder.java:454-483]
  @{verbatim \<open>        case READ_FIXED_LENGTH_CONTENT: {
            int readLimit = buffer.readableBytes();

            // Check if the buffer is readable first as we use the readable byte count
            // to create the HttpChunk. This is needed as otherwise we may end up with
            // create an HttpChunk instance that contains an empty buffer and so is
            // handled like it is the last HttpChunk.
            //
            // See https://github.com/netty/netty/issues/433
            if (readLimit == 0) {
                return;
            }

            int toRead = Math.min(readLimit, maxChunkSize);
            if (toRead > chunkSize) {
                toRead = (int) chunkSize;
            }
            ByteBuf content = buffer.readRetainedSlice(toRead);
            chunkSize -= toRead;
            contentConsumed = true;

            if (chunkSize == 0) {
                // Read all content.
                out.add(new DefaultLastHttpContent(content, trailersFactory));
                resetNow();
            } else {
                out.add(new DefaultHttpContent(content));
            }
            return;
        }\<close>}
\<close>

definition netty_decode_read_fixed_length_content ::
  \<open>netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_decode_read_fixed_length_content config st =
    (let read_limit = length (netty_ds_buffer st)
     in if read_limit = 0 then (st, [])
        else
          (let to_read0 = int (min read_limit (netty_config_max_chunk_size config));
               to_read = (if to_read0 > netty_ds_chunk_size st then netty_ds_chunk_size st else to_read0);
               content = map netty_octet_of_byte (take (nat to_read) (netty_ds_buffer st));
               st1 = st\<lparr> netty_ds_buffer := drop (nat to_read) (netty_ds_buffer st),
                          netty_ds_chunk_size := netty_ds_chunk_size st - to_read \<rparr>
           in if netty_ds_chunk_size st1 = 0
              then (netty_reset_now st1, [Netty_last_http_content_object content [] Netty_decoder_success])
              else (st1, [Netty_http_content_object content])))\<close>

subsection \<open>READ_CHUNK_SIZE, READ_CHUNKED_CONTENT and READ_CHUNK_DELIMITER\<close>

text \<open>
  The chunk-size line is read with the line parser (not skipping, and a control character that is not a line terminator
  throws @{verbatim \<open>InvalidChunkExtensionException\<close>}); the chunk extensions are checked (@{text netty_check_chunk_extensions_in}, AF-08)
  and the size is parsed with @{text netty_get_chunk_size}. A failure yields @{verbatim \<open>invalidChunk\<close>}. A zero size leads to the footer
  (trailing headers); any other size falls through into @{verbatim \<open>READ_CHUNKED_CONTENT\<close>}.

  [HttpObjectDecoder.java:488-506]
  @{verbatim \<open>        case READ_CHUNK_SIZE: try {
            ByteBuf line = lineParser.parse(buffer, THROW_INVALID_CHUNK_EXTENSION);
            if (line == null) {
                return;
            }
            contentConsumed = true;
            checkChunkExtensions(line);
            int chunkSize = getChunkSize(line.array(), line.arrayOffset() + line.readerIndex(), line.readableBytes());
            this.chunkSize = chunkSize;
            if (chunkSize == 0) {
                currentState = State.READ_CHUNK_FOOTER;
                return;
            }
            currentState = State.READ_CHUNKED_CONTENT;
            // fall-through
        } catch (Exception e) {
            out.add(invalidChunk(buffer, e));
            return;
        }\<close>}
\<close>

definition netty_decode_read_chunk_size ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_decode_outcome\<close> where
  \<open>netty_decode_read_chunk_size variant config st =
    (let r = netty_line_parser_parse (netty_ds_line_parser st) False (netty_ds_buffer st) (Some Invalid_chunk_extension_exception);
         p = netty_lpr_parse r;
         st1 = st\<lparr> netty_ds_buffer := netty_pr_remaining p, netty_ds_line_parser := netty_pr_parser p \<rparr>
     in (case netty_pr_outcome p of
           Netty_parse_incomplete \<Rightarrow> Netty_decode_done st1 []
         | Netty_parse_throws e \<Rightarrow> netty_decode_failed (netty_invalid_chunk st1 e)
         | Netty_parse_line line \<Rightarrow>
             (case netty_check_chunk_extensions_in variant line of
                Netty_throws e \<Rightarrow> netty_decode_failed (netty_invalid_chunk st1 e)
              | Netty_returns _ \<Rightarrow>
                  (case netty_get_chunk_size line of
                     Netty_throws e \<Rightarrow> netty_decode_failed (netty_invalid_chunk st1 e)
                   | Netty_returns csize \<Rightarrow>
                       (let st2 = st1\<lparr> netty_ds_chunk_size := csize \<rparr>
                        in if csize = 0
                           then Netty_decode_done (st2\<lparr> netty_ds_state := Netty_read_chunk_footer \<rparr>) []
                           else Netty_decode_falls_through (st2\<lparr> netty_ds_state := Netty_read_chunked_content \<rparr>) [])))))\<close>

text \<open>
  A chunk is emitted as soon as bytes are available (@{verbatim \<open>allowPartialChunks\<close>}), in pieces of at most
  @{verbatim \<open>maxChunkSize\<close>}. When the chunk is complete the case falls through into @{verbatim \<open>READ_CHUNK_DELIMITER\<close>}.

  [HttpObjectDecoder.java:507-527]
  @{verbatim \<open>        case READ_CHUNKED_CONTENT: {
            assert chunkSize <= Integer.MAX_VALUE;
            int toRead = Math.min((int) chunkSize, maxChunkSize);
            if (!allowPartialChunks && buffer.readableBytes() < toRead) {
                return;
            }
            toRead = Math.min(toRead, buffer.readableBytes());
            if (toRead == 0) {
                return;
            }
            HttpContent chunk = new DefaultHttpContent(buffer.readRetainedSlice(toRead));
            chunkSize -= toRead;

            out.add(chunk);

            if (chunkSize != 0) {
                return;
            }
            currentState = State.READ_CHUNK_DELIMITER;
            // fall-through
        }\<close>}
\<close>

definition netty_decode_read_chunked_content ::
  \<open>netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_decode_outcome\<close> where
  \<open>netty_decode_read_chunked_content config st =
    (let to_read0 = min (nat (netty_ds_chunk_size st)) (netty_config_max_chunk_size config)
     in if \<not> netty_config_allow_partial_chunks config \<and> length (netty_ds_buffer st) < to_read0
        then Netty_decode_done st []
        else
          (let to_read = min to_read0 (length (netty_ds_buffer st))
           in if to_read = 0 then Netty_decode_done st []
              else
                (let chunk = Netty_http_content_object (map netty_octet_of_byte (take to_read (netty_ds_buffer st)));
                     st1 = st\<lparr> netty_ds_buffer := drop to_read (netty_ds_buffer st),
                                netty_ds_chunk_size := netty_ds_chunk_size st - int to_read \<rparr>
                 in if netty_ds_chunk_size st1 \<noteq> 0
                    then Netty_decode_done st1 [chunk]
                    else Netty_decode_falls_through (st1\<lparr> netty_ds_state := Netty_read_chunk_delimiter \<rparr>) [chunk])))\<close>

text \<open>
  The CRLF that ends a chunk must be exactly CR LF (two bytes are needed to decide).

  [HttpObjectDecoder.java:528-540]
  @{verbatim \<open>        case READ_CHUNK_DELIMITER: {
            if (buffer.readableBytes() >= 2) {
                int rIdx = buffer.readerIndex();
                if (buffer.getByte(rIdx) == HttpConstants.CR &&
                        buffer.getByte(rIdx + 1) == HttpConstants.LF) {
                    buffer.skipBytes(2);
                    currentState = State.READ_CHUNK_SIZE;
                } else {
                    out.add(invalidChunk(buffer, new InvalidChunkTerminationException()));
                }
            }
            return;
        }\<close>}
\<close>

definition netty_decode_read_chunk_delimiter ::
  \<open>netty_decoder_state \<Rightarrow> netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_decode_read_chunk_delimiter st =
    (let buffer = netty_ds_buffer st
     in if length buffer \<ge> 2
        then (if buffer ! 0 = 13 \<and> buffer ! 1 = 10
              then (st\<lparr> netty_ds_buffer := drop 2 buffer, netty_ds_state := Netty_read_chunk_size \<rparr>, [])
              else netty_invalid_chunk st Invalid_chunk_termination_exception)
        else (st, []))\<close>

subsection \<open>READ_CHUNK_FOOTER and BAD_MESSAGE\<close>

text \<open>
  [HttpObjectDecoder.java:541-552]
  @{verbatim \<open>        case READ_CHUNK_FOOTER: try {
            LastHttpContent trailer = readTrailingHeaders(buffer);
            if (trailer == null) {
                return;
            }
            out.add(trailer);
            resetNow();
            return;
        } catch (Exception e) {
            out.add(invalidChunk(buffer, e));
            return;
        }\<close>}
\<close>

definition netty_decode_read_chunk_footer ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_decode_read_chunk_footer variant config st =
    (case netty_read_trailing_headers variant config st of
       (st1, Netty_trailer_incomplete) \<Rightarrow> (st1, [])
     | (st1, Netty_trailer_throws e) \<Rightarrow> netty_invalid_chunk st1 e
     | (st1, Netty_trailer_last trailer) \<Rightarrow>
         (netty_reset_now st1, [Netty_last_http_content_object [] trailer Netty_decoder_success]))\<close>

text \<open>
  After a decoder failure all input is discarded until the connection is closed.

  [HttpObjectDecoder.java:553-557]
  @{verbatim \<open>        case BAD_MESSAGE: {
            // Keep discarding until disconnection.
            buffer.skipBytes(buffer.readableBytes());
            break;
        }\<close>}
\<close>

definition netty_decode_bad_message :: \<open>netty_decoder_state \<Rightarrow> netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_decode_bad_message st = (st\<lparr> netty_ds_buffer := [] \<rparr>, [])\<close>

subsection \<open>decode\<close>

text \<open>
  One call of @{verbatim \<open>decode\<close>}: the dispatch on the current state (the @{verbatim \<open>resetRequested\<close>} test at the start is not modelled;
  @{verbatim \<open>SKIP_CONTROL_CHARS\<close>} is not a case of the switch and does nothing; @{verbatim \<open>UPGRADED\<close>} does not exist).

  [HttpObjectDecoder.java:370-376]
  @{verbatim \<open>    protected void decode(ChannelHandlerContext ctx, ByteBuf buffer, List<Object> out) throws Exception {
        if (resetRequested.get()) {
            resetNow();
        }

        switch (currentState) {
        case SKIP_INITIAL_LINE_CHARS:\<close>}
\<close>

definition netty_decode ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_decode variant config st =
    (case netty_ds_state st of
       Netty_skip_initial_line_chars \<Rightarrow>
         netty_decode_then (netty_decode_read_initial variant config st) (netty_decode_read_header variant config)
     | Netty_read_initial \<Rightarrow>
         netty_decode_then (netty_decode_read_initial variant config st) (netty_decode_read_header variant config)
     | Netty_read_header \<Rightarrow> netty_decode_read_header variant config st
     | Netty_read_variable_length_content \<Rightarrow> netty_decode_read_variable_length_content config st
     | Netty_read_fixed_length_content \<Rightarrow> netty_decode_read_fixed_length_content config st
     | Netty_read_chunk_size \<Rightarrow>
         netty_decode_then (netty_decode_read_chunk_size variant config st) (\<lambda>st1.
           netty_decode_then (netty_decode_read_chunked_content config st1) netty_decode_read_chunk_delimiter)
     | Netty_read_chunked_content \<Rightarrow>
         netty_decode_then (netty_decode_read_chunked_content config st) netty_decode_read_chunk_delimiter
     | Netty_read_chunk_delimiter \<Rightarrow> netty_decode_read_chunk_delimiter st
     | Netty_read_chunk_footer \<Rightarrow> netty_decode_read_chunk_footer variant config st
     | Netty_bad_message \<Rightarrow> netty_decode_bad_message st
     | Netty_skip_control_chars \<Rightarrow> (st, []))\<close>

section \<open>decodeLast, callDecode and the channel events\<close>

subsection \<open>decodeLast\<close>

text \<open>
  The input has ended (@{verbatim \<open>channelInactive\<close>} / @{verbatim \<open>channelInputClosed\<close>}). @{verbatim \<open>ByteToMessageDecoder.decodeLast\<close>} calls
  @{verbatim \<open>decode\<close>} once if bytes are left; @{verbatim \<open>HttpObjectDecoder.decodeLast\<close>} then looks at the state. The
  @{verbatim \<open>resetRequested\<close>} test is not modelled. @{verbatim \<open>prematureClosure\<close>} is true for a request, so the states in which the
  content is incomplete only reset the decoder and the request is not completed by an @{verbatim \<open>EMPTY_LAST_CONTENT\<close>}.

  [ByteToMessageDecoder.java:566-572]
  @{verbatim \<open>    protected void decodeLast(ChannelHandlerContext ctx, ByteBuf in, List<Object> out) throws Exception {
        if (in.isReadable()) {
            // Only call decode() if there is something left in the buffer to decode.
            // See https://github.com/netty/netty/issues/4386
            decodeRemovalReentryProtection(ctx, in, out);
        }
    }\<close>}

  [HttpObjectDecoder.java:574-631]
  @{verbatim \<open>    @Override
    protected void decodeLast(ChannelHandlerContext ctx, ByteBuf in, List<Object> out) throws Exception {
        super.decodeLast(ctx, in, out);

        if (resetRequested.get()) {
            // If a reset was requested by decodeLast() we need to do it now otherwise we may produce a
            // LastHttpContent while there was already one.
            resetNow();
        }

        // Handle the last unfinished message.
        switch (currentState) {
            case READ_VARIABLE_LENGTH_CONTENT:
                if (!chunked && !in.isReadable()) {
                    // End of connection.
                    out.add(LastHttpContent.EMPTY_LAST_CONTENT);
                    resetNow();
                }
                return;
            case READ_HEADER:
                // If we are still in the state of reading headers we need to create a new invalid message that
                // signals that the connection was closed before we received the headers.
                out.add(invalidMessage(message, Unpooled.EMPTY_BUFFER,
                        new PrematureChannelClosureException("Connection closed before received headers")));
                resetNow();
                return;
            case READ_CHUNK_DELIMITER: // fall-trough
            case READ_CHUNK_FOOTER: // fall-trough
            case READ_CHUNKED_CONTENT: // fall-trough
            case READ_CHUNK_SIZE: // fall-trough
            case READ_FIXED_LENGTH_CONTENT:
                // Check if the closure of the connection signifies the end of the content.
                boolean prematureClosure;
                if (isDecodingRequest() || chunked) {
                    // The last request did not wait for a response.
                    prematureClosure = true;
                } else {
                    // Compare the length of the received content and the 'Content-Length' header.
                    // If the 'Content-Length' header is absent, the length of the content is determined by the end of
                    // the connection, so it is perfectly fine.
                    prematureClosure = contentLength > 0;
                }
                if (!prematureClosure) {
                    out.add(LastHttpContent.EMPTY_LAST_CONTENT);
                }
                resetNow();
                return;
            case SKIP_CONTROL_CHARS: // fall-trough
            case SKIP_INITIAL_LINE_CHARS: // fall-trough
            case READ_INITIAL:// fall-trough
            case BAD_MESSAGE: // fall-trough
            case UPGRADED: // fall-trough
                // Do nothing
                break;
            default:
                throw new IllegalStateException("Unhandled state " + currentState);
        }
    }\<close>}
\<close>

definition netty_decode_last_by_state ::
  \<open>netty_decoder_state \<Rightarrow> netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_decode_last_by_state st =
    (case netty_ds_state st of
       Netty_read_variable_length_content \<Rightarrow>
         (if \<not> netty_ds_chunked st \<and> netty_ds_buffer st = []
          then (netty_reset_now st, [netty_empty_last_content])
          else (st, []))
     | Netty_read_header \<Rightarrow>
         (case netty_invalid_message (st\<lparr> netty_ds_buffer := [] \<rparr>) Premature_channel_closure_exception of
            (st1, out) \<Rightarrow> (netty_reset_now st1, out))
     | Netty_read_chunk_delimiter \<Rightarrow> (netty_reset_now st, [])
     | Netty_read_chunk_footer \<Rightarrow> (netty_reset_now st, [])
     | Netty_read_chunked_content \<Rightarrow> (netty_reset_now st, [])
     | Netty_read_chunk_size \<Rightarrow> (netty_reset_now st, [])
     | Netty_read_fixed_length_content \<Rightarrow> (netty_reset_now st, [])
     | Netty_skip_control_chars \<Rightarrow> (st, [])
     | Netty_skip_initial_line_chars \<Rightarrow> (st, [])
     | Netty_read_initial \<Rightarrow> (st, [])
     | Netty_bad_message \<Rightarrow> (st, []))\<close>

definition netty_decode_last ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_decode_last variant config st =
    (case (if netty_ds_buffer st = [] then (st, []) else netty_decode variant config st) of
       (st1, out1) \<Rightarrow> (case netty_decode_last_by_state st1 of (st2, out2) \<Rightarrow> (st2, out1 @ out2)))\<close>

subsection \<open>callDecode\<close>

text \<open>
  @{verbatim \<open>callDecode\<close>} calls @{verbatim \<open>decode\<close>} while the cumulation is readable. It stops when a call did not consume any byte:
  the Java @{verbatim \<open>break\<close>} when nothing was decoded, and a @{verbatim \<open>DecoderException\<close>} ("did not read anything but decoded a
  message") when something was; the model treats the latter as a stop too (an approximation, see the notes). The loop is written as
  a recursion on a fuel counter, the number of bytes in the cumulation plus one, which is enough since every iteration that
  continues consumes at least one byte.

  [ByteToMessageDecoder.java:464-517]
  @{verbatim \<open>    protected void callDecode(ChannelHandlerContext ctx, ByteBuf in, List<Object> out) {
        try {
            while (in.isReadable()) {
                final int outSize = out.size();

                if (outSize > 0) {
                    fireChannelRead(ctx, out, outSize);
                    out.clear();

                    // Check if this handler was removed before continuing with decoding.
                    // If it was removed, it is not safe to continue to operate on the buffer.
                    //
                    // See:
                    // - https://github.com/netty/netty/issues/4635
                    if (ctx.isRemoved()) {
                        break;
                    }
                }

                int oldInputLength = in.readableBytes();
                decodeRemovalReentryProtection(ctx, in, out);

                // Check if this handler was removed before continuing the loop.
                // If it was removed, it is not safe to continue to operate on the buffer.
                //
                // See https://github.com/netty/netty/issues/1664
                if (ctx.isRemoved()) {
                    break;
                }

                if (out.isEmpty()) {
                    if (oldInputLength == in.readableBytes()) {
                        break;
                    } else {
                        continue;
                    }
                }

                if (oldInputLength == in.readableBytes()) {
                    throw new DecoderException(
                            StringUtil.simpleClassName(getClass()) +
                                    ".decode() did not read anything but decoded a message.");
                }

                if (isSingleDecode()) {
                    break;
                }
            }
        } catch (DecoderException e) {
            throw e;
        } catch (Exception cause) {
            throw new DecoderException(cause);
        }
    }\<close>}
\<close>

primrec netty_call_decode_loop ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> nat \<Rightarrow> netty_decoder_state \<Rightarrow>
    netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_call_decode_loop variant config 0 st = (st, [])\<close>
| \<open>netty_call_decode_loop variant config (Suc fuel) st =
    (if netty_ds_buffer st = [] then (st, [])
     else
       (case netty_decode variant config st of
          (st1, out) \<Rightarrow>
            (if length (netty_ds_buffer st1) = length (netty_ds_buffer st) then (st1, out)
             else (case netty_call_decode_loop variant config fuel st1 of (st2, out2) \<Rightarrow> (st2, out @ out2)))))\<close>

definition netty_call_decode ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_call_decode variant config st =
    netty_call_decode_loop variant config (length (netty_ds_buffer st) + 1) st\<close>

subsection \<open>channelRead and channelInputClosed\<close>

text \<open>
  @{verbatim \<open>channelRead\<close>} appends the received bytes to the cumulation (the cumulator copies or merges; the contents are the
  same) and calls @{verbatim \<open>callDecode\<close>}.

  [ByteToMessageDecoder.java:286-296]
  @{verbatim \<open>    public void channelRead(ChannelHandlerContext ctx, Object input) throws Exception {
        if (decodeState == STATE_INIT) {
            do {
                if (input instanceof ByteBuf) {
                    selfFiredChannelRead = true;
                    CodecOutputList out = CodecOutputList.newInstance();
                    try {
                        first = cumulation == null;
                        cumulation = cumulator.cumulate(ctx.alloc(),
                                first ? EMPTY_BUFFER : cumulation, (ByteBuf) input);
                        callDecode(ctx, cumulation, out);\<close>}
\<close>

definition netty_channel_read ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow> string \<Rightarrow>
    netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_channel_read variant config st input =
    netty_call_decode variant config (st\<lparr> netty_ds_buffer := netty_ds_buffer st @ netty_bytes_of_string input \<rparr>)\<close>

text \<open>
  @{verbatim \<open>channelInputClosed\<close>}: @{verbatim \<open>callDecode\<close>} on the remaining cumulation, then @{verbatim \<open>decodeLast\<close>}.
  (When there is no cumulation, @{verbatim \<open>decodeLast\<close>} gets the empty buffer; in the model that is an empty cumulation.)

  [ByteToMessageDecoder.java:440-454]
  @{verbatim \<open>    void channelInputClosed(ChannelHandlerContext ctx, List<Object> out) throws Exception {
        if (cumulation != null) {
            callDecode(ctx, cumulation, out);
            // If callDecode(...) removed the handle from the pipeline we should not call decodeLast(...) as this would
            // be unexpected.
            if (!ctx.isRemoved()) {
                // Use Unpooled.EMPTY_BUFFER if cumulation become null after calling callDecode(...).
                // See https://github.com/netty/netty/issues/10802.
                ByteBuf buffer = cumulation == null ? Unpooled.EMPTY_BUFFER : cumulation;
                decodeLast(ctx, buffer, out);
            }
        } else {
            decodeLast(ctx, Unpooled.EMPTY_BUFFER, out);
        }
    }\<close>}
\<close>

definition netty_channel_input_closed ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> netty_decoder_state \<Rightarrow>
    netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_channel_input_closed variant config st =
    (case netty_call_decode variant config st of
       (st1, out1) \<Rightarrow> (case netty_decode_last variant config st1 of (st2, out2) \<Rightarrow> (st2, out1 @ out2)))\<close>

subsection \<open>Whole-buffer functions\<close>

text \<open>
  The input is delivered as a list of segments (the reads of the channel), starting from the fresh decoder
  (@{text netty_initial_decoder_state}); if the input has ended, @{text netty_channel_input_closed} follows. The result is the
  objects in the order in which they are emitted. C4 states that, for every list of segments with the same concatenation, the result
  is the same, so that @{text netty_decode_whole_buffer} (a single read) is representative.
\<close>

primrec netty_channel_read_all ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> string list \<Rightarrow> netty_decoder_state \<Rightarrow>
    netty_decoder_state \<times> netty_http_object list\<close> where
  \<open>netty_channel_read_all variant config [] st = (st, [])\<close>
| \<open>netty_channel_read_all variant config (seg # segs) st =
    (case netty_channel_read variant config st seg of
       (st1, out1) \<Rightarrow> (case netty_channel_read_all variant config segs st1 of (st2, out2) \<Rightarrow> (st2, out1 @ out2)))\<close>

definition netty_decode_segments ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> string list \<Rightarrow> bool \<Rightarrow> netty_http_object list\<close> where
  \<open>netty_decode_segments variant config segs input_ended =
    (case netty_channel_read_all variant config segs (netty_initial_decoder_state variant config) of
       (st1, out1) \<Rightarrow>
         (if input_ended then out1 @ snd (netty_channel_input_closed variant config st1) else out1))\<close>

definition netty_decode_whole_buffer ::
  \<open>netty_decoder_variant \<Rightarrow> netty_decoder_config \<Rightarrow> string \<Rightarrow> bool \<Rightarrow> netty_http_object list\<close> where
  \<open>netty_decode_whole_buffer variant config input input_ended =
    netty_decode_segments variant config [input] input_ended\<close>

section \<open>Examples\<close>

text \<open>
  Executable examples. Each cites the @{verbatim \<open>HttpRequestDecoderTest\<close>} test (in @{verbatim \<open>codec-http/src/test\<close>}) whose expectation it
  reproduces; where Netty's test uses the default @{verbatim \<open>HttpRequestDecoder\<close>} the example uses
  @{text netty_default_decoder_config}, otherwise Elasticsearch's. The failures are compared on the exception kind only.
\<close>

definition netty_ex_crlf :: string where
  \<open>netty_ex_crlf = [CHR 13, CHR 10]\<close>

definition netty_ex_header :: \<open>string \<Rightarrow> string \<Rightarrow> netty_header_name \<times> netty_header_value\<close> where
  \<open>netty_ex_header name value = (netty_bytes_of_string name, value)\<close>

definition netty_ex_request ::
  \<open>string \<Rightarrow> string \<Rightarrow> netty_http_version \<Rightarrow> netty_headers \<Rightarrow> netty_http_object\<close> where
  \<open>netty_ex_request m u v hs =
    Netty_http_request_object \<lparr> netty_req_line = \<lparr> netty_rl_method = m, netty_rl_uri = u, netty_rl_version = v \<rparr>,
      netty_req_headers = hs, netty_req_result = Netty_decoder_success, netty_req_full = False \<rparr>\<close>

definition netty_ex_failure :: \<open>netty_http_object \<Rightarrow> netty_exception option\<close> where
  \<open>netty_ex_failure obj =
    (case obj of
       Netty_http_request_object r \<Rightarrow> (case netty_req_result r of Netty_decoder_failure e \<Rightarrow> Some e | Netty_decoder_success \<Rightarrow> None)
     | Netty_http_content_object _ \<Rightarrow> None
     | Netty_last_http_content_object _ _ res \<Rightarrow> (case res of Netty_decoder_failure e \<Rightarrow> Some e | Netty_decoder_success \<Rightarrow> None))\<close>

definition netty_ex_headers_of :: \<open>netty_http_object \<Rightarrow> netty_headers\<close> where
  \<open>netty_ex_headers_of obj =
    (case obj of Netty_http_request_object r \<Rightarrow> netty_req_headers r | _ \<Rightarrow> [])\<close>

abbreviation netty_ex_run_shipped :: \<open>string \<Rightarrow> bool \<Rightarrow> netty_http_object list\<close> where
  \<open>netty_ex_run_shipped input ended \<equiv> netty_decode_whole_buffer netty_variant_as_shipped netty_default_decoder_config input ended\<close>

abbreviation netty_ex_run_fixed :: \<open>string \<Rightarrow> bool \<Rightarrow> netty_http_object list\<close> where
  \<open>netty_ex_run_fixed input ended \<equiv> netty_decode_whole_buffer netty_variant_assumed_fixes netty_default_decoder_config input ended\<close>

text \<open>testDecodeWholeRequestAtOnceCRLFDelimiters: a request without a body is followed by the empty last content.\<close>

lemma \<open>netty_ex_run_shipped (''GET /some/path?foo=bar HTTP/1.1'' @ netty_ex_crlf @ netty_ex_crlf) False =
    [netty_ex_request ''GET'' ''/some/path?foo=bar'' netty_http_1_1 [], netty_empty_last_content]\<close>
  by eval

text \<open>testMultiLineHeader: a continuation line is appended to the value, separated by a space.\<close>

lemma \<open>map netty_ex_headers_of
      (take 1 (netty_ex_run_shipped (''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Foo: a'' @ netty_ex_crlf @ '' b'' @ netty_ex_crlf @ netty_ex_crlf) False))
    = [[netty_ex_header ''Foo'' ''a b'']]\<close>
  by eval

text \<open>testEmptyHeaderValue.\<close>

lemma \<open>map netty_ex_headers_of
      (take 1 (netty_ex_run_shipped (''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Foo:'' @ netty_ex_crlf @ netty_ex_crlf) False))
    = [[netty_ex_header ''Foo'' '''']]\<close>
  by eval

text \<open>A request with Content-Length is followed by its body as the last content.\<close>

lemma \<open>netty_ex_run_shipped (''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Content-Length: 3'' @ netty_ex_crlf @ netty_ex_crlf @ ''abc'') False =
    [netty_ex_request ''POST'' ''/'' netty_http_1_1 [netty_ex_header ''Content-Length'' ''3''],
     Netty_last_http_content_object ''abc'' [] Netty_decoder_success]\<close>
  by eval

text \<open>A chunked body: one content object per chunk, then the last content.\<close>

lemma \<open>netty_ex_run_shipped (''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf
        @ ''3'' @ netty_ex_crlf @ ''abc'' @ netty_ex_crlf @ ''0'' @ netty_ex_crlf @ netty_ex_crlf) False =
    [netty_ex_request ''POST'' ''/'' netty_http_1_1 [netty_ex_header ''Transfer-Encoding'' ''chunked''],
     Netty_http_content_object ''abc'', Netty_last_http_content_object [] [] Netty_decoder_success]\<close>
  by eval

text \<open>testSingleTrailingHeader.\<close>

lemma \<open>last (netty_ex_run_shipped (''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf
        @ ''0'' @ netty_ex_crlf @ ''Foo: bar'' @ netty_ex_crlf @ netty_ex_crlf) False) =
    Netty_last_http_content_object [] [netty_ex_header ''Foo'' ''bar''] Netty_decoder_success\<close>
  by eval

text \<open>testForbiddenTrailingHeadersAreDropped: Content-Length, Transfer-Encoding and Trailer are not kept as trailing headers.\<close>

lemma \<open>last (netty_ex_run_shipped (''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf
        @ ''0'' @ netty_ex_crlf @ ''Content-Length: 5'' @ netty_ex_crlf @ ''X-Custom: keep'' @ netty_ex_crlf
        @ ''Trailer: X-Checksum'' @ netty_ex_crlf @ netty_ex_crlf) False) =
    Netty_last_http_content_object [] [netty_ex_header ''X-Custom'' ''keep''] Netty_decoder_success\<close>
  by eval

text \<open>
  AF-09: a dropped trailer field is not validated as shipped (a NUL in the value of Content-Length), but it is with the assumed fix.
\<close>

abbreviation netty_ex_dropped_invalid_trailer :: string where
  \<open>netty_ex_dropped_invalid_trailer \<equiv> ''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf
        @ ''0'' @ netty_ex_crlf @ ''Content-Length: a'' @ [CHR 0x00] @ ''b'' @ netty_ex_crlf @ netty_ex_crlf\<close>

lemma \<open>last (netty_ex_run_shipped netty_ex_dropped_invalid_trailer False) =
    Netty_last_http_content_object [] [] Netty_decoder_success\<close>
  by eval

lemma \<open>netty_ex_failure (last (netty_ex_run_fixed netty_ex_dropped_invalid_trailer False)) \<noteq> None\<close>
  by eval

text \<open>testTooLargeInitialLine (with the maximum initial line length 10).\<close>

lemma \<open>map netty_ex_failure
      (netty_decode_whole_buffer netty_variant_as_shipped (netty_default_decoder_config\<lparr> netty_config_max_initial_line_length := 10 \<rparr>)
         (''GET /some/path HTTP/1.1'' @ netty_ex_crlf @ netty_ex_crlf) False)
    = [Some Too_long_http_line_exception]\<close>
  by eval

text \<open>testInitialLineWithLeadingControlChars: leading empty lines before the request line are skipped.\<close>

lemma \<open>netty_ex_run_shipped (netty_ex_crlf @ netty_ex_crlf @ ''GET / HTTP/1.1'' @ netty_ex_crlf @ netty_ex_crlf) False =
    [netty_ex_request ''GET'' ''/'' netty_http_1_1 [], netty_empty_last_content]\<close>
  by eval

text \<open>testNonCrlfControlBytesPrecedingRequestLineAreRejected.\<close>

lemma \<open>map netty_ex_failure
      (netty_ex_run_shipped ([CHR 0x00, CHR 0x01] @ ''GET / HTTP/1.1'' @ netty_ex_crlf @ netty_ex_crlf) False)
    = [Some Invalid_line_separator_exception]\<close>
  by eval

text \<open>testMultipleContentLengthHeaders and testContentLengthHeaderWithCommaValue.\<close>

lemma \<open>netty_ex_failure (hd (netty_ex_run_shipped (''GET /some/path HTTP/1.1'' @ netty_ex_crlf @ ''Content-Length: 1'' @ netty_ex_crlf
        @ ''Content-Length: 0'' @ netty_ex_crlf @ netty_ex_crlf @ ''b'') False)) \<noteq> None\<close>
  by eval

lemma \<open>netty_ex_failure (hd (netty_ex_run_shipped (''GET /some/path HTTP/1.1'' @ netty_ex_crlf @ ''Content-Length: 1,1'' @ netty_ex_crlf
        @ netty_ex_crlf @ ''b'') False)) \<noteq> None\<close>
  by eval

text \<open>
  testContentLengthHeaderAndChunkedHttp11 and testContentLengthHeaderAndChunkedHttp10: Content-Length together with
  Transfer-Encoding: chunked is rejected (with different exceptions for HTTP/1.1 and HTTP/1.0).
\<close>

lemma \<open>map netty_ex_failure
      (take 1 (netty_ex_run_shipped (''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Host: example.com'' @ netty_ex_crlf @ ''Content-Length: 5'' @ netty_ex_crlf
        @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf @ ''0'' @ netty_ex_crlf @ netty_ex_crlf) False))
    = [Some Content_length_not_allowed_exception]\<close>
  by eval

lemma \<open>map netty_ex_failure
      (take 1 (netty_ex_run_shipped (''POST / HTTP/1.0'' @ netty_ex_crlf @ ''Host: example.com'' @ netty_ex_crlf @ ''Content-Length: 5'' @ netty_ex_crlf
        @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf @ ''0'' @ netty_ex_crlf @ netty_ex_crlf) False))
    = [Some Transfer_encoding_not_allowed_exception]\<close>
  by eval

text \<open>testChunkSizeOverflow: the request is fine, the chunk is a failure.\<close>

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None)
      (netty_ex_run_shipped (''PUT /some/path HTTP/1.1'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf
        @ ''8ccccccc'' @ netty_ex_crlf) False)
    = [False, True]\<close>
  by eval

text \<open>A chunk that is not followed by CRLF.\<close>

lemma \<open>map netty_ex_failure
      (netty_ex_run_shipped (''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf
        @ ''3'' @ netty_ex_crlf @ ''abcXY'') False)
    = [None, None, Some Invalid_chunk_termination_exception]\<close>
  by eval

text \<open>testNulInInitialLine.\<close>

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None)
      (netty_ex_run_shipped (''GET /a'' @ [CHR 0x00] @ ''b HTTP/1.1'' @ netty_ex_crlf @ netty_ex_crlf) False) = [True]\<close>
  by eval

text \<open>
  Closing the input in the middle of the headers yields a failed request (@{verbatim \<open>decodeLast\<close>}), and the request line alone does
  not produce anything.
\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped (''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf) True)
    = [Some Premature_channel_closure_exception]\<close>
  by eval

lemma \<open>netty_ex_run_shipped ''GET / HTT'' True = []\<close>
  by eval

text \<open>
  testMessagesSplitBetweenMultipleBuffers (and C4 for one input): the segmentation of the input does not change the result.
\<close>

abbreviation netty_ex_chunked_request :: string where
  \<open>netty_ex_chunked_request \<equiv> ''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf
        @ ''3'' @ netty_ex_crlf @ ''abc'' @ netty_ex_crlf @ ''0'' @ netty_ex_crlf @ ''Foo: bar'' @ netty_ex_crlf @ netty_ex_crlf\<close>

lemma \<open>netty_decode_segments netty_variant_as_shipped netty_default_decoder_config
      [take 5 netty_ex_chunked_request, take 20 (drop 5 netty_ex_chunked_request), drop 25 netty_ex_chunked_request] True
    = netty_decode_whole_buffer netty_variant_as_shipped netty_default_decoder_config netty_ex_chunked_request True\<close>
  by eval

text \<open>
  The segmentation can change how the body is cut into content objects (partial chunks are emitted as soon as their bytes arrive),
  not the concatenation of the bytes: C4 is stated up to this coalescing of adjacent content objects.
\<close>

lemma \<open>map (\<lambda>obj. case obj of Netty_http_content_object s \<Rightarrow> s | _ \<Rightarrow> '''')
      (netty_decode_segments netty_variant_as_shipped netty_default_decoder_config (map (\<lambda>c. [c]) netty_ex_chunked_request) True)
    = ['''', ''a'', ''b'', ''c'', '''']\<close>
  by eval

section \<open>As shipped versus assumed fixes\<close>

text \<open>
  The same input decoded by @{text netty_variant_as_shipped} and by @{text netty_variant_assumed_fixes}. (AF-01, AF-02, AF-05, AF-10 to
  AF-15 and AF-17 concern the Elasticsearch layers, not the decoder state machine; see the notes.)
\<close>

text \<open>AF-06: a lower-case protocol name is accepted by the shipped decoder (@{verbatim \<open>HttpVersion\<close>} upper-cases it).\<close>

lemma \<open>map (\<lambda>obj. netty_ex_failure obj = None) (netty_ex_run_shipped (''GET / http/1.1'' @ netty_ex_crlf @ netty_ex_crlf) False) = [True, True]\<close>
  by eval

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_fixed (''GET / http/1.1'' @ netty_ex_crlf @ netty_ex_crlf) False) = [True]\<close>
  by eval

text \<open>AF-07: with the Hixie-76 headers and no Content-Length, the shipped decoder swallows the next 8 bytes as a body.\<close>

abbreviation netty_ex_websocket_request :: string where
  \<open>netty_ex_websocket_request \<equiv> ''GET /chat HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ ''Sec-WebSocket-Key1: a'' @ netty_ex_crlf
    @ ''Sec-WebSocket-Key2: b'' @ netty_ex_crlf @ netty_ex_crlf @ ''12345678''\<close>

lemma \<open>last (netty_ex_run_shipped netty_ex_websocket_request False) = Netty_last_http_content_object ''12345678'' [] Netty_decoder_success\<close>
  by eval

lemma \<open>last (netty_ex_run_fixed netty_ex_websocket_request False) = netty_empty_last_content\<close>
  by eval

text \<open>AF-16: a transfer coding that precedes @{verbatim \<open>chunked\<close>} is not rejected as shipped.\<close>

abbreviation netty_ex_gzip_chunked :: string where
  \<open>netty_ex_gzip_chunked \<equiv> ''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ ''Transfer-Encoding: foo, chunked'' @ netty_ex_crlf @ netty_ex_crlf
    @ ''0'' @ netty_ex_crlf @ netty_ex_crlf\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped netty_ex_gzip_chunked False) = [None, None]\<close>
  by eval

lemma \<open>map netty_ex_failure (netty_ex_run_fixed netty_ex_gzip_chunked False) = [Some Transfer_coding_not_implemented_exception]\<close>
  by eval

text \<open>
  AF-24: a quoted-string parameter that contains a comma. RFC 9110 section 5.6.1.2 gives one member (coding @{verbatim \<open>x\<close>}, not chunked); Netty splits at the comma and
  sees @{verbatim \<open>chunked\<close>} as the last coding. The request is accepted as shipped and rejected with the fix (the final coding is not chunked). A comma inside a quoted-string followed by a real
  final @{verbatim \<open>chunked\<close>} is a valid list, which the quote-aware split keeps valid: with AF-16 switched off (so that the unknown coding @{verbatim \<open>x\<close>} is not answered with 501) it is accepted.
\<close>

abbreviation netty_ex_quoted_comma_te :: string where
  \<open>netty_ex_quoted_comma_te \<equiv> ''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ ''Transfer-Encoding: x;p="a,chunked'' @ netty_ex_crlf @ netty_ex_crlf
    @ ''0'' @ netty_ex_crlf @ netty_ex_crlf\<close>

abbreviation netty_ex_quoted_comma_then_chunked :: string where
  \<open>netty_ex_quoted_comma_then_chunked \<equiv> ''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ ''Transfer-Encoding: x;p="a,b", chunked'' @ netty_ex_crlf @ netty_ex_crlf
    @ ''0'' @ netty_ex_crlf @ netty_ex_crlf\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped netty_ex_quoted_comma_te False) = [None, None]\<close>
  by eval

lemma \<open>map netty_ex_failure (netty_ex_run_fixed netty_ex_quoted_comma_te False) =
    [Some (Illegal_argument_exception ''The final transfer coding must be chunked for HTTP requests'')]\<close>
  by eval

lemma \<open>map netty_ex_failure (netty_ex_run_shipped netty_ex_quoted_comma_then_chunked False) = [None, None]\<close>
  by eval

lemma \<open>map netty_ex_failure (netty_decode_whole_buffer (netty_variant_assumed_fixes\<lparr> netty_fix_unknown_transfer_coding := False \<rparr>)
    netty_default_decoder_config netty_ex_quoted_comma_then_chunked False) = [None, None]\<close>
  by eval

text \<open>AF-08: an empty chunk extension name.\<close>

abbreviation netty_ex_empty_extension :: string where
  \<open>netty_ex_empty_extension \<equiv> ''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf
    @ ''1;;'' @ netty_ex_crlf @ ''a'' @ netty_ex_crlf\<close>

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_shipped netty_ex_empty_extension False) = [False, False]\<close>
  by eval

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_fixed netty_ex_empty_extension False) = [False, True]\<close>
  by eval

text \<open>AF-03: a request-target that is none of the four forms of RFC 9112 section 3.2.\<close>

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_shipped (''GET foo HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf) False) = [False, False]\<close>
  by eval

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_fixed (''GET foo HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf) False) = [True]\<close>
  by eval

text \<open>AF-03: a target with a character that the Java validator allows but the grammar does not (@{verbatim \<open>|\<close>}).\<close>

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_shipped (''GET /a|b HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf) False) = [False, False]\<close>
  by eval

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_fixed (''GET /a|b HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf) False) = [True]\<close>
  by eval

text \<open>AF-20: a CRLF before the request line is skipped as shipped and rejected by the strict parser.\<close>

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_shipped (netty_ex_crlf @ ''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf) False) = [False, False]\<close>
  by eval

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_fixed (netty_ex_crlf @ ''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf) False) = [True]\<close>
  by eval

text \<open>AF-21: a bare CR, a second SP, or a HTAB between the words of the request line is accepted as shipped (@{verbatim \<open>isSPLenient\<close>}) and rejected by the strict parser.\<close>

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_shipped (''GET'' @ [CHR 0x0D] @ ''/ HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf) False) = [False, False]\<close>
  by eval

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_fixed (''GET'' @ [CHR 0x0D] @ ''/ HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf) False) = [True]\<close>
  by eval

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_shipped (''GET  / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf) False) = [False, False]\<close>
  by eval

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_fixed (''GET  / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf) False) = [True]\<close>
  by eval

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_shipped (''GET'' @ [CHR 0x09] @ ''/ HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf) False) = [False, False]\<close>
  by eval

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_fixed (''GET'' @ [CHR 0x09] @ ''/ HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf) False) = [True]\<close>
  by eval

text \<open>AF-22: an obs-fold continuation line is joined to the previous value as shipped and rejected by the strict parser.\<close>

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_shipped (''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ '' b'' @ netty_ex_crlf @ netty_ex_crlf) False) = [False, False]\<close>
  by eval

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_fixed (''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ '' b'' @ netty_ex_crlf @ netty_ex_crlf) False) = [True]\<close>
  by eval

text \<open>AF-04: a missing @{verbatim \<open>Host\<close>} header on HTTP/1.1.\<close>

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_shipped (''GET / HTTP/1.1'' @ netty_ex_crlf @ netty_ex_crlf) False) = [False, False]\<close>
  by eval

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None) (netty_ex_run_fixed (''GET / HTTP/1.1'' @ netty_ex_crlf @ netty_ex_crlf) False) = [True]\<close>
  by eval

lemma \<open>map (\<lambda>obj. netty_ex_failure obj \<noteq> None)
      (netty_ex_run_fixed (''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Host: example.com'' @ netty_ex_crlf @ netty_ex_crlf) False) = [False, False]\<close>
  by eval

end
