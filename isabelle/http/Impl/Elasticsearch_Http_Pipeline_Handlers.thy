theory Elasticsearch_Http_Pipeline_Handlers
  imports Netty_Http_Object_Decoder
begin

section \<open>Overview\<close>

text \<open>
  A model of the request-handling part of Elasticsearch's HTTP pipeline, downstream of Netty's @{verbatim \<open>HttpRequestDecoder\<close>}, at Elasticsearch
  commit @{verbatim \<open>3087140d6f7a\<close>} (see @{verbatim \<open>conformance/IMPLEMENTATION_NOTES_ES.md\<close>} and @{verbatim \<open>conformance/ASSUMED_FIXES.md\<close>}). This is step
  D1 of @{verbatim \<open>conformance/PLAN.md\<close>}. Paths in the quotes are abbreviated: @{verbatim \<open>N4/\<close>} is
  @{verbatim \<open>modules/transport-netty4/src/main/java/org/elasticsearch/http/netty4/\<close>}, @{verbatim \<open>H/\<close>} is
  @{verbatim \<open>server/src/main/java/org/elasticsearch/http/\<close>}, @{verbatim \<open>R/\<close>} is @{verbatim \<open>server/src/main/java/org/elasticsearch/rest/\<close>} and
  @{verbatim \<open>HU/\<close>} is Netty 4.1.142.Final @{verbatim \<open>codec-http/src/main/java/io/netty/handler/codec/http/\<close>}.

  \<^bold>\<open>Input and output.\<close> The input is the sequence of objects emitted by the decoder model (@{typ netty_http_object}, theory
  @{text Netty_Http_Object_Decoder}) and the REST layer's responses; the output is what the client can observe (@{text es_output}): the responses written
  to the channel and the close of the channel. A response is modelled as a status, the HTTP version of the status line, whether a @{verbatim \<open>Connection: close\<close>}
  header is present and the kind of the body (@{text es_response}); bytes are not modelled (that is the job of @{verbatim \<open>HttpResponseEncoder\<close>} in step D2).
  Two further outputs mark the boundary to the REST layer: the request handed to it and the request content handed to its body stream.

  \<^bold>\<open>Handlers.\<close> The handlers sit in this order in the pipeline (@{verbatim \<open>N4/Netty4HttpServerTransport.java:462-504\<close>}):
  @{text Netty4HttpContentSizeHandler}, @{text Netty4EmptyChunkHandler}, @{text Netty4HttpPipeliningHandler}, then
  @{text AbstractHttpServerTransport} and @{text DefaultRestChannel}. Each handler is a state (a record) and one definition per Java method. A handler's
  @{verbatim \<open>channelRead\<close>} returns the new state and the ordered list of effects the Java performs (@{text es_effect}): @{verbatim \<open>ctx.fireChannelRead\<close>}
  (@{text Es_fire_channel_read}), @{verbatim \<open>ctx.writeAndFlush\<close>} (@{text Es_write_and_flush_to_encoder}), and so on. The effects are interpreted by the
  composition at the end of this theory (@{text es_pipeline_step}), which is the state-transition function over decoder objects: a fired message is
  delivered to the next handler before the following effect is run, like the nested calls in Java.

  \<^bold>\<open>REST layer.\<close> The REST layer is a black box: a request handed to it (@{text Es_request_dispatched_to_rest}) is answered later by the environment event
  @{text Es_rest_response_ready}, constrained only by the contract stub @{text es_rest_response_contract}, which step D3 fixes.

  \<^bold>\<open>Variants.\<close> The functions take an @{text es_pipeline_variant}: @{text es_variant_as_shipped} is Elasticsearch as it behaves, and
  @{text es_variant_assumed_fixes} adds the assumed fixes of @{verbatim \<open>ASSUMED_FIXES.md\<close>} that concern the handlers; the definitions of each fix are
  tagged with its id (the decoder-side fixes are the @{typ netty_decoder_variant} of the decoder theory):

  \<^item> AF-01, AF-10: a failed request is answered with 400 and the connection is closed, whatever its version and @{verbatim \<open>Connection\<close>} header
    (@{text es_fix_failed_request_closes}).
  \<^item> AF-02: a failed @{verbatim \<open>HttpContent\<close>} (invalid chunk framing) is answered with 400 at the request's slot, then the connection is closed
    (@{text es_fix_failed_chunk_rejected}).
  \<^item> AF-11: a response that is followed by a close carries @{verbatim \<open>Connection: close\<close>} (@{text es_fix_close_header}).
  \<^item> AF-12: the @{verbatim \<open>Connection\<close>} header is a list of options over all field lines (@{text es_fix_connection_option_list}).
  \<^item> AF-13: exactly one 413 for an oversize chunked body (@{text es_fix_single_too_large_response}).
  \<^item> AF-14: 413 and 417 take a slot of the pipelining order and the close follows them (@{text es_fix_early_responses_ordered}).
  \<^item> AF-15: @{verbatim \<open>Expect\<close>} is ignored for HTTP/1.0 and @{verbatim \<open>100 Continue\<close>} is only sent for a request with a body
    (@{text es_fix_expect_handling}).

  \<^bold>\<open>Approximations\<close> (see also the notes at the definitions):

  \<^item> Timing is not modelled. The channel is always writable, so a write completes at once and its close listener runs at once. In particular a close
    takes effect immediately, so the duplicate 413 writes of AF-13 (which need a delayed close) are only visible at the level of the handler
    @{text es_content_size_channel_read}, not in the composition.
  \<^item> @{verbatim \<open>ctx.read()\<close>} calls, @{verbatim \<open>Netty4HttpFlowControlHandler\<close>} (it only delays), the activity tracker, leak detection and release of
    buffers are omitted. @{verbatim \<open>HttpContentDecompressor\<close>}, response compression, TLS, the security validator, CORS and the shutdown path
    (@{verbatim \<open>closeWhenIdle\<close>}) are out of scope (profile P0).
  \<^item> Chunked (streamed) responses and their continuations are not modelled; all responses are full responses. Only one 400 construction is modelled: the
    @{verbatim \<open>IOException\<close>} fallback to 500 of @{verbatim \<open>dispatchBadRequest\<close>} is omitted.
  \<^item> @{verbatim \<open>RestRequest.request\<close>} and the @{verbatim \<open>DefaultRestChannel\<close>} constructor can fail on bad parameters or media types
    (@{verbatim \<open>H/AbstractHttpServerTransport.java:568-618\<close>}); this is the environment predicate @{text es_rest_request_parse_fails}.
  \<^item> @{verbatim \<open>currentContentLength\<close>} is a Java @{verbatim \<open>int\<close>}; its overflow is not modelled (a body would have to exceed 2 GiB while the limit is below it).
    The assertions of the Java code are not checked; when one would fail the model does nothing.
\<close>

section \<open>Types\<close>

subsection \<open>Responses and outputs\<close>

text \<open>
  The kind of body of a response. @{text Es_body_empty} is a response with @{verbatim \<open>Content-Length: 0\<close>} that the transport layer generates
  itself (100, 413, 417); @{text Es_body_error_json} is the JSON error body that @{verbatim \<open>RestResponse(channel, BAD_REQUEST, e)\<close>}
  renders for a bad request; @{text Es_body_rest_content} is any body produced by the REST layer.
\<close>

datatype es_response_body_kind = Es_body_empty | Es_body_error_json | Es_body_rest_content

text \<open>
  A response as seen by the client: the status, the version of the status line, whether a @{verbatim \<open>Connection: close\<close>} header is present,
  and the kind of body. The version is the request's own version (@{verbatim \<open>Netty4HttpRequest.createResponse\<close>}).
\<close>

record es_response =
  es_resp_status :: nat
  es_resp_version :: netty_http_version
  es_resp_connection_close_header :: bool
  es_resp_body :: es_response_body_kind

text \<open>
  What the REST layer hands to @{verbatim \<open>RestChannel.sendResponse\<close>}: a @{verbatim \<open>RestResponse\<close>}, reduced to its status and the kind of its body.
\<close>

record es_rest_response =
  es_rest_status :: nat
  es_rest_body :: es_response_body_kind

text \<open>
  A @{verbatim \<open>Netty4HttpResponse\<close>} as seen by @{verbatim \<open>Netty4HttpPipeliningHandler.write\<close>}: the sequence number of its request, the response, and
  whether the listener attached to the write's promise closes the channel when the write completes (@{verbatim \<open>ActionListener.releasing(toClose)\<close>}
  with the close registered at @{verbatim \<open>H/DefaultRestChannel.java:101-102\<close>}; the @{verbatim \<open>ChannelFutureListener.CLOSE\<close>} of the content size handler).
\<close>

record es_netty4_http_response =
  es_n4_sequence :: nat
  es_n4_response :: es_response
  es_n4_close_after_write :: bool

text \<open>
  The observable outputs. @{text Es_response_written} and @{text Es_channel_closed} are what the client sees. The other two are the boundary to the REST layer:
  @{text Es_request_dispatched_to_rest} (@{verbatim \<open>dispatcher.dispatchRequest\<close>}, with the request's sequence number) and
  @{text Es_request_content_to_rest} (@{verbatim \<open>currentRequestStream.handleNettyContent\<close>}, for the request with that sequence number).
\<close>

datatype es_output =
    Es_response_written es_response
  | Es_channel_closed
  | Es_request_dispatched_to_rest nat netty_http_request
  | Es_request_content_to_rest nat netty_http_object

subsection \<open>Messages and effects of handlers\<close>

text \<open>
  A message travelling inbound through the handlers. Normally a decoder object; @{text Es_rejection_response} only exists in the assumed fix AF-14, where the
  content size handler passes a ready 413 or 417 response to the pipelining handler so that it takes its place in the response order.
\<close>

datatype es_inbound_message = Es_decoded_object netty_http_object | Es_rejection_response es_response

text \<open>
  The effects of a handler method, in the order in which the Java performs them.

  \<^item> @{text Es_fire_channel_read}: @{verbatim \<open>ctx.fireChannelRead(msg)\<close>}, the next inbound handler is called.
  \<^item> @{text Es_write_and_flush_to_encoder}: @{verbatim \<open>ctx.writeAndFlush(response)\<close>} of the content size handler, followed by
    @{verbatim \<open>addListener(ChannelFutureListener.CLOSE)\<close>} if the flag is set. The write starts below the pipelining handler.
  \<^item> @{text Es_incoming_request}: @{verbatim \<open>serverTransport.incomingRequest(request, channel)\<close>}, with the inbound exception of the request (@{term None} for a
    successfully decoded request).
  \<^item> @{text Es_reject_inflight_request}: only in AF-02: the request whose body is being streamed has to be answered as a bad request.
  \<^item> @{text Es_send_response}: @{verbatim \<open>HttpChannel.sendResponse\<close>}, which writes a response through the pipeline to @{verbatim \<open>Netty4HttpPipeliningHandler.write\<close>}.
  \<^item> @{text Es_output}: an output for the REST layer or the client.
  \<^item> @{text Es_exception_caught}: an exception reaches @{verbatim \<open>exceptionCaught\<close>} and the channel is closed without a response
    (@{verbatim \<open>H/AbstractHttpServerTransport.java:420-449\<close>}).
\<close>

datatype es_effect =
    Es_fire_channel_read es_inbound_message
  | Es_write_and_flush_to_encoder es_response bool
  | Es_incoming_request nat netty_http_request \<open>netty_exception option\<close>
  | Es_reject_inflight_request nat netty_http_request netty_exception
  | Es_send_response es_netty4_http_response
  | Es_output es_output
  | Es_exception_caught

subsection \<open>Variants and settings\<close>

text \<open>
  Selects between Elasticsearch as it behaves and the assumed fixes of @{verbatim \<open>conformance/ASSUMED_FIXES.md\<close>} for the handlers. The decoder's fixes
  (AF-03, AF-04, AF-06 to AF-09, AF-16) are in @{typ netty_decoder_variant}. AF-05 and AF-17 concern statuses chosen by the decoder and the REST layer and
  are not represented here.
\<close>

record es_pipeline_variant =
  es_fix_failed_request_closes :: bool
  es_fix_failed_chunk_rejected :: bool
  es_fix_close_header :: bool
  es_fix_connection_option_list :: bool
  es_fix_single_too_large_response :: bool
  es_fix_early_responses_ordered :: bool
  es_fix_expect_handling :: bool

definition es_variant_as_shipped :: es_pipeline_variant where
  \<open>es_variant_as_shipped =
    \<lparr> es_fix_failed_request_closes = False, es_fix_failed_chunk_rejected = False, es_fix_close_header = False,
      es_fix_connection_option_list = False, es_fix_single_too_large_response = False,
      es_fix_early_responses_ordered = False, es_fix_expect_handling = False \<rparr>\<close>

definition es_variant_assumed_fixes :: es_pipeline_variant where
  \<open>es_variant_assumed_fixes =
    \<lparr> es_fix_failed_request_closes = True, es_fix_failed_chunk_rejected = True, es_fix_close_header = True,
      es_fix_connection_option_list = True, es_fix_single_too_large_response = True,
      es_fix_early_responses_ordered = True, es_fix_expect_handling = True \<rparr>\<close>

text \<open>
  The settings (profile P0 of @{verbatim \<open>IMPLEMENTATION_NOTES_ES.md\<close>} section 2.2): @{verbatim \<open>http.max_content_length\<close>} (default 100 MiB, an @{verbatim \<open>int\<close>} in
  @{verbatim \<open>Netty4HttpContentSizeHandler\<close>}), @{verbatim \<open>http.pipelining.max_events\<close>} (default 10000), and the environment predicate for the failures of
  @{verbatim \<open>RestRequest.request\<close>} and the @{verbatim \<open>DefaultRestChannel\<close>} constructor (a stub to be fixed in D3; by default nothing fails).
\<close>

record es_pipeline_settings =
  es_max_content_length :: int
  es_pipelining_max_events_held :: nat
  es_rest_request_parse_fails :: \<open>netty_http_request \<Rightarrow> bool\<close>

definition es_default_settings :: es_pipeline_settings where
  \<open>es_default_settings =
    \<lparr> es_max_content_length = 104857600, es_pipelining_max_events_held = 10000, es_rest_request_parse_fails = (\<lambda>request. False) \<rparr>\<close>

subsection \<open>Helpers on headers, versions and decoder objects\<close>

definition es_header_name_expect :: netty_header_name where
  \<open>es_header_name_expect = netty_bytes_of_string ''expect''\<close>

definition es_header_name_connection :: netty_header_name where
  \<open>es_header_name_connection = netty_bytes_of_string ''connection''\<close>

text \<open>@{verbatim \<open>HttpHeaders.get(name)\<close>}: the first value of the first field line with that name, @{term None} for @{verbatim \<open>null\<close>}.\<close>

definition es_headers_get_first :: \<open>netty_headers \<Rightarrow> netty_header_name \<Rightarrow> string option\<close> where
  \<open>es_headers_get_first headers name = (case netty_headers_get_all headers name of [] \<Rightarrow> None | value # _ \<Rightarrow> Some value)\<close>

definition es_headers_remove :: \<open>netty_headers \<Rightarrow> netty_header_name \<Rightarrow> netty_headers\<close> where
  \<open>es_headers_remove headers name = filter (\<lambda>header. \<not> netty_ascii_string_equals_ignore_case (fst header) name) headers\<close>

text \<open>
  @{verbatim \<open>HttpVersion.equals\<close>}.

  [HU/../HttpVersion.java:295-305]
  @{verbatim \<open>    @Override
    public boolean equals(Object o) {
        if (!(o instanceof HttpVersion)) {
            return false;
        }

        HttpVersion that = (HttpVersion) o;
        return minorVersion() == that.minorVersion() &&
               majorVersion() == that.majorVersion() &&
               protocolName().equals(that.protocolName());
    }\<close>}
\<close>

definition es_netty_http_version_equals :: \<open>netty_http_version \<Rightarrow> netty_http_version \<Rightarrow> bool\<close> where
  \<open>es_netty_http_version_equals version other =
    (netty_hv_minor version = netty_hv_minor other \<and> netty_hv_major version = netty_hv_major other
     \<and> netty_hv_protocol_name version = netty_hv_protocol_name other)\<close>

definition es_request_is_http_1_0 :: \<open>netty_http_request \<Rightarrow> bool\<close> where
  \<open>es_request_is_http_1_0 request = es_netty_http_version_equals (netty_rl_version (netty_req_line request)) netty_http_1_0\<close>

text \<open>
  The failure cause of a decoder result, and the facts about a decoder object that the handlers consult: @{verbatim \<open>msg instanceof LastHttpContent\<close>}
  (a @{verbatim \<open>FullHttpRequest\<close>}, which only the decoder's invalid message is, is also a @{verbatim \<open>LastHttpContent\<close>}),
  @{verbatim \<open>content().readableBytes()\<close>} and the decoder result of a content object.
\<close>

definition es_decoder_failure_cause :: \<open>netty_decoder_result \<Rightarrow> netty_exception option\<close> where
  \<open>es_decoder_failure_cause result = (case result of Netty_decoder_failure cause \<Rightarrow> Some cause | Netty_decoder_success \<Rightarrow> None)\<close>

definition es_content_is_last :: \<open>netty_http_object \<Rightarrow> bool\<close> where
  \<open>es_content_is_last obj =
    (case obj of
       Netty_http_request_object request \<Rightarrow> netty_req_full request
     | Netty_http_content_object _ \<Rightarrow> False
     | Netty_last_http_content_object _ _ _ \<Rightarrow> True)\<close>

definition es_content_readable_bytes :: \<open>netty_http_object \<Rightarrow> nat\<close> where
  \<open>es_content_readable_bytes obj =
    (case obj of
       Netty_http_request_object _ \<Rightarrow> 0
     | Netty_http_content_object bytes \<Rightarrow> length bytes
     | Netty_last_http_content_object bytes _ _ \<Rightarrow> length bytes)\<close>

definition es_content_decoder_result :: \<open>netty_http_object \<Rightarrow> netty_decoder_result\<close> where
  \<open>es_content_decoder_result obj =
    (case obj of
       Netty_http_request_object request \<Rightarrow> netty_req_result request
     | Netty_http_content_object _ \<Rightarrow> Netty_decoder_success
     | Netty_last_http_content_object _ _ result \<Rightarrow> result)\<close>

section \<open>Netty4HttpContentSizeHandler\<close>

text \<open>
  The handler (@{verbatim \<open>N4/Netty4HttpContentSizeHandler.java\<close>}) rejects requests with an unsupported @{verbatim \<open>Expect\<close>} (417) or a body that is too large
  (413), and answers @{verbatim \<open>Expect: 100-continue\<close>}. Its responses are written with @{verbatim \<open>ctx.writeAndFlush\<close>} from its own position in the pipeline, below the
  pipelining handler, so they do not take part in the response ordering (AF-14).

  The constants, all HTTP/1.1.

  [N4/Netty4HttpContentSizeHandler.java:60-79]
  @{verbatim \<open>    // copied from netty's HttpObjectAggregator
    static final FullHttpResponse CONTINUE = new DefaultFullHttpResponse(
        HttpVersion.HTTP_1_1,
        HttpResponseStatus.CONTINUE,
        Unpooled.EMPTY_BUFFER
    );
    static final FullHttpResponse EXPECTATION_FAILED_CLOSE = new DefaultFullHttpResponse(
        HttpVersion.HTTP_1_1,
        HttpResponseStatus.EXPECTATION_FAILED,
        Unpooled.EMPTY_BUFFER,
        new DefaultHttpHeaders().add(CONTENT_LENGTH, 0).add(CONNECTION, HttpHeaderValues.CLOSE),
        EmptyHttpHeaders.INSTANCE
    );
    static final FullHttpResponse TOO_LARGE_CLOSE = new DefaultFullHttpResponse(
        HttpVersion.HTTP_1_1,
        HttpResponseStatus.REQUEST_ENTITY_TOO_LARGE,
        Unpooled.EMPTY_BUFFER,
        new DefaultHttpHeaders().add(CONTENT_LENGTH, 0).add(CONNECTION, HttpHeaderValues.CLOSE),
        EmptyHttpHeaders.INSTANCE
    );\<close>}
\<close>

definition es_continue_response :: es_response where
  \<open>es_continue_response =
    \<lparr> es_resp_status = 100, es_resp_version = netty_http_1_1, es_resp_connection_close_header = False, es_resp_body = Es_body_empty \<rparr>\<close>

definition es_expectation_failed_close_response :: es_response where
  \<open>es_expectation_failed_close_response =
    \<lparr> es_resp_status = 417, es_resp_version = netty_http_1_1, es_resp_connection_close_header = True, es_resp_body = Es_body_empty \<rparr>\<close>

definition es_too_large_close_response :: es_response where
  \<open>es_too_large_close_response =
    \<lparr> es_resp_status = 413, es_resp_version = netty_http_1_1, es_resp_connection_close_header = True, es_resp_body = Es_body_empty \<rparr>\<close>

text \<open>
  The fields of the handler. The handler is created for each channel (@{verbatim \<open>N4/Netty4HttpServerTransport.java:462\<close>}); @{verbatim \<open>maxContentLength\<close>} is
  the setting @{text es_max_content_length}.

  [N4/Netty4HttpContentSizeHandler.java:81-87]
  @{verbatim \<open>    private final int maxContentLength;
    private int currentContentLength; // chunked encoding does not provide content length, need to track actual length
    private boolean ignoreContent;

    public Netty4HttpContentSizeHandler(int maxContentLength) {
        this.maxContentLength = maxContentLength;
    }\<close>}
\<close>

record es_content_size_state =
  es_cs_current_content_length :: int
  es_cs_ignore_content :: bool

definition es_content_size_initial_state :: es_content_size_state where
  \<open>es_content_size_initial_state = \<lparr> es_cs_current_content_length = 0, es_cs_ignore_content = False \<rparr>\<close>

text \<open>
  \<^bold>\<open>AF-14.\<close> As shipped the three responses of the handler are written directly (and the channel is closed after the write, for 413 and 417). With the fix
  the handler hands the response to the pipelining handler as a @{text Es_rejection_response}, which gives it a sequence number and a place in the response
  order and closes after writing it. @{text es_content_size_reject} is the common tail of the four places that write 413 or 417:

  @{verbatim \<open>ctx.writeAndFlush(EXPECTATION_FAILED_CLOSE.retainedDuplicate()).addListener(ChannelFutureListener.CLOSE);\<close>}
\<close>

definition es_content_size_reject :: \<open>es_pipeline_variant \<Rightarrow> es_response \<Rightarrow> es_effect\<close> where
  \<open>es_content_size_reject variant response =
    (if es_fix_early_responses_ordered variant
     then Es_fire_channel_read (Es_rejection_response response)
     else Es_write_and_flush_to_encoder response True)\<close>

text \<open>
  @{verbatim \<open>HttpUtil.getContentLength(message, defaultValue)\<close>}. The @{verbatim \<open>Long.parseLong\<close>} cannot fail for a request that the decoder accepted (it validated
  @{verbatim \<open>Content-Length\<close>}); the failure is modelled anyway, as an exception that closes the channel (@{text Es_exception_caught}). The Hixie-76 WebSocket length is
  Netty's, so it is not changed by the decoder fix AF-07.

  [HU/HttpUtil.java:229-244]
  @{verbatim \<open>    public static long getContentLength(HttpMessage message, long defaultValue) {
        String value = message.headers().get(HttpHeaderNames.CONTENT_LENGTH);
        if (value != null) {
            return Long.parseLong(value);
        }

        // We know the content length if it's a Web Socket message even if
        // Content-Length header is missing.
        long webSocketContentLength = getWebSocketContentLength(message);
        if (webSocketContentLength >= 0) {
            return webSocketContentLength;
        }

        // Otherwise we don't.
        return defaultValue;
    }\<close>}
\<close>

definition es_http_util_get_content_length :: \<open>netty_http_request \<Rightarrow> int \<Rightarrow> int netty_result\<close> where
  \<open>es_http_util_get_content_length request default_value =
    (case es_headers_get_first (netty_req_headers request) netty_header_name_content_length of
       Some value \<Rightarrow> netty_long_parse_long value
     | None \<Rightarrow>
         (let web_socket_content_length =
            netty_get_web_socket_content_length (netty_req_headers request)
              (Netty_request_message (netty_rl_method (netty_req_line request)))
          in if web_socket_content_length \<ge> 0 then Netty_returns web_socket_content_length else Netty_returns default_value))\<close>

text \<open>
  @{verbatim \<open>HttpUtil.set100ContinueExpected(request, false)\<close>}.

  [HU/HttpUtil.java:345-351]
  @{verbatim \<open>    public static void set100ContinueExpected(HttpMessage message, boolean expected) {
        if (expected) {
            message.headers().set(HttpHeaderNames.EXPECT, HttpHeaderValues.CONTINUE);
        } else {
            message.headers().remove(HttpHeaderNames.EXPECT);
        }
    }\<close>}
\<close>

definition es_http_util_remove_100_continue_expected :: \<open>netty_http_request \<Rightarrow> netty_http_request\<close> where
  \<open>es_http_util_remove_100_continue_expected request =
    request\<lparr> netty_req_headers := es_headers_remove (netty_req_headers request) es_header_name_expect \<rparr>\<close>

text \<open>
  \<^bold>\<open>AF-15.\<close> The value of @{verbatim \<open>Expect\<close>} the handler acts on: the first field line, as shipped (@{verbatim \<open>request.headers().get(HttpHeaderNames.EXPECT)\<close>}); with the fix
  an HTTP/1.0 request has none (RFC 9110 section 10.1.1: a 100-continue expectation in an HTTP/1.0 request MUST be ignored).
\<close>

definition es_content_size_expect_value_as_shipped :: \<open>netty_http_request \<Rightarrow> string option\<close> where
  \<open>es_content_size_expect_value_as_shipped request = es_headers_get_first (netty_req_headers request) es_header_name_expect\<close>

definition es_content_size_expect_value_assumed_fix_af_15 :: \<open>netty_http_request \<Rightarrow> string option\<close> where
  \<open>es_content_size_expect_value_assumed_fix_af_15 request =
    (if es_request_is_http_1_0 request then None else es_content_size_expect_value_as_shipped request)\<close>

definition es_content_size_expect_value :: \<open>es_pipeline_variant \<Rightarrow> netty_http_request \<Rightarrow> string option\<close> where
  \<open>es_content_size_expect_value variant request =
    (if es_fix_expect_handling variant
     then es_content_size_expect_value_assumed_fix_af_15 request
     else es_content_size_expect_value_as_shipped request)\<close>

text \<open>
  \<^bold>\<open>AF-15.\<close> Whether @{verbatim \<open>100 Continue\<close>} is written for an accepted @{verbatim \<open>Expect: 100-continue\<close>}: always as shipped; with the fix only when the request
  indicates a body (chunked, or a positive @{verbatim \<open>Content-Length\<close>}). The argument is the content length as returned by @{text es_http_util_get_content_length}.
\<close>

definition es_content_size_sends_continue :: \<open>es_pipeline_variant \<Rightarrow> netty_http_request \<Rightarrow> int \<Rightarrow> bool\<close> where
  \<open>es_content_size_sends_continue variant request content_length =
    (\<not> es_fix_expect_handling variant \<or> netty_is_transfer_encoding_chunked (netty_req_headers request) \<or> content_length > 0)\<close>

text \<open>
  @{verbatim \<open>handleRequest\<close>}. The Java sets @{verbatim \<open>ignoreContent = true\<close>} first, so every path that does not forward the request leaves the content ignored.

  [N4/Netty4HttpContentSizeHandler.java:99-132]
  @{verbatim \<open>    private void handleRequest(ChannelHandlerContext ctx, HttpRequest request) {
        ignoreContent = true;
        if (request.decoderResult().isFailure()) {
            ctx.fireChannelRead(request);
            return;
        }

        final var expectValue = request.headers().get(HttpHeaderNames.EXPECT);
        boolean isContinueExpected = false;
        // Only "Expect: 100-Continue" header is supported
        if (expectValue != null) {
            if (HttpHeaderValues.CONTINUE.toString().equalsIgnoreCase(expectValue)) {
                isContinueExpected = true;
            } else {
                ctx.writeAndFlush(EXPECTATION_FAILED_CLOSE.retainedDuplicate()).addListener(ChannelFutureListener.CLOSE);
                ctx.read();
                return;
            }
        }

        boolean isOversized = HttpUtil.getContentLength(request, -1) > maxContentLength;
        if (isOversized) {
            ctx.writeAndFlush(TOO_LARGE_CLOSE.retainedDuplicate()).addListener(ChannelFutureListener.CLOSE);
            ctx.read();
        } else {
            ignoreContent = false;
            currentContentLength = 0;
            if (isContinueExpected) {
                ctx.writeAndFlush(CONTINUE.retainedDuplicate());
                HttpUtil.set100ContinueExpected(request, false);
            }
            ctx.fireChannelRead(request);
        }
    }\<close>}

  With AF-15 the @{verbatim \<open>Expect\<close>} header is still removed from the forwarded request when the expectation was accepted, and @{verbatim \<open>100 Continue\<close>}
  is only written for a request with a body (@{text es_content_size_sends_continue}).
\<close>

definition es_content_size_accept_request ::
  \<open>es_pipeline_variant \<Rightarrow> netty_http_request \<Rightarrow> bool \<Rightarrow> int \<Rightarrow> es_content_size_state \<times> es_effect list\<close> where
  \<open>es_content_size_accept_request variant request is_continue_expected content_length =
    (let continue_effects =
           (if is_continue_expected \<and> es_content_size_sends_continue variant request content_length
            then [Es_write_and_flush_to_encoder es_continue_response False] else []);
         forwarded =
           (if is_continue_expected then es_http_util_remove_100_continue_expected request else request)
     in (\<lparr> es_cs_current_content_length = 0, es_cs_ignore_content = False \<rparr>,
         continue_effects @ [Es_fire_channel_read (Es_decoded_object (Netty_http_request_object forwarded))]))\<close>

definition es_content_size_handle_request ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> es_content_size_state \<Rightarrow> netty_http_request \<Rightarrow>
   es_content_size_state \<times> es_effect list\<close> where
  \<open>es_content_size_handle_request variant settings state request =
    (let ignoring = state\<lparr> es_cs_ignore_content := True \<rparr>
     in case netty_req_result request of
          Netty_decoder_failure _ \<Rightarrow> (ignoring, [Es_fire_channel_read (Es_decoded_object (Netty_http_request_object request))])
        | Netty_decoder_success \<Rightarrow>
            (let expect_value = es_content_size_expect_value variant request;
                 is_continue_expected =
                   (case expect_value of Some value \<Rightarrow> netty_content_equals_ignore_case ''100-continue'' value | None \<Rightarrow> False);
                 is_expectation_failed = (case expect_value of Some _ \<Rightarrow> \<not> is_continue_expected | None \<Rightarrow> False)
             in if is_expectation_failed
                then (ignoring, [es_content_size_reject variant es_expectation_failed_close_response])
                else
                  case es_http_util_get_content_length request (- 1) of
                    Netty_throws _ \<Rightarrow> (ignoring, [Es_exception_caught])
                  | Netty_returns content_length \<Rightarrow>
                      (if content_length > es_max_content_length settings
                       then (ignoring, [es_content_size_reject variant es_too_large_close_response])
                       else es_content_size_accept_request variant request is_continue_expected content_length)))\<close>

text \<open>
  \<^bold>\<open>AF-13.\<close> After the first 413 for a content piece the handler ignores the content, as the declared-length path of @{text es_content_size_handle_request} does. As
  shipped @{verbatim \<open>ignoreContent\<close>} stays false, so every later piece (the running count only grows) triggers another 413.
\<close>

definition es_content_size_state_after_too_large_content ::
  \<open>es_pipeline_variant \<Rightarrow> es_content_size_state \<Rightarrow> es_content_size_state\<close> where
  \<open>es_content_size_state_after_too_large_content variant state =
    (if es_fix_single_too_large_response variant then state\<lparr> es_cs_ignore_content := True \<rparr> else state)\<close>

text \<open>
  @{verbatim \<open>handleContent\<close>}. The ignored content is released and dropped.

  [N4/Netty4HttpContentSizeHandler.java:134-148]
  @{verbatim \<open>    private void handleContent(ChannelHandlerContext ctx, HttpContent msg) {
        if (ignoreContent) {
            msg.release();
            ctx.read();
        } else {
            currentContentLength += msg.content().readableBytes();
            if (currentContentLength > maxContentLength) {
                msg.release();
                ctx.writeAndFlush(TOO_LARGE_CLOSE.retainedDuplicate()).addListener(ChannelFutureListener.CLOSE);
                ctx.read();
            } else {
                ctx.fireChannelRead(msg);
            }
        }
    }\<close>}
\<close>

definition es_content_size_handle_content ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> es_content_size_state \<Rightarrow> netty_http_object \<Rightarrow>
   es_content_size_state \<times> es_effect list\<close> where
  \<open>es_content_size_handle_content variant settings state content =
    (if es_cs_ignore_content state then (state, [])
     else
       (let current_content_length = es_cs_current_content_length state + int (es_content_readable_bytes content);
            counted = state\<lparr> es_cs_current_content_length := current_content_length \<rparr>
        in if current_content_length > es_max_content_length settings
           then
             (es_content_size_state_after_too_large_content variant counted,
              [es_content_size_reject variant es_too_large_close_response])
           else (counted, [Es_fire_channel_read (Es_decoded_object content)])))\<close>

text \<open>
  @{verbatim \<open>channelRead\<close>}.

  [N4/Netty4HttpContentSizeHandler.java:89-97]
  @{verbatim \<open>    @Override
    public void channelRead(ChannelHandlerContext ctx, Object msg) {
        assert msg instanceof HttpObject;
        if (msg instanceof HttpRequest request) {
            handleRequest(ctx, request);
        } else {
            handleContent(ctx, (HttpContent) msg);
        }
    }\<close>}
\<close>

definition es_content_size_channel_read ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> es_content_size_state \<Rightarrow> netty_http_object \<Rightarrow>
   es_content_size_state \<times> es_effect list\<close> where
  \<open>es_content_size_channel_read variant settings state msg =
    (case msg of
       Netty_http_request_object request \<Rightarrow> es_content_size_handle_request variant settings state request
     | Netty_http_content_object _ \<Rightarrow> es_content_size_handle_content variant settings state msg
     | Netty_last_http_content_object _ _ _ \<Rightarrow> es_content_size_handle_content variant settings state msg)\<close>

section \<open>Netty4EmptyChunkHandler\<close>

text \<open>
  The handler (@{verbatim \<open>N4/Netty4EmptyChunkHandler.java\<close>}) holds a successfully decoded chunked request until the first content arrives; if that content is an empty last
  chunk (the body is empty) it removes @{verbatim \<open>Transfer-Encoding: chunked\<close>} from the request so that the REST layer sees a request without a body.

  [N4/Netty4EmptyChunkHandler.java:21]
  @{verbatim \<open>    private HttpRequest currentRequest;\<close>}
\<close>

record es_empty_chunk_state =
  es_ec_current_request :: \<open>netty_http_request option\<close>

definition es_empty_chunk_initial_state :: es_empty_chunk_state where
  \<open>es_empty_chunk_initial_state = \<lparr> es_ec_current_request = None \<rparr>\<close>

text \<open>
  @{verbatim \<open>HttpUtil.setTransferEncodingChunked(request, false)\<close>}: the field lines that equal @{verbatim \<open>chunked\<close>} are removed; the others are set again (after all other headers).

  [HU/HttpUtil.java:371-394]
  @{verbatim \<open>    public static void setTransferEncodingChunked(HttpMessage m, boolean chunked) {
        if (chunked) {
            m.headers().set(HttpHeaderNames.TRANSFER_ENCODING, HttpHeaderValues.CHUNKED);
            m.headers().remove(HttpHeaderNames.CONTENT_LENGTH);
        } else {
            List<String> encodings = m.headers().getAll(HttpHeaderNames.TRANSFER_ENCODING);
            if (encodings.isEmpty()) {
                return;
            }
            List<CharSequence> values = new ArrayList<CharSequence>(encodings);
            Iterator<CharSequence> valuesIt = values.iterator();
            while (valuesIt.hasNext()) {
                CharSequence value = valuesIt.next();
                if (HttpHeaderValues.CHUNKED.contentEqualsIgnoreCase(value)) {
                    valuesIt.remove();
                }
            }
            if (values.isEmpty()) {
                m.headers().remove(HttpHeaderNames.TRANSFER_ENCODING);
            } else {
                m.headers().set(HttpHeaderNames.TRANSFER_ENCODING, values);
            }
        }
    }\<close>}
\<close>

definition es_http_util_set_transfer_encoding_not_chunked :: \<open>netty_http_request \<Rightarrow> netty_http_request\<close> where
  \<open>es_http_util_set_transfer_encoding_not_chunked request =
    (let headers = netty_req_headers request;
         encodings = netty_headers_get_all headers netty_header_name_transfer_encoding;
         remaining = filter (\<lambda>value. \<not> netty_content_equals_ignore_case netty_header_value_chunked value) encodings
     in if encodings = [] then request
        else
          request\<lparr> netty_req_headers :=
            es_headers_remove headers netty_header_name_transfer_encoding
            @ map (\<lambda>value. (netty_header_name_transfer_encoding, value)) remaining \<rparr>)\<close>

text \<open>
  @{verbatim \<open>channelRead\<close>}. The @{verbatim \<open>switch\<close>} tests @{verbatim \<open>HttpRequest\<close>} first, so the decoder's @{verbatim \<open>FullHttpRequest\<close>} is a request.
  A message that is not a decoder object (the AF-14 rejection) takes the @{verbatim \<open>default\<close>} branch.

  [N4/Netty4EmptyChunkHandler.java:23-49]
  @{verbatim \<open>    @Override
    public void channelRead(ChannelHandlerContext ctx, Object msg) throws Exception {
        switch (msg) {
            case HttpRequest request -> {
                if (request.decoderResult().isSuccess() && HttpUtil.isTransferEncodingChunked(request)) {
                    currentRequest = request;
                    ctx.read();
                } else {
                    currentRequest = null;
                    ctx.fireChannelRead(request);
                }
            }
            case HttpContent content -> {
                if (currentRequest != null) {
                    if (content instanceof LastHttpContent && content.content().readableBytes() == 0) {
                        HttpUtil.setTransferEncodingChunked(currentRequest, false);
                    }
                    ctx.fireChannelRead(currentRequest);
                    ctx.fireChannelRead(content);
                    currentRequest = null;
                } else {
                    ctx.fireChannelRead(content);
                }
            }
            default -> ctx.fireChannelRead(msg);
        }
    }\<close>}
\<close>

definition es_empty_chunk_channel_read ::
  \<open>es_empty_chunk_state \<Rightarrow> es_inbound_message \<Rightarrow> es_empty_chunk_state \<times> es_effect list\<close> where
  \<open>es_empty_chunk_channel_read state msg =
    (case msg of
       Es_rejection_response _ \<Rightarrow> (state, [Es_fire_channel_read msg])
     | Es_decoded_object obj \<Rightarrow>
         (case obj of
            Netty_http_request_object request \<Rightarrow>
              (if netty_req_result request = Netty_decoder_success \<and> netty_is_transfer_encoding_chunked (netty_req_headers request)
               then (\<lparr> es_ec_current_request = Some request \<rparr>, [])
               else (\<lparr> es_ec_current_request = None \<rparr>, [Es_fire_channel_read msg]))
          | _ \<Rightarrow>
              (case es_ec_current_request state of
                 Some request \<Rightarrow>
                   (let released_request =
                          (if es_content_is_last obj \<and> es_content_readable_bytes obj = 0
                           then es_http_util_set_transfer_encoding_not_chunked request else request)
                    in (\<lparr> es_ec_current_request = None \<rparr>,
                        [Es_fire_channel_read (Es_decoded_object (Netty_http_request_object released_request)),
                         Es_fire_channel_read msg]))
               | None \<Rightarrow> (state, [Es_fire_channel_read msg]))))\<close>

section \<open>Netty4HttpPipeliningHandler\<close>

subsection \<open>State\<close>

text \<open>
  The request side numbers the requests in the order they are read, and keeps the body stream of the current request; the response side releases responses in
  that order, holding the early ones. @{verbatim \<open>currentChunkedWrite\<close>} and @{verbatim \<open>queuedWrites\<close>} (chunked responses and an unwritable channel) are not modelled.

  [N4/Netty4HttpPipeliningHandler.java:63-87]
  @{verbatim \<open>    private final int maxEventsHeld;
    private final ThreadWatchdog.ActivityTracker activityTracker;
    private final PriorityQueue<Tuple<? extends Netty4HttpResponse, ChannelPromise>> outboundHoldingQueue;

    private record ChunkedWrite(PromiseCombiner combiner, ChannelPromise onDone, ChunkedRestResponseBodyPart responseBodyPart) {}

    /**
     * The current {@link ChunkedWrite} if a chunked write is executed at the moment.
     */
    @Nullable
    private ChunkedWrite currentChunkedWrite;

    /**
     * HTTP request content stream for current request, it's null if there is no current request or request is fully-aggregated
     */
    @Nullable
    private Netty4HttpRequestBodyStream currentRequestStream;

    /*
     * The current read and write sequence numbers. Read sequence numbers are attached to requests in the order they are read from the
     * channel, and then transferred to responses. A response is not written to the channel context until its sequence number matches the
     * current write sequence, implying that all preceding messages have been written.
     */
    private int readSequence;
    private int writeSequence;\<close>}

  The model's @{text es_pp_current_request_stream} is the sequence number and request of the stream's request (the Java stream object knows its request), which
  AF-02 needs. @{text es_pp_close_decided} is new in AF-14: a rejection (413 or 417) was given a slot, the connection closes after it, so no later
  request is accepted.
\<close>

record es_pipelining_state =
  es_pp_read_sequence :: nat
  es_pp_write_sequence :: nat
  es_pp_holding_queue :: \<open>es_netty4_http_response list\<close>
  es_pp_current_request_stream :: \<open>(nat \<times> netty_http_request) option\<close>
  es_pp_close_decided :: bool

definition es_pipelining_initial_state :: es_pipelining_state where
  \<open>es_pipelining_initial_state =
    \<lparr> es_pp_read_sequence = 0, es_pp_write_sequence = 0, es_pp_holding_queue = [], es_pp_current_request_stream = None,
      es_pp_close_decided = False \<rparr>\<close>

subsection \<open>Inbound: channelRead\<close>

text \<open>
  The @{verbatim \<open>finally\<close>} block of @{verbatim \<open>channelRead\<close>}: a @{verbatim \<open>LastHttpContent\<close>} ends the current request stream.

  @{verbatim \<open>            if (msg instanceof LastHttpContent) {
                currentRequestStream = null;
            }\<close>}
\<close>

definition es_pipelining_finish_read :: \<open>es_pipelining_state \<Rightarrow> netty_http_object \<Rightarrow> es_pipelining_state\<close> where
  \<open>es_pipelining_finish_read state obj =
    (if es_content_is_last obj then state\<lparr> es_pp_current_request_stream := None \<rparr> else state)\<close>

text \<open>
  \<^bold>\<open>AF-02.\<close> A failed @{verbatim \<open>HttpContent\<close>} (invalid chunk size, chunk terminator or trailer) is treated as a failed request. If the response of the request has already
  been written only the close remains. Otherwise the response of the request is the 400: a response of the REST layer that is already held back is discarded, and the
  transport is asked to answer the request as a bad request (@{text es_reject_inflight_request}), which also closes the connection (AF-01).
\<close>

definition es_pipelining_reject_failed_content_assumed_fix_af_02 ::
  \<open>es_pipelining_state \<Rightarrow> nat \<Rightarrow> netty_http_request \<Rightarrow> netty_exception \<Rightarrow> es_pipelining_state \<times> es_effect list\<close> where
  \<open>es_pipelining_reject_failed_content_assumed_fix_af_02 state sequence request cause =
    (if sequence < es_pp_write_sequence state then (state, [Es_output Es_channel_closed])
     else
       (state\<lparr> es_pp_holding_queue := filter (\<lambda>held. es_n4_sequence held \<noteq> sequence) (es_pp_holding_queue state) \<rparr>,
        [Es_reject_inflight_request sequence request cause]))\<close>

text \<open>
  @{verbatim \<open>channelRead\<close>}. Without the fix a failed @{verbatim \<open>HttpContent\<close>} goes to the body stream like any other, its @{verbatim \<open>decoderResult\<close>} is never examined (AF-02).
  A failed request gets a @{verbatim \<open>Netty4HttpRequest\<close>} carrying the exception and no body stream. The @{verbatim \<open>Es_rejection_response\<close>} branch is AF-14: the
  response takes the next sequence number (the request it answers was never forwarded) and closes the connection after it is written.

  [N4/Netty4HttpPipeliningHandler.java:120-160]
  @{verbatim \<open>    @Override
    public void channelRead(final ChannelHandlerContext ctx, final Object msg) {
        activityTracker.startActivity();
        boolean shouldRead = true;
        try {
            if (msg instanceof HttpRequest request) {
                final Netty4HttpRequest netty4HttpRequest;
                if (request.decoderResult().isFailure()) {
                    final Throwable cause = request.decoderResult().cause();
                    final Exception nonError;
                    if (cause instanceof Error) {
                        ExceptionsHelper.maybeDieOnAnotherThread(cause);
                        nonError = new Exception(cause);
                    } else {
                        nonError = (Exception) cause;
                    }
                    netty4HttpRequest = new Netty4HttpRequest(readSequence++, request, nonError, scheme);
                } else {
                    assert currentRequestStream == null : "current stream must be null for new request";
                    var contentStream = new Netty4HttpRequestBodyStream(ctx, serverTransport.getThreadPool().getThreadContext());
                    currentRequestStream = contentStream;
                    netty4HttpRequest = new Netty4HttpRequest(readSequence++, request, contentStream, scheme);
                    shouldRead = false;
                }
                handlePipelinedRequest(ctx, netty4HttpRequest);
            } else {
                assert msg instanceof HttpContent : "expect HttpContent got " + msg;
                assert currentRequestStream != null : "current stream must exists before handling http content";
                shouldRead = false;
                currentRequestStream.handleNettyContent((HttpContent) msg);
            }
        } finally {
            if (msg instanceof LastHttpContent) {
                currentRequestStream = null;
            }
            if (shouldRead) {
                ctx.channel().eventLoop().execute(ctx::read);
            }
            activityTracker.stopActivity();
        }
    }\<close>}
\<close>

definition es_pipelining_read_rejection ::
  \<open>es_pipelining_state \<Rightarrow> es_response \<Rightarrow> es_pipelining_state \<times> es_effect list\<close> where
  \<open>es_pipelining_read_rejection state response =
    (let sequence = es_pp_read_sequence state
     in (state\<lparr> es_pp_read_sequence := Suc sequence, es_pp_close_decided := True \<rparr>,
         [Es_send_response \<lparr> es_n4_sequence = sequence, es_n4_response = response, es_n4_close_after_write = True \<rparr>]))\<close>

definition es_pipelining_read_request ::
  \<open>es_pipelining_state \<Rightarrow> netty_http_request \<Rightarrow> es_pipelining_state \<times> es_effect list\<close> where
  \<open>es_pipelining_read_request state request =
    (let sequence = es_pp_read_sequence state;
         numbered = state\<lparr> es_pp_read_sequence := Suc sequence \<rparr>
     in case netty_req_result request of
          Netty_decoder_failure cause \<Rightarrow>
            (es_pipelining_finish_read numbered (Netty_http_request_object request), [Es_incoming_request sequence request (Some cause)])
        | Netty_decoder_success \<Rightarrow>
            (es_pipelining_finish_read (numbered\<lparr> es_pp_current_request_stream := Some (sequence, request) \<rparr>)
               (Netty_http_request_object request),
             [Es_incoming_request sequence request None]))\<close>

definition es_pipelining_read_content ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipelining_state \<Rightarrow> netty_http_object \<Rightarrow> es_pipelining_state \<times> es_effect list\<close> where
  \<open>es_pipelining_read_content variant state content =
    (case es_pp_current_request_stream state of
       None \<Rightarrow> (state, [])
     | Some (sequence, request) \<Rightarrow>
         (case es_decoder_failure_cause (es_content_decoder_result content) of
            Some cause \<Rightarrow>
              (if es_fix_failed_chunk_rejected variant
               then
                 (let (rejected, effects) = es_pipelining_reject_failed_content_assumed_fix_af_02 state sequence request cause
                  in (es_pipelining_finish_read rejected content, effects))
               else (es_pipelining_finish_read state content, [Es_output (Es_request_content_to_rest sequence content)]))
          | None \<Rightarrow> (es_pipelining_finish_read state content, [Es_output (Es_request_content_to_rest sequence content)])))\<close>

definition es_pipelining_channel_read ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipelining_state \<Rightarrow> es_inbound_message \<Rightarrow> es_pipelining_state \<times> es_effect list\<close> where
  \<open>es_pipelining_channel_read variant state msg =
    (if es_pp_close_decided state then (state, [])
     else
       case msg of
         Es_rejection_response response \<Rightarrow> es_pipelining_read_rejection state response
       | Es_decoded_object (Netty_http_request_object request) \<Rightarrow> es_pipelining_read_request state request
       | Es_decoded_object content \<Rightarrow> es_pipelining_read_content variant state content)\<close>

text \<open>
  @{verbatim \<open>handlePipelinedRequest\<close>} hands the request to the transport (@{text es_incoming_request}); the interpretation of the effect @{text Es_incoming_request} in
  @{text es_pipeline_step} does that.

  [N4/Netty4HttpPipeliningHandler.java:162-176]
  @{verbatim \<open>    // protected so tests can override it
    protected void handlePipelinedRequest(ChannelHandlerContext ctx, Netty4HttpRequest pipelinedRequest) {
        final Netty4HttpChannel channel = ctx.channel().attr(Netty4HttpServerTransport.HTTP_CHANNEL_KEY).get();
        boolean success = false;
        assert Transports.assertDefaultThreadContext(serverTransport.getThreadPool().getThreadContext());
        assert ctx.channel().eventLoop().inEventLoop();
        try {
            serverTransport.incomingRequest(pipelinedRequest, channel);
            success = true;
        } finally {
            if (success == false) {
                pipelinedRequest.release();
            }
        }
    }\<close>}
\<close>

subsection \<open>Outbound: write and close-after-write\<close>

text \<open>
  The holding queue is a @{verbatim \<open>PriorityQueue\<close>} ordered by sequence number; @{text es_pp_holding_head} is its @{verbatim \<open>peek()\<close>}. The sequence numbers in it are distinct
  (an assertion in @{verbatim \<open>enqueuePipelinedResponse\<close>}).
\<close>

definition es_pp_holding_head :: \<open>es_netty4_http_response list \<Rightarrow> es_netty4_http_response option\<close> where
  \<open>es_pp_holding_head held =
    (case sort_key es_n4_sequence held of [] \<Rightarrow> None | first # _ \<Rightarrow> Some first)\<close>

text \<open>
  @{verbatim \<open>doWrite\<close>} and @{verbatim \<open>doWriteFullResponse\<close>} (chunked responses are not modelled; the split of large responses does not change what the client
  sees). The response is written to the channel and the write sequence advances. The write is reported to the caller, which runs the close listeners after the flush.

  [N4/Netty4HttpPipeliningHandler.java:246-253]
  @{verbatim \<open>    private void doWriteFullResponse(ChannelHandlerContext ctx, Netty4FullHttpResponse readyResponse, ChannelPromise promise) {
        if (DO_NOT_SPLIT_HTTP_RESPONSES || readyResponse.content().readableBytes() <= SPLIT_THRESHOLD) {
            enqueueWrite(ctx, readyResponse, promise);
        } else {
            splitAndWrite(ctx, readyResponse, promise);
        }
        writeSequence++;
    }\<close>}
\<close>

definition es_pipelining_do_write_full_response :: \<open>es_pipelining_state \<Rightarrow> es_pipelining_state\<close> where
  \<open>es_pipelining_do_write_full_response state = state\<lparr> es_pp_write_sequence := Suc (es_pp_write_sequence state) \<rparr>\<close>

text \<open>
  @{verbatim \<open>doWriteQueued\<close>}: write the held responses that have become writable, in sequence order. The loop terminates because each iteration removes one held
  response; the fuel is the number of held responses. The result is the list of responses written, in order.

  [N4/Netty4HttpPipeliningHandler.java:208-214]
  @{verbatim \<open>    private void doWriteQueued(ChannelHandlerContext ctx) {
        while (outboundHoldingQueue.isEmpty() == false && outboundHoldingQueue.peek().v1().getSequence() == writeSequence) {
            final Tuple<? extends Netty4HttpResponse, ChannelPromise> top = outboundHoldingQueue.poll();
            assert top != null : "we know the outbound holding queue to not be empty at this point";
            doWrite(ctx, top.v1(), top.v2());
        }
    }\<close>}
\<close>

primrec es_pipelining_do_write_queued ::
  \<open>nat \<Rightarrow> es_pipelining_state \<Rightarrow> es_pipelining_state \<times> es_netty4_http_response list\<close> where
  \<open>es_pipelining_do_write_queued 0 state = (state, [])\<close>
| \<open>es_pipelining_do_write_queued (Suc fuel) state =
    (case es_pp_holding_head (es_pp_holding_queue state) of
       Some head_response \<Rightarrow>
         (if es_n4_sequence head_response = es_pp_write_sequence state
          then
            (let polled =
                   state\<lparr> es_pp_holding_queue := filter (\<lambda>held. es_n4_sequence held \<noteq> es_n4_sequence head_response) (es_pp_holding_queue state) \<rparr>;
                 (state_after_queued, written) = es_pipelining_do_write_queued fuel (es_pipelining_do_write_full_response polled)
             in (state_after_queued, head_response # written))
          else (state, []))
     | None \<Rightarrow> (state, []))\<close>

text \<open>
  @{verbatim \<open>enqueuePipelinedResponse\<close>}: a response that is not yet writable is held; at @{verbatim \<open>maxEventsHeld\<close>} held responses the channel is closed instead
  (the promise fails, which does not change the close).

  [N4/Netty4HttpPipeliningHandler.java:193-206]
  @{verbatim \<open>    private void enqueuePipelinedResponse(ChannelHandlerContext ctx, Netty4HttpResponse restResponse, ChannelPromise promise) {
        assert restResponse instanceof Netty4ChunkedHttpContinuation == false
            : "received out-of-order continuation at [" + restResponse.getSequence() + "], expecting [" + writeSequence + "]";
        assert restResponse.getSequence() > writeSequence
            : "response sequence [" + restResponse.getSequence() + "] we below write sequence [" + writeSequence + "]";
        if (outboundHoldingQueue.size() >= maxEventsHeld) {
            ctx.channel().close();
            promise.tryFailure(new ClosedChannelException());
        } else {
            assert outboundHoldingQueue.stream().noneMatch(t -> t.v1().getSequence() == restResponse.getSequence())
                : "duplicate outbound entries for seqno " + restResponse.getSequence();
            outboundHoldingQueue.add(new Tuple<>(restResponse, promise));
        }
    }\<close>}
\<close>

definition es_pipelining_enqueue_response ::
  \<open>es_pipeline_settings \<Rightarrow> es_pipelining_state \<Rightarrow> es_netty4_http_response \<Rightarrow> es_pipelining_state \<times> es_output list\<close> where
  \<open>es_pipelining_enqueue_response settings state response =
    (if length (es_pp_holding_queue state) \<ge> es_pipelining_max_events_held settings then (state, [Es_channel_closed])
     else (state\<lparr> es_pp_holding_queue := es_pp_holding_queue state @ [response] \<rparr>, []))\<close>

text \<open>
  @{verbatim \<open>write\<close>}: the responses are written to the channel in order; the promise of a written response completes when it is flushed, and its listener then closes the
  channel if it was registered with a close (@{text es_n4_close_after_write}: the @{verbatim \<open>ChannelFutureListener.CLOSE\<close>} of AF-14's rejections and
  @{verbatim \<open>H/DefaultRestChannel.java:101-102\<close>}). The flush of @{verbatim \<open>writeAndFlush\<close>} comes after the whole @{verbatim \<open>write\<close>} call, so responses that the call releases from
  the holding queue are written before the close.
  A response for a sequence number that has already been written is dropped (the Java asserts that this does not happen).

  [N4/Netty4HttpPipeliningHandler.java:178-191]
  @{verbatim \<open>    @Override
    public void write(final ChannelHandlerContext ctx, final Object msg, final ChannelPromise promise) {
        assert msg instanceof Netty4HttpResponse : "Invalid message type: " + msg.getClass();
        final Netty4HttpResponse restResponse = (Netty4HttpResponse) msg;
        if (restResponse.getSequence() != writeSequence) {
            // response is not at the current sequence number so we add it to the outbound queue
            enqueuePipelinedResponse(ctx, restResponse, promise);
        } else {
            // response is at the current sequence number and does not need to wait for any other response to be written
            doWrite(ctx, restResponse, promise);
            // see if we have any queued up responses that became writeable due to the above write
            doWriteQueued(ctx);
        }
    }\<close>}
\<close>

definition es_pipelining_write ::
  \<open>es_pipeline_settings \<Rightarrow> es_pipelining_state \<Rightarrow> es_netty4_http_response \<Rightarrow> es_pipelining_state \<times> es_output list\<close> where
  \<open>es_pipelining_write settings state restResponse =
    (if es_n4_sequence restResponse < es_pp_write_sequence state then (state, [])
     else if es_n4_sequence restResponse \<noteq> es_pp_write_sequence state then es_pipelining_enqueue_response settings state restResponse
     else
       (let (state_after_queued, written) =
              es_pipelining_do_write_queued (length (es_pp_holding_queue state)) (es_pipelining_do_write_full_response state);
            written_responses = restResponse # written
        in (state_after_queued,
            map (\<lambda>response. Es_response_written (es_n4_response response)) written_responses
            @ (if list_ex es_n4_close_after_write written_responses then [Es_channel_closed] else []))))\<close>

section \<open>Request handling in the transport: AbstractHttpServerTransport, DefaultRestChannel\<close>

subsection \<open>Version and the close decision\<close>

datatype es_http_version = Es_http_1_0 | Es_http_1_1

text \<open>
  @{verbatim \<open>Netty4HttpRequest.protocolVersion\<close>}: the exception for any version other than HTTP/1.0 and HTTP/1.1 is @{term None}.

  [N4/Netty4HttpRequest.java:140-149]
  @{verbatim \<open>    @Override
    public HttpVersion protocolVersion() {
        if (nettyRequest.protocolVersion().equals(io.netty.handler.codec.http.HttpVersion.HTTP_1_0)) {
            return HttpVersion.HTTP_1_0;
        } else if (nettyRequest.protocolVersion().equals(io.netty.handler.codec.http.HttpVersion.HTTP_1_1)) {
            return HttpVersion.HTTP_1_1;
        } else {
            throw new IllegalArgumentException("Unexpected http protocol version: " + nettyRequest.protocolVersion());
        }
    }\<close>}
\<close>

definition es_netty4_http_request_protocol_version :: \<open>netty_http_request \<Rightarrow> es_http_version option\<close> where
  \<open>es_netty4_http_request_protocol_version request =
    (if es_netty_http_version_equals (netty_rl_version (netty_req_line request)) netty_http_1_0 then Some Es_http_1_0
     else if es_netty_http_version_equals (netty_rl_version (netty_req_line request)) netty_http_1_1 then Some Es_http_1_1
     else None)\<close>

text \<open>
  @{verbatim \<open>HttpUtils.shouldCloseConnection\<close>}. @{verbatim \<open>httpRequest.header(CONNECTION)\<close>} is the first value of the first @{verbatim \<open>Connection\<close>} field line
  (@{verbatim \<open>H/HttpPreRequest.java:60-66\<close>} over @{verbatim \<open>Netty4HttpRequest.getHttpHeadersAsMap\<close>}), and the comparison is on the whole value (AF-12). The @{verbatim \<open>catch\<close>} is the
  @{term None} case of the version.

  [H/HttpUtils.java:29-39]
  @{verbatim \<open>    // Determine if the request connection should be closed on completion.
    public static boolean shouldCloseConnection(HttpRequest httpRequest) {
        try {
            final boolean http10 = httpRequest.protocolVersion() == HttpRequest.HttpVersion.HTTP_1_0;
            return CLOSE.equalsIgnoreCase(httpRequest.header(CONNECTION))
                || (http10 && KEEP_ALIVE.equalsIgnoreCase(httpRequest.header(CONNECTION)) == false);
        } catch (Exception e) {
            // In case we fail to parse the http protocol version out of the request we always close the connection
            return true;
        }
    }\<close>}
\<close>

definition es_http_utils_should_close_connection_as_shipped :: \<open>netty_http_request \<Rightarrow> bool\<close> where
  \<open>es_http_utils_should_close_connection_as_shipped request =
    (case es_netty4_http_request_protocol_version request of
       None \<Rightarrow> True
     | Some version \<Rightarrow>
         (let http10 = (version = Es_http_1_0);
              connection = es_headers_get_first (netty_req_headers request) es_header_name_connection;
              equals_ignore_case = (\<lambda>expected. case connection of Some value \<Rightarrow> netty_content_equals_ignore_case expected value | None \<Rightarrow> False)
          in equals_ignore_case ''close'' \<or> (http10 \<and> \<not> equals_ignore_case ''keep-alive'')))\<close>

text \<open>
  \<^bold>\<open>AF-12.\<close> @{verbatim \<open>Connection\<close>} is a list of options over all field lines (RFC 9110 section 7.6.1), compared case-insensitively.
\<close>

definition es_http_utils_should_close_connection_assumed_fix_af_12 :: \<open>netty_http_request \<Rightarrow> bool\<close> where
  \<open>es_http_utils_should_close_connection_assumed_fix_af_12 request =
    (case es_netty4_http_request_protocol_version request of
       None \<Rightarrow> True
     | Some version \<Rightarrow>
         (let has_option = (\<lambda>option. netty_headers_contains_value (netty_req_headers request) es_header_name_connection option True)
          in has_option ''close'' \<or> (version = Es_http_1_0 \<and> \<not> has_option ''keep-alive'')))\<close>

definition es_http_utils_should_close_connection :: \<open>es_pipeline_variant \<Rightarrow> netty_http_request \<Rightarrow> bool\<close> where
  \<open>es_http_utils_should_close_connection variant request =
    (if es_fix_connection_option_list variant
     then es_http_utils_should_close_connection_assumed_fix_af_12 request
     else es_http_utils_should_close_connection_as_shipped request)\<close>

subsection \<open>DefaultRestChannel\<close>

text \<open>
  The @{verbatim \<open>DefaultRestChannel\<close>} created for a request: the request, its sequence number (@{verbatim \<open>Netty4HttpRequest\<close>} carries it) and, new in the model, whether the
  request is being answered as a bad request. The Java channel does not know that, and so does not close for a decoder failure (AF-01); with the fix
  @{text es_rc_bad_request} makes it close (this covers the REST-level failures of AF-10 too).
\<close>

record es_rest_channel =
  es_rc_http_request :: netty_http_request
  es_rc_sequence :: nat
  es_rc_bad_request :: bool

text \<open>
  \<^bold>\<open>AF-01, AF-10.\<close> The decision whether the response is followed by a close: @{text es_http_utils_should_close_connection} as shipped; with the fix also whenever the
  request is a bad request.
\<close>

definition es_default_rest_channel_closes_after_response :: \<open>es_pipeline_variant \<Rightarrow> es_rest_channel \<Rightarrow> bool\<close> where
  \<open>es_default_rest_channel_closes_after_response variant channel =
    (es_http_utils_should_close_connection variant (es_rc_http_request channel)
     \<or> (es_fix_failed_request_closes variant \<and> es_rc_bad_request channel))\<close>

text \<open>
  \<^bold>\<open>AF-11.\<close> Whether the response carries @{verbatim \<open>Connection: close\<close>}: never as shipped (the channel adds none); with the fix, whenever the connection is closed after it.
\<close>

definition es_default_rest_channel_connection_close_header :: \<open>es_pipeline_variant \<Rightarrow> bool \<Rightarrow> bool\<close> where
  \<open>es_default_rest_channel_connection_close_header variant closes_after_response =
    (es_fix_close_header variant \<and> closes_after_response)\<close>

text \<open>
  @{verbatim \<open>sendResponse\<close>}. The model keeps the parts that decide the status line, @{verbatim \<open>Connection\<close>} and the close; the other headers, @{verbatim \<open>HEAD\<close>} handling, the
  chunked path, tracing and the release of buffers are omitted. The status line has the request's own version (@{verbatim \<open>createResponse\<close>}); the close is registered
  as a @{verbatim \<open>Releasable\<close>} of the write's listener. @{verbatim \<open>httpChannel.sendResponse\<close>} (through @{verbatim \<open>RequestTrackingHttpChannel\<close>}, which only adds
  @{verbatim \<open>Connection: close\<close>} when shutting down, out of scope) writes to the pipeline (@{text Es_send_response}).

  [H/DefaultRestChannel.java:95-103]
  @{verbatim \<open>    @Override
    public void sendResponse(RestResponse restResponse) {
        // We're sending a response so we know we won't be needing the request content again and release it
        httpRequest.release();

        final ArrayList<Releasable> toClose = new ArrayList<>(4);
        if (HttpUtils.shouldCloseConnection(httpRequest)) {
            toClose.add(() -> CloseableChannel.closeChannel(httpChannel));
        }\<close>}

  [H/DefaultRestChannel.java:154]
  @{verbatim \<open>                httpResponse = httpRequest.createResponse(restResponse.status(), finalContent);\<close>}

  [H/DefaultRestChannel.java:190-202]
  @{verbatim \<open>            ActionListener<Void> listener = ActionListener.releasing(Releasables.wrap(toClose));
            if (httpLogger != null) {
                final var finalContentLength = contentLength;
                final var finalOpaque = opaque;
                listener = ActionListener.runAfter(
                    listener,
                    () -> httpLogger.logResponse(restResponse, httpChannel, finalContentLength, finalOpaque, request.getRequestId(), true)
                );
            }

            try (ThreadContext.StoredContext ignored = threadContext.stashContext()) {
                httpChannel.sendResponse(httpResponse, listener);
            }\<close>}

  [N4/Netty4HttpRequest.java:169-172]
  @{verbatim \<open>    @Override
    public Netty4FullHttpResponse createResponse(RestStatus status, BytesReference contentRef) {
        return new Netty4FullHttpResponse(sequence, nettyRequest.protocolVersion(), status, contentRef);
    }\<close>}
\<close>

definition es_default_rest_channel_send_response ::
  \<open>es_pipeline_variant \<Rightarrow> es_rest_channel \<Rightarrow> es_rest_response \<Rightarrow> es_effect list\<close> where
  \<open>es_default_rest_channel_send_response variant channel restResponse =
    (let closes_after_response = es_default_rest_channel_closes_after_response variant channel
     in [Es_send_response
           \<lparr> es_n4_sequence = es_rc_sequence channel,
             es_n4_response =
               \<lparr> es_resp_status = es_rest_status restResponse,
                 es_resp_version = netty_rl_version (netty_req_line (es_rc_http_request channel)),
                 es_resp_connection_close_header = es_default_rest_channel_connection_close_header variant closes_after_response,
                 es_resp_body = es_rest_body restResponse \<rparr>,
             es_n4_close_after_write = closes_after_response \<rparr>])\<close>

subsection \<open>RestController.dispatchBadRequest and the REST layer\<close>

text \<open>
  @{verbatim \<open>RestController.dispatchBadRequest\<close>}: any cause is answered with 400 and the JSON error body. The @{verbatim \<open>HttpHeadersValidationException\<close>} branch (security
  validator, out of scope) and the 500 fallback for an @{verbatim \<open>IOException\<close>} while rendering the error are omitted.

  [R/RestController.java:442-470]
  @{verbatim \<open>    @Override
    public void dispatchBadRequest(final RestChannel channel, final ThreadContext threadContext, final Throwable cause) {
        threadContext.addResponseHeader(ELASTIC_PRODUCT_HTTP_HEADER, ELASTIC_PRODUCT_HTTP_HEADER_VALUE);
        try {
            final Exception e;
            if (cause == null) {
                e = new ElasticsearchException("unknown cause");
            } else if (cause instanceof Exception) {
                e = (Exception) cause;
            } else {
                e = new ElasticsearchException(cause);
            }
            // unless it's a http headers validation error, we consider any exceptions encountered so far during request processing
            // to be a problem of invalid/malformed request (hence the RestStatus#BAD_REQEST (400) HTTP response code)
            if (e instanceof HttpHeadersValidationException) {
                sendFailure(channel, (Exception) e.getCause());
            } else {
                channel.sendResponse(new RestResponse(channel, BAD_REQUEST, e));
                recordRequestMetric(BAD_REQUEST, requestsCounter);
            }
        } catch (final IOException e) {
            if (cause != null) {
                e.addSuppressed(cause);
            }
            logger.warn("failed to send bad request response", e);
            channel.sendResponse(new RestResponse(INTERNAL_SERVER_ERROR, RestResponse.TEXT_CONTENT_TYPE, BytesArray.EMPTY));
            recordRequestMetric(INTERNAL_SERVER_ERROR, requestsCounter);
        }
    }\<close>}
\<close>

definition es_rest_controller_dispatch_bad_request :: \<open>es_pipeline_variant \<Rightarrow> es_rest_channel \<Rightarrow> es_effect list\<close> where
  \<open>es_rest_controller_dispatch_bad_request variant channel =
    es_default_rest_channel_send_response variant channel \<lparr> es_rest_status = 400, es_rest_body = Es_body_error_json \<rparr>\<close>

text \<open>
  The REST layer's contract on the content of a response (@{verbatim \<open>conformance/CONTRACTS.md\<close>}, contract K-STATUS): the status is a status code that
  @{verbatim \<open>RestStatus\<close>} can produce, 100 to 599. The transport layer builds the rest of the response itself (the REST layer adds no @{verbatim \<open>Connection\<close>} header, and the
  connection is only closed through @{text es_http_utils_should_close_connection}, contract K-NO-CONNECTION). Deferred: how a 1xx status from the REST layer is handled
  (@{verbatim \<open>DefaultRestChannel\<close>} would send it as a final response); the model treats it like any other.
\<close>

definition es_rest_response_contract :: \<open>es_rest_response \<Rightarrow> bool\<close> where
  \<open>es_rest_response_contract response = (100 \<le> es_rest_status response \<and> es_rest_status response < 600)\<close>

subsection \<open>AbstractHttpServerTransport\<close>

text \<open>
  The transport remembers the channels of the requests that it handed to the REST layer, which answers them later (@{text Es_rest_response_ready}).
\<close>

record es_transport_state =
  es_ts_pending_channels :: \<open>(nat \<times> es_rest_channel) list\<close>

definition es_transport_initial_state :: es_transport_state where
  \<open>es_transport_initial_state = \<lparr> es_ts_pending_channels = [] \<rparr>\<close>

text \<open>
  @{verbatim \<open>dispatchRequest\<close>}: a bad request cause goes to @{verbatim \<open>dispatchBadRequest\<close>}, a good request to the REST layer. The thread-context population and its
  failure branch are omitted.

  [H/AbstractHttpServerTransport.java:521-542]
  @{verbatim \<open>    // Visible for testing
    void dispatchRequest(final RestRequest restRequest, final RestChannel channel, final Throwable badRequestCause) {
        final ThreadContext threadContext = threadPool.getThreadContext();
        try (ThreadContext.StoredContext ignore = threadContext.stashContext()) {
            if (badRequestCause != null) {
                dispatcher.dispatchBadRequest(channel, threadContext, badRequestCause);
            } else {
                try {
                    populatePerRequestThreadContext(restRequest, threadContext);
                } catch (Exception e) {
                    try {
                        dispatcher.dispatchBadRequest(channel, threadContext, e);
                    } catch (Exception inner) {
                        inner.addSuppressed(e);
                        logger.error(() -> "failed to send failure response for uri [" + restRequest.uri() + "]", inner);
                    }
                    return;
                }
                dispatcher.dispatchRequest(restRequest, channel, threadContext);
            }
        }
    }\<close>}
\<close>

definition es_dispatch_request ::
  \<open>es_pipeline_variant \<Rightarrow> es_transport_state \<Rightarrow> es_rest_channel \<Rightarrow> bool \<Rightarrow> es_transport_state \<times> es_effect list\<close> where
  \<open>es_dispatch_request variant transport channel has_bad_request_cause =
    (if has_bad_request_cause then (transport, es_rest_controller_dispatch_bad_request variant channel)
     else
       (transport\<lparr> es_ts_pending_channels := es_ts_pending_channels transport @ [(es_rc_sequence channel, channel)] \<rparr>,
        [Es_output (Es_request_dispatched_to_rest (es_rc_sequence channel) (es_rc_http_request channel))]))\<close>

text \<open>
  @{verbatim \<open>handleIncomingRequest\<close>}. The CORS early response is skipped (@{verbatim \<open>http.cors.enabled\<close>} is false). A bad request cause is the inbound exception, or one
  of the failures of building the @{verbatim \<open>RestRequest\<close>} and the @{verbatim \<open>DefaultRestChannel\<close>}: the environment predicate @{text es_rest_request_parse_fails}.

  [H/AbstractHttpServerTransport.java:546-623]
  @{verbatim \<open>    private void handleIncomingRequest(final HttpRequest httpRequest, final HttpChannel httpChannel, final Exception exception) {
        if (exception == null) {
            HttpResponse earlyResponse = corsHandler.handleInbound(httpRequest);
            if (earlyResponse != null) {
                httpChannel.sendResponse(earlyResponse, earlyResponseListener(httpRequest, httpChannel));
                httpRequest.release();
                return;
            }
        }

        Exception badRequestCause = exception;

        /*
         * We want to create a REST request from the incoming request from Netty. However, creating this request could fail if there
         * are incorrectly encoded parameters, or the Content-Type header is invalid. If one of these specific failures occurs, we
         * attempt to create a REST request again without the input that caused the exception (e.g., we remove the Content-Type header,
         * or skip decoding the parameters). Once we have a request in hand, we then dispatch the request as a bad request with the
         * underlying exception that caused us to treat the request as bad.
         */
        final RestRequest restRequest;
        {
            RestRequest innerRestRequest;
            try {
                innerRestRequest = RestRequest.request(parserConfig, httpRequest, httpChannel);
            } catch (final RestRequest.MediaTypeHeaderException e) {
                badRequestCause = ExceptionsHelper.useOrSuppress(badRequestCause, e);
                innerRestRequest = requestWithoutFailedHeader(httpRequest, httpChannel, badRequestCause, e.getFailedHeaderNames());
            } catch (final RestRequest.BadParameterException e) {
                badRequestCause = ExceptionsHelper.useOrSuppress(badRequestCause, e);
                innerRestRequest = RestRequest.requestWithoutParameters(parserConfig, httpRequest, httpChannel);
            }
            restRequest = innerRestRequest;
        }

        final HttpTracer maybeHttpLogger = httpLogger.maybeLogRequest(restRequest, exception);

        /*
         * We now want to create a channel used to send the response on. However, creating this channel can fail if there are invalid
         * parameter values for any of the filter_path, human, or pretty parameters. We detect these specific failures via an
         * IllegalArgumentException from the channel constructor and then attempt to create a new channel that bypasses parsing of these
         * parameter values.
         */
        final RestChannel channel;
        {
            RestChannel innerChannel;
            ThreadContext threadContext = threadPool.getThreadContext();
            try {
                innerChannel = new DefaultRestChannel(
                    httpChannel,
                    httpRequest,
                    restRequest,
                    recycler,
                    handlingSettings,
                    threadContext,
                    corsHandler,
                    maybeHttpLogger,
                    instrumentation
                );
            } catch (final IllegalArgumentException e) {
                badRequestCause = ExceptionsHelper.useOrSuppress(badRequestCause, e);
                final RestRequest innerRequest = RestRequest.requestWithoutParameters(parserConfig, httpRequest, httpChannel);
                innerChannel = new DefaultRestChannel(
                    httpChannel,
                    httpRequest,
                    innerRequest,
                    recycler,
                    handlingSettings,
                    threadContext,
                    corsHandler,
                    httpLogger,
                    instrumentation
                );
            }
            channel = innerChannel;
        }

        dispatchRequest(restRequest, channel, badRequestCause);
    }\<close>}
\<close>

definition es_handle_incoming_request ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> es_transport_state \<Rightarrow> nat \<Rightarrow> netty_http_request \<Rightarrow> netty_exception option \<Rightarrow>
   es_transport_state \<times> es_effect list\<close> where
  \<open>es_handle_incoming_request variant settings transport sequence request inbound_exception =
    (let has_bad_request_cause = (inbound_exception \<noteq> None \<or> es_rest_request_parse_fails settings request)
     in es_dispatch_request variant transport
          \<lparr> es_rc_http_request = request, es_rc_sequence = sequence, es_rc_bad_request = has_bad_request_cause \<rparr>
          has_bad_request_cause)\<close>

text \<open>
  @{verbatim \<open>incomingRequest\<close>}. The statistics, the tracking channel (a missing one means that the channel is already closed, which the composition handles) and the
  timing are omitted.

  [H/AbstractHttpServerTransport.java:501-502]
  @{verbatim \<open>            trackingChannel.incomingRequest();
            handleIncomingRequest(httpRequest, trackingChannel, httpRequest.getInboundException());\<close>}
\<close>

definition es_incoming_request ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> es_transport_state \<Rightarrow> nat \<Rightarrow> netty_http_request \<Rightarrow> netty_exception option \<Rightarrow>
   es_transport_state \<times> es_effect list\<close> where
  \<open>es_incoming_request = es_handle_incoming_request\<close>

text \<open>
  \<^bold>\<open>AF-02.\<close> The request whose body is being streamed fails in its body: the REST layer's channel for it is dropped (its response, if it comes, is ignored) and the
  request is answered as a bad request with the failure of the chunk.
\<close>

definition es_reject_inflight_request_assumed_fix_af_02 ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> es_transport_state \<Rightarrow> nat \<Rightarrow> netty_http_request \<Rightarrow> netty_exception \<Rightarrow>
   es_transport_state \<times> es_effect list\<close> where
  \<open>es_reject_inflight_request_assumed_fix_af_02 variant settings transport sequence request cause =
    es_handle_incoming_request variant settings
      (transport\<lparr> es_ts_pending_channels := filter (\<lambda>pending. fst pending \<noteq> sequence) (es_ts_pending_channels transport) \<rparr>)
      sequence (request\<lparr> netty_req_result := Netty_decoder_failure cause \<rparr>) (Some cause)\<close>

text \<open>
  The environment event @{text Es_rest_response_ready}: the REST layer calls @{verbatim \<open>RestChannel.sendResponse\<close>} of the channel of the request with this sequence number
  (@{text es_default_rest_channel_send_response}). A response for a request that is no longer pending is ignored.
\<close>

definition es_rest_response_ready ::
  \<open>es_pipeline_variant \<Rightarrow> es_transport_state \<Rightarrow> nat \<Rightarrow> es_rest_response \<Rightarrow> es_transport_state \<times> es_effect list\<close> where
  \<open>es_rest_response_ready variant transport sequence restResponse =
    (case map_of (es_ts_pending_channels transport) sequence of
       None \<Rightarrow> (transport, [])
     | Some channel \<Rightarrow>
         (transport\<lparr> es_ts_pending_channels := filter (\<lambda>pending. fst pending \<noteq> sequence) (es_ts_pending_channels transport) \<rparr>,
          es_default_rest_channel_send_response variant channel restResponse))\<close>

section \<open>The composition: from decoder objects to outputs\<close>

text \<open>
  The state of the pipeline is the state of each handler and whether the channel is still open. The events are the objects that the decoder emits and the
  responses that the REST layer produces. @{text es_pipeline_step} handles one event and returns the outputs.

  The effects of a handler are interpreted bottom-up, one function per handler: a fired message is delivered to the next handler before the next effect of the
  firing handler is run, as in the Java. Outputs after the first close of the channel are dropped (writes to a closed channel fail), and a closed channel
  ignores all later events.
\<close>

record es_pipeline_state =
  es_ps_content_size :: es_content_size_state
  es_ps_empty_chunk :: es_empty_chunk_state
  es_ps_pipelining :: es_pipelining_state
  es_ps_transport :: es_transport_state
  es_ps_channel_open :: bool

definition es_pipeline_initial_state :: es_pipeline_state where
  \<open>es_pipeline_initial_state =
    \<lparr> es_ps_content_size = es_content_size_initial_state, es_ps_empty_chunk = es_empty_chunk_initial_state,
      es_ps_pipelining = es_pipelining_initial_state, es_ps_transport = es_transport_initial_state, es_ps_channel_open = True \<rparr>\<close>

datatype es_pipeline_event = Es_decoder_emitted netty_http_object | Es_rest_response_ready nat es_rest_response

definition es_apply_send_response ::
  \<open>es_pipeline_settings \<Rightarrow> es_pipeline_state \<Rightarrow> es_netty4_http_response \<Rightarrow> es_pipeline_state \<times> es_output list\<close> where
  \<open>es_apply_send_response settings state response =
    (let (pipelining, outputs) = es_pipelining_write settings (es_ps_pipelining state) response
     in (state\<lparr> es_ps_pipelining := pipelining \<rparr>, outputs))\<close>

text \<open>The effects of the transport (@{text es_incoming_request}, @{text es_rest_response_ready}) are outputs and writes.\<close>

definition es_run_transport_effect ::
  \<open>es_pipeline_settings \<Rightarrow> es_pipeline_state \<Rightarrow> es_effect \<Rightarrow> es_pipeline_state \<times> es_output list\<close> where
  \<open>es_run_transport_effect settings state effect =
    (case effect of
       Es_output output \<Rightarrow> (state, [output])
     | Es_send_response response \<Rightarrow> es_apply_send_response settings state response
     | _ \<Rightarrow> (state, []))\<close>

primrec es_run_transport_effects ::
  \<open>es_pipeline_settings \<Rightarrow> es_pipeline_state \<Rightarrow> es_effect list \<Rightarrow> es_pipeline_state \<times> es_output list\<close> where
  \<open>es_run_transport_effects settings state [] = (state, [])\<close>
| \<open>es_run_transport_effects settings state (effect # effects) =
    (let (state1, outputs1) = es_run_transport_effect settings state effect;
         (state2, outputs2) = es_run_transport_effects settings state1 effects
     in (state2, outputs1 @ outputs2))\<close>

text \<open>The effects of the pipelining handler: requests go to the transport, responses are written.\<close>

definition es_run_pipelining_effect ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> es_pipeline_state \<Rightarrow> es_effect \<Rightarrow> es_pipeline_state \<times> es_output list\<close> where
  \<open>es_run_pipelining_effect variant settings state effect =
    (case effect of
       Es_incoming_request sequence request inbound_exception \<Rightarrow>
         (let (transport, effects) = es_incoming_request variant settings (es_ps_transport state) sequence request inbound_exception
          in es_run_transport_effects settings (state\<lparr> es_ps_transport := transport \<rparr>) effects)
     | Es_reject_inflight_request sequence request cause \<Rightarrow>
         (let (transport, effects) =
                es_reject_inflight_request_assumed_fix_af_02 variant settings (es_ps_transport state) sequence request cause
          in es_run_transport_effects settings (state\<lparr> es_ps_transport := transport \<rparr>) effects)
     | Es_output output \<Rightarrow> (state, [output])
     | Es_send_response response \<Rightarrow> es_apply_send_response settings state response
     | _ \<Rightarrow> (state, []))\<close>

primrec es_run_pipelining_effects ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> es_pipeline_state \<Rightarrow> es_effect list \<Rightarrow> es_pipeline_state \<times> es_output list\<close> where
  \<open>es_run_pipelining_effects variant settings state [] = (state, [])\<close>
| \<open>es_run_pipelining_effects variant settings state (effect # effects) =
    (let (state1, outputs1) = es_run_pipelining_effect variant settings state effect;
         (state2, outputs2) = es_run_pipelining_effects variant settings state1 effects
     in (state2, outputs1 @ outputs2))\<close>

definition es_pipelining_receive ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> es_pipeline_state \<Rightarrow> es_inbound_message \<Rightarrow> es_pipeline_state \<times> es_output list\<close> where
  \<open>es_pipelining_receive variant settings state msg =
    (let (pipelining, effects) = es_pipelining_channel_read variant (es_ps_pipelining state) msg
     in es_run_pipelining_effects variant settings (state\<lparr> es_ps_pipelining := pipelining \<rparr>) effects)\<close>

text \<open>The effects of the empty chunk handler are fired messages.\<close>

primrec es_run_empty_chunk_effects ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> es_pipeline_state \<Rightarrow> es_effect list \<Rightarrow> es_pipeline_state \<times> es_output list\<close> where
  \<open>es_run_empty_chunk_effects variant settings state [] = (state, [])\<close>
| \<open>es_run_empty_chunk_effects variant settings state (effect # effects) =
    (let (state1, outputs1) =
           (case effect of
              Es_fire_channel_read msg \<Rightarrow> es_pipelining_receive variant settings state msg
            | _ \<Rightarrow> (state, []));
         (state2, outputs2) = es_run_empty_chunk_effects variant settings state1 effects
     in (state2, outputs1 @ outputs2))\<close>

definition es_empty_chunk_receive ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> es_pipeline_state \<Rightarrow> es_inbound_message \<Rightarrow> es_pipeline_state \<times> es_output list\<close> where
  \<open>es_empty_chunk_receive variant settings state msg =
    (let (empty_chunk, effects) = es_empty_chunk_channel_read (es_ps_empty_chunk state) msg
     in es_run_empty_chunk_effects variant settings (state\<lparr> es_ps_empty_chunk := empty_chunk \<rparr>) effects)\<close>

text \<open>
  The effects of the content size handler: fired messages, and its own writes, which go straight to the encoder and the channel, skipping the pipelining handler.
\<close>

primrec es_run_content_size_effects ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> es_pipeline_state \<Rightarrow> es_effect list \<Rightarrow> es_pipeline_state \<times> es_output list\<close> where
  \<open>es_run_content_size_effects variant settings state [] = (state, [])\<close>
| \<open>es_run_content_size_effects variant settings state (effect # effects) =
    (let (state1, outputs1) =
           (case effect of
              Es_fire_channel_read msg \<Rightarrow> es_empty_chunk_receive variant settings state msg
            | Es_write_and_flush_to_encoder response close_after_write \<Rightarrow>
                (state, Es_response_written response # (if close_after_write then [Es_channel_closed] else []))
            | Es_exception_caught \<Rightarrow> (state, [Es_channel_closed])
            | _ \<Rightarrow> (state, []));
         (state2, outputs2) = es_run_content_size_effects variant settings state1 effects
     in (state2, outputs1 @ outputs2))\<close>

definition es_content_size_receive ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> es_pipeline_state \<Rightarrow> netty_http_object \<Rightarrow> es_pipeline_state \<times> es_output list\<close> where
  \<open>es_content_size_receive variant settings state obj =
    (let (content_size, effects) = es_content_size_channel_read variant settings (es_ps_content_size state) obj
     in es_run_content_size_effects variant settings (state\<lparr> es_ps_content_size := content_size \<rparr>) effects)\<close>

text \<open>
  The outputs up to and including the first close.
\<close>

definition es_outputs_until_close :: \<open>es_output list \<Rightarrow> es_output list\<close> where
  \<open>es_outputs_until_close outputs =
    takeWhile (\<lambda>output. output \<noteq> Es_channel_closed) outputs @ (if Es_channel_closed \<in> set outputs then [Es_channel_closed] else [])\<close>

text \<open>
  The state-transition function: one event, the new state and the outputs. A decoder object enters at the content size handler; a REST response enters at the
  transport and is written through the pipelining handler.
\<close>

definition es_pipeline_step ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> es_pipeline_state \<Rightarrow> es_pipeline_event \<Rightarrow> es_pipeline_state \<times> es_output list\<close> where
  \<open>es_pipeline_step variant settings state event =
    (if \<not> es_ps_channel_open state then (state, [])
     else
       (let (state1, outputs) =
              (case event of
                 Es_decoder_emitted obj \<Rightarrow> es_content_size_receive variant settings state obj
               | Es_rest_response_ready sequence restResponse \<Rightarrow>
                   (let (transport, effects) = es_rest_response_ready variant (es_ps_transport state) sequence restResponse
                    in es_run_transport_effects settings (state\<lparr> es_ps_transport := transport \<rparr>) effects));
            closed_outputs = es_outputs_until_close outputs
        in (state1\<lparr> es_ps_channel_open := (Es_channel_closed \<notin> set closed_outputs) \<rparr>, closed_outputs)))\<close>

text \<open>A run: the events in order, with all the outputs.\<close>

primrec es_pipeline_run ::
  \<open>es_pipeline_variant \<Rightarrow> es_pipeline_settings \<Rightarrow> es_pipeline_state \<Rightarrow> es_pipeline_event list \<Rightarrow> es_pipeline_state \<times> es_output list\<close> where
  \<open>es_pipeline_run variant settings state [] = (state, [])\<close>
| \<open>es_pipeline_run variant settings state (event # events) =
    (let (state1, outputs1) = es_pipeline_step variant settings state event;
         (state2, outputs2) = es_pipeline_run variant settings state1 events
     in (state2, outputs1 @ outputs2))\<close>

section \<open>Examples\<close>

text \<open>
  Executable examples. The input of the pipeline is what the decoder model emits for a byte string (@{text es_ex_decoder_objects}); the decoder uses the
  variant that matches the pipeline variant, so the as-shipped examples run Netty and Elasticsearch as they are, and the assumed-fixes examples run the
  fixed model (@{text es_ex_shipped}, @{text es_ex_fixed}). What the client sees is the list of responses and closes (@{text es_ex_client_view}).
\<close>

definition es_ex_decoder_objects :: \<open>netty_decoder_variant \<Rightarrow> string \<Rightarrow> es_pipeline_event list\<close> where
  \<open>es_ex_decoder_objects decoder_variant input =
    map Es_decoder_emitted (netty_decode_whole_buffer decoder_variant netty_elasticsearch_decoder_config input False)\<close>

definition es_ex_shipped :: \<open>string \<Rightarrow> es_pipeline_event list \<Rightarrow> es_pipeline_state \<times> es_output list\<close> where
  \<open>es_ex_shipped input rest_events =
    es_pipeline_run es_variant_as_shipped es_default_settings es_pipeline_initial_state
      (es_ex_decoder_objects netty_variant_as_shipped input @ rest_events)\<close>

definition es_ex_fixed :: \<open>string \<Rightarrow> es_pipeline_event list \<Rightarrow> es_pipeline_state \<times> es_output list\<close> where
  \<open>es_ex_fixed input rest_events =
    es_pipeline_run es_variant_assumed_fixes es_default_settings es_pipeline_initial_state
      (es_ex_decoder_objects netty_variant_assumed_fixes input @ rest_events)\<close>

definition es_ex_client_view :: \<open>es_output list \<Rightarrow> es_output list\<close> where
  \<open>es_ex_client_view outputs =
    filter (\<lambda>output. case output of Es_response_written _ \<Rightarrow> True | Es_channel_closed \<Rightarrow> True | _ \<Rightarrow> False) outputs\<close>

definition es_ex_response :: \<open>nat \<Rightarrow> netty_http_version \<Rightarrow> bool \<Rightarrow> es_response_body_kind \<Rightarrow> es_response\<close> where
  \<open>es_ex_response status version connection_close body =
    \<lparr> es_resp_status = status, es_resp_version = version, es_resp_connection_close_header = connection_close, es_resp_body = body \<rparr>\<close>

definition es_ex_rest_ok :: es_rest_response where
  \<open>es_ex_rest_ok = \<lparr> es_rest_status = 200, es_rest_body = Es_body_rest_content \<rparr>\<close>

text \<open>A well-formed request is handed to the REST layer; its response is written and the connection stays open.\<close>

lemma \<open>es_ex_client_view (snd (es_ex_shipped (''GET /_cluster/health HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf)
        [Es_rest_response_ready 0 es_ex_rest_ok]))
    = [Es_response_written (es_ex_response 200 netty_http_1_1 False Es_body_rest_content)]\<close>
  by eval

text \<open>An HTTP/1.0 request is closed after its response (@{verbatim \<open>shouldCloseConnection\<close>}), without a @{verbatim \<open>Connection\<close>} header as shipped (AF-11).\<close>

lemma \<open>es_ex_client_view (snd (es_ex_shipped (''GET / HTTP/1.0'' @ netty_ex_crlf @ netty_ex_crlf) [Es_rest_response_ready 0 es_ex_rest_ok]))
    = [Es_response_written (es_ex_response 200 netty_http_1_0 False Es_body_rest_content), Es_channel_closed]\<close>
  by eval

lemma \<open>es_ex_client_view (snd (es_ex_fixed (''GET / HTTP/1.0'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf)
        [Es_rest_response_ready 0 es_ex_rest_ok]))
    = [Es_response_written (es_ex_response 200 netty_http_1_0 True Es_body_rest_content), Es_channel_closed]\<close>
  by eval

subsection \<open>AF-01: a header-phase decoder failure on HTTP/1.1\<close>

text \<open>
  A request whose headers are malformed (here a list in @{verbatim \<open>Content-Length\<close>}) fails after the request line was parsed. As shipped the 400 is written with the
  request's version, without @{verbatim \<open>Connection: close\<close>}, and the connection is not closed: it stays open although the decoder discards everything that follows.
  With the fixes the 400 carries @{verbatim \<open>Connection: close\<close>} and the connection is closed.
\<close>

definition es_ex_header_failure :: string where
  \<open>es_ex_header_failure =
    ''GET /_cluster/health HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ ''Content-Length: 1,1'' @ netty_ex_crlf @ netty_ex_crlf\<close>

lemma \<open>es_ex_client_view (snd (es_ex_shipped es_ex_header_failure []))
    = [Es_response_written (es_ex_response 400 netty_http_1_1 False Es_body_error_json)]\<close>
  by eval

lemma \<open>es_ps_channel_open (fst (es_ex_shipped es_ex_header_failure []))\<close>
  by eval

lemma \<open>es_ex_client_view (snd (es_ex_fixed es_ex_header_failure []))
    = [Es_response_written (es_ex_response 400 netty_http_1_1 True Es_body_error_json), Es_channel_closed]\<close>
  by eval

lemma \<open>\<not> es_ps_channel_open (fst (es_ex_fixed es_ex_header_failure []))\<close>
  by eval

text \<open>
  A failure before the request line is complete (here a NUL in the target) is answered for the decoder's synthetic @{verbatim \<open>HTTP/1.0 GET /bad-request\<close>}: as shipped the
  400 has version HTTP/1.0 and the connection is closed, because an HTTP/1.0 request without @{verbatim \<open>keep-alive\<close>} is closed.
\<close>

lemma \<open>es_ex_client_view (snd (es_ex_shipped (''GET /a'' @ [CHR 0x00] @ ''b HTTP/1.1'' @ netty_ex_crlf @ netty_ex_crlf) []))
    = [Es_response_written (es_ex_response 400 netty_http_1_0 False Es_body_error_json), Es_channel_closed]\<close>
  by eval

text \<open>
  A header failure with @{verbatim \<open>Connection: close\<close>} parsed before the failure is closed even as shipped, but without the header in the response (AF-11).
\<close>

lemma \<open>es_ex_client_view (snd (es_ex_shipped (''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Connection: close'' @ netty_ex_crlf @ ''Content-Length: 1,1'' @ netty_ex_crlf
        @ netty_ex_crlf) []))
    = [Es_response_written (es_ex_response 400 netty_http_1_1 False Es_body_error_json), Es_channel_closed]\<close>
  by eval

subsection \<open>AF-02: invalid chunk framing\<close>

text \<open>
  The chunk @{verbatim \<open>abc\<close>} is followed by @{verbatim \<open>XY\<close>} instead of CRLF. As shipped the failed last chunk is handed to the REST layer as the end of the body (the
  last output of the REST boundary below), the REST layer answers 200 and the connection stays open (a zombie: the decoder discards everything after the failure).
  With the fix the response of the request is a 400 with @{verbatim \<open>Connection: close\<close>}, the connection is closed, and the response of the REST layer is ignored.
\<close>

definition es_ex_invalid_chunk :: string where
  \<open>es_ex_invalid_chunk =
    ''POST /_bulk HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf
    @ ''3'' @ netty_ex_crlf @ ''abcXY''\<close>

lemma \<open>es_ex_client_view (snd (es_ex_shipped es_ex_invalid_chunk [Es_rest_response_ready 0 es_ex_rest_ok]))
    = [Es_response_written (es_ex_response 200 netty_http_1_1 False Es_body_rest_content)]\<close>
  by eval

lemma \<open>Es_request_content_to_rest 0 (Netty_last_http_content_object [] [] (Netty_decoder_failure Invalid_chunk_termination_exception))
    \<in> set (snd (es_ex_shipped es_ex_invalid_chunk [Es_rest_response_ready 0 es_ex_rest_ok]))\<close>
  by eval

lemma \<open>es_ex_client_view (snd (es_ex_fixed es_ex_invalid_chunk [Es_rest_response_ready 0 es_ex_rest_ok]))
    = [Es_response_written (es_ex_response 400 netty_http_1_1 True Es_body_error_json), Es_channel_closed]\<close>
  by eval

text \<open>
  If the response of the request has already been written when the chunk fails, the fix only closes: here the REST layer answers before the invalid chunk arrives.
\<close>

lemma \<open>es_ex_client_view
      (snd (es_pipeline_run es_variant_assumed_fixes es_default_settings es_pipeline_initial_state
         (take 2 (es_ex_decoder_objects netty_variant_assumed_fixes es_ex_invalid_chunk) @ [Es_rest_response_ready 0 es_ex_rest_ok]
          @ drop 2 (es_ex_decoder_objects netty_variant_assumed_fixes es_ex_invalid_chunk))))
    = [Es_response_written (es_ex_response 200 netty_http_1_1 False Es_body_rest_content), Es_channel_closed]\<close>
  by eval

subsection \<open>AF-12: Connection option lists\<close>

text \<open>
  @{verbatim \<open>Connection: keep-alive, close\<close>} does not equal @{verbatim \<open>close\<close>}, so as shipped the connection stays open; with the fix @{verbatim \<open>close\<close>} is found among the options.
\<close>

definition es_ex_connection_option_list :: string where
  \<open>es_ex_connection_option_list =
    ''GET / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ ''Connection: keep-alive, close'' @ netty_ex_crlf @ netty_ex_crlf\<close>

lemma \<open>es_ex_client_view (snd (es_ex_shipped es_ex_connection_option_list [Es_rest_response_ready 0 es_ex_rest_ok]))
    = [Es_response_written (es_ex_response 200 netty_http_1_1 False Es_body_rest_content)]\<close>
  by eval

lemma \<open>es_ex_client_view (snd (es_ex_fixed es_ex_connection_option_list [Es_rest_response_ready 0 es_ex_rest_ok]))
    = [Es_response_written (es_ex_response 200 netty_http_1_1 True Es_body_rest_content), Es_channel_closed]\<close>
  by eval

subsection \<open>AF-13, AF-14, AF-15: the content size handler\<close>

text \<open>
  AF-13 at the level of the handler. With @{verbatim \<open>http.max_content_length\<close>} 4, a chunked request sends two chunks of 3 bytes: the second makes the body too large and
  gets a 413 with a close. A third chunk before the close takes effect (the close is not immediate on a congested channel) is answered with another 413 as shipped, and
  ignored with the fix.
\<close>

definition es_ex_small_settings :: es_pipeline_settings where
  \<open>es_ex_small_settings = es_default_settings\<lparr> es_max_content_length := 4 \<rparr>\<close>

definition es_ex_chunked_request :: netty_http_object where
  \<open>es_ex_chunked_request =
    netty_ex_request ''POST'' ''/'' netty_http_1_1 [netty_ex_header ''Host'' ''a'', netty_ex_header ''Transfer-Encoding'' ''chunked'']\<close>

definition es_ex_content_size_run ::
  \<open>es_pipeline_variant \<Rightarrow> netty_http_object list \<Rightarrow> es_effect list\<close> where
  \<open>es_ex_content_size_run variant objects =
    snd (foldl (\<lambda>(state, effects) obj.
                  (let (state1, effects1) = es_content_size_channel_read variant es_ex_small_settings state obj in (state1, effects @ effects1)))
                (es_content_size_initial_state, []) objects)\<close>

lemma \<open>es_ex_content_size_run es_variant_as_shipped
      [es_ex_chunked_request, Netty_http_content_object ''abc'', Netty_http_content_object ''def'', Netty_http_content_object ''ghi'']
    = [Es_fire_channel_read (Es_decoded_object es_ex_chunked_request), Es_fire_channel_read (Es_decoded_object (Netty_http_content_object ''abc'')),
       Es_write_and_flush_to_encoder es_too_large_close_response True, Es_write_and_flush_to_encoder es_too_large_close_response True]\<close>
  by eval

lemma \<open>es_ex_content_size_run es_variant_assumed_fixes
      [es_ex_chunked_request, Netty_http_content_object ''abc'', Netty_http_content_object ''def'', Netty_http_content_object ''ghi'']
    = [Es_fire_channel_read (Es_decoded_object es_ex_chunked_request), Es_fire_channel_read (Es_decoded_object (Netty_http_content_object ''abc'')),
       Es_fire_channel_read (Es_rejection_response es_too_large_close_response)]\<close>
  by eval

text \<open>
  AF-14. Two requests are pipelined; the REST layer has not answered the first when the second, with @{verbatim \<open>Expect: foo\<close>}, arrives. As shipped the 417 is written at once
  and the channel is closed, so the response of the first request is lost. With the fix the 417 takes the second slot: the response of the first request is written, then the
  417, then the connection is closed.
\<close>

definition es_ex_pipelined_expectation_failed :: string where
  \<open>es_ex_pipelined_expectation_failed =
    ''GET /first HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ netty_ex_crlf
    @ ''GET /second HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ ''Expect: foo'' @ netty_ex_crlf @ netty_ex_crlf\<close>

lemma \<open>es_ex_client_view (snd (es_ex_shipped es_ex_pipelined_expectation_failed [Es_rest_response_ready 0 es_ex_rest_ok]))
    = [Es_response_written es_expectation_failed_close_response, Es_channel_closed]\<close>
  by eval

lemma \<open>es_ex_client_view (snd (es_ex_fixed es_ex_pipelined_expectation_failed [Es_rest_response_ready 0 es_ex_rest_ok]))
    = [Es_response_written (es_ex_response 200 netty_http_1_1 False Es_body_rest_content),
       Es_response_written es_expectation_failed_close_response, Es_channel_closed]\<close>
  by eval

lemma \<open>es_ex_client_view (snd (es_ex_fixed es_ex_pipelined_expectation_failed [])) = []\<close>
  by eval

text \<open>
  AF-15. @{verbatim \<open>Expect: 100-continue\<close>} on an HTTP/1.0 request: as shipped the handler writes @{verbatim \<open>100 Continue\<close>}; with the fix the expectation is ignored. On an HTTP/1.1
  request without a body the fix does not write @{verbatim \<open>100 Continue\<close>} either, and with a body it does.
\<close>

definition es_ex_expect_request :: \<open>netty_http_version \<Rightarrow> netty_headers \<Rightarrow> netty_http_object\<close> where
  \<open>es_ex_expect_request version headers =
    netty_ex_request ''PUT'' ''/idx'' version (netty_ex_header ''Host'' ''a'' # netty_ex_header ''Expect'' ''100-continue'' # headers)\<close>

lemma \<open>filter (\<lambda>effect. case effect of Es_write_and_flush_to_encoder _ _ \<Rightarrow> True | _ \<Rightarrow> False)
      (es_ex_content_size_run es_variant_as_shipped [es_ex_expect_request netty_http_1_0 []])
    = [Es_write_and_flush_to_encoder es_continue_response False]\<close>
  by eval

lemma \<open>es_ex_content_size_run es_variant_assumed_fixes [es_ex_expect_request netty_http_1_0 []]
    = [Es_fire_channel_read (Es_decoded_object (es_ex_expect_request netty_http_1_0 []))]\<close>
  by eval

lemma \<open>filter (\<lambda>effect. case effect of Es_write_and_flush_to_encoder _ _ \<Rightarrow> True | _ \<Rightarrow> False)
      (es_ex_content_size_run es_variant_as_shipped [es_ex_expect_request netty_http_1_1 []])
    = [Es_write_and_flush_to_encoder es_continue_response False]\<close>
  by eval

lemma \<open>filter (\<lambda>effect. case effect of Es_write_and_flush_to_encoder _ _ \<Rightarrow> True | _ \<Rightarrow> False)
      (es_ex_content_size_run es_variant_assumed_fixes [es_ex_expect_request netty_http_1_1 []])
    = []\<close>
  by eval

lemma \<open>filter (\<lambda>effect. case effect of Es_write_and_flush_to_encoder _ _ \<Rightarrow> True | _ \<Rightarrow> False)
      (es_ex_content_size_run es_variant_assumed_fixes [es_ex_expect_request netty_http_1_1 [netty_ex_header ''Content-Length'' ''3'']])
    = [Es_write_and_flush_to_encoder es_continue_response False]\<close>
  by eval

text \<open>
  An empty chunked body: the empty chunk handler removes @{verbatim \<open>Transfer-Encoding: chunked\<close>}, so the REST layer sees a request without a body.
\<close>

lemma \<open>es_ex_client_view (snd (es_ex_shipped (''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf
        @ ''0'' @ netty_ex_crlf @ netty_ex_crlf) [Es_rest_response_ready 0 es_ex_rest_ok]))
    = [Es_response_written (es_ex_response 200 netty_http_1_1 False Es_body_rest_content)]\<close>
  by eval

lemma \<open>case snd (es_ex_shipped (''POST / HTTP/1.1'' @ netty_ex_crlf @ ''Host: a'' @ netty_ex_crlf @ ''Transfer-Encoding: chunked'' @ netty_ex_crlf @ netty_ex_crlf
        @ ''0'' @ netty_ex_crlf @ netty_ex_crlf) []) of
       Es_request_dispatched_to_rest 0 request # _ \<Rightarrow> netty_req_headers request = [netty_ex_header ''Host'' ''a'']
     | _ \<Rightarrow> False\<close>
  by eval

end
