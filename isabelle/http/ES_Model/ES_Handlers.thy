theory ES_Handlers
  imports Netty_Contract.Contract_Statement
begin

text \<open>
  Front door of ES_Model (read in order: ES_Handlers, Dispatch_Safety, End_To_End). This theory models the Elasticsearch handlers between the decoder and the REST layer. Design notes: DESIGN.md.
\<close>

section \<open>The Elasticsearch handlers between the decoder and the REST layer\<close>

text \<open>
  What this theory models: the part of the Netty4 pipeline of Elasticsearch that sits between Netty's @{verbatim \<open>HttpRequestDecoder\<close>} (theory @{text Netty_Model}) and the
  call of @{verbatim \<open>AbstractHttpServerTransport.handleIncomingRequest\<close>}, as a function from the decoder's objects to ES-level events (DESIGN.md has the full analysis).
  Paths are relative to @{verbatim \<open>modules/transport-netty4/src/main/java/org/elasticsearch/http/netty4/\<close>}.

  The pipeline (Netty4HttpServerTransport.java:401-506), in the order of the inbound traffic:
  decoder, [header validator: off], flow control (428), decompressor (430), @{verbatim \<open>Netty4HttpContentSizeHandler\<close>} (462), @{verbatim \<open>Netty4EmptyChunkHandler\<close>} (491),
  flow control (494), @{verbatim \<open>Netty4HttpPipeliningHandler\<close>} (496).

  \<^item> The two flow control handlers (Netty4HttpFlowControlHandler.java:30-97) are first-in first-out queues that release one object per @{verbatim \<open>read()\<close>}: they neither drop,
    reorder nor change objects, only pace them. They are not modelled: the real events of a connection are a prefix of the model's (T2, the REST layer may stop reading).
  \<^item> The decompressor (@{verbatim \<open>HttpContentDecoder.java:60-135\<close>} of Netty) alters head and body of a request whose selected content encoding is supported. This is outside the model: the
    event @{text Es_altered} marks such a message and nothing else is claimed about it (profile assumption P0 excludes it).
  \<^item> The content size handler, the empty chunk handler and the pipelining handler are modelled as state machines, below.
  \<^item> Every object carries a \<^emph>\<open>ghost\<close> tag, the index of the decoder message it belongs to (the number of request objects before it). It is carried unchanged by every stage and only
    names things in the statements. It is not ES's @{verbatim \<open>readSequence\<close>} (a head dropped by the content size handler never reaches the pipelining handler).

  A \<^emph>\<open>dispatch event\<close> @{text \<open>Es_dispatch i h\<close>} is the call of @{verbatim \<open>incomingRequest\<close>} with no inbound exception (Netty4HttpPipeliningHandler.java:139-142 and 169, the call of
  @{verbatim \<open>handleIncomingRequest(httpRequest, channel, null)\<close>}, AbstractHttpServerTransport.java:502), on the head, before the body arrives. The body arrives afterwards, as
  @{text \<open>Es_body i d b\<close>} (@{verbatim \<open>onNext(d, b)\<close>} of Netty4HttpRequestBodyStream.java:74-95), and @{text b} is the marker the REST layer takes as "body complete".
\<close>

subsection \<open>Events and configuration\<close>

record es_cfg =
  es_max_content :: nat
  es_fix_failed_last :: bool

text \<open>
  @{text es_max_content} is @{verbatim \<open>http.max_content_length\<close>}. @{text es_fix_failed_last} is the assumed fix ES-AF1 (DESIGN.md, Q1): a last-content object that carries a decoder failure
  (a malformed chunk or trailer) is not delivered as a complete body. As shipped it is (Netty4HttpRequestBodyStream.java:82 does not look at the decoder result): the flag is False.
\<close>

datatype es_event =
    Es_dispatch nat netty_http_request
  | Es_bad_request nat netty_exception
  | Es_body nat string bool
  | Es_body_failed nat netty_exception
  | Es_reject nat
  | Es_altered nat

fun es_event_index :: \<open>es_event \<Rightarrow> nat\<close> where
  \<open>es_event_index (Es_dispatch i _) = i\<close>
| \<open>es_event_index (Es_bad_request i _) = i\<close>
| \<open>es_event_index (Es_body i _ _) = i\<close>
| \<open>es_event_index (Es_body_failed i _) = i\<close>
| \<open>es_event_index (Es_reject i) = i\<close>
| \<open>es_event_index (Es_altered i) = i\<close>

type_synonym es_step_tagged = \<open>nat \<times> netty_http_object\<close>

primrec es_apply_handler :: \<open>('s \<Rightarrow> 'a \<Rightarrow> 's \<times> 'b list) \<Rightarrow> 's \<Rightarrow> 'a list \<Rightarrow> 's \<times> 'b list\<close> where
  \<open>es_apply_handler f s [] = (s, [])\<close>
| \<open>es_apply_handler f s (x # xs) = (case f s x of (s1, o1) \<Rightarrow> (case es_apply_handler f s1 xs of (s2, o2) \<Rightarrow> (s2, o1 @ o2)))\<close>

subsection \<open>Header predicates\<close>

definition es_name_expect :: netty_header_name where
  \<open>es_name_expect = netty_bytes_of_string ''expect''\<close>

definition es_name_content_encoding :: netty_header_name where
  \<open>es_name_content_encoding = netty_bytes_of_string ''content-encoding''\<close>

definition es_is_te :: \<open>netty_header_name \<Rightarrow> bool\<close> where
  \<open>es_is_te n = netty_ascii_string_equals_ignore_case n netty_header_name_transfer_encoding\<close>

definition es_is_expect :: \<open>netty_header_name \<Rightarrow> bool\<close> where
  \<open>es_is_expect n = netty_ascii_string_equals_ignore_case n es_name_expect\<close>

text \<open>
  The content encoding selected by @{verbatim \<open>HttpContentDecoder.decode\<close>} (HttpContentDecoder.java:94-110): the first @{verbatim \<open>Content-Encoding\<close>} value, trimmed, else the part of the
  first @{verbatim \<open>Transfer-Encoding\<close>} value before the first comma, trimmed. A decoder is created for gzip, x-gzip, deflate, x-deflate, br, snappy, zstd
  (HttpContentDecompressor.java:92-117; the Prometheus exception of Netty4HttpServerTransport.java:437-444 and the availability of br and zstd are ignored: this only enlarges the set).
\<close>

definition es_selected_encoding :: \<open>netty_headers \<Rightarrow> string option\<close> where
  \<open>es_selected_encoding hs =
    (case netty_headers_get_all hs es_name_content_encoding of
       v # _ \<Rightarrow> Some (netty_string_trim v)
     | [] \<Rightarrow>
         (case netty_headers_get_all hs netty_header_name_transfer_encoding of
            v # _ \<Rightarrow> Some (netty_string_trim (takeWhile (\<lambda>c. c \<noteq> CHR 0x2C) v))
          | [] \<Rightarrow> None))\<close>

definition es_decoder_active :: \<open>netty_headers \<Rightarrow> bool\<close> where
  \<open>es_decoder_active hs =
    (case es_selected_encoding hs of
       None \<Rightarrow> False
     | Some v \<Rightarrow> (\<exists>c \<in> set [''gzip'', ''x-gzip'', ''deflate'', ''x-deflate'', ''br'', ''snappy'', ''zstd'']. netty_content_equals_ignore_case v c))\<close>

subsection \<open>Decompressor: only the marker\<close>

text \<open>
  State: whether the current message is altered. A success head whose encoding is supported is replaced by the marker and its content is swallowed (the real handler forwards decompressed
  content: not modelled). Failed heads pass (the decompressor does not look at the decoder result; the head is forwarded either way).
\<close>

definition es_decompressor_step :: \<open>bool \<Rightarrow> es_step_tagged \<Rightarrow> bool \<times> es_step_tagged option \<times> es_event list\<close> where
  \<open>es_decompressor_step alt t =
    (case snd t of
       Netty_http_request_object r \<Rightarrow>
         (if netty_req_result r = Netty_decoder_success \<and> es_decoder_active (netty_req_headers r)
          then (True, None, [Es_altered (fst t)]) else (False, Some t, []))
     | _ \<Rightarrow> (if alt then (alt, None, []) else (alt, Some t, [])))\<close>

subsection \<open>Netty4HttpContentSizeHandler\<close>

text \<open>
  [Netty4HttpContentSizeHandler.java:99-148]
  @{verbatim \<open>    private void handleRequest(ChannelHandlerContext ctx, HttpRequest request) {
        ignoreContent = true;
        if (request.decoderResult().isFailure()) { ctx.fireChannelRead(request); return; }
        final var expectValue = request.headers().get(HttpHeaderNames.EXPECT);
        boolean isContinueExpected = false;
        if (expectValue != null) {
            if (HttpHeaderValues.CONTINUE.toString().equalsIgnoreCase(expectValue)) { isContinueExpected = true; }
            else { ctx.writeAndFlush(EXPECTATION_FAILED_CLOSE.retainedDuplicate()).addListener(ChannelFutureListener.CLOSE);
                   ctx.read(); return; }
        }
        boolean isOversized = HttpUtil.getContentLength(request, -1) > maxContentLength;
        if (isOversized) { ctx.writeAndFlush(TOO_LARGE_CLOSE.retainedDuplicate()).addListener(ChannelFutureListener.CLOSE); ctx.read(); }
        else {
            ignoreContent = false; currentContentLength = 0;
            if (isContinueExpected) { ctx.writeAndFlush(CONTINUE.retainedDuplicate()); HttpUtil.set100ContinueExpected(request, false); }
            ctx.fireChannelRead(request);
        }
    }
    private void handleContent(ChannelHandlerContext ctx, HttpContent msg) {
        if (ignoreContent) { msg.release(); ctx.read(); }
        else {
            currentContentLength += msg.content().readableBytes();
            if (currentContentLength > maxContentLength) { msg.release(); ctx.writeAndFlush(TOO_LARGE_CLOSE.retainedDuplicate()).addListener(ChannelFutureListener.CLOSE); ctx.read(); }
            else { ctx.fireChannelRead(msg); }
        }
    }\<close>}
  State: @{text ignoreContent} and @{text currentContentLength}. The responses and the close are not modelled; a dropped object is the event @{text Es_reject}.
  Simplification: an oversize content object also sets @{text ignoreContent} (the Java closes the channel at this point, so nothing after it is processed; the model drops the rest of the message instead).
  Simplification: only the first @{verbatim \<open>Content-Length\<close>} value is used, and the WebSocket length of @{verbatim \<open>HttpUtil.getContentLength\<close>} (HttpUtil.java:229-244) is ignored: a request that Java
  would drop as oversized because of its WebSocket headers is forwarded here (more events, the safe direction). A head with a non-numeric Content-Length would make the Java throw
  (@{verbatim \<open>Long.parseLong\<close>}); the decoder has already validated it.
  The int overload of @{verbatim \<open>getContentLength\<close>} clamps the length to @{text \<open>2^31-1\<close>} (HttpUtil.java:254-255), as @{text es_oversized} does (@{text min}).
  Simplification: @{verbatim \<open>currentContentLength\<close>} is an @{verbatim \<open>int\<close>} in Java (Netty4HttpContentSizeHandler.java:82); the model uses an unbounded counter, so the int overflow
  (only reachable if @{text es_max_content} is within one chunk of @{text \<open>2^31-1\<close>}) is not modelled.
  @{verbatim \<open>set100ContinueExpected(request, false)\<close>} removes all @{verbatim \<open>Expect\<close>} headers (HttpUtil.java:345-351).
\<close>

definition es_expect_value :: \<open>netty_headers \<Rightarrow> string option\<close> where
  \<open>es_expect_value hs = (case netty_headers_get_all hs es_name_expect of [] \<Rightarrow> None | v # _ \<Rightarrow> Some v)\<close>

definition es_oversized :: \<open>es_cfg \<Rightarrow> netty_headers \<Rightarrow> bool\<close> where
  \<open>es_oversized cfg hs =
    (case netty_headers_get_all hs netty_header_name_content_length of
       [] \<Rightarrow> False
     | v # _ \<Rightarrow> (case netty_long_parse_long v of Netty_returns n \<Rightarrow> min (2 ^ 31 - 1) n > int (es_max_content cfg) | Netty_throws _ \<Rightarrow> False))\<close>

definition es_content_size_head :: \<open>es_cfg \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> netty_http_request \<Rightarrow> bool \<Rightarrow> (bool \<times> nat) \<times> es_step_tagged option \<times> es_event list\<close> where
  \<open>es_content_size_head cfg len i r contin =
    (if es_oversized cfg (netty_req_headers r) then ((True, len), None, [Es_reject i])
     else ((False, 0),
           Some (i, Netty_http_request_object (if contin then r\<lparr> netty_req_headers := netty_headers_remove (netty_req_headers r) es_name_expect \<rparr> else r)), []))\<close>

definition es_content_size_step :: \<open>es_cfg \<Rightarrow> bool \<times> nat \<Rightarrow> es_step_tagged \<Rightarrow> (bool \<times> nat) \<times> es_step_tagged option \<times> es_event list\<close> where
  \<open>es_content_size_step cfg st t =
    (case st of (ign, len) \<Rightarrow>
      (case snd t of
         Netty_http_request_object r \<Rightarrow>
           (if netty_req_result r \<noteq> Netty_decoder_success then ((True, len), Some t, [])
            else (case es_expect_value (netty_req_headers r) of
                    None \<Rightarrow> es_content_size_head cfg len (fst t) r False
                  | Some v \<Rightarrow>
                      (if netty_content_equals_ignore_case v ''100-continue'' then es_content_size_head cfg len (fst t) r True
                       else ((True, len), None, [Es_reject (fst t)]))))
       | Netty_http_content_object d \<Rightarrow>
           (if ign then (st, None, [])
            else (if len + length d > es_max_content cfg then ((True, len + length d), None, [Es_reject (fst t)]) else ((ign, len + length d), Some t, [])))
       | Netty_last_http_content_object d _ _ \<Rightarrow>
           (if ign then (st, None, [])
            else (if len + length d > es_max_content cfg then ((True, len + length d), None, [Es_reject (fst t)]) else ((ign, len + length d), Some t, []))))) \<close>

subsection \<open>Netty4EmptyChunkHandler\<close>

text \<open>
  [Netty4EmptyChunkHandler.java:24-47]
  A chunked head is held until the first content object, so the request is dispatched only then; a head that is held when another head arrives is lost (not reachable from the decoder).
\<close>

definition es_empty_chunk_headers :: \<open>netty_headers \<Rightarrow> netty_headers\<close> where
  \<open>es_empty_chunk_headers hs =
    netty_headers_remove hs netty_header_name_transfer_encoding @
      map (\<lambda>v. (netty_header_name_transfer_encoding, v))
        (filter (\<lambda>v. \<not> netty_content_equals_ignore_case v ''chunked'') (netty_headers_get_all hs netty_header_name_transfer_encoding))\<close>

definition es_empty_chunk_step :: \<open>(nat \<times> netty_http_request) option \<Rightarrow> es_step_tagged \<Rightarrow> (nat \<times> netty_http_request) option \<times> es_step_tagged list\<close> where
  \<open>es_empty_chunk_step held t =
    (case snd t of
       Netty_http_request_object r \<Rightarrow>
         (if netty_req_result r = Netty_decoder_success \<and> netty_is_transfer_encoding_chunked (netty_req_headers r)
          then (Some (fst t, r), []) else (None, [t]))
     | Netty_http_content_object _ \<Rightarrow>
         (case held of Some (j, r) \<Rightarrow> (None, [(j, Netty_http_request_object r), t]) | None \<Rightarrow> (None, [t]))
     | Netty_last_http_content_object d _ _ \<Rightarrow>
         (case held of
            Some (j, r) \<Rightarrow>
              (None, [(j, Netty_http_request_object (if d = [] then r\<lparr> netty_req_headers := es_empty_chunk_headers (netty_req_headers r) \<rparr> else r)), t])
          | None \<Rightarrow> (None, [t])))\<close>

subsection \<open>Netty4HttpPipeliningHandler and the body stream\<close>

text \<open>
  [Netty4HttpPipeliningHandler.java:123-153, Netty4HttpRequestBodyStream.java:74-95]
  @{verbatim \<open>            if (msg instanceof HttpRequest request) {
                if (request.decoderResult().isFailure()) { ... netty4HttpRequest = new Netty4HttpRequest(readSequence++, request, nonError, scheme); }
                else { var contentStream = new Netty4HttpRequestBodyStream(...); currentRequestStream = contentStream;
                       netty4HttpRequest = new Netty4HttpRequest(readSequence++, request, contentStream, scheme); }
                handlePipelinedRequest(ctx, netty4HttpRequest);
            } else { currentRequestStream.handleNettyContent((HttpContent) msg); }
            ... finally { if (msg instanceof LastHttpContent) { currentRequestStream = null; } ... }\<close>}
  @{verbatim \<open>handleNettyContent\<close>} computes @{verbatim \<open>var isLast = httpContent instanceof LastHttpContent;\<close>} and calls @{verbatim \<open>handler.onNext(buf, isLast)\<close>}.
  State: whether a body stream is open. A failed head gives @{text Es_bad_request} (@{verbatim \<open>dispatchBadRequest\<close>}, AbstractHttpServerTransport.java:526, 532), which is not a request dispatch; it closes the
  model's stream (Java leaves @{verbatim \<open>currentRequestStream\<close>} alone; the decoder emits nothing after a failed head, so no content can observe the difference). Content with no open stream is dropped
  (Java: assertion failure or a @{verbatim \<open>NullPointerException\<close>} that closes the channel; the decoder's output has none).
  Assumed fix ES-AF1 (@{text es_fix_failed_last}): a last content with a failure result is reported as @{text Es_body_failed}, never as the completion marker.
\<close>

definition es_pipelining_step :: \<open>es_cfg \<Rightarrow> bool \<Rightarrow> es_step_tagged \<Rightarrow> bool \<times> es_event list\<close> where
  \<open>es_pipelining_step cfg op t =
    (case snd t of
       Netty_http_request_object r \<Rightarrow>
         (case netty_req_result r of
            Netty_decoder_failure e \<Rightarrow> (False, [Es_bad_request (fst t) e])
          | Netty_decoder_success \<Rightarrow> (True, [Es_dispatch (fst t) r]))
     | Netty_http_content_object d \<Rightarrow> (if op then (op, [Es_body (fst t) d False]) else (op, []))
     | Netty_last_http_content_object d _ res \<Rightarrow>
         (False,
          (if op then
             (case res of
                Netty_decoder_failure e \<Rightarrow> (if es_fix_failed_last cfg then [Es_body_failed (fst t) e] else [Es_body (fst t) d True])
              | Netty_decoder_success \<Rightarrow> [Es_body (fst t) d True])
           else [])))\<close>

subsection \<open>The pipeline\<close>

record es_state =
  es_message_count :: nat
  es_decompressor_state :: bool
  es_content_size_state :: \<open>bool \<times> nat\<close>
  es_empty_chunk_state :: \<open>(nat \<times> netty_http_request) option\<close>
  es_pipelining_state :: bool

definition es_init :: es_state where
  \<open>es_init = \<lparr> es_message_count = 0, es_decompressor_state = False, es_content_size_state = (False, 0), es_empty_chunk_state = None, es_pipelining_state = False \<rparr>\<close>

definition es_tag_events :: \<open>nat \<Rightarrow> netty_http_object \<Rightarrow> nat \<times> es_step_tagged\<close> where
  \<open>es_tag_events n obj = (case obj of Netty_http_request_object _ \<Rightarrow> (Suc n, (n, obj)) | _ \<Rightarrow> (n, (n - 1, obj)))\<close>

definition es_step :: \<open>es_cfg \<Rightarrow> es_state \<Rightarrow> netty_http_object \<Rightarrow> es_state \<times> es_event list\<close> where
  \<open>es_step cfg st obj =
    (case es_tag_events (es_message_count st) obj of (n', t) \<Rightarrow>
      (case es_decompressor_step (es_decompressor_state st) t of (dc', o1, e1) \<Rightarrow>
        (case (case o1 of None \<Rightarrow> (es_content_size_state st, None, []) | Some x \<Rightarrow> es_content_size_step cfg (es_content_size_state st) x) of (cs', o2, e2) \<Rightarrow>
          (case (case o2 of None \<Rightarrow> (es_empty_chunk_state st, []) | Some x \<Rightarrow> es_empty_chunk_step (es_empty_chunk_state st) x) of (ec', o3) \<Rightarrow>
            (case es_apply_handler (es_pipelining_step cfg) (es_pipelining_state st) o3 of (pl', e3) \<Rightarrow>
              (\<lparr> es_message_count = n', es_decompressor_state = dc', es_content_size_state = cs', es_empty_chunk_state = ec', es_pipelining_state = pl' \<rparr>, e1 @ e2 @ e3))))))\<close>

definition es_run :: \<open>es_cfg \<Rightarrow> netty_http_object list \<Rightarrow> es_event list\<close> where
  \<open>es_run cfg objs = snd (es_apply_handler (es_step cfg) es_init objs)\<close>

definition es_events :: \<open>es_cfg \<Rightarrow> string list \<Rightarrow> bool \<Rightarrow> es_event list\<close> where
  \<open>es_events cfg segs input_closed = es_run cfg (decode_reads es_decoder_config segs input_closed)\<close>

subsection \<open>Derived notions for the statements\<close>

definition es_data :: \<open>es_event list \<Rightarrow> nat \<Rightarrow> string\<close> where
  \<open>es_data evs i = concat (map (\<lambda>e. case e of Es_body j d _ \<Rightarrow> (if j = i then d else []) | _ \<Rightarrow> []) evs)\<close>

definition es_complete :: \<open>es_event list \<Rightarrow> nat \<Rightarrow> bool\<close> where
  \<open>es_complete evs i \<longleftrightarrow> (\<exists>d. Es_body i d True \<in> set evs)\<close>

text \<open>
  @{text \<open>es_head_edit h0 h\<close>}: @{text h} is the head @{text h0} of the decoder after ES's edits: the same request line and decoder result; all fields other than
  @{verbatim \<open>Expect\<close>} and @{verbatim \<open>Transfer-Encoding\<close>} are unchanged and in the same order; there is no @{verbatim \<open>Expect\<close>} field any more; each @{verbatim \<open>Transfer-Encoding\<close>} field
  of @{text h} has the value of a field of @{text h0}.
\<close>

definition es_edit_free :: \<open>netty_header_name \<times> netty_header_value \<Rightarrow> bool\<close> where
  \<open>es_edit_free nv \<longleftrightarrow> \<not> es_is_te (fst nv) \<and> \<not> es_is_expect (fst nv)\<close>

definition es_head_edit :: \<open>netty_http_request \<Rightarrow> netty_http_request \<Rightarrow> bool\<close> where
  \<open>es_head_edit h0 h \<longleftrightarrow>
    netty_req_line h = netty_req_line h0 \<and> netty_req_result h = netty_req_result h0 \<and> netty_req_full h = netty_req_full h0 \<and>
    filter es_edit_free (netty_req_headers h) = filter es_edit_free (netty_req_headers h0) \<and>
    (\<forall>nv \<in> set (netty_req_headers h). \<not> es_is_expect (fst nv)) \<and>
    (\<forall>nv \<in> set (netty_req_headers h). es_is_te (fst nv) \<longrightarrow> (\<exists>n0. es_is_te n0 \<and> (n0, snd nv) \<in> set (netty_req_headers h0)))\<close>

subsection \<open>Examples\<close>

abbreviation es_cfg_ex :: es_cfg where
  \<open>es_cfg_ex \<equiv> \<lparr> es_max_content = 1000, es_fix_failed_last = True \<rparr>\<close>

abbreviation es_cfg_shipped :: es_cfg where
  \<open>es_cfg_shipped \<equiv> \<lparr> es_max_content = 1000, es_fix_failed_last = False \<rparr>\<close>

definition es_summary :: \<open>es_event list \<Rightarrow> string list\<close> where
  \<open>es_summary evs = map (\<lambda>e. case e of
      Es_dispatch i h \<Rightarrow> ''D'' @ netty_decimal_of_nat i @ '' '' @ netty_rl_method (netty_req_line h)
    | Es_bad_request i _ \<Rightarrow> ''B'' @ netty_decimal_of_nat i
    | Es_body i d b \<Rightarrow> ''C'' @ netty_decimal_of_nat i @ (if b then ''L'' else '' '') @ d
    | Es_body_failed i _ \<Rightarrow> ''F'' @ netty_decimal_of_nat i
    | Es_reject i \<Rightarrow> ''R'' @ netty_decimal_of_nat i
    | Es_altered i \<Rightarrow> ''A'' @ netty_decimal_of_nat i) evs\<close>

lemma es_example_get:
  \<open>es_summary (es_events es_cfg_ex [''GET / HTTP/1.1'' @ crlf_s @ ''Host: a'' @ crlf_s @ crlf_s] False) = [''D0 GET'', ''C0L'']\<close>
  by eval

lemma es_example_post_content_length:
  \<open>es_summary (es_events es_cfg_ex [''POST /p HTTP/1.1'' @ crlf_s @ ''Content-Length: 3'' @ crlf_s @ crlf_s @ ''a'', ''bc''] False) =
    [''D0 POST'', ''C0 a'', ''C0Lbc'']\<close>
  by eval

lemma es_example_chunked_dispatched_at_first_content:
  \<open>es_summary (es_events es_cfg_ex [''POST /p HTTP/1.1'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s] False) = []\<close>
  \<open>es_summary (es_events es_cfg_ex [''POST /p HTTP/1.1'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''3'' @ crlf_s @ ''abc'' @ crlf_s @ ''0'' @ crlf_s @ crlf_s] False) =
    [''D0 POST'', ''C0 abc'', ''C0L'']\<close>
  by eval+

lemma es_example_pipelined:
  \<open>es_summary (es_events es_cfg_ex [''GET /a HTTP/1.1'' @ crlf_s @ crlf_s @ ''GET /b HTTP/1.1'' @ crlf_s @ crlf_s] False) =
    [''D0 GET'', ''C0L'', ''D1 GET'', ''C1L'']\<close>
  by eval

lemma es_example_bad_head:
  \<open>es_summary (es_events es_cfg_ex [''GET /a HTTP/1.1'' @ crlf_s @ crlf_s @ ''GET /b HTTP/1.2'' @ crlf_s @ crlf_s @ ''GET /c HTTP/1.1'' @ crlf_s @ crlf_s] False) =
    [''D0 GET'', ''C0L'', ''B1'']\<close>
  by eval

lemma es_example_incomplete_body:
  \<open>es_summary (es_events es_cfg_ex [''POST /p HTTP/1.1'' @ crlf_s @ ''Content-Length: 5'' @ crlf_s @ crlf_s @ ''ab''] False) = [''D0 POST'', ''C0 ab'']\<close>
  by eval

lemma es_example_expect_other_rejected:
  \<open>es_summary (es_events es_cfg_ex [''POST /p HTTP/1.1'' @ crlf_s @ ''Expect: foo'' @ crlf_s @ ''Content-Length: 1'' @ crlf_s @ crlf_s @ ''a''
      @ ''GET /b HTTP/1.1'' @ crlf_s @ crlf_s] False) = [''R0'', ''D1 GET'', ''C1L'']\<close>
  by eval

lemma es_example_oversized:
  \<open>es_summary (es_events \<lparr> es_max_content = 2, es_fix_failed_last = True \<rparr> [''POST /p HTTP/1.1'' @ crlf_s @ ''Content-Length: 3'' @ crlf_s @ crlf_s @ ''abc''] False) = [''R0'']\<close>
  by eval

text \<open>
  The defect of Q1. @{text \<open>POST / HTTP/1.1, Transfer-Encoding: chunked, empty line, ZZ CRLF\<close>} is malformed under the profile. As shipped, ES dispatches POST with a complete, empty body; with
  the assumed fix it is reported as a failed body.
\<close>

lemma es_shipped_defect_example:
  \<open>es_summary (es_events es_cfg_shipped [''POST / HTTP/1.1'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''ZZ'' @ crlf_s] False) = [''D0 POST'', ''C0L'']\<close>
  \<open>es_summary (es_events es_cfg_ex [''POST / HTTP/1.1'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''ZZ'' @ crlf_s] False) = [''D0 POST'', ''F0'']\<close>
  \<open>es_summary (es_events es_cfg_shipped [''POST / HTTP/1.1'' @ crlf_s @ ''Transfer-Encoding: chunked'' @ crlf_s @ crlf_s @ ''3'' @ crlf_s @ ''abc'' @ crlf_s @ ''ZZ'' @ crlf_s] False) =
    [''D0 POST'', ''C0 abc'', ''C0L'']\<close>
  by eval+

end
