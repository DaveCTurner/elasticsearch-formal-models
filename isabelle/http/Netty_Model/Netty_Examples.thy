theory Netty_Examples
  imports Netty_Http_Object_Decoder
begin

section \<open>Examples: the expectations of Netty's own tests, and the assumed fixes\<close>

text \<open>
  Executable examples for the decoder model. The first part reproduces expectations of @{verbatim \<open>HttpRequestDecoderTest\<close>}
  (@{verbatim \<open>codec-http/src/test/java/io/netty/handler/codec/http/HttpRequestDecoderTest.java\<close>}, Netty 4.1.142.Final); each
  example names the test that it reproduces. The tests run the decoder in an @{verbatim \<open>EmbeddedChannel\<close>}; here the input is decoded by
  @{text netty_decode_segments} or @{text netty_decode_whole_buffer}, with the record @{text netty_no_assumed_fixes} (Netty as shipped) and
  the default configuration (@{verbatim \<open>new HttpRequestDecoder()\<close>}), unless the test configures the decoder, in which case the
  configuration is given in the example. The second part shows, for each assumed fix, an input that the decoder as shipped decodes differently
  from the decoder with the fix.

  The results are compared on the objects that the decoder emits. The exception of a failed decoder result is compared by its constructor.
\<close>

subsection \<open>Helpers\<close>

definition netty_ex_crlf :: string where
  \<open>netty_ex_crlf = [CHR 0x0D, CHR 0x0A]\<close>

text \<open>A message as a list of lines, each terminated by CR LF. The empty string is the empty line that ends a section.\<close>

definition netty_ex_lines :: \<open>string list \<Rightarrow> string\<close> where
  \<open>netty_ex_lines ls = concat (map (\<lambda>l. l @ netty_ex_crlf) ls)\<close>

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

definition netty_ex_body_of :: \<open>netty_http_object \<Rightarrow> string\<close> where
  \<open>netty_ex_body_of obj =
    (case obj of
       Netty_http_content_object s \<Rightarrow> s
     | Netty_last_http_content_object s _ _ \<Rightarrow> s
     | Netty_http_request_object _ \<Rightarrow> [])\<close>

definition netty_ex_is_failed :: \<open>netty_http_object \<Rightarrow> bool\<close> where
  \<open>netty_ex_is_failed obj = (netty_ex_failure obj \<noteq> None)\<close>

definition netty_ex_is_illegal_argument :: \<open>netty_http_object \<Rightarrow> bool\<close> where
  \<open>netty_ex_is_illegal_argument obj =
    (case netty_ex_failure obj of Some (Illegal_argument_exception _) \<Rightarrow> True | _ \<Rightarrow> False)\<close>

definition netty_ex_is_number_format :: \<open>netty_http_object \<Rightarrow> bool\<close> where
  \<open>netty_ex_is_number_format obj =
    (case netty_ex_failure obj of Some (Number_format_exception _) \<Rightarrow> True | _ \<Rightarrow> False)\<close>

text \<open>
  A summary of the output that does not depend on how the body is cut into content objects: the first object (the request), the
  concatenation of the bodies and the failures.
\<close>

definition netty_ex_summary :: \<open>netty_http_object list \<Rightarrow> netty_http_object list \<times> string \<times> netty_exception list\<close> where
  \<open>netty_ex_summary objs =
    (take 1 objs, concat (map netty_ex_body_of objs),
     concat (map (\<lambda>obj. case netty_ex_failure obj of None \<Rightarrow> [] | Some e \<Rightarrow> [e]) objs))\<close>

abbreviation netty_ex_run_shipped :: \<open>string \<Rightarrow> bool \<Rightarrow> netty_http_object list\<close> where
  \<open>netty_ex_run_shipped input input_closed \<equiv>
    netty_decode_whole_buffer netty_no_assumed_fixes netty_default_decoder_config input input_closed\<close>

abbreviation netty_ex_run_fixed :: \<open>string \<Rightarrow> bool \<Rightarrow> netty_http_object list\<close> where
  \<open>netty_ex_run_fixed input input_closed \<equiv>
    netty_decode_whole_buffer netty_all_assumed_fixes netty_default_decoder_config input input_closed\<close>

abbreviation netty_ex_run_segments :: \<open>string list \<Rightarrow> bool \<Rightarrow> netty_http_object list\<close> where
  \<open>netty_ex_run_segments segs input_closed \<equiv>
    netty_decode_segments netty_no_assumed_fixes netty_default_decoder_config segs input_closed\<close>

text \<open>
  The helper function of the test class: @{verbatim \<open>testInvalidHeaders0\<close>} decodes the input and expects the first object to be an
  @{verbatim \<open>HttpRequest\<close>} whose decoder result is a failure with an @{verbatim \<open>IllegalArgumentException\<close>}.
\<close>

definition netty_ex_invalid_headers :: \<open>netty_decoder_config \<Rightarrow> string \<Rightarrow> bool\<close> where
  \<open>netty_ex_invalid_headers config input =
    (case netty_decode_whole_buffer netty_no_assumed_fixes config input False of
       Netty_http_request_object r # _ \<Rightarrow>
         (case netty_req_result r of Netty_decoder_failure (Illegal_argument_exception _) \<Rightarrow> True | _ \<Rightarrow> False)
     | _ \<Rightarrow> False)\<close>

abbreviation netty_ex_invalid_headers_default :: \<open>string \<Rightarrow> bool\<close> where
  \<open>netty_ex_invalid_headers_default input \<equiv> netty_ex_invalid_headers netty_default_decoder_config input\<close>

definition netty_ex_one_byte_segments :: \<open>string \<Rightarrow> string list\<close> where
  \<open>netty_ex_one_byte_segments s = map (\<lambda>c. [c]) s\<close>

definition netty_ex_two_way_cuts :: \<open>string \<Rightarrow> string list list\<close> where
  \<open>netty_ex_two_way_cuts s = map (\<lambda>i. [take i s, drop i s]) [0..<Suc (length s)]\<close>

subsection \<open>Whole request at once and in several steps\<close>

text \<open>
  The request of the fixtures @{verbatim \<open>CONTENT_CRLF_DELIMITERS\<close>}, @{verbatim \<open>CONTENT_LF_DELIMITERS\<close>} and
  @{verbatim \<open>CONTENT_MIXED_DELIMITERS\<close>}: the legacy WebSocket handshake with @{verbatim \<open>Content-Length: 8\<close>} and the body
  @{verbatim \<open>12345678\<close>}.
\<close>

definition netty_ex_websocket_head :: \<open>string \<Rightarrow> string \<Rightarrow> string\<close> where
  \<open>netty_ex_websocket_head d1 d2 =
    ''GET /some/path?foo=bar&wibble=eek HTTP/1.1'' @ netty_ex_crlf @
    ''Upgrade: WebSocket'' @ d2 @ ''Connection: Upgrade'' @ d1 @ ''Host: localhost'' @ d2 @ ''Accept: */*'' @ d1 @
    ''Origin: http://localhost:8080'' @ d1 @ ''Sec-WebSocket-Key1: 10  28 8V7 8 48     0'' @ d2 @
    ''Sec-WebSocket-Key2: 8 Xt754O3Q3QW 0   _60'' @ d1 @ ''Content-Length: 8'' @ d2 @ netty_ex_crlf\<close>

definition netty_ex_websocket_headers :: netty_headers where
  \<open>netty_ex_websocket_headers =
    [netty_ex_header ''Upgrade'' ''WebSocket'', netty_ex_header ''Connection'' ''Upgrade'',
     netty_ex_header ''Host'' ''localhost'', netty_ex_header ''Accept'' ''*/*'',
     netty_ex_header ''Origin'' ''http://localhost:8080'',
     netty_ex_header ''Sec-WebSocket-Key1'' ''10  28 8V7 8 48     0'',
     netty_ex_header ''Sec-WebSocket-Key2'' ''8 Xt754O3Q3QW 0   _60'', netty_ex_header ''Content-Length'' ''8'']\<close>

definition netty_ex_websocket_crlf :: string where
  \<open>netty_ex_websocket_crlf = netty_ex_websocket_head netty_ex_crlf netty_ex_crlf @ ''12345678''\<close>

definition netty_ex_websocket_lf :: string where
  \<open>netty_ex_websocket_lf = netty_ex_websocket_head [CHR 0x0A] [CHR 0x0A] @ ''12345678''\<close>

definition netty_ex_websocket_mixed :: string where
  \<open>netty_ex_websocket_mixed = netty_ex_websocket_head [CHR 0x0A] netty_ex_crlf @ ''12345678''\<close>

definition netty_ex_websocket_request :: \<open>string \<Rightarrow> netty_http_object\<close> where
  \<open>netty_ex_websocket_request _ =
    netty_ex_request ''GET'' ''/some/path?foo=bar&wibble=eek'' netty_http_1_1 netty_ex_websocket_headers\<close>

text \<open>
  testDecodeWholeRequestAtOnceCRLFDelimiters: the request and then the body as the last content. (The test also checks that the
  eight header names are distinct; the model keeps the header list in order.)
\<close>

lemma \<open>netty_ex_run_shipped netty_ex_websocket_crlf False =
    [netty_ex_websocket_request '''', Netty_last_http_content_object ''12345678'' [] Netty_decoder_success]\<close>
  unfolding netty_ex_websocket_crlf_def netty_ex_websocket_head_def netty_ex_websocket_request_def
  by eval

text \<open>
  testDecodeWholeRequestAtOnceLFDelimiters and testDecodeWholeRequestAtOnceMixedDelimiters: the tests run with
  @{verbatim \<open>strictLineParsing\<close>} false and accept bare LF.
\<close>

abbreviation netty_ex_lenient_config :: netty_decoder_config where
  \<open>netty_ex_lenient_config \<equiv> netty_default_decoder_config\<lparr> netty_config_strict_line_parsing := False \<rparr>\<close>

lemma \<open>netty_decode_whole_buffer netty_no_assumed_fixes netty_ex_lenient_config netty_ex_websocket_lf False =
    [netty_ex_websocket_request '''', Netty_last_http_content_object ''12345678'' [] Netty_decoder_success]\<close>
  unfolding netty_ex_websocket_lf_def netty_ex_websocket_head_def netty_ex_websocket_request_def
  by eval

lemma \<open>netty_decode_whole_buffer netty_no_assumed_fixes netty_ex_lenient_config netty_ex_websocket_mixed False =
    [netty_ex_websocket_request '''', Netty_last_http_content_object ''12345678'' [] Netty_decoder_success]\<close>
  unfolding netty_ex_websocket_mixed_def netty_ex_websocket_head_def netty_ex_websocket_request_def
  by eval

text \<open>
  testDecodeWholeRequestAtOnceFailesWithLFDelimiters and testDecodeWholeRequestAtOnceFailsWithMixedDelimiters: with strict
  line parsing (the default) the request has a decoder failure @{verbatim \<open>InvalidLineSeparatorException\<close>} and no more objects follow.
\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped netty_ex_websocket_lf False) = [Some Invalid_line_separator_exception]\<close>
  unfolding netty_ex_websocket_lf_def netty_ex_websocket_head_def by eval

lemma \<open>map netty_ex_failure (netty_ex_run_shipped netty_ex_websocket_mixed False) = [Some Invalid_line_separator_exception]\<close>
  unfolding netty_ex_websocket_mixed_def netty_ex_websocket_head_def by eval

text \<open>
  testDecodeWholeRequestInMultipleStepsCRLFDelimiters: the head is written in fragments of every size, then the body one byte
  at a time. The head arrives as one request; each body byte is its own content object, the last one is the last content
  (the first example: fragments of size 1 for the whole message; the second: all two-way cuts of the head).
\<close>

lemma \<open>netty_ex_run_segments (netty_ex_one_byte_segments netty_ex_websocket_crlf) False =
    netty_ex_websocket_request '''' # map (\<lambda>c. Netty_http_content_object [c]) (butlast ''12345678'') @
      [Netty_last_http_content_object ''8'' [] Netty_decoder_success]\<close>
  unfolding netty_ex_websocket_crlf_def netty_ex_websocket_head_def netty_ex_websocket_request_def netty_ex_one_byte_segments_def
  by eval

lemma \<open>list_all (\<lambda>segs. netty_ex_summary (netty_ex_run_segments segs False) =
                       netty_ex_summary (netty_ex_run_shipped netty_ex_websocket_crlf False))
    (netty_ex_two_way_cuts netty_ex_websocket_crlf)\<close>
  unfolding netty_ex_websocket_crlf_def netty_ex_websocket_head_def netty_ex_two_way_cuts_def netty_ex_summary_def
  by eval

text \<open>
  testDecodeWholeRequestInMultipleStepsFailsWithLFDelimiters: with strict line parsing the failure does not depend on the cutting,
  here byte by byte.
\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_segments (netty_ex_one_byte_segments netty_ex_websocket_lf) False) =
    [Some Invalid_line_separator_exception]\<close>
  unfolding netty_ex_websocket_lf_def netty_ex_websocket_head_def netty_ex_one_byte_segments_def by eval

subsection \<open>Headers\<close>

text \<open>testMultiLineHeader: a continuation line is appended to the value with one SP, whatever the leading white space.\<close>

lemma \<open>map netty_ex_headers_of
      (take 1 (netty_ex_run_shipped (netty_ex_lines [''GET /some/path HTTP/1.1'', ''Host: localhost'', ''MyTestHeader: part1'',
          ''              newLinePart2'', ''MyTestHeader2: part21'', [CHR 0x09] @ ''            newLinePart22'', '''']) False))
    = [[netty_ex_header ''Host'' ''localhost'', netty_ex_header ''MyTestHeader'' ''part1 newLinePart2'',
        netty_ex_header ''MyTestHeader2'' ''part21 newLinePart22'']]\<close>
  unfolding netty_ex_lines_def netty_ex_header_def by eval

text \<open>testEmptyHeaderValue.\<close>

lemma \<open>map netty_ex_headers_of
      (take 1 (netty_ex_run_shipped (netty_ex_lines [''GET /some/path HTTP/1.1'', ''Host: localhost'', ''EmptyHeader:'', '''']) False))
    = [[netty_ex_header ''Host'' ''localhost'', netty_ex_header ''EmptyHeader'' '''']]\<close>
  unfolding netty_ex_lines_def netty_ex_header_def by eval

text \<open>
  headerValuesMayBeBracketedByZeroOrMoreWhitespace: SP and HTAB around the value are removed; the request is followed by the empty last
  content.
\<close>

lemma \<open>netty_ex_run_shipped
      (netty_ex_lines [''GET / HTTP/1.1'', ''Host:example.com'', ''X-0-Header:  x0'', ''X-1-Header:'' @ [CHR 0x09] @ ''x1'',
         ''X-2-Header: '' @ [CHR 0x09] @ '' x2'', ''X-3-Header:x3'' @ [CHR 0x09] @ '' '', '''']) False =
    [netty_ex_request ''GET'' ''/'' netty_http_1_1
       [netty_ex_header ''Host'' ''example.com'', netty_ex_header ''X-0-Header'' ''x0'', netty_ex_header ''X-1-Header'' ''x1'',
        netty_ex_header ''X-2-Header'' ''x2'', netty_ex_header ''X-3-Header'' ''x3''],
     netty_empty_last_content]\<close>
  unfolding netty_ex_lines_def netty_ex_header_def by eval

text \<open>testOrderOfHeadersWithContentLength: the headers are kept in the order of the input.\<close>

lemma \<open>map (map fst) (map netty_ex_headers_of
      (take 1 (netty_ex_run_shipped (netty_ex_lines [''GET /some/path HTTP/1.1'', ''Host: example.com'', ''Content-Length: 5'',
          ''Connection: close'', ''''] @ ''hello'') False)))
    = [map netty_bytes_of_string [''Host'', ''Content-Length'', ''Connection'']]\<close>
  unfolding netty_ex_lines_def by eval

text \<open>testNormalRequestStillDecodes and testMessagesSplitBetweenMultipleBuffers (the second request is cut inside the name of a header).\<close>

lemma \<open>netty_ex_run_shipped (netty_ex_lines [''GET / HTTP/1.1'', ''Host: example.com'', '''']) False =
    [netty_ex_request ''GET'' ''/'' netty_http_1_1 [netty_ex_header ''Host'' ''example.com''], netty_empty_last_content]\<close>
  unfolding netty_ex_lines_def netty_ex_header_def by eval

lemma \<open>netty_ex_run_segments
      [netty_ex_lines [''GET /some/path HTTP/1.1'', ''Host: localhost1'', '''', ''GET /some/other/path HTTP/1.0''] @ ''Hos'',
       ''t: localhost2'' @ netty_ex_crlf @ ''content-length: 0'' @ netty_ex_crlf @ netty_ex_crlf] False =
    [netty_ex_request ''GET'' ''/some/path'' netty_http_1_1 [netty_ex_header ''Host'' ''localhost1''], netty_empty_last_content,
     netty_ex_request ''GET'' ''/some/other/path'' netty_http_1_0
       [netty_ex_header ''Host'' ''localhost2'', netty_ex_header ''content-length'' ''0''], netty_empty_last_content]\<close>
  unfolding netty_ex_lines_def netty_ex_header_def by eval

text \<open>
  testHeaderNameStartsWithControlChar1c, 1d, 1e, 1f, 0c and testHeaderNameEndsWithControlChar1c, 1d, 1e, 1f, 0c: a control
  octet at the start or the end of a header name fails the request with an @{verbatim \<open>IllegalArgumentException\<close>}.
\<close>

lemma \<open>list_all (\<lambda>c. netty_ex_invalid_headers_default
      (netty_ex_lines [''GET /some/path HTTP/1.1'', ''Host: netty.io'', c # ''Transfer-Encoding: chunked'', '''']))
    [CHR 0x1C, CHR 0x1D, CHR 0x1E, CHR 0x1F, CHR 0x0C]\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>list_all (\<lambda>c. netty_ex_invalid_headers_default
      (netty_ex_lines [''GET /some/path HTTP/1.1'', ''Host: netty.io'', ''Transfer-Encoding'' @ c # '': chunked'', '''']))
    [CHR 0x1C, CHR 0x1D, CHR 0x1E, CHR 0x1F, CHR 0x0C]\<close>
  unfolding netty_ex_lines_def by eval

text \<open>
  testWhitespace, testWhitespaceInTransferEncoding01, testWhitespaceInTransferEncoding02, testHeaderWithNoValueAndMissingColon,
  testLeadingWhitespaceInFirstHeaderName: whitespace before the colon, a line without colon, and a first header line that starts with HTAB.
\<close>

lemma \<open>netty_ex_invalid_headers_default
      (netty_ex_lines [''GET /some/path HTTP/1.1'', ''Transfer-Encoding : chunked'', ''Host: netty.io'', ''''])\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>netty_ex_invalid_headers_default
      (netty_ex_lines [''GET /some/path HTTP/1.1'', ''Transfer-Encoding : chunked'', ''Content-Length: 1'', ''Host: netty.io'', ''''] @ ''a'')\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>netty_ex_invalid_headers_default
      (''POST / HTTP/1.1'' @ ''Transfer-Encoding : chunked'' @ netty_ex_crlf @ ''Host: target.com'' @ ''Content-Length: 65'' @ netty_ex_crlf @
       netty_ex_crlf @ ''0'' @ netty_ex_crlf @ netty_ex_crlf @ ''GET /maliciousRequest HTTP/1.1'' @ netty_ex_crlf @
       ''Host: evilServer.com'' @ netty_ex_crlf @ ''Foo: x'')\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>netty_ex_invalid_headers_default
      (netty_ex_lines [''GET /some/path HTTP/1.1'', ''Content-Length: 0'', ''Host:'', ''netty.io'', ''''])\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>netty_ex_invalid_headers_default
      (netty_ex_lines [''POST / HTTP/1.1'', [CHR 0x09] @ ''Content-Length: 1'', ''''] @ ''X'')\<close>
  unfolding netty_ex_lines_def by eval

text \<open>
  testHeaderValueWithInvalidSuffix (CR, VT and FF at the end of a value) and testNulInInitialLine, testNulInVersionTokenIsRejected,
  testNulInMethodTokenIsRejected.
\<close>

lemma \<open>list_all (\<lambda>c. netty_ex_invalid_headers_default
      (netty_ex_lines [''GET / HTTP/1.1'', ''Host: whatever'', ''Test-Key: test-value'' @ [c], '''']))
    [CHR 0x0D, CHR 0x0B, CHR 0x0C]\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>netty_ex_invalid_headers_default (netty_ex_lines [''GET / HTTP/1.1'' @ [CHR 0x00], ''Host: whatever'', ''''])\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>netty_ex_invalid_headers_default (netty_ex_lines [''GET / '' @ [CHR 0x00] @ ''HTTP/1.1'', ''Host: whatever'', ''''])\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>netty_ex_invalid_headers_default (netty_ex_lines [''GET'' @ [CHR 0x00] @ '' / HTTP/1.1'', ''Host: whatever'', ''''])\<close>
  unfolding netty_ex_lines_def by eval

text \<open>
  testInvalidVersion: versions that are not @{verbatim \<open>HTTP/<digit>.<digit>\<close>} are rejected as shipped.
\<close>

lemma \<open>list_all (\<lambda>v. netty_ex_invalid_headers_default (netty_ex_lines [''GET / '' @ v, ''Host: whatever'', '''']))
    [''HTP/1.1'', ''HTTP'', ''HTTP/1x'', ''Something/1.1'', ''HTTP/1'', ''HTTP/1.11'', ''HTTP/11.1'', ''HTTP/A.1'', ''HTTP/1.B'']\<close>
  unfolding netty_ex_lines_def by eval

subsection \<open>Content-Length and Transfer-Encoding\<close>

text \<open>
  testMultipleContentLengthHeaders, testMultipleContentLengthHeaders2, testContentLengthHeaderWithCommaValue,
  testMultipleContentLengthHeadersWithFolding: several Content-Length values are rejected, also when one is on a continuation
  line, and also when they are equal in a comma list (duplicates are not allowed by default).
\<close>

lemma \<open>netty_ex_invalid_headers_default
      (netty_ex_lines [''GET /some/path HTTP/1.1'', ''Content-Length: 1'', ''Content-Length: 0'', ''''] @ ''b'')\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>netty_ex_invalid_headers_default
      (netty_ex_lines [''GET /some/path HTTP/1.1'', ''Content-Length: 1'', ''Connection: close'', ''Content-Length: 0'', ''''] @ ''b'')\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>netty_ex_invalid_headers_default (netty_ex_lines [''GET /some/path HTTP/1.1'', ''Content-Length: 1,1'', ''''] @ ''b'')\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>netty_ex_invalid_headers_default
      (netty_ex_lines [''POST / HTTP/1.1'', ''Host: example.com'', ''Connection: close'', ''Content-Length: 5'', ''Content-Length:'',
         [CHR 0x09] @ ''6'', ''''] @ ''123456'')\<close>
  unfolding netty_ex_lines_def by eval

text \<open>
  testInvalidTransferEncodingFraming: Transfer-Encoding values in which @{verbatim \<open>chunked\<close>} is not the final coding, or occurs twice, are rejected.
\<close>

definition netty_ex_te_request :: \<open>string list \<Rightarrow> string\<close> where
  \<open>netty_ex_te_request hs = netty_ex_lines ([''GET /some/path HTTP/1.1''] @ hs @ [''Host: netty.io'', ''''])\<close>

lemma \<open>list_all (\<lambda>hs. netty_ex_invalid_headers_default (netty_ex_te_request hs))
    [[''Transfer-Encoding: chunked, identity'', ''Content-Length: 1''],
     [''Transfer-Encoding: chunked'', ''Transfer-Encoding: gzip''],
     [''Transfer-Encoding: chunked, gzip,''],
     [''Transfer-Encoding: chunked, xchunked''],
     [''Transfer-Encoding: gzip''],
     [''Transfer-Encoding: chunked gzip'', ''Content-Length: 1''],
     [''Transfer-Encoding: chunked, chunked''],
     [''Transfer-Encoding: chunked, gzip, chunked''],
     [''Transfer-Encoding: chunked'', ''Transfer-Encoding: chunked''],
     [''Transfer-Encoding: Chunked, , CHUNKED,''],
     [''Transfer-Encoding: chunked;foo=bar'']]\<close>
  unfolding netty_ex_te_request_def netty_ex_lines_def by eval

text \<open>
  testChunkedLastInMultiLineTransferEncoding: chunked is last in the list of all the Transfer-Encoding fields; the request is accepted
  and keeps both fields.
\<close>

lemma \<open>list_all (\<lambda>hs.
      (case netty_ex_run_shipped (netty_ex_te_request hs @ ''0'' @ netty_ex_crlf @ netty_ex_crlf) False of
         [req, fin] \<Rightarrow> netty_ex_failure req = None \<and> netty_ex_failure fin = None
                          \<and> length (filter (\<lambda>h. fst h = netty_bytes_of_string ''Transfer-Encoding'') (netty_ex_headers_of req)) = 2
       | _ \<Rightarrow> False))
    [[''Transfer-Encoding: gzip'', ''Transfer-Encoding: chunked''],
     [''Transfer-Encoding: gzip'', ''Transfer-Encoding: chunked,''],
     [''Transfer-Encoding: chunked'', ''Transfer-Encoding: , '' @ [CHR 0x09] @ '','']]\<close>
  unfolding netty_ex_te_request_def netty_ex_lines_def by eval

text \<open>
  testChunkedNotLastInTransferEncodingHttp10WithRfc9112Disabled and ...NonNoOpEncoding: with @{verbatim \<open>useRfc9112TransferEncoding\<close>} false,
  @{verbatim \<open>chunked\<close>} that is not last is still rejected on HTTP/1.0.
\<close>

lemma \<open>list_all (\<lambda>te. netty_ex_invalid_headers (netty_default_decoder_config\<lparr> netty_config_use_rfc9112_transfer_encoding := False \<rparr>)
      (netty_ex_lines [''GET /some/path HTTP/1.0'', te, ''Content-Length: 1'', ''Host: netty.io'', ''''] @ ''a''))
    [''Transfer-Encoding: chunked, identity'', ''Transfer-Encoding: chunked, gzip'']\<close>
  unfolding netty_ex_lines_def by eval

text \<open>
  testContentLengthAndTransferEncodingHeadersWithVerticalTab and ...WithCR: a VT or CR between the colon and the value of the
  Transfer-Encoding is rejected (the request has Content-Length and could otherwise be framed two ways).
\<close>

lemma \<open>list_all (\<lambda>sep. list_all (\<lambda>extra. netty_ex_invalid_headers_default
      (netty_ex_lines [''POST / HTTP/1.1'', ''Host: example.com'', ''Connection: close'', ''Content-Length: 9'',
         ''Transfer-Encoding:'' @ sep # ''chunked'', ''''] @ extra @ ''something'' @ netty_ex_crlf @ netty_ex_crlf))
      ['''', ''0'' @ netty_ex_crlf @ netty_ex_crlf])
    [CHR 0x0B, CHR 0x0D]\<close>
  unfolding netty_ex_lines_def by eval

text \<open>
  testContentLengthHeaderAndChunkedHttp11 and testContentLengthHeaderAndChunkedHttp10: Content-Length together with
  Transfer-Encoding: chunked is rejected, with @{verbatim \<open>ContentLengthNotAllowedException\<close>} on HTTP/1.1 and
  @{verbatim \<open>TransferEncodingNotAllowedException\<close>} on HTTP/1.0.
\<close>

lemma \<open>map netty_ex_failure
      (take 1 (netty_ex_run_shipped (netty_ex_lines [''POST / HTTP/1.1'', ''Host: example.com'', ''Connection: close'', ''Content-Length: 5'',
          ''Transfer-Encoding: chunked'', ''''] @ ''0'' @ netty_ex_crlf @ netty_ex_crlf) False))
    = [Some Content_length_not_allowed_exception]\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>map netty_ex_failure
      (take 1 (netty_ex_run_shipped (netty_ex_lines [''POST / HTTP/1.0'', ''Host: example.com'', ''Connection: close'', ''Content-Length: 5'',
          ''Transfer-Encoding: chunked'', ''''] @ ''0'' @ netty_ex_crlf @ netty_ex_crlf) False))
    = [Some Transfer_encoding_not_allowed_exception]\<close>
  unfolding netty_ex_lines_def by eval

text \<open>
  testContentLengthHeaderAndChunkedHttp11RFC7230: with @{verbatim \<open>useRfc9112TransferEncoding\<close>} false the Content-Length is removed, @{verbatim \<open>Connection: close\<close>} is
  added (@{verbatim \<open>HttpUtil.setKeepAlive(message, false)\<close>}, HttpObjectDecoder.java:995-997) and the request is accepted as chunked.
\<close>

lemma \<open>(case netty_decode_whole_buffer netty_no_assumed_fixes
          (netty_default_decoder_config\<lparr> netty_config_use_rfc9112_transfer_encoding := False \<rparr>)
          (netty_ex_lines [''POST / HTTP/1.1'', ''Host: example.com'', ''Content-Length: 5'', ''Transfer-Encoding: chunked'', ''''] @
             ''0'' @ netty_ex_crlf @ netty_ex_crlf) False of
        Netty_http_request_object r # rest \<Rightarrow>
          netty_req_result r = Netty_decoder_success \<and> netty_req_headers r = [netty_ex_header ''Host'' ''example.com'',
            netty_ex_header ''Transfer-Encoding'' ''chunked'', netty_ex_header ''connection'' ''close''] \<and> map netty_ex_failure rest = [None]
      | _ \<Rightarrow> False)\<close>
  unfolding netty_ex_lines_def netty_ex_header_def by eval

text \<open>A request with Content-Length and a body: the body is the last content. testHttpMessageDecoderResult (the body of the request).\<close>

lemma \<open>netty_ex_run_shipped (netty_ex_lines [''PUT /some/path HTTP/1.1'', ''Content-Length: 11'', ''Connection: close'', ''''] @ ''Lorem ipsum'') False =
    [netty_ex_request ''PUT'' ''/some/path'' netty_http_1_1 [netty_ex_header ''Content-Length'' ''11'', netty_ex_header ''Connection'' ''close''],
     Netty_last_http_content_object ''Lorem ipsum'' [] Netty_decoder_success]\<close>
  unfolding netty_ex_lines_def netty_ex_header_def by eval

text \<open>
  test100Continue: a request that announces a body that is never sent yields only the request (the Expect header is not
  interpreted by the decoder); the test then resets the decoder, which the model does not have.
\<close>

lemma \<open>length (netty_ex_run_shipped (netty_ex_lines [''PUT /file HTTP/1.1'', ''Expect: 100-continue'', ''Content-Length: 1048576000'', '''']) False) = 1\<close>
  unfolding netty_ex_lines_def by eval

text \<open>
  testExpectationFailedAfterPartialFixedLengthBodyDoesNotSmuggleBody (without the event, which the model does not have): the
  bytes that follow the partial body are body, not a new request.
\<close>

lemma \<open>list_all (\<lambda>obj. case obj of Netty_http_request_object _ \<Rightarrow> False | _ \<Rightarrow> True)
      (tl (netty_ex_run_shipped
        (netty_ex_lines [''POST / HTTP/1.1'', ''Host: target'', ''Expect: 100-continue'', ''Content-Length: 41'', ''''] @ ''XXXX'' @
         netty_ex_lines [''GET /admin HTTP/1.1'', ''Host: target'', '''']) False))\<close>
  unfolding netty_ex_lines_def by eval

subsection \<open>Trailers and chunks\<close>

definition netty_ex_chunked_head :: string where
  \<open>netty_ex_chunked_head = netty_ex_lines [''POST / HTTP/1.1'', ''Host: localhost'', ''Transfer-Encoding: chunked'', '''']\<close>

text \<open>
  testSingleTrailingHeader, testMultiLineTrailingHeader (obs-fold in a trailer is joined, as shipped), testForbiddenTrailingHeadersAreDropped.
\<close>

lemma \<open>netty_ex_run_shipped (netty_ex_chunked_head @ netty_ex_lines [''5'', ''hello'', ''0'', ''X-Checksum: abc123'', '''']) False =
    [netty_ex_request ''POST'' ''/'' netty_http_1_1 [netty_ex_header ''Host'' ''localhost'', netty_ex_header ''Transfer-Encoding'' ''chunked''],
     Netty_http_content_object ''hello'',
     Netty_last_http_content_object [] [netty_ex_header ''X-Checksum'' ''abc123''] Netty_decoder_success]\<close>
  unfolding netty_ex_chunked_head_def netty_ex_lines_def netty_ex_header_def by eval

lemma \<open>last (netty_ex_run_shipped (netty_ex_chunked_head @ netty_ex_lines [''5'', ''hello'', ''0'', ''X-Long: part1'', ''        part2'',
        [CHR 0x09, CHR 0x09, CHR 0x09] @ ''  part3'', ''X-Short: value'', '''']) False) =
    Netty_last_http_content_object [] [netty_ex_header ''X-Long'' ''part1 part2 part3'', netty_ex_header ''X-Short'' ''value''] Netty_decoder_success\<close>
  unfolding netty_ex_chunked_head_def netty_ex_lines_def netty_ex_header_def by eval

lemma \<open>last (netty_ex_run_shipped (netty_ex_chunked_head @ netty_ex_lines [''5'', ''hello'', ''0'', ''Content-Length: 5'', ''Transfer-Encoding: chunked'',
        ''X-Custom: keep'', ''Trailer: X-Checksum'', '''']) False) =
    Netty_last_http_content_object [] [netty_ex_header ''X-Custom'' ''keep''] Netty_decoder_success\<close>
  unfolding netty_ex_chunked_head_def netty_ex_lines_def netty_ex_header_def by eval

text \<open>
  mustParsedChunkExtensionsWithQuotedStrings, mustParseMultipleChunkExtensionsWithTokenValues: valid chunk extensions are accepted.
  (mustParseChunkExtensionsWithQuotedStringsAndEscapes has no @{verbatim \<open>@Test\<close>} annotation in the source and is not run by Netty.)
\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped (netty_ex_chunked_head @ netty_ex_lines [''1;a=";'' @ [CHR 0x09] @ ''"'', ''Y'', ''0'', '''']) False)
    = [None, None, None]\<close>
  unfolding netty_ex_chunked_head_def netty_ex_lines_def by eval

lemma \<open>map netty_ex_failure (netty_ex_run_shipped (netty_ex_chunked_head @ netty_ex_lines [''1;name1=val1;name2=val2'', ''Y'', ''0'', '''']) False)
    = [None, None, None]\<close>
  unfolding netty_ex_chunked_head_def netty_ex_lines_def by eval

text \<open>
  mustRejectImproperlyTerminatedChunkExtensions: a chunk-size line that ends in a bare LF after @{verbatim \<open>;\<close>} fails the chunk with
  @{verbatim \<open>InvalidChunkExtensionException\<close>}; nothing after it is decoded.
\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped (netty_ex_chunked_head @ ''2;'' @ [CHR 0x0A] @ ''xx'' @ netty_ex_crlf @ ''45'' @ netty_ex_crlf @
        ''0'' @ netty_ex_crlf @ netty_ex_crlf @ netty_ex_lines [''GET /two HTTP/1.1'', ''Host: localhost'', '''']) False)
    = [None, Some Invalid_chunk_extension_exception]\<close>
  unfolding netty_ex_chunked_head_def netty_ex_lines_def by eval

text \<open>
  mustRejectChunkExtensionsWithLineBreaksInQuotedStrings, ...WithEscapedLineBreakInQuotedStrings and ...EscapedCarriageReturn...: a line
  break inside a quoted string of a chunk extension is rejected.
\<close>

lemma \<open>list_all (\<lambda>(ext, term). map netty_ex_failure (netty_ex_run_shipped (netty_ex_chunked_head @ ext @ term) False) = [None, Some Invalid_chunk_extension_exception])
    [(''1;a="'' @ [CHR 0x0A] @ ''"'', netty_ex_crlf @ ''Y'' @ netty_ex_crlf),
     (''1;a="'' @ [CHR 0x5C, CHR 0x0A] @ ''"'', netty_ex_crlf @ ''Y'' @ netty_ex_crlf),
     (''1;a="'' @ [CHR 0x5C, CHR 0x0D] @ ''"'', netty_ex_crlf @ ''Y'' @ netty_ex_crlf)]\<close>
  unfolding netty_ex_chunked_head_def netty_ex_lines_def by eval

text \<open>
  mustRejectImproperlyTerminatedChunkBodies: the chunk body is followed by other bytes than CR LF; the content that the chunk size
  promised is delivered, then the chunk delimiter fails with @{verbatim \<open>InvalidChunkTerminationException\<close>}.
\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped (netty_ex_chunked_head @ ''5'' @ netty_ex_crlf @ ''AAAAAXX'' @ ''45'' @ netty_ex_crlf @ ''0'' @ netty_ex_crlf)
      False) = [None, None, Some Invalid_chunk_termination_exception]\<close>
  unfolding netty_ex_chunked_head_def netty_ex_lines_def by eval

text \<open>
  lineLengthRestrictionMustNotApplyToChunkContents: with a maximum initial line length of 10 (and header size 1024) a chunk of 40 bytes is
  accepted (the test uses a 10000 byte chunk and the default limits).
\<close>

lemma \<open>(netty_ex_summary (netty_decode_whole_buffer netty_no_assumed_fixes
        (netty_default_decoder_config\<lparr> netty_config_max_initial_line_length := 30, netty_config_max_chunk_size := 10 \<rparr>)
        (netty_ex_chunked_head @ ''28'' @ netty_ex_crlf @ replicate 40 (CHR 0x61) @ netty_ex_crlf @ ''0'' @ netty_ex_crlf @ netty_ex_crlf) False)) =
    (take 1 (netty_ex_run_shipped netty_ex_chunked_head False), replicate 40 (CHR 0x61), [])\<close>
  unfolding netty_ex_chunked_head_def netty_ex_lines_def netty_ex_summary_def by eval

text \<open>
  mustRejectChunkSizeWithNonHexadecimalCharacters, mustRejectChunkSizeWithNonAsciiCharacters, testChunkSizeOverflow,
  testChunkSizeOverflow2, mustRejectChunkSizeThatWouldCauseOverflow: a chunk size that is not a hexadecimal number, or does not fit in an
  @{verbatim \<open>int\<close>}, fails the chunk with @{verbatim \<open>NumberFormatException\<close>}; the next request in the buffer is not decoded.
\<close>

lemma \<open>list_all (\<lambda>size_line. map netty_ex_is_number_format (tl (netty_ex_run_shipped (netty_ex_chunked_head @ size_line @ netty_ex_crlf @ ''test'' @ netty_ex_crlf @
        ''0'' @ netty_ex_crlf @ netty_ex_crlf @ netty_ex_lines [''GET /smuggled HTTP/1.1'', ''Host: localhost'', ''Content-Length: 0'', '''']) False)) = [True])
    [''test'', ''1'' @ [CHR 0xFF], ''8ccccccc'', ''bbbbbbbe;'', ''100000004'']\<close>
  unfolding netty_ex_chunked_head_def netty_ex_lines_def by eval

text \<open>
  mustRejectChunkSizeWithIllegalWhitespaceOrExtraTokens: white space or extra tokens in the chunk-size line fail the chunk (as
  @{verbatim \<open>NumberFormatException\<close>} here); the request is not decoded further.
\<close>

lemma \<open>list_all (\<lambda>size_line. (case netty_ex_run_shipped (netty_ex_chunked_head @ size_line @ netty_ex_crlf @ ''GPOST'' @ netty_ex_crlf @ ''0'' @ netty_ex_crlf @ netty_ex_crlf @
        netty_ex_lines [''GET /smuggled HTTP/1.1'', ''Host: example'', '''']) False of
        [_, c] \<Rightarrow> netty_ex_is_failed c | _ \<Rightarrow> False))
    ['''', ''5 '', '' 5'', ''5 c'', ''5 x'', ''5 c;foo=bar'', ''  5 c'', ''  5 x'', ''  5 c;foo=bar'']\<close>
  unfolding netty_ex_chunked_head_def netty_ex_lines_def by eval

subsection \<open>The request line and the limits\<close>

text \<open>
  testInitialLineWithLeadingControlChars: an empty line before the request line is skipped (as shipped; see AF-25 below).
\<close>

lemma \<open>netty_ex_run_shipped (netty_ex_crlf @ netty_ex_lines [''GET /some/path HTTP/1.1'', ''Host: localhost'', '''']) False =
    [netty_ex_request ''GET'' ''/some/path'' netty_http_1_1 [netty_ex_header ''Host'' ''localhost''], netty_empty_last_content]\<close>
  unfolding netty_ex_lines_def netty_ex_header_def by eval

text \<open>
  testNonCrlfControlBytesPrecedingRequestLineAreRejected: NUL and SOH before the request line fail with
  @{verbatim \<open>InvalidLineSeparatorException\<close>}.
\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped ([CHR 0x00, CHR 0x01] @ netty_ex_lines [''GET / HTTP/1.1'', ''Host: example.com'', '''']) False)
    = [Some Invalid_line_separator_exception]\<close>
  unfolding netty_ex_lines_def by eval

text \<open>
  testTooLargeInitialLine (@{verbatim \<open>new HttpRequestDecoder(10, 1024, 1024)\<close>}), testTooLargeHeaders (@{verbatim \<open>(1024, 10, 1024)\<close>}) and
  testTotalHeaderLimit (header size 18 fails, 19 passes).
\<close>

definition netty_ex_limits :: \<open>nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> netty_decoder_config\<close> where
  \<open>netty_ex_limits max_initial max_header max_chunk =
    netty_default_decoder_config\<lparr> netty_config_max_initial_line_length := max_initial, netty_config_max_header_size := max_header,
      netty_config_max_chunk_size := max_chunk \<rparr>\<close>

lemma \<open>map netty_ex_failure (netty_decode_whole_buffer netty_no_assumed_fixes (netty_ex_limits 10 1024 1024)
      (netty_ex_lines [''GET /some/path HTTP/1.1'', ''Host: localhost1'', '''']) False) = [Some Too_long_http_line_exception]\<close>
  unfolding netty_ex_lines_def netty_ex_limits_def by eval

lemma \<open>map netty_ex_failure (netty_decode_whole_buffer netty_no_assumed_fixes (netty_ex_limits 1024 10 1024)
      (netty_ex_lines [''GET /some/path HTTP/1.1'', ''Host: localhost1'', '''']) False) = [Some Too_long_http_header_exception]\<close>
  unfolding netty_ex_lines_def netty_ex_limits_def by eval

lemma \<open>list_all (\<lambda>(limit, expected). map netty_ex_failure (netty_decode_whole_buffer netty_no_assumed_fixes (netty_ex_limits 1024 limit 1024)
      (netty_ex_lines [''GET /some/path HTTP/1.1'', ''Host: a.b'', ''a1: b'', ''a2: b'', '''']) False) = expected)
    [(18, [Some Too_long_http_header_exception]), (19, [None, None])]\<close>
  unfolding netty_ex_lines_def netty_ex_limits_def by eval

text \<open>
  testTooLargeInitialLineWithWSOnly and testTooLargeInitialLineWithCRLFOnly (@{verbatim \<open>new HttpRequestDecoder(15, 1024, 1024)\<close>}): 20 SP,
  or 8 CR LF pairs, before @{verbatim \<open>GET / HTTP/1.1\<close>} fail with @{verbatim \<open>TooLongHttpLineException\<close>}.
\<close>

lemma \<open>list_all (\<lambda>prefix. map netty_ex_failure (netty_decode_whole_buffer netty_no_assumed_fixes (netty_ex_limits 15 1024 1024)
      (prefix @ netty_ex_lines [''GET / HTTP/1.1'', ''Host: localhost1'', '''']) False) = [Some Too_long_http_line_exception])
    [replicate 20 (CHR 0x20), concat (replicate 8 netty_ex_crlf)]\<close>
  unfolding netty_ex_lines_def netty_ex_limits_def netty_ex_crlf_def by eval

subsection \<open>Premature end of input\<close>

text \<open>
  Closing the input in the middle of the headers fails the request (@{verbatim \<open>decodeLast\<close>}); an unfinished request line gives nothing.
\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped (netty_ex_lines [''GET / HTTP/1.1'', ''Host: a'']) True) = [Some Premature_channel_closure_exception]\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>netty_ex_run_shipped ''GET / HTT'' True = []\<close>
  by eval

section \<open>Assumed fixes: the decoder as shipped against the decoder with the fix\<close>

text \<open>
  Each example gives the as-shipped result and the result of the decoder with the named fix. Fixes are switched on one at a time by
  updating a field of @{const netty_no_assumed_fixes}. The fixes are listed in NETTY_DIFFS.md.
\<close>

abbreviation netty_ex_with_fix :: \<open>(netty_assumed_fixes \<Rightarrow> netty_assumed_fixes) \<Rightarrow> string \<Rightarrow> bool \<Rightarrow> netty_http_object list\<close> where
  \<open>netty_ex_with_fix f input input_closed \<equiv> netty_decode_whole_buffer (f netty_no_assumed_fixes) netty_default_decoder_config input input_closed\<close>

subsection \<open>AF-06: HTTP version\<close>

text \<open>
  Shipped: @{verbatim \<open>HttpVersion.valueOf\<close>} accepts other versions than 1.0 and 1.1 and other letter case. Fixed: only exactly
  @{verbatim \<open>HTTP/1.0\<close>} and @{verbatim \<open>HTTP/1.1\<close>} (HTTP is case-sensitive, RFC 9110 section 2.5).
\<close>

lemma \<open>list_all (\<lambda>v. map netty_ex_failure (netty_ex_run_shipped (netty_ex_lines [''GET / '' @ v, ''Host: a'', '''']) False) = [None, None])
    [''http/1.1'', ''HTTP/1.2'', ''HTTP/2.0'']\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>list_all (\<lambda>v. case netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_http_version := True \<rparr>) (netty_ex_lines [''GET / '' @ v, ''Host: a'', '''']) False of
       r # _ \<Rightarrow> netty_ex_is_illegal_argument r | _ \<Rightarrow> False)
    [''http/1.1'', ''HTTP/1.2'', ''HTTP/2.0'']\<close>
  unfolding netty_ex_lines_def by eval

subsection \<open>AF-03: request-target\<close>

lemma \<open>list_all (\<lambda>t. map netty_ex_failure (netty_ex_run_shipped (netty_ex_lines [''GET '' @ t @ '' HTTP/1.1'', ''Host: a'', '''']) False) = [None, None])
    [''foo'', ''/a|b'', ''/a"b'']\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>list_all (\<lambda>t. case netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_request_target := True \<rparr>) (netty_ex_lines [''GET '' @ t @ '' HTTP/1.1'', ''Host: a'', '''']) False of
       r # _ \<Rightarrow> netty_ex_is_illegal_argument r | _ \<Rightarrow> False)
    [''foo'', ''/a|b'', ''/a"b'']\<close>
  unfolding netty_ex_lines_def by eval

lemma \<open>list_all (\<lambda>t. map netty_ex_failure (netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_request_target := True \<rparr>)
      (netty_ex_lines [''GET '' @ t @ '' HTTP/1.1'', ''Host: a'', '''']) False) = [None, None])
    [''/'', ''/a/b?c=d&e=%20'', ''*'']\<close>
  unfolding netty_ex_lines_def by eval

subsection \<open>AF-07: legacy WebSocket handshake body\<close>

text \<open>
  Shipped: a request with @{verbatim \<open>Sec-WebSocket-Key1\<close>} and @{verbatim \<open>Sec-WebSocket-Key2\<close>} and no Content-Length is
  given an 8-byte body (Hixie-76). Fixed: no body.
\<close>

definition netty_ex_websocket_no_length :: string where
  \<open>netty_ex_websocket_no_length = netty_ex_lines [''GET /ws HTTP/1.1'', ''Host: a'', ''Sec-WebSocket-Key1: 1 2'', ''Sec-WebSocket-Key2: 3 4'', ''''] @ ''12345678''\<close>

lemma \<open>netty_ex_body_of (last (netty_ex_run_shipped netty_ex_websocket_no_length False)) = ''12345678''\<close>
  unfolding netty_ex_websocket_no_length_def netty_ex_lines_def by eval

lemma \<open>netty_ex_body_of (last (netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_websocket_content_length := True \<rparr>) netty_ex_websocket_no_length False)) = []\<close>
  unfolding netty_ex_websocket_no_length_def netty_ex_lines_def by eval

subsection \<open>AF-08: chunk extensions\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped (netty_ex_chunked_head @ netty_ex_lines [''1;;'', ''Y'', ''0'', '''']) False) = [None, None, None]\<close>
  unfolding netty_ex_chunked_head_def netty_ex_lines_def by eval

lemma \<open>netty_ex_is_failed (last (netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_chunk_extension := True \<rparr>)
      (netty_ex_chunked_head @ netty_ex_lines [''1;;'', ''Y'', ''0'', '''']) False))\<close>
  unfolding netty_ex_chunked_head_def netty_ex_lines_def by eval

text \<open>The fix still accepts the valid extensions of mustParsedChunkExtensionsWithQuotedStrings.\<close>

lemma \<open>map netty_ex_failure (netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_chunk_extension := True \<rparr>)
      (netty_ex_chunked_head @ netty_ex_lines [''1;a=";'' @ [CHR 0x09] @ ''"'', ''Y'', ''0'', '''']) False) = [None, None, None]\<close>
  unfolding netty_ex_chunked_head_def netty_ex_lines_def by eval

subsection \<open>AF-09 and AF-22: trailers\<close>

text \<open>
  AF-09: a trailer field that is forbidden in trailers (here Content-Length) is dropped without validation as shipped, even with an invalid value; with the fix its value is validated and the trailer section is rejected.
  AF-22: obs-fold in a trailer is joined as shipped; with the fix it is rejected.
\<close>

definition netty_ex_bad_trailer :: string where
  \<open>netty_ex_bad_trailer = netty_ex_chunked_head @ netty_ex_lines [''0''] @ ''Content-Length: a'' @ [CHR 0x00] @ ''b'' @ netty_ex_crlf @ netty_ex_crlf\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped netty_ex_bad_trailer False) = [None, None]\<close>
  unfolding netty_ex_bad_trailer_def netty_ex_chunked_head_def netty_ex_lines_def by eval

lemma \<open>netty_ex_is_failed (last (netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_trailer_validation := True \<rparr>) netty_ex_bad_trailer False))\<close>
  unfolding netty_ex_bad_trailer_def netty_ex_chunked_head_def netty_ex_lines_def by eval

definition netty_ex_folded_trailer :: string where
  \<open>netty_ex_folded_trailer = netty_ex_chunked_head @ netty_ex_lines [''0'', ''X-Y: a'', '' b'', '''']\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped netty_ex_folded_trailer False) = [None, None]\<close>
  unfolding netty_ex_folded_trailer_def netty_ex_chunked_head_def netty_ex_lines_def by eval

lemma \<open>netty_ex_is_failed (last (netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_trailer_obs_fold := True \<rparr>) netty_ex_folded_trailer False))\<close>
  unfolding netty_ex_folded_trailer_def netty_ex_chunked_head_def netty_ex_lines_def by eval

subsection \<open>AF-19: control octets in an obs-fold continuation line\<close>

definition netty_ex_folded_control :: string where
  \<open>netty_ex_folded_control = netty_ex_lines [''GET / HTTP/1.1'', ''Host: a'', ''X-Y: a'', '' b'' @ [CHR 0x00], '''']\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped netty_ex_folded_control False) = [None, None]\<close>
  unfolding netty_ex_folded_control_def netty_ex_lines_def by eval

lemma \<open>(case netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_obs_fold_control_octets := True \<rparr>) netty_ex_folded_control False of
      r # _ \<Rightarrow> netty_ex_is_illegal_argument r | _ \<Rightarrow> False)\<close>
  unfolding netty_ex_folded_control_def netty_ex_lines_def by eval

subsection \<open>AF-19 (b): blank continuation lines\<close>

text \<open>
  Shipped: a continuation line that trims to empty still appends a SP, so the value of @{text \<open>X: a\<close>} followed by a line of three SP is @{text \<open>"a "\<close>},
  and the other two streams give @{text \<open>"a  c"\<close>} and @{text \<open>"a c "\<close>}, where the profile has @{text \<open>"a"\<close>} and @{text \<open>"a c"\<close>}. Fixed: each stream is rejected.
\<close>

definition netty_ex_blank_cont_1 :: string where
  \<open>netty_ex_blank_cont_1 = netty_ex_lines [''GET / HTTP/1.1'', ''X: a'', ''   '', '''']\<close>

definition netty_ex_blank_cont_2 :: string where
  \<open>netty_ex_blank_cont_2 = netty_ex_lines [''GET / HTTP/1.1'', ''X: a'', ''  '', ''  c'', '''']\<close>

definition netty_ex_blank_cont_3 :: string where
  \<open>netty_ex_blank_cont_3 = netty_ex_lines [''GET / HTTP/1.1'', ''X: a'', ''  c'', ''   '', '''']\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped netty_ex_blank_cont_1 False) = [None, None]\<close>
  unfolding netty_ex_blank_cont_1_def netty_ex_lines_def by eval

lemma \<open>\<forall>s \<in> {netty_ex_blank_cont_1, netty_ex_blank_cont_2, netty_ex_blank_cont_3}.
    (case netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_obs_fold_control_octets := True \<rparr>) s False of
      r # _ \<Rightarrow> netty_ex_is_illegal_argument r | _ \<Rightarrow> False)\<close>
  unfolding netty_ex_blank_cont_1_def netty_ex_blank_cont_2_def netty_ex_blank_cont_3_def netty_ex_lines_def by eval

subsection \<open>AF-24: quoted comma in Transfer-Encoding\<close>

text \<open>
  Shipped: the value @{verbatim \<open>x;p="a,chunked\<close>} is split at the comma inside the quoted string and ends in @{verbatim \<open>chunked\<close>}.
  Fixed: the quoted string is not split, so @{verbatim \<open>chunked\<close>} is not the last coding.
\<close>

definition netty_ex_quoted_comma :: string where
  \<open>netty_ex_quoted_comma = netty_ex_lines [''POST / HTTP/1.1'', ''Host: a'', ''Transfer-Encoding: x;p="a,chunked'', ''''] @ ''0'' @ netty_ex_crlf @ netty_ex_crlf\<close>

lemma \<open>(case netty_ex_run_shipped netty_ex_quoted_comma False of r # _ \<Rightarrow> netty_ex_failure r = None | _ \<Rightarrow> False)\<close>
  unfolding netty_ex_quoted_comma_def netty_ex_lines_def by eval

lemma \<open>(case netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_quoted_transfer_coding := True \<rparr>) netty_ex_quoted_comma False of
      r # _ \<Rightarrow> netty_ex_is_illegal_argument r | _ \<Rightarrow> False)\<close>
  unfolding netty_ex_quoted_comma_def netty_ex_lines_def by eval

subsection \<open>AF-18: CR at the limit of the line length\<close>

text \<open>
  A request line of exactly the maximum length (14 for @{verbatim \<open>GET / HTTP/1.1\<close>}) followed by CR LF, with the CR as the last byte of one
  segment and the LF the first of the next. Shipped: @{verbatim \<open>TooLongHttpLineException\<close>}, although the same bytes in one segment are accepted.
\<close>

definition netty_ex_at_limit_config :: netty_decoder_config where
  \<open>netty_ex_at_limit_config = netty_default_decoder_config\<lparr> netty_config_max_initial_line_length := 14 \<rparr>\<close>

definition netty_ex_at_limit_segments :: \<open>string list\<close> where
  \<open>netty_ex_at_limit_segments = [''GET / HTTP/1.1'' @ [CHR 0x0D], [CHR 0x0A] @ netty_ex_lines [''Host: a'', '''']]\<close>

lemma \<open>map netty_ex_failure (netty_decode_segments netty_no_assumed_fixes netty_ex_at_limit_config netty_ex_at_limit_segments False)
    = [Some Too_long_http_line_exception]\<close>
  unfolding netty_ex_at_limit_segments_def netty_ex_lines_def by eval

lemma \<open>map netty_ex_failure (netty_decode_segments (netty_no_assumed_fixes\<lparr> netty_fix_cr_at_limit := True \<rparr>) netty_ex_at_limit_config
      netty_ex_at_limit_segments False) = [None, None]\<close>
  unfolding netty_ex_at_limit_segments_def netty_ex_lines_def by eval

lemma \<open>map netty_ex_failure (netty_decode_whole_buffer netty_no_assumed_fixes netty_ex_at_limit_config (concat netty_ex_at_limit_segments) False)
    = [None, None]\<close>
  unfolding netty_ex_at_limit_segments_def netty_ex_lines_def by eval

subsection \<open>AF-25: empty lines before the request line\<close>

text \<open>
  Shipped: every CR and LF before the request line is skipped. Fixed: only whole CR LF pairs are skipped (RFC 9112 section 2.2).
\<close>

lemma \<open>list_all (\<lambda>prefix. map netty_ex_failure (netty_ex_run_shipped (prefix @ netty_ex_lines [''GET / HTTP/1.1'', ''Host: a'', '''']) False) = [None, None])
    [[CHR 0x0A], [CHR 0x0D], netty_ex_crlf, netty_ex_crlf @ netty_ex_crlf]\<close>
  unfolding netty_ex_lines_def netty_ex_crlf_def by eval

lemma \<open>list_all (\<lambda>prefix. case netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_leading_empty_lines := True \<rparr>)
        (prefix @ netty_ex_lines [''GET / HTTP/1.1'', ''Host: a'', '''']) False of
      r # _ \<Rightarrow> netty_ex_is_failed r | _ \<Rightarrow> False)
    [[CHR 0x0A], [CHR 0x0D]]\<close>
  unfolding netty_ex_lines_def netty_ex_crlf_def by eval

lemma \<open>list_all (\<lambda>prefix. map netty_ex_failure (netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_leading_empty_lines := True \<rparr>)
        (prefix @ netty_ex_lines [''GET / HTTP/1.1'', ''Host: a'', '''']) False) = [None, None])
    [netty_ex_crlf, netty_ex_crlf @ netty_ex_crlf]\<close>
  unfolding netty_ex_lines_def netty_ex_crlf_def by eval

subsection \<open>AF-26: CONNECT with a body\<close>

definition netty_ex_connect_with_body :: string where
  \<open>netty_ex_connect_with_body = netty_ex_lines [''CONNECT example.com:80 HTTP/1.1'', ''Host: example.com:80'', ''Content-Length: 1'', ''''] @ ''X''\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped netty_ex_connect_with_body False) = [None, None]\<close>
  unfolding netty_ex_connect_with_body_def netty_ex_lines_def by eval

lemma \<open>(case netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_connect_with_body := True \<rparr>) netty_ex_connect_with_body False of
      r # _ \<Rightarrow> netty_ex_is_illegal_argument r | _ \<Rightarrow> False)\<close>
  unfolding netty_ex_connect_with_body_def netty_ex_lines_def by eval

subsection \<open>AF-31: chunked with parameters in a Transfer-Encoding list\<close>

definition netty_ex_te_chunked_params :: \<open>string \<Rightarrow> string\<close> where
  \<open>netty_ex_te_chunked_params te = netty_ex_lines [''POST / HTTP/1.1'', ''Transfer-Encoding: '' @ te, ''''] @ ''0'' @ netty_ex_crlf @ netty_ex_crlf\<close>

text \<open>Shipped: @{verbatim \<open>chunked;a=b, chunked\<close>} is one chunked coding (the first member is not equal to chunked), the request is complete. The profile rejects it (two chunked codings, R9112-7.1-04).\<close>

lemma \<open>map netty_ex_failure (netty_ex_run_shipped (netty_ex_te_chunked_params ''chunked;a=b, chunked'') False) = [None, None]\<close>
  unfolding netty_ex_te_chunked_params_def netty_ex_lines_def netty_ex_crlf_def by eval

lemma \<open>list_all (\<lambda>te. case netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_transfer_encoding_chunked_parameters := True \<rparr>) (netty_ex_te_chunked_params te) False of
      r # _ \<Rightarrow> netty_ex_is_illegal_argument r | _ \<Rightarrow> False)
    [''chunked;a=b, chunked'', ''chunked ;a=b, chunked'', ''Chunked;a, chunked'']\<close>
  unfolding netty_ex_te_chunked_params_def netty_ex_lines_def netty_ex_crlf_def by eval

text \<open>Unaffected with the fix: plain chunked, a coding before chunked, and a parameter on another coding.\<close>

lemma \<open>list_all (\<lambda>te. map netty_ex_failure (netty_ex_with_fix (\<lambda>f. f\<lparr> netty_fix_transfer_encoding_chunked_parameters := True \<rparr>) (netty_ex_te_chunked_params te) False) = [None, None])
    [''chunked'', ''gzip, chunked'', ''gzip;q=1, chunked'']\<close>
  unfolding netty_ex_te_chunked_params_def netty_ex_lines_def netty_ex_crlf_def by eval

end
