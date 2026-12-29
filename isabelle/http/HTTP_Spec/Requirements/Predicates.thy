theory Predicates
  imports Requirement Request_Model
begin

section \<open>Malformed requests: requirement predicates\<close>

text \<open>
  A request is @{emph \<open>malformed\<close>} if it is not in the language of the grammar (theory @{text RFC9112}), after the robustness exceptions that the server is configured
  to apply, or if it violates one of the enabled prose requirements. Each PREDICATE or LENIENCY row of @{verbatim \<open>docs/REQUIREMENTS.md\<close>} that is covered here has

  \<^item> a @{text text} block with its row id, its RFC reference and the verbatim sentence,
  \<^item> a predicate @{text \<open>pred_...\<close>} that holds when the requirement is @{emph \<open>violated\<close>} (after any enabled leniency), and
  \<^item> a requirement record @{text \<open>rq_...\<close>} (theory @{text Requirement}) with the same id, level, quote and expected response.

  Lexical predicates look at the lines of the header section before any repair (@{term head_lines}); semantic predicates look at the decomposed request
  (@{term parses_request}) after the repairs of @{term normalise}. The table @{text requirement_table} pairs each requirement with its check;
  @{text malformed_request} is defined from it.
\<close>

subsection \<open>Server configuration\<close>

text \<open>
  @{text lenient}: the robustness exceptions of @{typ leniency}. The other fields are the server-specific parameters that some requirements mention
  (``any that it implements'', ``a transfer coding it does not understand''); @{const None} means no limit / everything is known, so that the requirement never fires.
  @{text CL_list_of_equal_values} switches on the exception of R9112-6.3-05 (a comma-separated list of equal valid Content-Length values is accepted).
\<close>

record server_config =
  lenient :: leniency
  CL_list_of_equal_values :: bool
  max_method_length :: \<open>nat option\<close>
  max_target_length :: \<open>nat option\<close>
  known_codings :: \<open>octet list list option\<close>
  known_methods :: \<open>octet list list option\<close>
  max_chunk_ext_length :: \<open>nat option\<close>
  max_field_line_length :: \<open>nat option\<close>
  max_field_value_length :: \<open>nat option\<close>
  max_field_section_length :: \<open>nat option\<close>

definition default_config :: server_config where
  \<open>default_config = \<lparr>lenient = no_leniency, CL_list_of_equal_values = False, max_method_length = None, max_target_length = None, known_codings = None,
    known_methods = None, max_chunk_ext_length = None, max_field_line_length = None, max_field_value_length = None, max_field_section_length = None\<rparr>\<close>

datatype rq_check =
  Grammar
| Lexical \<open>server_config \<Rightarrow> octet list list \<Rightarrow> bool\<close>
| Semantic \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close>

definition mkreq :: \<open>string \<Rightarrow> string \<Rightarrow> string \<Rightarrow> level \<Rightarrow> string \<Rightarrow> nat \<Rightarrow> close_origin \<Rightarrow> requirement\<close> where
  \<open>mkreq rid rfc sec lvl quote status close =
    requirement_template\<lparr>rq_id := rid, rq_rfc := rfc, rq_section := sec, rq_level := lvl, rq_quote := quote, rq_status := status, rq_close := close\<rparr>\<close>

subsection \<open>Helpers\<close>

definition after_colon :: \<open>octet list \<Rightarrow> octet list\<close> where
  \<open>after_colon l = drop 1 (dropWhile (\<lambda>c. c \<noteq> colon_octet) l)\<close>

definition header_lines :: \<open>server_config \<Rightarrow> octet list list \<Rightarrow> octet list list\<close> where
  \<open>header_lines cfg ls =
    (if ignore_ws_lines_after_start_line (lenient cfg) then dropWhile starts_ws (tl ls) else tl ls)\<close>

definition chunked_is_final :: \<open>http_request \<Rightarrow> bool\<close> where
  \<open>chunked_is_final req \<longleftrightarrow> te_codings req \<noteq> [] \<and> ci_equal (coding_name (last (te_codings req))) ''chunked''\<close>

definition ver_major :: \<open>octet list \<Rightarrow> nat\<close> where
  \<open>ver_major v = octet_code (v ! 5) - 0x30\<close>

definition ver_minor :: \<open>octet list \<Rightarrow> nat\<close> where
  \<open>ver_minor v = octet_code (v ! 7) - 0x30\<close>

text \<open>
  R9110-6.2-07 (RFC 9110 \<section>6.2): a request with major version 1 and a minor version above those implemented is processed as HTTP/1.1. @{text http11_semantics} holds for every
  version @{verbatim \<open>HTTP/1.x\<close>} with @{text \<open>x \<ge> 1\<close>}; the requirements that are stated for ``HTTP/1.1 requests'' use it.
\<close>

definition http11_semantics :: \<open>http_request \<Rightarrow> bool\<close> where
  \<open>http11_semantics req \<longleftrightarrow> length (req_version req) = 8 \<and> ver_major (req_version req) = 1 \<and> 1 \<le> ver_minor (req_version req)\<close>

definition decimal_value :: \<open>octet list \<Rightarrow> nat\<close> where
  \<open>decimal_value = foldl (\<lambda>a c. 10 * a + (octet_code c - 0x30)) 0\<close>

text \<open>
  A body decodes as chunked-body when some prefix of it does (the rest belongs to the next message); the fuel of the executable decoder is the length of the prefix.
  A body that is cut off inside a chunk therefore has no such prefix (see ambiguity A-18 about incomplete versus malformed).
\<close>

definition chunk_framing_ok :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>chunk_framing_ok body \<longleftrightarrow> (\<exists>n \<in> set [0..<Suc (length body)]. chunked_decode_exec n (take n body) \<noteq> [])\<close>

lemma chunk_framing_ok_iff:
  \<open>chunk_framing_ok body \<longleftrightarrow> (\<exists>pre post. body = pre @ post \<and> (\<exists>c t. chunked_body_decodes pre c t))\<close>
proof
  assume \<open>chunk_framing_ok body\<close>
  then obtain n where n: \<open>n \<in> set [0..<Suc (length body)]\<close> \<open>chunked_decode_exec n (take n body) \<noteq> []\<close>
    unfolding chunk_framing_ok_def by blast
  then have \<open>n \<le> length body\<close> by (auto simp: less_Suc_eq_le)
  with n(2) have \<open>length (take n body) = n\<close> by simp
  then have \<open>\<exists>c t. chunked_body_decodes (take n body) c t\<close>
    using chunked_body_decodable_iff_exec[of \<open>take n body\<close>] n(2) by simp
  then show \<open>\<exists>pre post. body = pre @ post \<and> (\<exists>c t. chunked_body_decodes pre c t)\<close>
    by (metis append_take_drop_id)
next
  assume \<open>\<exists>pre post. body = pre @ post \<and> (\<exists>c t. chunked_body_decodes pre c t)\<close>
  then obtain pre post c t where \<open>body = pre @ post\<close> \<open>chunked_body_decodes pre c t\<close> by blast
  then show \<open>chunk_framing_ok body\<close>
    using chunked_body_decodable_iff_exec[of pre]
    by (auto simp: chunk_framing_ok_def less_Suc_eq_le intro!: bexI[of _ \<open>length pre\<close>])
qed

subsection \<open>RFC 9112 \<section>2.2 Message Parsing\<close>

text \<open>
  R9112-2.2-04 (MUST, 400), RFC 9112 \<section>2.2:

  ``A recipient of such a bare CR MUST consider that element to be invalid or replace each bare CR with SP before processing the element or forwarding the message.''

  Violated when a line contains a CR (the CR of CRLF is not part of the line) and the replacement option @{text bare_CR_to_SP} is off.
\<close>

definition pred_R9112_2_2_04 :: \<open>server_config \<Rightarrow> octet list list \<Rightarrow> bool\<close> where
  \<open>pred_R9112_2_2_04 cfg ls \<longleftrightarrow> \<not> bare_CR_to_SP (lenient cfg) \<and> (\<exists>l \<in> set ls. cr_octet \<in> set l)\<close>

definition rq_R9112_2_2_04 :: requirement where
  \<open>rq_R9112_2_2_04 = mkreq ''R9112-2.2-04'' ''RFC 9112'' ''2.2'' MUST
    ''A recipient of such a bare CR MUST consider that element to be invalid or replace each bare CR with SP before processing the element or forwarding the message.''
    400 Close_extension\<close>

text \<open>
  R9112-2.2-09 (MUST, 400 implied), RFC 9112 \<section>2.2:

  ``A recipient that receives whitespace between the start-line and the first header field MUST either reject the message as invalid or consume each whitespace-preceded line without
  further processing of it (i.e., ignore the entire line, along with any subsequent lines preceded by whitespace, until a properly formed header field is received or the header section is
  terminated).''

  Violated when the first line after the start-line begins with SP or HTAB and option @{text ignore_ws_lines_after_start_line} is off.
\<close>

definition pred_R9112_2_2_09 :: \<open>server_config \<Rightarrow> octet list list \<Rightarrow> bool\<close> where
  \<open>pred_R9112_2_2_09 cfg ls \<longleftrightarrow>
    \<not> ignore_ws_lines_after_start_line (lenient cfg) \<and> tl ls \<noteq> [] \<and> starts_ws (hd (tl ls))\<close>

definition rq_R9112_2_2_09 :: requirement where
  \<open>rq_R9112_2_2_09 = mkreq ''R9112-2.2-09'' ''RFC 9112'' ''2.2'' MUST
    ''A recipient that receives whitespace between the start-line and the first header field MUST either reject the message as invalid or consume each whitespace-preceded line without further processing of it (i.e., ignore the entire line, along with any subsequent lines preceded by whitespace, until a properly formed header field is received or the header section is terminated).''
    400 Close_extension\<close>

text \<open>
  R9112-2.2-10 (SHOULD, 400 and close), RFC 9112 \<section>2.2:

  ``When a server listening only for HTTP request messages, or processing what appears from the start-line to be an HTTP request message, receives a sequence of octets that does not
  match the HTTP-message grammar aside from the robustness exceptions listed above, the server SHOULD respond with a 400 (Bad Request) response and close the connection.''

  The grammar check: the message after @{term normalise} (the robustness exceptions) is not in @{term HTTP_message_request}. This is the entry @{const Grammar}.
\<close>

definition rq_R9112_2_2_10 :: requirement where
  \<open>rq_R9112_2_2_10 = mkreq ''R9112-2.2-10'' ''RFC 9112'' ''2.2'' SHOULD
    ''When a server listening only for HTTP request messages, or processing what appears from the start-line to be an HTTP request message, receives a sequence of octets that does not match the HTTP-message grammar aside from the robustness exceptions listed above, the server SHOULD respond with a 400 (Bad Request) response and close the connection.''
    400 Close_RFC\<close>

subsection \<open>RFC 9112 \<section>3 Request Line\<close>

text \<open>
  R9112-3-02 (SHOULD, 501), RFC 9112 \<section>3:

  ``A server that receives a method longer than any that it implements SHOULD respond with a 501 (Not Implemented) status code.''

  Parameter: @{text max_method_length}.
\<close>

definition pred_R9112_3_02 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9112_3_02 cfg req \<longleftrightarrow>
    (case max_method_length cfg of Some n \<Rightarrow> n < length (req_method req) | None \<Rightarrow> False)\<close>

definition rq_R9112_3_02 :: requirement where
  \<open>rq_R9112_3_02 = mkreq ''R9112-3-02'' ''RFC 9112'' ''3'' SHOULD
    ''A server that receives a method longer than any that it implements SHOULD respond with a 501 (Not Implemented) status code.''
    501 Close_extension\<close>

text \<open>
  R9112-3-03 (MUST, 414), RFC 9112 \<section>3:

  ``A server that receives a request-target longer than any URI it wishes to parse MUST respond with a 414 (URI Too Long) status code (see Section 15.5.15 of [HTTP]).''

  Parameter: @{text max_target_length}.
\<close>

definition pred_R9112_3_03 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9112_3_03 cfg req \<longleftrightarrow>
    (case max_target_length cfg of Some n \<Rightarrow> n < length (req_target req) | None \<Rightarrow> False)\<close>

definition rq_R9112_3_03 :: requirement where
  \<open>rq_R9112_3_03 = mkreq ''R9112-3-03'' ''RFC 9112'' ''3'' MUST
    ''A server that receives a request-target longer than any URI it wishes to parse MUST respond with a 414 (URI Too Long) status code (see Section 15.5.15 of [HTTP]).''
    414 Close_extension\<close>

subsection \<open>RFC 9112 \<section>3.2 Request Target\<close>

text \<open>
  R9112-3.2-06 (MUST, 400), RFC 9112 \<section>3.2:

  ``A server MUST respond with a 400 (Bad Request) status code to any HTTP/1.1 request message that lacks a Host header field and to any request message that contains more than one Host
  header field line or a Host header field with an invalid field value.''

  Violated by an HTTP/1.1 request that does not have exactly one Host field line whose value is in the @{term Host} rule. The second half of the sentence (``any request message that
  contains more than one Host header field line'') is read as applying to every version, so a repeated or invalid Host is also a violation for other versions.
\<close>

definition pred_R9112_3_2_06 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9112_3_2_06 cfg req \<longleftrightarrow>
    (case field_values req ''Host'' of
       [] \<Rightarrow> http11_semantics req
     | [h] \<Rightarrow> h \<notin> lang Host
     | _ \<Rightarrow> True)\<close>

definition rq_R9112_3_2_06 :: requirement where
  \<open>rq_R9112_3_2_06 = mkreq ''R9112-3.2-06'' ''RFC 9112'' ''3.2'' MUST
    ''A server MUST respond with a 400 (Bad Request) status code to any HTTP/1.1 request message that lacks a Host header field and to any request message that contains more than one Host header field line or a Host header field with an invalid field value.''
    400 Close_extension\<close>

subsection \<open>RFC 9112 \<section>5 Field Syntax\<close>

text \<open>
  R9112-5.1-01 (MUST, 400), RFC 9112 \<section>5.1:

  ``A server MUST reject, with a response status code of 400 (Bad Request), any received request message that contains whitespace between a header field name and colon.''

  Violated when a header line has a colon, and what precedes the first colon ends in SP or HTAB and is, without that whitespace, a @{term field_name}.
\<close>

definition ws_before_colon :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>ws_before_colon l \<longleftrightarrow>
    colon_octet \<in> set l \<and>
    (let b = takeWhile (\<lambda>c. c \<noteq> colon_octet) l in b \<noteq> [] \<and> ows_octet (last b) \<and> rtrim_ows b \<in> lang field_name)\<close>

definition pred_R9112_5_1_01 :: \<open>server_config \<Rightarrow> octet list list \<Rightarrow> bool\<close> where
  \<open>pred_R9112_5_1_01 cfg ls \<longleftrightarrow> (\<exists>l \<in> set (tl ls). ws_before_colon l)\<close>

definition rq_R9112_5_1_01 :: requirement where
  \<open>rq_R9112_5_1_01 = mkreq ''R9112-5.1-01'' ''RFC 9112'' ''5.1'' MUST
    ''A server MUST reject, with a response status code of 400 (Bad Request), any received request message that contains whitespace between a header field name and colon.''
    400 Close_extension\<close>

text \<open>
  R9112-5.2-02 (MUST, 400), RFC 9112 \<section>5.2:

  ``A server that receives an obs-fold in a request message that is not within a "message/http" container MUST either reject the message by sending a 400 (Bad Request), preferably with a
  representation explaining that obsolete line folding is unacceptable, or replace each received obs-fold with one or more SP octets prior to interpreting the field value or forwarding
  the message downstream.''

  An obs-fold is a CRLF followed by SP or HTAB inside a field value, so a header line (after the first) that starts with whitespace. Violated when such a line exists and option
  @{text obs_fold_to_SP} is off. Header lines that option @{text ignore_ws_lines_after_start_line} consumes are not obs-folds.
\<close>

definition pred_R9112_5_2_02 :: \<open>server_config \<Rightarrow> octet list list \<Rightarrow> bool\<close> where
  \<open>pred_R9112_5_2_02 cfg ls \<longleftrightarrow>
    \<not> obs_fold_to_SP (lenient cfg) \<and> (\<exists>l \<in> set (header_lines cfg ls). starts_ws l)\<close>

definition rq_R9112_5_2_02 :: requirement where
  \<open>rq_R9112_5_2_02 = mkreq ''R9112-5.2-02'' ''RFC 9112'' ''5.2'' MUST
    ''A server that receives an obs-fold in a request message that is not within a "message/http" container MUST either reject the message by sending a 400 (Bad Request), preferably with a representation explaining that obsolete line folding is unacceptable, or replace each received obs-fold with one or more SP octets prior to interpreting the field value or forwarding the message downstream.''
    400 Close_extension\<close>

subsection \<open>RFC 9110 \<section>5.5 Field Values\<close>

text \<open>
  R9110-5.5-04 (MUST, 400 implied), RFC 9110 \<section>5.5:

  ``Field values containing CR, LF, or NUL characters are invalid and dangerous, due to the varying ways that implementations might parse and interpret those characters; a recipient of CR, LF,
  or NUL within a field value MUST either reject the message or replace each of those characters with SP before further processing or forwarding of that message.''

  Violated when the value part of a header line contains a CR (and @{text bare_CR_to_SP} is off), an LF, or a NUL (and @{text NUL_to_SP} is off). The value of a line that starts with SP or HTAB (an
  obs-fold continuation, RFC 9112 \<section>5.2: the fold is replaced by SP and the rest belongs to the field value of the preceding field) is the whole line, as it has no colon; every other line has the
  text after its first colon as its value.
\<close>

definition field_value_text :: \<open>octet list \<Rightarrow> octet list\<close> where
  \<open>field_value_text l = (if starts_ws l then l else after_colon l)\<close>

definition pred_R9110_5_5_04 :: \<open>server_config \<Rightarrow> octet list list \<Rightarrow> bool\<close> where
  \<open>pred_R9110_5_5_04 cfg ls \<longleftrightarrow>
    (\<exists>l \<in> set (tl ls).
      (cr_octet \<in> set (field_value_text l) \<and> \<not> bare_CR_to_SP (lenient cfg)) \<or> lf_octet \<in> set (field_value_text l) \<or>
      (nul_octet \<in> set (field_value_text l) \<and> \<not> NUL_to_SP (lenient cfg)))\<close>

definition rq_R9110_5_5_04 :: requirement where
  \<open>rq_R9110_5_5_04 = mkreq ''R9110-5.5-04'' ''RFC 9110'' ''5.5'' MUST
    ''Field values containing CR, LF, or NUL characters are invalid and dangerous, due to the varying ways that implementations might parse and interpret those characters; a recipient of CR, LF, or NUL within a field value MUST either reject the message or replace each of those characters with SP before further processing or forwarding of that message.''
    400 Close_extension\<close>

subsection \<open>RFC 9112 \<section>6 Message Body\<close>

text \<open>
  R9112-6.1-09 (SHOULD, 501), RFC 9112 \<section>6.1:

  ``A server that receives a request message with a transfer coding it does not understand SHOULD respond with 501 (Not Implemented).''

  Parameter: @{text known_codings} (compared case-insensitively, as transfer-coding names are).
\<close>

definition pred_R9112_6_1_09 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9112_6_1_09 cfg req \<longleftrightarrow>
    (case known_codings cfg of
       Some ks \<Rightarrow> \<exists>m \<in> set (te_codings req). \<not> (\<exists>k \<in> set ks. ci_equal (coding_name m) k)
     | None \<Rightarrow> False)\<close>

definition rq_R9112_6_1_09 :: requirement where
  \<open>rq_R9112_6_1_09 = mkreq ''R9112-6.1-09'' ''RFC 9112'' ''6.1'' SHOULD
    ''A server that receives a request message with a transfer coding it does not understand SHOULD respond with 501 (Not Implemented).''
    501 Close_extension\<close>

text \<open>
  R9112-6.3-02 (OUGHT, 400 implied), RFC 9112 \<section>6.3, item 3 (a message with both Transfer-Encoding and Content-Length):

  ``Such a message might indicate an attempt to perform request smuggling (Section 11.2) or response splitting (Section 11.1) and ought to be handled as an error.''

  Off in the default selection (level OUGHT); see ambiguity A-5.
\<close>

definition pred_R9112_6_3_02 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9112_6_3_02 cfg req \<longleftrightarrow> field_values req ''Transfer-Encoding'' \<noteq> [] \<and> field_values req ''Content-Length'' \<noteq> []\<close>

definition rq_R9112_6_3_02 :: requirement where
  \<open>rq_R9112_6_3_02 = mkreq ''R9112-6.3-02'' ''RFC 9112'' ''6.3'' OUGHT
    ''Such a message might indicate an attempt to perform request smuggling (Section 11.2) or response splitting (Section 11.1) and ought to be handled as an error.''
    400 Close_extension\<close>

text \<open>
  R9112-6.3-04 (MUST, 400 and close), RFC 9112 \<section>6.3, item 4:

  ``If a Transfer-Encoding header field is present in a request and the chunked transfer coding is not the final encoding, the message body length cannot be determined reliably; the server
  MUST respond with the 400 (Bad Request) status code and then close the connection.''
\<close>

definition pred_R9112_6_3_04 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9112_6_3_04 cfg req \<longleftrightarrow> field_values req ''Transfer-Encoding'' \<noteq> [] \<and> \<not> chunked_is_final req\<close>

definition rq_R9112_6_3_04 :: requirement where
  \<open>rq_R9112_6_3_04 = mkreq ''R9112-6.3-04'' ''RFC 9112'' ''6.3'' MUST
    ''If a Transfer-Encoding header field is present in a request and the chunked transfer coding is not the final encoding, the message body length cannot be determined reliably; the server MUST respond with the 400 (Bad Request) status code and then close the connection.''
    400 Close_RFC\<close>

text \<open>
  R9112-6.3-05 (MUST) and R9112-6.3-06 (MUST, 400 and close), RFC 9112 \<section>6.3, item 5:

  ``If a message is received without Transfer-Encoding and with an invalid Content-Length header field, then the message framing is invalid and the recipient MUST treat it as an unrecoverable
  error, unless the field value can be successfully parsed as a comma-separated list (Section 5.6.1 of [HTTP]), all values in the list are valid, and all values in the list are the same
  (in which case, the message is processed with that single value used as the Content-Length field value).''

  ``If the unrecoverable error is in a request message, the server MUST respond with a 400 (Bad Request) status code and then close the connection.''

  Content-Length is valid if there is one field line and its value is in @{term Content_Length}. With option @{text CL_list_of_equal_values} several field lines and comma-separated lists are
  also valid when every member is a @{term Content_Length} and all members are identical as strings. (Equal numeric values with different leading zeros are treated as different.)
  Both rows share this predicate.
\<close>

definition content_length_valid :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>content_length_valid cfg req \<longleftrightarrow>
    (let vs = field_values req ''Content-Length'' in
      (case vs of [v] \<Rightarrow> v \<in> lang Content_Length | _ \<Rightarrow> False) \<or>
      (CL_list_of_equal_values cfg \<and>
        (let ms = concat (map list_members vs) in ms \<noteq> [] \<and> (\<forall>m \<in> set ms. m \<in> lang Content_Length \<and> m = hd ms))))\<close>

definition pred_R9112_6_3_05 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9112_6_3_05 cfg req \<longleftrightarrow>
    field_values req ''Transfer-Encoding'' = [] \<and> field_values req ''Content-Length'' \<noteq> [] \<and> \<not> content_length_valid cfg req\<close>

definition rq_R9112_6_3_05 :: requirement where
  \<open>rq_R9112_6_3_05 = mkreq ''R9112-6.3-05'' ''RFC 9112'' ''6.3'' MUST
    ''If a message is received without Transfer-Encoding and with an invalid Content-Length header field, then the message framing is invalid and the recipient MUST treat it as an unrecoverable error, unless the field value can be successfully parsed as a comma-separated list (Section 5.6.1 of [HTTP]), all values in the list are valid, and all values in the list are the same (in which case, the message is processed with that single value used as the Content-Length field value).''
    400 Close_RFC\<close>

definition rq_R9112_6_3_06 :: requirement where
  \<open>rq_R9112_6_3_06 = mkreq ''R9112-6.3-06'' ''RFC 9112'' ''6.3'' MUST
    ''If the unrecoverable error is in a request message, the server MUST respond with a 400 (Bad Request) status code and then close the connection.''
    400 Close_RFC\<close>

subsection \<open>RFC 9112 \<section>7 Transfer Codings\<close>

text \<open>
  R9112-7.1-02 (MUST), RFC 9112 \<section>7.1:

  ``A recipient MUST be able to parse and decode the chunked transfer coding.''

  Read as: a request whose final transfer coding is chunked and whose body does not begin with a complete chunked-body is malformed (400, by A-11). See @{term chunk_framing_ok}.
\<close>

definition pred_R9112_7_1_02 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9112_7_1_02 cfg req \<longleftrightarrow> chunked_is_final req \<and> \<not> chunk_framing_ok (req_body req)\<close>

definition rq_R9112_7_1_02 :: requirement where
  \<open>rq_R9112_7_1_02 = mkreq ''R9112-7.1-02'' ''RFC 9112'' ''7.1'' MUST
    ''A recipient MUST be able to parse and decode the chunked transfer coding.''
    400 Close_extension\<close>

text \<open>
  R9112-7.1-04 (SHOULD), RFC 9112 \<section>7.1:

  ``The chunked coding does not define any parameters. Their presence SHOULD be treated as an error.''
\<close>

definition pred_R9112_7_1_04 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9112_7_1_04 cfg req \<longleftrightarrow>
    (\<exists>m \<in> set (te_codings req). ci_equal (coding_name m) ''chunked'' \<and> has_parameters m)\<close>

definition rq_R9112_7_1_04 :: requirement where
  \<open>rq_R9112_7_1_04 = mkreq ''R9112-7.1-04'' ''RFC 9112'' ''7.1'' SHOULD
    ''The chunked coding does not define any parameters. Their presence SHOULD be treated as an error.''
    400 Close_extension\<close>

text \<open>
  R9112-7.2-01 (SHOULD), RFC 9112 \<section>7.2 (the compression codings gzip, deflate, compress and their x- aliases of \<section>7.2):

  ``The presence of parameters with any of these compression codings SHOULD be treated as an error.''
\<close>

definition compression_coding :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>compression_coding n \<longleftrightarrow> (\<exists>k \<in> set [''gzip'', ''x-gzip'', ''deflate'', ''compress'', ''x-compress'']. ci_equal n k)\<close>

definition pred_R9112_7_2_01 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9112_7_2_01 cfg req \<longleftrightarrow> (\<exists>m \<in> set (te_codings req). compression_coding (coding_name m) \<and> has_parameters m)\<close>

definition rq_R9112_7_2_01 :: requirement where
  \<open>rq_R9112_7_2_01 = mkreq ''R9112-7.2-01'' ''RFC 9112'' ''7.2'' SHOULD
    ''The presence of parameters with any of these compression codings SHOULD be treated as an error.''
    400 Close_extension\<close>

subsection \<open>RFC 9110 \<section>6.2, \<section>7.1 and \<section>9.3.6\<close>

text \<open>
  R9110-6.2-06 (MAY, 505), RFC 9110 \<section>6.2:

  ``A server can send a 505 (HTTP Version Not Supported) response if it wishes, for any reason, to refuse service of the client's major protocol version.''

  A permission, so off in the default selection; when enabled it refuses every major version other than 1.
\<close>

definition pred_R9110_6_2_06 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9110_6_2_06 cfg req \<longleftrightarrow> length (req_version req) = 8 \<and> ver_major (req_version req) \<noteq> 1\<close>

definition rq_R9110_6_2_06 :: requirement where
  \<open>rq_R9110_6_2_06 = mkreq ''R9110-6.2-06'' ''RFC 9110'' ''6.2'' MAY
    ''A server can send a 505 (HTTP Version Not Supported) response if it wishes, for any reason, to refuse service of the client's major protocol version.''
    505 Close_extension\<close>

text \<open>
  R9110-7.1-01 (MUST NOT, 400 implied), RFC 9110 \<section>7.1 (about authority-form, used only with CONNECT, and asterisk-form, used only with OPTIONS):

  ``These forms MUST NOT be used with other methods.''

  Violated by the target @{verbatim \<open>*\<close>} with a method other than OPTIONS, and by an authority-form target with a method other than CONNECT. The ABNF cannot tell
  @{verbatim \<open>example.com:80\<close>} from an absolute-form target with scheme @{verbatim \<open>example.com\<close>} (see @{term absolute_form}), so a target that is also an absolute-form is not
  counted as an authority-form. Method names are case-sensitive.
\<close>

definition pred_R9110_7_1_01 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9110_7_1_01 cfg req \<longleftrightarrow>
    (req_target req = ''*'' \<and> req_method req \<noteq> ''OPTIONS'') \<or>
    (req_target req \<in> lang authority_form \<and> req_target req \<notin> lang absolute_form \<and> req_method req \<noteq> ''CONNECT'')\<close>

definition rq_R9110_7_1_01 :: requirement where
  \<open>rq_R9110_7_1_01 = mkreq ''R9110-7.1-01'' ''RFC 9110'' ''7.1'' MUST_NOT
    ''These forms MUST NOT be used with other methods.''
    400 Close_extension\<close>

text \<open>
  R9110-9.3.6-02 (MUST, 400 typically), RFC 9110 \<section>9.3.6:

  ``A server MUST reject a CONNECT request that targets an empty or invalid port number, typically by responding with a 400 (Bad Request) status code.''

  Violated by a CONNECT request whose target (an authority-form) has an empty port or a port above 65535.
\<close>

definition pred_R9110_9_3_6_02 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9110_9_3_6_02 cfg req \<longleftrightarrow>
    req_method req = ''CONNECT'' \<and> req_target req \<in> lang authority_form \<and>
    (let p = rev (takeWhile (\<lambda>c. c \<noteq> colon_octet) (rev (req_target req))) in p = [] \<or> 65535 < decimal_value p)\<close>

definition rq_R9110_9_3_6_02 :: requirement where
  \<open>rq_R9110_9_3_6_02 = mkreq ''R9110-9.3.6-02'' ''RFC 9110'' ''9.3.6'' MUST
    ''A server MUST reject a CONNECT request that targets an empty or invalid port number, typically by responding with a 400 (Bad Request) status code.''
    400 Close_extension\<close>

subsection \<open>RFC 9112 \<section>3.3, \<section>6, \<section>7.1.1 and Appendix C.1\<close>

text \<open>
  R9112-3.3-01 (MAY, lower-case ``can''; ambiguity A-17), RFC 9112 \<section>3.3:

  ``If the target URI's authority component is empty and its URI scheme requires a non-empty authority (as is the case for "http" and "https"), the server can reject the request or determine whether a configured default applies that is consistent with the incoming connection's context.''

  The authority of a request whose target is in origin-form (or the asterisk) is reconstructed from the Host field line (RFC 9112 \<section>3.3); it is empty when there is no Host field line
  (HTTP/1.0) or every Host field line is empty. For the absolute-form the authority is that of the target (rows R9110-4.2.1-02 and R9110-4.2.2-02) and for the authority-form it is the target itself.
  The default configuration of the server is not modelled: this row is a permission to reject, so it is off in the default selection.
\<close>

definition pred_R9112_3_3_01 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9112_3_3_01 cfg req \<longleftrightarrow>
    (req_target req \<in> lang origin_form \<or> req_target req = ''*'') \<and> (\<forall>h \<in> set (field_values req ''Host''). h = [])\<close>

definition rq_R9112_3_3_01 :: requirement where
  \<open>rq_R9112_3_3_01 = mkreq ''R9112-3.3-01'' ''RFC 9112'' ''3.3'' MAY
    ''If the target URI's authority component is empty and its URI scheme requires a non-empty authority (as is the case for "http" and "https"), the server can reject the request or determine whether a configured default applies that is consistent with the incoming connection's context.''
    400 Close_extension\<close>

text \<open>
  R9112-6.1-12 (MAY), RFC 9112 \<section>6.1:

  ``A server MAY reject a request that contains both Content-Length and Transfer-Encoding or process such a request in accordance with the Transfer-Encoding alone.''

  The reject branch is the same check as R9112-6.3-02 (@{const pred_R9112_6_3_02}); the other branch is how @{text Framing} determines the length of such a request (the Transfer-Encoding wins).
  The obligation of R9112-6.1-13 to close the connection afterwards is a response-side obligation and is not part of the predicate (ambiguity A-5).
\<close>

definition pred_R9112_6_1_12 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9112_6_1_12 cfg req \<longleftrightarrow> pred_R9112_6_3_02 cfg req\<close>

definition rq_R9112_6_1_12 :: requirement where
  \<open>rq_R9112_6_1_12 = mkreq ''R9112-6.1-12'' ''RFC 9112'' ''6.1'' MAY
    ''A server MAY reject a request that contains both Content-Length and Transfer-Encoding or process such a request in accordance with the Transfer-Encoding alone.''
    400 Close_extension\<close>

text \<open>
  R9112-6.3-11 (MAY, 411), RFC 9112 \<section>6.3:

  ``A server MAY reject a request that contains a message body but not a Content-Length by responding with 411 (Length Required).''

  A request has a message body but no Content-Length when it has a Transfer-Encoding field and no Content-Length field (a request without either has no body, \<section>6.3 item 7).
\<close>

definition pred_R9112_6_3_11 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9112_6_3_11 cfg req \<longleftrightarrow> field_values req ''Transfer-Encoding'' \<noteq> [] \<and> field_values req ''Content-Length'' = []\<close>

definition rq_R9112_6_3_11 :: requirement where
  \<open>rq_R9112_6_3_11 = mkreq ''R9112-6.3-11'' ''RFC 9112'' ''6.3'' MAY
    ''A server MAY reject a request that contains a message body but not a Content-Length by responding with 411 (Length Required).''
    411 Close_none\<close>

text \<open>
  R9112-7.1.1-02 (OUGHT, ``appropriate 4xx''; ambiguity A-9), RFC 9112 \<section>7.1.1:

  ``A server ought to limit the total length of chunk extensions received in a request to an amount reasonable for the services provided, in the same way that it applies length limitations and timeouts for other parts of a message, and generate an appropriate 4xx (Client Error) response if that amount is exceeded.''

  Parameter: @{text max_chunk_ext_length}, the limit on the total number of octets of @{term chunk_ext} over all chunks (including that of the last chunk) of the chunked body.
  @{text chunked_ext_total} is @{term chunked_body_decodes} with the sum of the extension lengths as its result; 400 is chosen from the conforming statuses.
\<close>

inductive chunked_ext_total :: \<open>octet list \<Rightarrow> nat \<Rightarrow> bool\<close> where
  ext_last:
    \<open>\<lbrakk> digits \<in> lang chunk_size; hex_value digits = 0; ext \<in> lang chunk_ext; trailer \<in> lang trailer_section \<rbrakk> \<Longrightarrow>
     chunked_ext_total (digits @ ext @ crlf_octets @ trailer @ crlf_octets) (length ext)\<close>
| ext_chunk:
    \<open>\<lbrakk> digits \<in> lang chunk_size; ext \<in> lang chunk_ext; data \<in> lang chunk_data; length data = hex_value digits;
       chunked_ext_total rest ext_len \<rbrakk> \<Longrightarrow>
     chunked_ext_total (digits @ ext @ crlf_octets @ data @ crlf_octets @ rest) (length ext + ext_len)\<close>

lemma chunked_ext_total_decodes:
  \<open>chunked_ext_total body ext_len \<Longrightarrow> \<exists>content trailer. chunked_body_decodes body content trailer\<close>
  by (induction rule: chunked_ext_total.induct) (blast intro: chunked_body_decodes.decodes_last, blast intro: chunked_body_decodes.decodes_chunk)

definition pred_R9112_7_1_1_02 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9112_7_1_1_02 cfg req \<longleftrightarrow>
    chunked_is_final req \<and>
    (case max_chunk_ext_length cfg of
       Some limit \<Rightarrow> \<exists>pre post ext_len. req_body req = pre @ post \<and> chunked_ext_total pre ext_len \<and> limit < ext_len
     | None \<Rightarrow> False)\<close>

text \<open>
  @{const pred_R9112_7_1_1_02} quantifies over the decompositions of the body and is not executable; it is not needed for evaluating the default selection (the row is OUGHT), so
  evaluation of it is aborted instead of failing code generation for @{text requirement_table}.
\<close>

declare [[code abort: pred_R9112_7_1_1_02]]

definition rq_R9112_7_1_1_02 :: requirement where
  \<open>rq_R9112_7_1_1_02 = mkreq ''R9112-7.1.1-02'' ''RFC 9112'' ''7.1.1'' OUGHT
    ''A server ought to limit the total length of chunk extensions received in a request to an amount reasonable for the services provided, in the same way that it applies length limitations and timeouts for other parts of a message, and generate an appropriate 4xx (Client Error) response if that amount is exceeded.''
    400 Close_extension\<close>

text \<open>
  R9112-C.1-01 (OUGHT), RFC 9112 Appendix C.1 (Changes from HTTP/0.9):

  ``Any server that implements name-based virtual hosts ought to disable support for HTTP/0.9.''

  An HTTP/0.9 request has a request-line without an HTTP-version (@{verbatim \<open>GET /\<close>}); it is not in @{term request_line}, so the grammar already rejects it (R9112-2.2-10) and the
  requirement only matters for a server that chooses to support it. The shape of the line is not in the pinned RFCs (it is RFC 1945's ``Simple-Request''); @{text request_line_09} is its
  approximation @{verbatim \<open>method SP request-target\<close>}. This is a check of the first line of a header section that has an empty line (@{term head_lines}); a bare @{verbatim \<open>GET /\<close>} CRLF without an empty line
  is not a header section and is caught by the grammar only.
\<close>

definition request_line_09 :: abnf where
  \<open>request_line_09 = method \<odot> SP \<odot> request_target\<close>

definition pred_R9112_C_1_01 :: \<open>server_config \<Rightarrow> octet list list \<Rightarrow> bool\<close> where
  \<open>pred_R9112_C_1_01 cfg ls \<longleftrightarrow> hd ls \<in> lang request_line_09\<close>

definition rq_R9112_C_1_01 :: requirement where
  \<open>rq_R9112_C_1_01 = mkreq ''R9112-C.1-01'' ''RFC 9112'' ''C.1'' OUGHT
    ''Any server that implements name-based virtual hosts ought to disable support for HTTP/0.9.''
    400 Close_extension\<close>

subsection \<open>RFC 9110 \<section>4.2: empty host and userinfo in an absolute-form target\<close>

text \<open>
  The authority of an absolute-form target: for @{verbatim \<open>scheme://authority/...\<close>} the octets after the @{verbatim \<open>//\<close>} up to the first @{verbatim \<open>/\<close>}, @{verbatim \<open>?\<close>} or @{verbatim \<open>#\<close>}.
  Its host is empty when what follows the userinfo (up to the first @{verbatim \<open>@\<close>}, if any) is empty or starts with the port delimiter. A target in @{term absolute_form} without @{verbatim \<open>//\<close>} has no authority.
\<close>

definition uri_scheme :: \<open>octet list \<Rightarrow> octet list\<close> where
  \<open>uri_scheme t = takeWhile (\<lambda>c. c \<noteq> colon_octet) t\<close>

definition uri_authority :: \<open>octet list \<Rightarrow> octet list option\<close> where
  \<open>uri_authority t =
    (let rest = drop 1 (dropWhile (\<lambda>c. c \<noteq> colon_octet) t) in
     if take 2 rest = ''//'' then Some (takeWhile (\<lambda>c. c \<noteq> CHR 0x2F \<and> c \<noteq> CHR 0x3F \<and> c \<noteq> CHR 0x23) (drop 2 rest)) else None)\<close>

definition authority_has_userinfo :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>authority_has_userinfo a \<longleftrightarrow> CHR 0x40 \<in> set a\<close>

definition authority_host_empty :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>authority_host_empty a \<longleftrightarrow>
    (let h = (if authority_has_userinfo a then tl (dropWhile (\<lambda>c. c \<noteq> CHR 0x40) a) else a) in h = [] \<or> hd h = colon_octet)\<close>

definition http_uri_target :: \<open>octet list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>http_uri_target scheme_name t \<longleftrightarrow> t \<in> lang absolute_form \<and> ci_equal (uri_scheme t) scheme_name\<close>

text \<open>
  R9110-4.2.1-02 (MUST, 400 implied; ambiguity A-11), RFC 9110 \<section>4.2.1:

  ``A recipient that processes such a URI reference MUST reject it as invalid.''

  ``Such a URI reference'' is the ``http'' URI with an empty host identifier of the preceding sentence (``A sender MUST NOT generate an "http" URI with an empty host identifier.'').
  Violated by an absolute-form target with scheme @{verbatim \<open>http\<close>} (case-insensitive) whose host is empty. The grammar admits an empty host, since @{verbatim \<open>reg-name\<close>} may be empty.
\<close>

definition pred_R9110_4_2_1_02 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9110_4_2_1_02 cfg req \<longleftrightarrow>
    http_uri_target ''http'' (req_target req) \<and> (case uri_authority (req_target req) of Some a \<Rightarrow> authority_host_empty a | None \<Rightarrow> False)\<close>

definition rq_R9110_4_2_1_02 :: requirement where
  \<open>rq_R9110_4_2_1_02 = mkreq ''R9110-4.2.1-02'' ''RFC 9110'' ''4.2.1'' MUST
    ''A recipient that processes such a URI reference MUST reject it as invalid.''
    400 Close_extension\<close>

text \<open>
  R9110-4.2.2-02 (MUST, 400 implied), RFC 9110 \<section>4.2.2:

  ``A recipient that processes such a URI reference MUST reject it as invalid.''

  As R9110-4.2.1-02 for the scheme @{verbatim \<open>https\<close>} (``A sender MUST NOT generate an "https" URI with an empty host identifier.'').
\<close>

definition pred_R9110_4_2_2_02 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9110_4_2_2_02 cfg req \<longleftrightarrow>
    http_uri_target ''https'' (req_target req) \<and> (case uri_authority (req_target req) of Some a \<Rightarrow> authority_host_empty a | None \<Rightarrow> False)\<close>

definition rq_R9110_4_2_2_02 :: requirement where
  \<open>rq_R9110_4_2_2_02 = mkreq ''R9110-4.2.2-02'' ''RFC 9110'' ''4.2.2'' MUST
    ''A recipient that processes such a URI reference MUST reject it as invalid.''
    400 Close_extension\<close>

text \<open>
  R9110-4.2.4-02 (SHOULD, 400 implied), RFC 9110 \<section>4.2.4:

  ``Before making use of an "http" or "https" URI reference received from an untrusted source, a recipient SHOULD parse for userinfo and treat its presence as an error; it is likely being used to obscure the authority for the sake of phishing attacks.''

  A request-target is an input from an untrusted source. Violated by an absolute-form target with scheme @{verbatim \<open>http\<close>} or @{verbatim \<open>https\<close>} whose authority has a userinfo.
  The Host field of the request is a field value that is only the authority, not a URI reference, so it is not checked. \<section>3.2.2-05 of RFC 9112 (the origin server ignores the Host field of an absolute-form request)
  and ambiguity A-3 give no consistency requirement between the target's host and the Host field value, so none is modelled.
\<close>

definition pred_R9110_4_2_4_02 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9110_4_2_4_02 cfg req \<longleftrightarrow>
    (http_uri_target ''http'' (req_target req) \<or> http_uri_target ''https'' (req_target req)) \<and>
    (case uri_authority (req_target req) of Some a \<Rightarrow> authority_has_userinfo a | None \<Rightarrow> False)\<close>

definition rq_R9110_4_2_4_02 :: requirement where
  \<open>rq_R9110_4_2_4_02 = mkreq ''R9110-4.2.4-02'' ''RFC 9110'' ''4.2.4'' SHOULD
    ''Before making use of an "http" or "https" URI reference received from an untrusted source, a recipient SHOULD parse for userinfo and treat its presence as an error; it is likely being used to obscure the authority for the sake of phishing attacks.''
    400 Close_extension\<close>

subsection \<open>RFC 9110 \<section>5.4 Field Limits\<close>

text \<open>
  R9110-5.4-02 (MUST, ``appropriate 4xx''; ambiguity A-9), RFC 9110 \<section>5.4:

  ``A server that receives a request header field line, field value, or set of fields larger than it wishes to process MUST respond with an appropriate 4xx (Client Error) status code.''

  Parameters: @{text max_field_line_length} (octets of a header line without its line terminator), @{text max_field_value_length} (octets of the value without the optional whitespace around it)
  and @{text max_field_section_length} (octets of all header lines, each with its CRLF). 431 (RFC 6585, not one of the pinned RFCs) is the status chosen from the conforming ones (400, 413, 414, 431).
  The limits are the server's own; with no limit the requirement cannot fire. A request that exceeds the limit is malformed only relative to the configuration, as for R9112-3-02 and R9112-3-03.
\<close>

definition pred_R9110_5_4_02 :: \<open>server_config \<Rightarrow> octet list list \<Rightarrow> bool\<close> where
  \<open>pred_R9110_5_4_02 cfg ls \<longleftrightarrow>
    (let hs = header_lines cfg ls in
      (case max_field_line_length cfg of Some n \<Rightarrow> \<exists>l \<in> set hs. n < length l | None \<Rightarrow> False) \<or>
      (case max_field_value_length cfg of Some n \<Rightarrow> \<exists>l \<in> set hs. n < length (trim_ows (after_colon l)) | None \<Rightarrow> False) \<or>
      (case max_field_section_length cfg of Some n \<Rightarrow> n < sum_list (map (\<lambda>l. length l + 2) hs) | None \<Rightarrow> False))\<close>

definition rq_R9110_5_4_02 :: requirement where
  \<open>rq_R9110_5_4_02 = mkreq ''R9110-5.4-02'' ''RFC 9110'' ''5.4'' MUST
    ''A server that receives a request header field line, field value, or set of fields larger than it wishes to process MUST respond with an appropriate 4xx (Client Error) status code.''
    431 Close_extension\<close>

subsection \<open>RFC 9110 \<section>6.2-07, \<section>9.1, \<section>9.3 and \<section>10.1.1\<close>

text \<open>
  R9110-6.2-07 (SHOULD, LENIENCY), RFC 9110 \<section>6.2:

  ``A recipient that receives a message with a major version number that it implements and a minor version number higher than what it implements SHOULD process the message as if it were in the highest minor version within that major version to which the recipient is conformant.''

  This is a duty to be lenient: it forbids rejecting a request only because of its minor version (@{verbatim \<open>HTTP/1.9\<close>} is in @{term HTTP_version}). It is not a property of a request that can be violated, so the
  check never fires (see the note of the requirement table); the requirement acts through @{const http11_semantics}, which the HTTP/1.1-specific requirements use (R9112-3.2-06 and the framing of @{text Framing}).
\<close>

definition pred_R9110_6_2_07 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9110_6_2_07 cfg req \<longleftrightarrow> False\<close>

definition rq_R9110_6_2_07 :: requirement where
  \<open>rq_R9110_6_2_07 = mkreq ''R9110-6.2-07'' ''RFC 9110'' ''6.2'' SHOULD
    ''A recipient that receives a message with a major version number that it implements and a minor version number higher than what it implements SHOULD process the message as if it were in the highest minor version within that major version to which the recipient is conformant.''
    400 Close_none\<close>

text \<open>
  R9110-9.1-02 (SHOULD, 501), RFC 9110 \<section>9.1:

  ``An origin server that receives a request method that is unrecognized or not implemented SHOULD respond with the 501 (Not Implemented) status code.''

  Parameter: @{text known_methods}; method names are case-sensitive (RFC 9110 \<section>9.1).
\<close>

definition pred_R9110_9_1_02 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9110_9_1_02 cfg req \<longleftrightarrow> (case known_methods cfg of Some ms \<Rightarrow> req_method req \<notin> set ms | None \<Rightarrow> False)\<close>

definition rq_R9110_9_1_02 :: requirement where
  \<open>rq_R9110_9_1_02 = mkreq ''R9110-9.1-02'' ''RFC 9110'' ''9.1'' SHOULD
    ''An origin server that receives a request method that is unrecognized or not implemented SHOULD respond with the 501 (Not Implemented) status code.''
    501 Close_extension\<close>

text \<open>
  R9110-9.3.1-01, R9110-9.3.2-03 and R9110-9.3.5-01 (MAY-allowance, SHOULD NOT for the client; ambiguity A-4), RFC 9110 \<section>9.3.1 (GET), \<section>9.3.2 (HEAD), \<section>9.3.5 (DELETE):

  ``Although request message framing is independent of the method used, content received in a GET request has no generally defined semantics, cannot alter the meaning or target of the request, and might lead some implementations to reject the request and close the connection because of its potential as a request smuggling attack (Section 11.2 of [HTTP/1.1]).  A client SHOULD NOT generate content in a GET request unless it is made directly to an origin server that has previously indicated, in or out of band, that such a request has a purpose and will be adequately supported.  An origin server SHOULD NOT rely on private agreements to receive content, since participants in HTTP communication are often unaware of intermediaries along the request chain.''

  (and the same sentences for HEAD and DELETE). The only server behaviour allowed is to reject; framing is unchanged. The predicate holds for a request of that method that declares content: a Transfer-Encoding
  field, or a valid Content-Length above zero. The level is MAY, so the rows are off in the default selection. TRACE (R9110-9.3.8-04) is a MUST NOT for the client only and is not
  checked on a received request (docs/REQUIREMENTS.md: SENDER-ONLY).
\<close>

definition content_length_value :: \<open>http_request \<Rightarrow> nat\<close> where
  \<open>content_length_value req = decimal_value (hd (concat (map list_members (field_values req ''Content-Length''))))\<close>

definition declares_content :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>declares_content cfg req \<longleftrightarrow>
    field_values req ''Transfer-Encoding'' \<noteq> [] \<or> (content_length_valid cfg req \<and> 0 < content_length_value req)\<close>

definition pred_R9110_9_3_1_01 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9110_9_3_1_01 cfg req \<longleftrightarrow> req_method req = ''GET'' \<and> declares_content cfg req\<close>

definition pred_R9110_9_3_2_03 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9110_9_3_2_03 cfg req \<longleftrightarrow> req_method req = ''HEAD'' \<and> declares_content cfg req\<close>

definition pred_R9110_9_3_5_01 :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9110_9_3_5_01 cfg req \<longleftrightarrow> req_method req = ''DELETE'' \<and> declares_content cfg req\<close>

definition mkreq_content_on :: \<open>string \<Rightarrow> string \<Rightarrow> string \<Rightarrow> requirement\<close> where
  \<open>mkreq_content_on rid sec method_name =
    mkreq rid ''RFC 9110'' sec MAY
      (''Although request message framing is independent of the method used, content received in a '' @ method_name @ '' request has no generally defined semantics, cannot alter the meaning or target of the request, and might lead some implementations to reject the request and close the connection because of its potential as a request smuggling attack (Section 11.2 of [HTTP/1.1]).  A client SHOULD NOT generate content in a '' @ method_name @ '' request unless it is made directly to an origin server that has previously indicated, in or out of band, that such a request has a purpose and will be adequately supported.  An origin server SHOULD NOT rely on private agreements to receive content, since participants in HTTP communication are often unaware of intermediaries along the request chain.'')
      400 Close_none\<close>

definition rq_R9110_9_3_1_01 :: requirement where
  \<open>rq_R9110_9_3_1_01 = mkreq_content_on ''R9110-9.3.1-01'' ''9.3.1'' ''GET''\<close>

definition rq_R9110_9_3_2_03 :: requirement where
  \<open>rq_R9110_9_3_2_03 = mkreq_content_on ''R9110-9.3.2-03'' ''9.3.2'' ''HEAD''\<close>

definition rq_R9110_9_3_5_01 :: requirement where
  \<open>rq_R9110_9_3_5_01 = mkreq_content_on ''R9110-9.3.5-01'' ''9.3.5'' ''DELETE''\<close>

text \<open>
  R9110-10.1.1-04a (MAY, 417), RFC 9110 \<section>10.1.1:

  ``A server that receives an Expect field value containing a member other than 100-continue MAY respond with a 417 (Expectation Failed) status code to indicate that the unexpected expectation cannot be met.''

  The members are those of the list-based Expect field (@{term list_members}, over all Expect field lines); the name of a member is what precedes any @{verbatim \<open>=\<close>}, @{verbatim \<open>;\<close>} or whitespace,
  compared case-insensitively. R9110-10.1.1-05 (a 100-continue expectation in an HTTP/1.0 request is ignored) is not a rejection and is not modelled; the check applies to every version.
\<close>

definition expectation_name :: \<open>octet list \<Rightarrow> octet list\<close> where
  \<open>expectation_name m = takeWhile (\<lambda>c. c \<noteq> CHR 0x3D \<and> c \<noteq> CHR 0x3B \<and> \<not> ows_octet c) m\<close>

definition pred_R9110_10_1_1_04a :: \<open>server_config \<Rightarrow> http_request \<Rightarrow> bool\<close> where
  \<open>pred_R9110_10_1_1_04a cfg req \<longleftrightarrow>
    (\<exists>m \<in> set (concat (map list_members (field_values req ''Expect''))). \<not> ci_equal (expectation_name m) ''100-continue'')\<close>

definition rq_R9110_10_1_1_04a :: requirement where
  \<open>rq_R9110_10_1_1_04a = mkreq ''R9110-10.1.1-04a'' ''RFC 9110'' ''10.1.1'' MAY
    ''A server that receives an Expect field value containing a member other than 100-continue MAY respond with a 417 (Expectation Failed) status code to indicate that the unexpected expectation cannot be met.''
    417 Close_none\<close>

subsection \<open>The table and malformed_request\<close>

definition requirement_table :: \<open>(requirement \<times> rq_check) list\<close> where
  \<open>requirement_table =
    [(rq_R9112_2_2_04, Lexical pred_R9112_2_2_04),
     (rq_R9112_2_2_09, Lexical pred_R9112_2_2_09),
     (rq_R9112_2_2_10, Grammar),
     (rq_R9112_3_02, Semantic pred_R9112_3_02),
     (rq_R9112_3_03, Semantic pred_R9112_3_03),
     (rq_R9112_3_2_06, Semantic pred_R9112_3_2_06),
     (rq_R9112_5_1_01, Lexical pred_R9112_5_1_01),
     (rq_R9112_5_2_02, Lexical pred_R9112_5_2_02),
     (rq_R9110_5_5_04, Lexical pred_R9110_5_5_04),
     (rq_R9112_6_1_09, Semantic pred_R9112_6_1_09),
     (rq_R9112_6_3_02, Semantic pred_R9112_6_3_02),
     (rq_R9112_6_3_04, Semantic pred_R9112_6_3_04),
     (rq_R9112_6_3_05, Semantic pred_R9112_6_3_05),
     (rq_R9112_6_3_06, Semantic pred_R9112_6_3_05),
     (rq_R9112_7_1_02, Semantic pred_R9112_7_1_02),
     (rq_R9112_7_1_04, Semantic pred_R9112_7_1_04),
     (rq_R9112_7_2_01, Semantic pred_R9112_7_2_01),
     (rq_R9110_6_2_06, Semantic pred_R9110_6_2_06),
     (rq_R9110_7_1_01, Semantic pred_R9110_7_1_01),
     (rq_R9110_9_3_6_02, Semantic pred_R9110_9_3_6_02),
     (rq_R9112_3_3_01, Semantic pred_R9112_3_3_01),
     (rq_R9112_6_1_12, Semantic pred_R9112_6_1_12),
     (rq_R9112_6_3_11, Semantic pred_R9112_6_3_11),
     (rq_R9112_7_1_1_02, Semantic pred_R9112_7_1_1_02),
     (rq_R9112_C_1_01, Lexical pred_R9112_C_1_01),
     (rq_R9110_4_2_1_02, Semantic pred_R9110_4_2_1_02),
     (rq_R9110_4_2_2_02, Semantic pred_R9110_4_2_2_02),
     (rq_R9110_4_2_4_02, Semantic pred_R9110_4_2_4_02),
     (rq_R9110_5_4_02, Lexical pred_R9110_5_4_02),
     (rq_R9110_6_2_07, Semantic pred_R9110_6_2_07),
     (rq_R9110_9_1_02, Semantic pred_R9110_9_1_02),
     (rq_R9110_9_3_1_01, Semantic pred_R9110_9_3_1_01),
     (rq_R9110_9_3_2_03, Semantic pred_R9110_9_3_2_03),
     (rq_R9110_9_3_5_01, Semantic pred_R9110_9_3_5_01),
     (rq_R9110_10_1_1_04a, Semantic pred_R9110_10_1_1_04a)]\<close>

text \<open>
  @{text \<open>fires cfg raw check\<close>}: the check finds a violation in @{text raw}. Lexical checks see the header lines before repair; the grammar and semantic checks see the message after
  @{term normalise}. A semantic check holds if some decomposition of the normalised message violates it (the decomposition is in fact unique for messages of the grammar).
\<close>

primrec fires :: \<open>server_config \<Rightarrow> octet list \<Rightarrow> rq_check \<Rightarrow> bool\<close> where
  \<open>fires cfg raw Grammar = (normalise (lenient cfg) raw \<notin> lang HTTP_message_request)\<close>
| \<open>fires cfg raw (Lexical p) = (case head_lines (lenient cfg) raw of Some (ls, _) \<Rightarrow> ls \<noteq> [] \<and> p cfg ls | None \<Rightarrow> False)\<close>
| \<open>fires cfg raw (Semantic p) = (\<exists>req. parses_request (normalise (lenient cfg) raw) req \<and> p cfg req)\<close>

text \<open>
  A complete octet sequence @{text raw} is a malformed request for configuration @{text cfg} and selection @{text sel} if some enabled requirement of the table is violated.
  @{text \<open>violated cfg raw\<close>} lists the (ids of the) requirements it violates, regardless of selection.
\<close>

definition malformed_request :: \<open>server_config \<Rightarrow> selection \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>malformed_request cfg sel raw \<longleftrightarrow> (\<exists>e \<in> set requirement_table. sel (fst e) \<and> fires cfg raw (snd e))\<close>

definition violates :: \<open>server_config \<Rightarrow> octet list \<Rightarrow> requirement \<Rightarrow> bool\<close> where
  \<open>violates cfg raw r \<longleftrightarrow> (\<exists>e \<in> set requirement_table. fst e = r \<and> fires cfg raw (snd e))\<close>

lemma malformed_request_I:
  \<open>(r, c) \<in> set requirement_table \<Longrightarrow> sel r \<Longrightarrow> fires cfg raw c \<Longrightarrow> malformed_request cfg sel raw\<close>
  unfolding malformed_request_def by force

lemma malformed_default_I:
  \<open>(r, c) \<in> set requirement_table \<Longrightarrow> enabled_default r \<Longrightarrow> fires default_config raw c \<Longrightarrow>
    malformed_request default_config enabled_default raw\<close>
  by (rule malformed_request_I[where sel = enabled_default])

text \<open>The default: all MUST, MUST NOT, SHOULD and SHOULD NOT requirements, no leniency.\<close>

abbreviation malformed_default :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>malformed_default \<equiv> malformed_request default_config enabled_default\<close>

section \<open>Examples\<close>

definition mk_req :: \<open>octet list \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> (octet list \<times> octet list) list \<Rightarrow> octet list \<Rightarrow> http_request\<close> where
  \<open>mk_req m t v fs b = \<lparr>req_method = m, req_target = t, req_version = v, req_fields = fs, req_body = b\<rparr>\<close>

lemma lexical_examples:
  \<open>pred_R9112_2_2_04 default_config [''GET / HTTP/1.1'', ''A: b'' @ [cr_octet] @ ''c'']\<close>
  \<open>\<not> pred_R9112_2_2_04 (default_config\<lparr>lenient := no_leniency\<lparr>bare_CR_to_SP := True\<rparr>\<rparr>) [''GET / HTTP/1.1'', ''A: b'' @ [cr_octet] @ ''c'']\<close>
  \<open>\<not> pred_R9112_2_2_04 default_config [''GET / HTTP/1.1'', ''A: b'']\<close>
  \<open>pred_R9112_2_2_09 default_config [''GET / HTTP/1.1'', '' X: y'', ''Host: a'']\<close>
  \<open>\<not> pred_R9112_2_2_09 (default_config\<lparr>lenient := no_leniency\<lparr>ignore_ws_lines_after_start_line := True\<rparr>\<rparr>) [''GET / HTTP/1.1'', '' X: y'', ''Host: a'']\<close>
  \<open>\<not> pred_R9112_2_2_09 default_config [''GET / HTTP/1.1'', ''Host: a'', '' X: y'']\<close>
  \<open>pred_R9112_5_2_02 default_config [''GET / HTTP/1.1'', ''A: b'', '' c'']\<close>
  \<open>\<not> pred_R9112_5_2_02 (default_config\<lparr>lenient := no_leniency\<lparr>obs_fold_to_SP := True\<rparr>\<rparr>) [''GET / HTTP/1.1'', ''A: b'', '' c'']\<close>
  \<open>\<not> pred_R9112_5_2_02 default_config [''GET / HTTP/1.1'', ''A: b'', ''C: d'']\<close>
  \<open>pred_R9110_5_5_04 default_config [''GET / HTTP/1.1'', ''A: b'' @ [nul_octet]]\<close>
  \<open>\<not> pred_R9110_5_5_04 (default_config\<lparr>lenient := no_leniency\<lparr>NUL_to_SP := True\<rparr>\<rparr>) [''GET / HTTP/1.1'', ''A: b'' @ [nul_octet]]\<close>
  \<open>pred_R9110_5_5_04 default_config [''GET / HTTP/1.1'', ''A: b'' @ [lf_octet] @ ''C: d'']\<close>
  \<open>\<not> pred_R9110_5_5_04 default_config [''GET / HTTP/1.1'', ''A: b'']\<close>
  \<open>pred_R9110_5_5_04 default_config [''GET / HTTP/1.1'', ''A: b'', '' c'' @ [nul_octet]]\<close>
  by eval+

text \<open>Membership in a grammar language is made executable through the matcher @{const rm}, so that predicates mentioning @{text \<open>\<in> lang\<close>} can be evaluated.\<close>

declare lang_iff_rm [code_unfold]

lemma lexical_examples_5_1:
  \<open>pred_R9112_5_1_01 default_config [''GET / HTTP/1.1'', ''Host : a'']\<close>
  \<open>pred_R9112_5_1_01 default_config [''GET / HTTP/1.1'', ''A: b'', ''Host'' @ [htab_octet] @ '': a'']\<close>
  \<open>\<not> pred_R9112_5_1_01 default_config [''GET / HTTP/1.1'', ''Host: a'']\<close>
  \<open>\<not> pred_R9112_5_1_01 default_config [''GET / HTTP/1.1'', ''Host x: a'']\<close>
  \<open>\<not> pred_R9112_5_1_01 default_config [''GET / HTTP/1.1'', ''Host: a : b'']\<close>
  by eval+

abbreviation get11 :: \<open>(octet list \<times> octet list) list \<Rightarrow> octet list \<Rightarrow> http_request\<close> where
  \<open>get11 fs b \<equiv> mk_req ''POST'' ''/'' ''HTTP/1.1'' fs b\<close>

lemma semantic_examples_host:
  \<open>pred_R9112_3_2_06 default_config (get11 [] [])\<close>
  \<open>pred_R9112_3_2_06 default_config (get11 [(''Host'', ''a''), (''host'', ''b'')] [])\<close>
  \<open>pred_R9112_3_2_06 default_config (get11 [(''Host'', ''a b'')] [])\<close>
  \<open>\<not> pred_R9112_3_2_06 default_config (get11 [(''Host'', ''example.org:8080'')] [])\<close>
  \<open>\<not> pred_R9112_3_2_06 default_config (get11 [(''hOsT'', '''')] [])\<close>
  \<open>\<not> pred_R9112_3_2_06 default_config (mk_req ''GET'' ''/'' ''HTTP/1.0'' [] [])\<close>
  by eval+

lemma semantic_examples_limits:
  \<open>pred_R9112_3_02 (default_config\<lparr>max_method_length := Some 3\<rparr>) (mk_req ''PATCH'' ''/'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9112_3_02 (default_config\<lparr>max_method_length := Some 5\<rparr>) (mk_req ''PATCH'' ''/'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9112_3_02 default_config (mk_req ''PATCH'' ''/'' ''HTTP/1.1'' [] [])\<close>
  \<open>pred_R9112_3_03 (default_config\<lparr>max_target_length := Some 3\<rparr>) (mk_req ''GET'' ''/abcd'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9112_3_03 (default_config\<lparr>max_target_length := Some 5\<rparr>) (mk_req ''GET'' ''/abcd'' ''HTTP/1.1'' [] [])\<close>
  by eval+

lemma semantic_examples_framing:
  \<open>pred_R9112_6_1_09 (default_config\<lparr>known_codings := Some [''chunked'', ''gzip'']\<rparr>) (get11 [(''Transfer-Encoding'', ''br, chunked'')] [])\<close>
  \<open>\<not> pred_R9112_6_1_09 (default_config\<lparr>known_codings := Some [''chunked'', ''gzip'']\<rparr>) (get11 [(''Transfer-Encoding'', ''GZIP, Chunked'')] [])\<close>
  \<open>pred_R9112_6_3_02 default_config (get11 [(''Transfer-Encoding'', ''chunked''), (''Content-Length'', ''3'')] [])\<close>
  \<open>\<not> pred_R9112_6_3_02 default_config (get11 [(''Content-Length'', ''3'')] [])\<close>
  \<open>pred_R9112_6_3_04 default_config (get11 [(''Transfer-Encoding'', ''chunked, gzip'')] [])\<close>
  \<open>pred_R9112_6_3_04 default_config (get11 [(''Transfer-Encoding'', '','')] [])\<close>
  \<open>\<not> pred_R9112_6_3_04 default_config (get11 [(''Transfer-Encoding'', ''gzip''), (''Transfer-Encoding'', ''chunked'')] [])\<close>
  \<open>\<not> pred_R9112_6_3_04 default_config (get11 [] [])\<close>
  by eval+

lemma semantic_examples_content_length:
  \<open>pred_R9112_6_3_05 default_config (get11 [(''Content-Length'', ''abc'')] [])\<close>
  \<open>pred_R9112_6_3_05 default_config (get11 [(''Content-Length'', ''-1'')] [])\<close>
  \<open>pred_R9112_6_3_05 default_config (get11 [(''Content-Length'', ''5''), (''Content-Length'', ''5'')] [])\<close>
  \<open>pred_R9112_6_3_05 default_config (get11 [(''Content-Length'', ''5, 5'')] [])\<close>
  \<open>\<not> pred_R9112_6_3_05 (default_config\<lparr>CL_list_of_equal_values := True\<rparr>) (get11 [(''Content-Length'', ''5, 5'')] [])\<close>
  \<open>\<not> pred_R9112_6_3_05 (default_config\<lparr>CL_list_of_equal_values := True\<rparr>) (get11 [(''Content-Length'', ''5''), (''Content-Length'', ''5'')] [])\<close>
  \<open>pred_R9112_6_3_05 (default_config\<lparr>CL_list_of_equal_values := True\<rparr>) (get11 [(''Content-Length'', ''5, 6'')] [])\<close>
  \<open>\<not> pred_R9112_6_3_05 default_config (get11 [(''Content-Length'', ''5'')] [])\<close>
  \<open>\<not> pred_R9112_6_3_05 default_config (get11 [(''Content-Length'', ''abc''), (''Transfer-Encoding'', ''chunked'')] [])\<close>
  by eval+

lemma semantic_examples_chunks:
  \<open>\<not> pred_R9112_7_1_02 default_config (get11 [(''Transfer-Encoding'', ''chunked'')] (''0'' @ crlf_s @ crlf_s))\<close>
  \<open>\<not> pred_R9112_7_1_02 default_config (get11 [(''Transfer-Encoding'', ''chunked'')] (''3'' @ crlf_s @ ''abc'' @ crlf_s @ ''0'' @ crlf_s @ crlf_s @ ''GET''))\<close>
  \<open>pred_R9112_7_1_02 default_config (get11 [(''Transfer-Encoding'', ''chunked'')] (''5'' @ crlf_s @ ''abc''))\<close>
  \<open>pred_R9112_7_1_02 default_config (get11 [(''Transfer-Encoding'', ''chunked'')] (''3'' @ crlf_s @ ''abcd'' @ crlf_s @ ''0'' @ crlf_s @ crlf_s))\<close>
  \<open>pred_R9112_7_1_02 default_config (get11 [(''Transfer-Encoding'', ''chunked'')] '''')\<close>
  \<open>\<not> pred_R9112_7_1_02 default_config (get11 [(''Content-Length'', ''3'')] ''abc'')\<close>
  \<open>pred_R9112_7_1_04 default_config (get11 [(''Transfer-Encoding'', ''chunked;q=1'')] [])\<close>
  \<open>\<not> pred_R9112_7_1_04 default_config (get11 [(''Transfer-Encoding'', ''gzip;q=1, chunked'')] [])\<close>
  \<open>pred_R9112_7_2_01 default_config (get11 [(''Transfer-Encoding'', ''gzip;q=1, chunked'')] [])\<close>
  \<open>pred_R9112_7_2_01 default_config (get11 [(''Transfer-Encoding'', ''x-gzip ; q=1, chunked'')] [])\<close>
  \<open>\<not> pred_R9112_7_2_01 default_config (get11 [(''Transfer-Encoding'', ''gzip, chunked'')] [])\<close>
  by eval+

lemma semantic_examples_targets:
  \<open>pred_R9110_6_2_06 default_config (mk_req ''GET'' ''/'' ''HTTP/2.0'' [] [])\<close>
  \<open>\<not> pred_R9110_6_2_06 default_config (mk_req ''GET'' ''/'' ''HTTP/1.0'' [] [])\<close>
  \<open>pred_R9110_7_1_01 default_config (mk_req ''GET'' ''*'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9110_7_1_01 default_config (mk_req ''OPTIONS'' ''*'' ''HTTP/1.1'' [] [])\<close>
  \<open>pred_R9110_7_1_01 default_config (mk_req ''GET'' ''[::1]:80'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9110_7_1_01 default_config (mk_req ''CONNECT'' ''[::1]:80'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9110_7_1_01 default_config (mk_req ''GET'' ''http://a/b'' ''HTTP/1.1'' [] [])\<close>
  \<open>pred_R9110_9_3_6_02 default_config (mk_req ''CONNECT'' ''example.com:'' ''HTTP/1.1'' [] [])\<close>
  \<open>pred_R9110_9_3_6_02 default_config (mk_req ''CONNECT'' ''example.com:65536'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9110_9_3_6_02 default_config (mk_req ''CONNECT'' ''example.com:443'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9110_9_3_6_02 default_config (mk_req ''GET'' ''example.com:'' ''HTTP/1.1'' [] [])\<close>
  by eval+

lemma examples_authority_and_framing_rows:
  \<open>pred_R9112_3_3_01 default_config (mk_req ''GET'' ''/'' ''HTTP/1.1'' [(''Host'', '''')] [])\<close>
  \<open>pred_R9112_3_3_01 default_config (mk_req ''GET'' ''/'' ''HTTP/1.0'' [] [])\<close>
  \<open>\<not> pred_R9112_3_3_01 default_config (mk_req ''GET'' ''/'' ''HTTP/1.1'' [(''Host'', ''a'')] [])\<close>
  \<open>\<not> pred_R9112_3_3_01 default_config (mk_req ''GET'' ''http://a/'' ''HTTP/1.1'' [(''Host'', '''')] [])\<close>
  \<open>pred_R9112_6_1_12 default_config (get11 [(''Transfer-Encoding'', ''chunked''), (''Content-Length'', ''3'')] [])\<close>
  \<open>\<not> pred_R9112_6_1_12 default_config (get11 [(''Content-Length'', ''3'')] [])\<close>
  \<open>pred_R9112_6_3_11 default_config (get11 [(''Transfer-Encoding'', ''chunked'')] [])\<close>
  \<open>\<not> pred_R9112_6_3_11 default_config (get11 [(''Transfer-Encoding'', ''chunked''), (''Content-Length'', ''3'')] [])\<close>
  \<open>\<not> pred_R9112_6_3_11 default_config (get11 [] [])\<close>
  \<open>pred_R9112_C_1_01 default_config [''GET /'']\<close>
  \<open>\<not> pred_R9112_C_1_01 default_config [''GET / HTTP/1.1'']\<close>
  \<open>\<not> pred_R9112_C_1_01 default_config [''GET'']\<close>
  by eval+

lemma examples_absolute_form_rows:
  \<open>pred_R9110_4_2_1_02 default_config (mk_req ''GET'' ''http:///x'' ''HTTP/1.1'' [] [])\<close>
  \<open>pred_R9110_4_2_1_02 default_config (mk_req ''GET'' ''HTTP://:80/'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9110_4_2_1_02 default_config (mk_req ''GET'' ''http://a/x'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9110_4_2_1_02 default_config (mk_req ''GET'' ''https:///x'' ''HTTP/1.1'' [] [])\<close>
  \<open>pred_R9110_4_2_2_02 default_config (mk_req ''GET'' ''https:///x'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9110_4_2_2_02 default_config (mk_req ''GET'' ''https://a:443/x'' ''HTTP/1.1'' [] [])\<close>
  \<open>pred_R9110_4_2_4_02 default_config (mk_req ''GET'' ''http://user@host/x'' ''HTTP/1.1'' [] [])\<close>
  \<open>pred_R9110_4_2_4_02 default_config (mk_req ''GET'' ''https://u:p@host:8/'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9110_4_2_4_02 default_config (mk_req ''GET'' ''http://host/x@y'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9110_4_2_4_02 default_config (mk_req ''GET'' ''ftp://u@host/'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9110_4_2_4_02 default_config (mk_req ''GET'' ''/x'' ''HTTP/1.1'' [] [])\<close>
  by eval+

lemma examples_limits_methods_content:
  \<open>pred_R9110_5_4_02 (default_config\<lparr>max_field_line_length := Some 5\<rparr>) [''GET / HTTP/1.1'', ''A: bcdef'']\<close>
  \<open>\<not> pred_R9110_5_4_02 (default_config\<lparr>max_field_line_length := Some 5\<rparr>) [''GET / HTTP/1.1'', ''A: bc'']\<close>
  \<open>pred_R9110_5_4_02 (default_config\<lparr>max_field_value_length := Some 2\<rparr>) [''GET / HTTP/1.1'', ''A:  bcd  '']\<close>
  \<open>\<not> pred_R9110_5_4_02 (default_config\<lparr>max_field_value_length := Some 3\<rparr>) [''GET / HTTP/1.1'', ''A:  bcd  '']\<close>
  \<open>pred_R9110_5_4_02 (default_config\<lparr>max_field_section_length := Some 11\<rparr>) [''GET / HTTP/1.1'', ''A: b'', ''C: d'']\<close>
  \<open>\<not> pred_R9110_5_4_02 (default_config\<lparr>max_field_section_length := Some 12\<rparr>) [''GET / HTTP/1.1'', ''A: b'', ''C: d'']\<close>
  \<open>\<not> pred_R9110_5_4_02 default_config [''GET / HTTP/1.1'', ''A: bcdef'']\<close>
  \<open>\<not> http11_semantics (mk_req ''GET'' ''/'' ''HTTP/1.0'' [] [])\<close>
  \<open>http11_semantics (mk_req ''GET'' ''/'' ''HTTP/1.9'' [] [])\<close>
  \<open>\<not> http11_semantics (mk_req ''GET'' ''/'' ''HTTP/2.0'' [] [])\<close>
  \<open>pred_R9112_3_2_06 default_config (mk_req ''GET'' ''/'' ''HTTP/1.9'' [] [])\<close>
  \<open>pred_R9110_9_1_02 (default_config\<lparr>known_methods := Some [''GET'', ''POST'']\<rparr>) (mk_req ''PATCH'' ''/'' ''HTTP/1.1'' [] [])\<close>
  \<open>pred_R9110_9_1_02 (default_config\<lparr>known_methods := Some [''GET'', ''POST'']\<rparr>) (mk_req ''get'' ''/'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9110_9_1_02 (default_config\<lparr>known_methods := Some [''GET'', ''POST'']\<rparr>) (mk_req ''GET'' ''/'' ''HTTP/1.1'' [] [])\<close>
  \<open>\<not> pred_R9110_9_1_02 default_config (mk_req ''PATCH'' ''/'' ''HTTP/1.1'' [] [])\<close>
  \<open>pred_R9110_9_3_1_01 default_config (mk_req ''GET'' ''/'' ''HTTP/1.1'' [(''Content-Length'', ''3'')] ''abc'')\<close>
  \<open>\<not> pred_R9110_9_3_1_01 default_config (mk_req ''GET'' ''/'' ''HTTP/1.1'' [(''Content-Length'', ''0'')] [])\<close>
  \<open>\<not> pred_R9110_9_3_1_01 default_config (mk_req ''GET'' ''/'' ''HTTP/1.1'' [] [])\<close>
  \<open>pred_R9110_9_3_2_03 default_config (mk_req ''HEAD'' ''/'' ''HTTP/1.1'' [(''Transfer-Encoding'', ''chunked'')] [])\<close>
  \<open>pred_R9110_9_3_5_01 default_config (mk_req ''DELETE'' ''/'' ''HTTP/1.1'' [(''Content-Length'', ''1'')] ''x'')\<close>
  \<open>\<not> pred_R9110_9_3_5_01 default_config (mk_req ''POST'' ''/'' ''HTTP/1.1'' [(''Content-Length'', ''1'')] ''x'')\<close>
  \<open>\<not> pred_R9110_9_3_5_01 default_config (mk_req ''DELETE'' ''/'' ''HTTP/1.1'' [(''Content-Length'', ''x'')] ''x'')\<close>
  \<open>pred_R9110_10_1_1_04a default_config (get11 [(''Expect'', ''foo'')] [])\<close>
  \<open>pred_R9110_10_1_1_04a default_config (get11 [(''Expect'', ''100-continue, foo=bar'')] [])\<close>
  \<open>\<not> pred_R9110_10_1_1_04a default_config (get11 [(''Expect'', ''100-Continue'')] [])\<close>
  \<open>\<not> pred_R9110_10_1_1_04a default_config (get11 [] [])\<close>
  by eval+

definition ext_example_body :: \<open>octet list\<close> where
  \<open>ext_example_body = ''5;a=b'' @ crlf_s @ ''hello'' @ crlf_s @ ''0'' @ crlf_s @ crlf_s\<close>

lemma example_chunk_extension_limit:
  shows \<open>chunked_ext_total ext_example_body 4\<close>
    and \<open>pred_R9112_7_1_1_02 (default_config\<lparr>max_chunk_ext_length := Some 3\<rparr>) (get11 [(''Transfer-Encoding'', ''chunked'')] ext_example_body)\<close>
    and \<open>\<not> pred_R9112_7_1_1_02 default_config (get11 [(''Transfer-Encoding'', ''chunked'')] ext_example_body)\<close>
    and \<open>\<not> pred_R9112_7_1_1_02 (default_config\<lparr>max_chunk_ext_length := Some 3\<rparr>) (get11 [(''Content-Length'', ''3'')] ext_example_body)\<close>
proof -
  have last: \<open>chunked_ext_total (''0'' @ [] @ crlf_octets @ [] @ crlf_octets) (length ([] :: octet list))\<close>
    by (rule ext_last) eval+
  have \<open>chunked_ext_total (''5'' @ '';a=b'' @ crlf_octets @ ''hello'' @ crlf_octets @ (''0'' @ [] @ crlf_octets @ [] @ crlf_octets)) (length '';a=b'' + length ([] :: octet list))\<close>
    by (rule ext_chunk[OF _ _ _ _ last]) eval+
  then show total: \<open>chunked_ext_total ext_example_body 4\<close>
    unfolding ext_example_body_def by (simp add: numeral_eq_Suc)
  have fin: \<open>chunked_is_final (get11 [(''Transfer-Encoding'', ''chunked'')] ext_example_body)\<close>
    by eval
  show \<open>pred_R9112_7_1_1_02 (default_config\<lparr>max_chunk_ext_length := Some 3\<rparr>) (get11 [(''Transfer-Encoding'', ''chunked'')] ext_example_body)\<close>
    unfolding pred_R9112_7_1_1_02_def using fin total
    by (simp add: default_config_def mk_req_def, intro exI[of _ ext_example_body] conjI exI[of _ "[]"] exI[of _ 4], simp_all add: total)
  show \<open>\<not> pred_R9112_7_1_1_02 default_config (get11 [(''Transfer-Encoding'', ''chunked'')] ext_example_body)\<close>
    unfolding pred_R9112_7_1_1_02_def default_config_def by simp
  have nfin: \<open>\<not> chunked_is_final (get11 [(''Content-Length'', ''3'')] ext_example_body)\<close>
    by eval
  show \<open>\<not> pred_R9112_7_1_1_02 (default_config\<lparr>max_chunk_ext_length := Some 3\<rparr>) (get11 [(''Content-Length'', ''3'')] ext_example_body)\<close>
    unfolding pred_R9112_7_1_1_02_def using nfin by simp
qed

subsection \<open>Whole messages\<close>

abbreviation raw_no_headers :: \<open>octet list \<Rightarrow> octet list\<close> where
  \<open>raw_no_headers sl \<equiv> sl @ crlf_s @ crlf_s\<close>

lemma malformed_example_grammar:
  \<open>malformed_default (raw_no_headers ''GET /'')\<close>
  \<open>malformed_default (''GET / HTTP/1.1'' @ [lf_octet, lf_octet])\<close>
  \<open>malformed_default (''GET / HTTP/1.1'' @ crlf_s)\<close>
proof -
  have e: \<open>(rq_R9112_2_2_10, Grammar) \<in> set requirement_table\<close> \<open>enabled_default rq_R9112_2_2_10\<close>
    by (simp_all add: requirement_table_def enabled_default_def rq_R9112_2_2_10_def mkreq_def requirement_template_def)
  show \<open>malformed_default (raw_no_headers ''GET /'')\<close>
    by (rule malformed_default_I[OF e]) (simp, eval)
  show \<open>malformed_default (''GET / HTTP/1.1'' @ [lf_octet, lf_octet])\<close>
    by (rule malformed_default_I[OF e]) (simp, eval)
  show \<open>malformed_default (''GET / HTTP/1.1'' @ crlf_s)\<close>
    by (rule malformed_default_I[OF e]) (simp, eval)
qed

lemma leniency_example_grammar:
  \<open>\<not> fires (default_config\<lparr>lenient := no_leniency\<lparr>bare_LF_terminator := True\<rparr>\<rparr>) (''GET / HTTP/1.1'' @ [lf_octet, lf_octet]) Grammar\<close>
  \<open>\<not> fires (default_config\<lparr>lenient := no_leniency\<lparr>skip_leading_CRLF := True\<rparr>\<rparr>) (crlf_s @ raw_no_headers ''GET / HTTP/1.1'') Grammar\<close>
  \<open>fires default_config (crlf_s @ raw_no_headers ''GET / HTTP/1.1'') Grammar\<close>
  unfolding fires.simps by eval+

lemma malformed_example_host:
  \<open>malformed_default (raw_no_headers ''GET / HTTP/1.1'')\<close>
proof -
  have e: \<open>(rq_R9112_3_2_06, Semantic pred_R9112_3_2_06) \<in> set requirement_table\<close> \<open>enabled_default rq_R9112_3_2_06\<close>
    by (simp_all add: requirement_table_def enabled_default_def rq_R9112_3_2_06_def mkreq_def requirement_template_def)
  have p: \<open>parses_request (raw_no_headers ''GET / HTTP/1.1'') (mk_req ''GET'' ''/'' ''HTTP/1.1'' [] [])\<close>
    unfolding parses_request_def mk_req_def by simp eval
  have n: \<open>normalise (lenient default_config) (raw_no_headers ''GET / HTTP/1.1'') = raw_no_headers ''GET / HTTP/1.1''\<close>
    unfolding default_config_def by eval
  show ?thesis
    by (rule malformed_default_I[OF e])
       (simp only: fires.simps n, rule exI[of _ \<open>mk_req ''GET'' ''/'' ''HTTP/1.1'' [] []\<close>], rule conjI[OF p], eval)
qed

end
