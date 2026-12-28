theory RFC9112_Response
  imports RFC9112
begin

section \<open>RFC 9112: the response side as a server emits it\<close>

text \<open>
  Theory @{text RFC9112} already transcribes the ABNF rules @{text status_code}, @{text reason_phrase} and @{text status_line} (\<section>4), the field rule
  @{text field_line} (\<section>5), @{text message_body} (\<section>6), the chunked rules (\<section>7.1) and the relation @{text chunked_body_decodes} with its executable
  form @{text chunked_decode_exec}. None of them is repeated here. This theory adds only what the response side needs on top of them:

  \<^item> the response-only specialisation of @{text HTTP_message} (@{text HTTP_response_head}, @{text HTTP_message_response}), derived from \<section>2.1 in the same way as
    @{text HTTP_message_request};
  \<^item> the numeric reading of a @{text status_code} and the status-code constraints of RFC 9110 \<section>15 and RFC 9112 \<section>6.3 that decide whether a body may follow;
  \<^item> an encoder for the chunked transfer coding (\<section>7.1) as a server emits it, whose output is checked against @{text chunked_body_decodes}.

  Nothing here is an ABNF rule of RFC 9112 except through the theory @{text RFC9112}; the definitions below are marked as derived.
\<close>

section \<open>\<section>2.1 Message Format: responses only\<close>

text \<open>
  This is the responses-only specialisation of @{text HTTP_message}. It is NOT a rule of RFC 9112; it is derived from \<section>2.1 by one change:

  @{verbatim \<open>HTTP-message   = start-line CRLF\<close>}
  @{verbatim \<open>                 *( field-line CRLF )\<close>}
  @{verbatim \<open>                 CRLF\<close>}
  @{verbatim \<open>                 [ message-body ]\<close>}
  @{verbatim \<open>start-line     = request-line / status-line\<close>}

  becomes

  @{verbatim \<open>HTTP-response-head = status-line CRLF\<close>}
  @{verbatim \<open>                    *( field-line CRLF )\<close>}
  @{verbatim \<open>                    CRLF\<close>}
  @{verbatim \<open>HTTP-message_response = HTTP-response-head [ message-body ]\<close>}

  Context: ``The first line of a response message is the status-line, consisting of the protocol version, a space (SP), the status code, and another space and ending with an OPTIONAL textual phrase describing the status code.'' (\<section>4)
  Context: ``Syntactically, the two types of messages differ only in the start-line, which is either a request-line (for requests) or a status-line (for responses), and in the algorithm for determining the length of the message body (Section 6).'' (\<section>2.1)

  Note: the only deviation from @{text HTTP_message} is that @{text start_line} is replaced by @{text status_line}. The header section is the same @{text field_line} rule.
  A server emits CRLF line terminators only; the robustness exceptions of \<section>2.2 and the lenient parsing of \<section>4 are for recipients and are not part of it.
  How many octets of the message body belong to the response is a function of the status code, the request method and the header fields (\<section>6.3), not of the ABNF.
\<close>

definition HTTP_response_head :: abnf where
  \<open>HTTP_response_head =
    status_line \<odot> CRLF \<odot>
    Star (field_line \<odot> CRLF) \<odot>
    CRLF\<close>

definition HTTP_message_response :: abnf where
  \<open>HTTP_message_response =
    status_line \<odot> CRLF \<odot>
    Star (field_line \<odot> CRLF) \<odot>
    CRLF \<odot>
    Opt message_body\<close>

lemma lang_HTTP_message_response_subset: \<open>lang HTTP_message_response \<subseteq> lang HTTP_message\<close>
  unfolding HTTP_message_response_def HTTP_message_def start_line_def
  by (rule lang_Seq_mono_left) simp

section \<open>\<section>4 Status Line: the numeric status code\<close>

text \<open>
  RFC 9110 \<section>15 Status Codes

  Context: ``The status code of a response is a three-digit integer code that describes the result of the request and the semantics of the response, including whether the request was successful and what content is enclosed (if any). All valid status codes are within the range of 100 to 599, inclusive.''
  Context: ``Values outside the range 100..599 are invalid. Implementations often use three-digit integer values outside of that range (i.e., 600..999) for internal communication of non-HTTP status (e.g., library errors).''

  The ABNF rule @{text status_code} (@{verbatim \<open>3DIGIT\<close>}) admits 000..999; the range is a separate constraint. @{text status_code_value} reads the digits from the left
  as a decimal numeral; the value of an octet that is not a DIGIT is irrelevant.

  Note: this is not an ABNF rule. It is the formal reading of ``three-digit integer code'' and of the range sentence.
\<close>

definition status_code_value :: \<open>octet list \<Rightarrow> nat\<close> where
  \<open>status_code_value digits = foldl (\<lambda>acc c. 10 * acc + (octet_code c - 0x30)) 0 digits\<close>

definition valid_status_code :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>valid_status_code digits = (100 \<le> status_code_value digits \<and> status_code_value digits \<le> 599)\<close>

text \<open>
  RFC 9112 \<section>6.3 Message Body Length, item 1

  Context: ``Any response to a HEAD request and any response with a 1xx (Informational), 204 (No Content), or 304 (Not Modified) status code is always terminated by the first empty line after the header fields, regardless of the header fields present in the message, and thus cannot contain a message body or trailer section.''

  Note: the HEAD-request half of the sentence depends on the request method; the half that depends only on the status code is @{text status_forbids_body}.
\<close>

definition status_forbids_body :: \<open>octet list \<Rightarrow> bool\<close> where
  \<open>status_forbids_body digits =
    (status_code_value digits div 100 = 1 \<or> status_code_value digits = 204 \<or> status_code_value digits = 304)\<close>

section \<open>\<section>7.1 Chunked Transfer Coding: encoding as emitted by a server\<close>

text \<open>
  RFC 9112 \<section>7.1 Chunked Transfer Coding

  Context: ``The chunked transfer coding wraps content in order to transfer it as a series of chunks, each with its own size indicator, followed by an OPTIONAL trailer section containing trailer fields.''
  Context: ``The chunk-size field is a string of hex digits indicating the size of the chunk-data in octets.''

  The encoder below is not an ABNF rule. A server emits, for each non-empty chunk of content, the chunk-size as a hexadecimal numeral (without extension), CRLF, the chunk-data and CRLF;
  then the last-chunk @{verbatim \<open>0\<close>}, CRLF, the trailer section and the empty line. Decoding is not redefined: the output is meant to satisfy the existing
  @{text chunked_body_decodes} (executable form @{text chunked_decode_exec}) with the concatenated chunks as the decoded content.
  Chunks must be non-empty because @{text chunk_data} is @{verbatim \<open>1*OCTET\<close>}; an empty chunk would be the last-chunk.
\<close>

definition hex_digit_char :: \<open>nat \<Rightarrow> octet\<close> where
  \<open>hex_digit_char digit = (if digit < 10 then char_of (0x30 + digit) else char_of (0x41 + digit - 10))\<close>

text \<open>The fuel only makes the recursion structural; @{text \<open>Suc n\<close>} suffices for @{text n} because every digit consumes a division by 16.\<close>

primrec hex_digits_fuel :: \<open>nat \<Rightarrow> nat \<Rightarrow> octet list \<Rightarrow> octet list\<close> where
  \<open>hex_digits_fuel 0 n acc = acc\<close>
| \<open>hex_digits_fuel (Suc fuel) n acc =
    (if n < 16 then hex_digit_char n # acc
     else hex_digits_fuel fuel (n div 16) (hex_digit_char (n mod 16) # acc))\<close>

definition hex_digits :: \<open>nat \<Rightarrow> octet list\<close> where
  \<open>hex_digits n = hex_digits_fuel (Suc n) n []\<close>

definition chunk_encode :: \<open>octet list \<Rightarrow> octet list\<close> where
  \<open>chunk_encode data = hex_digits (length data) @ crlf_octets @ data @ crlf_octets\<close>

definition chunked_encode :: \<open>octet list list \<Rightarrow> octet list \<Rightarrow> octet list\<close> where
  \<open>chunked_encode chunks trailer = concat (map chunk_encode chunks) @ ''0'' @ crlf_octets @ trailer @ crlf_octets\<close>

section \<open>Examples\<close>

text \<open>RFC 9112 \<section>4 status-line: version, SP, three-digit status code, SP, reason phrase.\<close>

lemma \<open>''HTTP/1.1 200 OK'' \<in> lang status_line\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''HTTP/1.1 404 Not Found'' \<in> lang status_line\<close>
  by (subst lang_iff_rm, eval)

text \<open>RFC 9112 \<section>4: ``A server MUST send the space that separates the status-code from the reason-phrase even when the reason-phrase is absent''.\<close>

lemma \<open>''HTTP/1.1 200 '' \<in> lang status_line\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''HTTP/1.1 200'' \<notin> lang status_line\<close>
  by (subst lang_iff_rm, eval)

text \<open>The status-code is exactly three digits, and the components are separated by a single SP.\<close>

lemma \<open>''HTTP/1.1 20 OK'' \<notin> lang status_line\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''HTTP/1.1 2000 OK'' \<notin> lang status_line\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''HTTP/1.1  200 OK'' \<notin> lang status_line\<close>
  by (subst lang_iff_rm, eval)

text \<open>RFC 9110 \<section>15: the grammar admits 600..999 but the status code is invalid there; 100..599 is valid.\<close>

lemma \<open>''600'' \<in> lang status_code\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>status_code_value ''404'' = 404\<close>
  by eval

lemma \<open>valid_status_code ''599''\<close>
  by eval

lemma \<open>\<not> valid_status_code ''600''\<close>
  by eval

lemma \<open>\<not> valid_status_code ''099''\<close>
  by eval

text \<open>RFC 9112 \<section>6.3 item 1: 1xx, 204 and 304 cannot carry a body.\<close>

lemma \<open>status_forbids_body ''101'' \<and> status_forbids_body ''204'' \<and> status_forbids_body ''304''\<close>
  by eval

lemma \<open>\<not> status_forbids_body ''200'' \<and> \<not> status_forbids_body ''404'' \<and> \<not> status_forbids_body ''500''\<close>
  by eval

text \<open>Complete response messages, checked against the strict responses-only grammar. CRLF is written @{term crlf_octets}.\<close>

lemma \<open>''HTTP/1.1 204 No Content'' @ crlf_octets @ crlf_octets \<in> lang HTTP_message_response\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''HTTP/1.1 200 OK'' @ crlf_octets @ ''Content-Length: 5'' @ crlf_octets @ crlf_octets @ ''hello'' \<in> lang HTTP_message_response\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''HTTP/1.1 400 '' @ crlf_octets @ ''Connection: close'' @ crlf_octets @ crlf_octets \<in> lang HTTP_message_response\<close>
  by (subst lang_iff_rm, eval)

text \<open>A response head ends with the empty line; without it the head is incomplete.\<close>

lemma \<open>''HTTP/1.1 200 OK'' @ crlf_octets @ ''Content-Length: 0'' @ crlf_octets @ crlf_octets \<in> lang HTTP_response_head\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''HTTP/1.1 200 OK'' @ crlf_octets @ ''Content-Length: 0'' @ crlf_octets \<notin> lang HTTP_response_head\<close>
  by (subst lang_iff_rm, eval)

text \<open>A bare LF terminator is rejected by the strict grammar, and a response is not a request.\<close>

lemma \<open>''HTTP/1.1 200 OK'' @ [CHR 0x0A] @ [CHR 0x0A] \<notin> lang HTTP_message_response\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''HTTP/1.1 200 OK'' @ crlf_octets @ crlf_octets \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

text \<open>A chunked response: the status-line and header section, then a chunked-body (RFC 9112 \<section>6.1, \<section>7.1).\<close>

lemma \<open>''HTTP/1.1 200 OK'' @ crlf_octets @ ''Transfer-Encoding: chunked'' @ crlf_octets @ crlf_octets @
    ''5'' @ crlf_octets @ ''hello'' @ crlf_octets @ ''0'' @ crlf_octets @ crlf_octets \<in> lang HTTP_message_response\<close>
  by (subst lang_iff_rm, eval)

text \<open>The encoder: hexadecimal chunk sizes of both digit counts, round trip through @{text chunked_body_decodes}, and membership in @{text chunked_body}.\<close>

lemma \<open>hex_digits 0 = ''0'' \<and> hex_digits 10 = ''A'' \<and> hex_digits 255 = ''FF'' \<and> hex_digits 256 = ''100''\<close>
  by eval

lemma \<open>hex_value (hex_digits 65535) = 65535\<close>
  by eval

lemma \<open>chunked_encode [''hello'', ''0123456789''] [] =
    ''5'' @ crlf_octets @ ''hello'' @ crlf_octets @ ''A'' @ crlf_octets @ ''0123456789'' @ crlf_octets @ ''0'' @ crlf_octets @ crlf_octets\<close>
  by eval

lemma \<open>chunked_body_decodes (chunked_encode [''hello'', ''0123456789''] []) (''hello'' @ ''0123456789'') []\<close>
  by (subst chunked_body_decodes_iff_exec, eval)

lemma \<open>chunked_body_decodes (chunked_encode [''hello''] (''T: v'' @ crlf_octets)) ''hello'' (''T: v'' @ crlf_octets)\<close>
  by (subst chunked_body_decodes_iff_exec, eval)

lemma \<open>chunked_encode [''hello'', ''0123456789''] [] \<in> lang chunked_body\<close>
  by (subst lang_iff_rm, eval)

text \<open>No chunks: the encoding is the bare last-chunk, ``0 CRLF CRLF''.\<close>

lemma \<open>chunked_encode [] [] = ''0'' @ crlf_octets @ crlf_octets\<close>
  by eval

lemma \<open>chunked_body_decodes (chunked_encode [] []) [] []\<close>
  by (subst chunked_body_decodes_iff_exec, eval)

end
