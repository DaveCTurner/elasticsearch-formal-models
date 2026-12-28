theory RFC9112
  imports RFC9110
begin

section \<open>RFC 9112: HTTP/1.1\<close>

text \<open>
  Every ABNF rule of RFC 9112 is transcribed, in the order of the RFC body (\<section>2.1 onward). The rules are listed in
  Appendix A "Collected ABNF" of the RFC; where the body text and Appendix A differ textually the body text is transcribed and the
  Appendix A form is recorded in a Note:. The rules that Appendix A imports from RFC 9110 (@{verbatim \<open><rule, see [HTTP], Section X>\<close>})
  and RFC 3986 (@{verbatim \<open><rule, see [URI], Section X>\<close>}) are not redefined; each is mapped to the constant that already exists in
  theory @{text RFC9110} or @{text RFC3986} (see the next text block).

  Names are the RFC names with @{verbatim \<open>-\<close>} replaced by @{verbatim \<open>_\<close>}. A rule is defined before it is used, so where an RFC rule uses a rule that the
  RFC only gives later (e.g.\ @{verbatim \<open>HTTP-message\<close>} in \<section>2.1 uses @{verbatim \<open>request-line\<close>} of \<section>3), the order differs from the RFC and the rule has a Note.

  The rules of the response side (@{verbatim \<open>status-line\<close>}, @{verbatim \<open>status-code\<close>}, @{verbatim \<open>reason-phrase\<close>}) are out of scope for requests; they are transcribed
  only so that the transcription is complete and @{text HTTP_message} is exactly the RFC rule. The requests-only specialisation is a separate definition
  (section "Requests only" below). The chunked body relation, which is not ABNF, is in section "Chunked_Body_Semantics".
\<close>

section \<open>Rules imported by RFC 9112 Appendix A\<close>

text \<open>
  RFC 9112 Appendix A Collected ABNF: ``In the collected ABNF below, list rules are expanded per Section 5.6.1 of [HTTP].''

  Appendix A refers to rules defined elsewhere with the notation @{verbatim \<open><rule, see [HTTP], Section X>\<close>} ([HTTP] is RFC 9110) or
  @{verbatim \<open><rule, see [URI], Section X>\<close>} ([URI] is RFC 3986). Each reference is mapped to the existing Isabelle constant, which is used directly (no alias constant is introduced):

  @{verbatim \<open>BWS = <BWS, see [HTTP], Section 5.6.3>\<close>}
  @{verbatim \<open>OWS = <OWS, see [HTTP], Section 5.6.3>\<close>}
  @{verbatim \<open>RWS = <RWS, see [HTTP], Section 5.6.3>\<close>}
  @{verbatim \<open>absolute-path = <absolute-path, see [HTTP], Section 4.1>\<close>}
  @{verbatim \<open>field-name = <field-name, see [HTTP], Section 5.1>\<close>}
  @{verbatim \<open>field-value = <field-value, see [HTTP], Section 5.5>\<close>}
  @{verbatim \<open>obs-text = <obs-text, see [HTTP], Section 5.6.4>\<close>}
  @{verbatim \<open>quoted-string = <quoted-string, see [HTTP], Section 5.6.4>\<close>}
  @{verbatim \<open>token = <token, see [HTTP], Section 5.6.2>\<close>}
  @{verbatim \<open>transfer-coding = <transfer-coding, see [HTTP], Section 10.1.4>\<close>}
  @{verbatim \<open>uri-host = <host, see [URI], Section 3.2.2>\<close>}
  @{verbatim \<open>absolute-URI = <absolute-URI, see [URI], Section 4.3>\<close>}
  @{verbatim \<open>authority = <authority, see [URI], Section 3.2>\<close>}
  @{verbatim \<open>port = <port, see [URI], Section 3.2.3>\<close>}
  @{verbatim \<open>query = <query, see [URI], Section 3.4>\<close>}

  \<^item> @{verbatim \<open>BWS\<close>}, @{verbatim \<open>OWS\<close>}, @{verbatim \<open>RWS\<close>}: @{term BWS}, @{term OWS}, @{term RWS} (RFC 9110 \<section>5.6.3, theory @{text RFC9110}).
  \<^item> @{verbatim \<open>absolute-path\<close>}: @{term absolute_path} (RFC 9110 \<section>4.1).
  \<^item> @{verbatim \<open>field-name\<close>}: @{term field_name} (RFC 9110 \<section>5.1); @{verbatim \<open>field-value\<close>}: @{term field_value} (RFC 9110 \<section>5.5).
  \<^item> @{verbatim \<open>obs-text\<close>}: @{term obs_text} (RFC 9110 \<section>5.5; see the Note below on the section number).
  \<^item> @{verbatim \<open>quoted-string\<close>}: @{term quoted_string} (RFC 9110 \<section>5.6.4); @{verbatim \<open>token\<close>}: @{term token} (RFC 9110 \<section>5.6.2).
  \<^item> @{verbatim \<open>transfer-coding\<close>}: @{term transfer_coding} (RFC 9110 \<section>10.1.4).
  \<^item> @{verbatim \<open>uri-host\<close>}: @{term uri_host} (RFC 9110 \<section>4.1, an alias of the RFC 3986 rule @{term host}).
  \<^item> @{verbatim \<open>absolute-URI\<close>}: @{term absolute_URI} (RFC 3986 \<section>4.3); @{verbatim \<open>authority\<close>}: @{term authority} (RFC 3986 \<section>3.2);
    @{verbatim \<open>port\<close>}: @{term port} (RFC 3986 \<section>3.2.3); @{verbatim \<open>query\<close>}: @{term query} (RFC 3986 \<section>3.4); theory @{text RFC3986}.
  \<^item> @{verbatim \<open>method = token\<close>} (\<section>3.1 and Appendix A) is the RFC 9110 \<section>9.1 rule @{term method}, which is not duplicated.
  \<^item> @{verbatim \<open>Transfer-Encoding\<close>} (\<section>6.1 and Appendix A) is @{term Transfer_Encoding_sender} (Appendix A expansion) and @{term Transfer_Encoding_recipient}
    (RFC 9110 \<section>5.6.1.2 expansion) of theory @{text RFC9110}; it is not redefined.

  Note: @{verbatim \<open>authority\<close>} is imported by Appendix A but no rule of RFC 9112 uses it: @{verbatim \<open>authority-form\<close>} is @{verbatim \<open>uri-host ":" port\<close>}.

  Note: Appendix A and \<section>1.2 give the section of @{verbatim \<open>obs-text\<close>} as RFC 9110 Section 5.6.4 (Quoted Strings), but the rule is defined in
  RFC 9110 \<section>5.5 (Field Values); \<section>5.6.4 only uses it (in @{verbatim \<open>qdtext\<close>} and @{verbatim \<open>quoted-pair\<close>}). The rule is the same.
\<close>

section \<open>\<section>2.3 HTTP Version\<close>

text \<open>
  RFC 9112 \<section>2.3 HTTP Version

  @{verbatim \<open>HTTP-name     = %s"HTTP"\<close>}

  Context: ``HTTP-version is case-sensitive.''

  Note: Appendix A gives @{verbatim \<open>HTTP-name = %x48.54.54.50 ; HTTP\<close>}. Both denote the language @{text \<open>{"HTTP"}\<close>} (see @{text HTTP_name_appendix_A}).
  Defined before @{text HTTP_version}, which uses it (the RFC lists @{verbatim \<open>HTTP-version\<close>} first).
\<close>

definition HTTP_name :: abnf where
  \<open>HTTP_name =
    str ''HTTP''\<close>

text \<open>
  RFC 9112 Appendix A (the form of @{verbatim \<open>HTTP-name\<close>} in the collected ABNF)

  @{verbatim \<open>HTTP-name = %x48.54.54.50 ; HTTP\<close>}
\<close>

definition HTTP_name_appendix_A :: abnf where
  \<open>HTTP_name_appendix_A =
    Octets [CHR 0x48, CHR 0x54, CHR 0x54, CHR 0x50]\<close>

lemma HTTP_name_eq_appendix_A: \<open>lang HTTP_name = lang HTTP_name_appendix_A\<close>
  by (simp add: HTTP_name_def HTTP_name_appendix_A_def)

text \<open>
  RFC 9112 \<section>2.3 HTTP Version

  @{verbatim \<open>HTTP-version  = HTTP-name "/" DIGIT "." DIGIT\<close>}

  Context: ``The version of an HTTP/1.x message is indicated by an HTTP-version field in the start-line. HTTP-version is case-sensitive.''

  Note: the quoted @{verbatim \<open>"/"\<close>} and @{verbatim \<open>"."\<close>} are case-insensitive strings (RFC 5234 \<section>2.3) but have no case. The grammar admits every
  single-digit major and minor version (e.g.\ @{verbatim \<open>HTTP/2.0\<close>}, @{verbatim \<open>HTTP/0.9\<close>}); that only @{verbatim \<open>HTTP/1.1\<close>} (and @{verbatim \<open>HTTP/1.0\<close>}) is
  acceptable is a semantic matter (RFC 9110 \<section>2.5), not a grammar one. Appendix A has the same rule.
\<close>

definition HTTP_version :: abnf where
  \<open>HTTP_version =
    HTTP_name \<odot> ci ''/'' \<odot> DIGIT \<odot> ci ''.'' \<odot> DIGIT\<close>

section \<open>\<section>3 Request Line\<close>

text \<open>
  RFC 9112 \<section>3.2.1 origin-form

  @{verbatim \<open>origin-form    = absolute-path [ "?" query ]\<close>}

  Context: ``When making a request directly to an origin server, other than a CONNECT or server-wide OPTIONS request (as detailed below), a client MUST send only the absolute path and query components of the target URI as the request-target.''

  Note: @{text absolute_path} is RFC 9110 \<section>4.1 and @{text query} is RFC 3986 \<section>3.4. Defined before @{text request_target} (\<section>3.2), which uses it.
\<close>

definition origin_form :: abnf where
  \<open>origin_form =
    absolute_path \<odot> Opt (ci ''?'' \<odot> query)\<close>

text \<open>
  RFC 9112 \<section>3.2.2 absolute-form

  @{verbatim \<open>absolute-form  = absolute-URI\<close>}

  Context: ``When making a request to a proxy, other than a CONNECT or server-wide OPTIONS request (as detailed below), a client MUST send the target URI in "absolute-form" as the request-target.''
  Context: ``A server MUST accept the absolute-form in requests even though most HTTP/1.1 clients will only send the absolute-form to a proxy.''

  Note: @{text absolute_URI} is RFC 3986 \<section>4.3. The absolute-form is accepted by a server for every method.
\<close>

definition absolute_form :: abnf where
  \<open>absolute_form =
    absolute_URI\<close>

text \<open>
  RFC 9112 \<section>3.2.3 authority-form

  @{verbatim \<open>authority-form = uri-host ":" port\<close>}

  Context: ``The "authority-form" of request-target is only used for CONNECT requests (Section 9.3.6 of [HTTP]).''

  Note: ``only used for CONNECT requests'' is a prose requirement on the pairing of method and request-target form, not part of the ABNF; this rule alone
  admits an authority-form target with any method. The pairing predicate is outside this theory (later work package). @{text uri_host} is RFC 9110 \<section>4.1
  (an alias of the RFC 3986 rule @{text host}) and @{text port} is RFC 3986 \<section>3.2.3 (@{verbatim \<open>*DIGIT\<close>}, so the port may be empty).
  Because a @{verbatim \<open>scheme\<close>} may contain digits, letters and @{verbatim \<open>.\<close>}, a target such as @{verbatim \<open>www.example.com:80\<close>} is also an
  @{text absolute_form} (scheme @{verbatim \<open>www.example.com\<close>}, hier-part @{verbatim \<open>80\<close>}); the request-target alternatives are ambiguous
  and the grammar language is their union (see the examples).
\<close>

definition authority_form :: abnf where
  \<open>authority_form =
    uri_host \<odot> ci '':'' \<odot> port\<close>

text \<open>
  RFC 9112 \<section>3.2.4 asterisk-form

  @{verbatim \<open>asterisk-form  = "*"\<close>}

  Context: ``The "asterisk-form" of request-target is only used for a server-wide OPTIONS request (Section 9.3.7 of [HTTP]).''

  Note: ``only used for a server-wide OPTIONS request'' is a prose requirement on the pairing of method and request-target form (see the Note of
  @{text authority_form}); the ABNF alone admits @{verbatim \<open>*\<close>} with any method.
\<close>

definition asterisk_form :: abnf where
  \<open>asterisk_form =
    ci ''*''\<close>

text \<open>
  RFC 9112 \<section>3.2 Request Target

  @{verbatim \<open>request-target = origin-form\<close>}
  @{verbatim \<open>               / absolute-form\<close>}
  @{verbatim \<open>               / authority-form\<close>}
  @{verbatim \<open>               / asterisk-form\<close>}

  Context: ``No whitespace is allowed in the request-target.''

  Note: Appendix A gives the same rule on two lines: @{verbatim \<open>request-target = origin-form / absolute-form / authority-form /\<close>} @{verbatim \<open>asterisk-form\<close>}.
  The four forms \<section>3.2.1 to \<section>3.2.4 are defined first, because this rule uses them.
  No alternative contains SP, so a request-target never contains whitespace.
\<close>

definition request_target :: abnf where
  \<open>request_target =
    origin_form \<oplus>
    absolute_form \<oplus>
    authority_form \<oplus>
    asterisk_form\<close>

text \<open>
  RFC 9112 \<section>3.1 Method

  @{verbatim \<open>method         = token\<close>}

  Context: ``The method token indicates the request method to be performed on the target resource. The request method is case-sensitive.''

  Note: this is the same rule as RFC 9110 \<section>9.1 (@{verbatim \<open>method = token\<close>}) and Appendix A has it too; it is not duplicated: the constant
  @{term method} of theory @{text RFC9110} is used by @{text request_line}.
\<close>

text \<open>
  RFC 9112 \<section>3 Request Line

  @{verbatim \<open>request-line   = method SP request-target SP HTTP-version\<close>}

  Context: ``A request-line begins with a method token, followed by a single space (SP), the request-target, and another single space (SP), and ends with the protocol version.''
  Context: ``Although the request-line grammar rule requires that each of the component elements be separated by a single SP octet, recipients MAY instead parse on whitespace-delimited word boundaries and, aside from the CRLF terminator, treat any form of whitespace as the SP separator while ignoring preceding or trailing whitespace; such whitespace includes one or more of the following octets: SP, HTAB, VT (%x0B), FF (%x0C), or bare CR.''

  Note: this is the strict grammar. The lenient parsing allowed by the second Context sentence is a robustness exception to be modelled as an explicit option, not part of this rule.
  The rule contains no CRLF; the line terminator is part of @{text HTTP_message}.
\<close>

definition request_line :: abnf where
  \<open>request_line =
    method \<odot> SP \<odot> request_target \<odot> SP \<odot> HTTP_version\<close>

section \<open>\<section>4 Status Line (responses; out of scope for requests)\<close>

text \<open>
  The response-side rules are out of scope for requests but are kept so that the transcription is complete and @{text HTTP_message} is exactly the RFC rule.
  A server that listens for requests only never matches a @{text status_line}, apart from the response being interpreted as an invalid request (\<section>2.1).
\<close>

text \<open>
  RFC 9112 \<section>4 Status Line

  @{verbatim \<open>status-code    = 3DIGIT\<close>}

  Context: ``The status-code element is a 3-digit integer code describing the result of the server's attempt to understand and satisfy the client's corresponding request.''

  Note: defined before @{text status_line}, which uses it (the RFC lists @{verbatim \<open>status-line\<close>} first).
\<close>

definition status_code :: abnf where
  \<open>status_code =
    Times 3 DIGIT\<close>

text \<open>
  RFC 9112 \<section>4 Status Line

  @{verbatim \<open>reason-phrase  = 1*( HTAB / SP / VCHAR / obs-text )\<close>}

  Context: ``The reason-phrase element exists for the sole purpose of providing a textual description associated with the numeric status code, mostly out of deference to earlier Internet application protocols that were more frequently used with interactive text clients.''

  Note: defined before @{text status_line}, which uses it. @{text obs_text} is RFC 9110 \<section>5.5 (see the section on imported rules).
\<close>

definition reason_phrase :: abnf where
  \<open>reason_phrase =
    Plus1 (HTAB \<oplus> SP \<oplus> VCHAR \<oplus> obs_text)\<close>

text \<open>
  RFC 9112 \<section>4 Status Line

  @{verbatim \<open>status-line = HTTP-version SP status-code SP [ reason-phrase ]\<close>}

  Context: ``A server MUST send the space that separates the status-code from the reason-phrase even when the reason-phrase is absent (i.e., the status-line would end with the space).''

  Note: so a status-line always ends with SP when the reason-phrase is absent; the status-line grammar mirrors that.
\<close>

definition status_line :: abnf where
  \<open>status_line =
    HTTP_version \<odot> SP \<odot> status_code \<odot> SP \<odot> Opt reason_phrase\<close>

section \<open>\<section>5 Field Syntax\<close>

text \<open>
  RFC 9112 \<section>5 Field Syntax

  @{verbatim \<open>field-line   = field-name ":" OWS field-value OWS\<close>}

  Context: ``No whitespace is allowed between the field name and colon.'' (\<section>5.1)

  Note: @{text field_name} is RFC 9110 \<section>5.1 (a token, so it contains no whitespace and no colon) and @{text field_value} is RFC 9110 \<section>5.5 (@{verbatim \<open>*field-content\<close>}:
  it contains no CR, LF, NUL or other control character, except HTAB inside the value). The whitespace between the name and the colon is therefore excluded by the grammar itself;
  that it MUST be answered with 400 is a prose requirement (\<section>5.1) handled elsewhere. Likewise an @{text obs_fold} (\<section>5.2) cannot occur inside a @{text field_line}.
  This rule is also used by @{text trailer_section} (\<section>7.1.2). Appendix A has the same rule.
\<close>

definition field_line :: abnf where
  \<open>field_line =
    field_name \<odot> ci '':'' \<odot> OWS \<odot> field_value \<odot> OWS\<close>

text \<open>
  RFC 9112 \<section>5.2 Obsolete Line Folding

  @{verbatim \<open>obs-fold     = OWS CRLF RWS\<close>}
  @{verbatim \<open>             ; obsolete line folding\<close>}

  Context: ``A sender MUST NOT generate a message that includes line folding (i.e., that has any field line value that contains a match to the obs-fold rule) unless the message is intended for packaging within the "message/http" media type.''
  Context: ``A server that receives an obs-fold in a request message that is not within a "message/http" container MUST either reject the message by sending a 400 (Bad Request), preferably with a representation explaining that obsolete line folding is unacceptable, or replace each received obs-fold with one or more SP octets prior to interpreting the field value or forwarding the message downstream.''

  Note: @{text obs_fold} is not used by any other ABNF rule, so the strict message grammar never matches it: a field value cannot contain CR or LF. It is transcribed for
  the prose requirement above and for the leniency option "replace obs-fold by SP". Appendix A has the same rule (without the comment).
\<close>

definition obs_fold :: abnf where
  \<open>obs_fold =
    OWS \<odot> CRLF \<odot> RWS\<close>

section \<open>\<section>6 Message Body\<close>

text \<open>
  RFC 9112 \<section>6 Message Body

  @{verbatim \<open>message-body = *OCTET\<close>}

  Context: ``The message body is identical to the content unless a transfer coding has been applied, as described in Section 6.1.''
  Context: ``The presence of a message body in a request is signaled by a Content-Length or Transfer-Encoding header field. Request message framing is independent of method semantics.''

  Note: the grammar allows any sequence of octets, including the empty one and including bytes that would start another message. How many octets belong to the
  message is a function of the header fields (\<section>6.3 framing), not of the ABNF.
\<close>

definition message_body :: abnf where
  \<open>message_body =
    Star OCTET\<close>

text \<open>
  RFC 9112 \<section>6.1 Transfer-Encoding

  @{verbatim \<open>Transfer-Encoding = #transfer-coding\<close>}
  @{verbatim \<open>                     ; defined in [HTTP], Section 10.1.4\<close>}

  Note: already defined in theory @{text RFC9110}, where it builds on @{term transfer_coding}: @{term Transfer_Encoding_sender} is the
  Appendix A expansion (@{verbatim \<open>[ transfer-coding *( OWS "," OWS transfer-coding ) ]\<close>}) and @{term Transfer_Encoding_recipient} is the RFC 9110 \<section>5.6.1.2 recipient
  expansion. It is not redefined here. No rule of this theory uses it: the message grammar treats the field line as an opaque @{text field_value}.
\<close>

section \<open>\<section>7.1 Chunked Transfer Coding\<close>

text \<open>
  RFC 9112 \<section>7.1 Chunked Transfer Coding

  @{verbatim \<open>chunk-size     = 1*HEXDIG\<close>}

  Context: ``The chunk-size field is a string of hex digits indicating the size of the chunk-data in octets.''
  Context: ``recipients MUST anticipate potentially large hexadecimal numerals and prevent parsing errors due to integer conversion overflows or precision loss due to integer representation.''

  Note: as a language this is every non-empty string of hex digits of either case (RFC 5234 @{verbatim \<open>HEXDIG\<close>} includes @{verbatim \<open>"A"\<close>} to @{verbatim \<open>"F"\<close>},
  which are case-insensitive), with no bound on the length, so leading zeros and huge numerals are accepted. The ABNF alone does not tie the chunk-size to the length of the chunk-data; see the Note
  of @{text chunk_data} and the section "Chunked_Body_Semantics". Defined first of the chunked rules because @{text chunk} uses it (the RFC lists @{verbatim \<open>chunked-body\<close>} first).
\<close>

definition chunk_size :: abnf where
  \<open>chunk_size =
    Plus1 HEXDIG\<close>

text \<open>
  RFC 9112 \<section>7.1.1 Chunk Extensions

  @{verbatim \<open>chunk-ext-name = token\<close>}

  Note: defined before @{text chunk_ext}, which uses it (the RFC lists @{verbatim \<open>chunk-ext\<close>} first). @{text token} is RFC 9110 \<section>5.6.2.
\<close>

definition chunk_ext_name :: abnf where
  \<open>chunk_ext_name =
    token\<close>

text \<open>
  RFC 9112 \<section>7.1.1 Chunk Extensions

  @{verbatim \<open>chunk-ext-val  = token / quoted-string\<close>}

  Note: defined before @{text chunk_ext}, which uses it. @{text quoted_string} is RFC 9110 \<section>5.6.4.
\<close>

definition chunk_ext_val :: abnf where
  \<open>chunk_ext_val =
    token \<oplus> quoted_string\<close>

text \<open>
  RFC 9112 \<section>7.1.1 Chunk Extensions

  @{verbatim \<open>chunk-ext      = *( BWS ";" BWS chunk-ext-name\<close>}
  @{verbatim \<open>                    [ BWS "=" BWS chunk-ext-val ] )\<close>}

  Context: ``The chunked coding allows each chunk to include zero or more chunk extensions, immediately following the chunk-size, for the sake of supplying per-chunk metadata (such as a signature or hash), mid-message control information, or randomization of message body size.''
  Context: ``A recipient MUST ignore unrecognized chunk extensions.''

  Note: Appendix A wraps the rule as @{verbatim \<open>chunk-ext = *( BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val\<close>} @{verbatim \<open>] )\<close>}; the tokens are identical.
  @{text BWS} (RFC 9110 \<section>5.6.3) is optional whitespace allowed here for historical reasons, so the extension may be preceded and followed by whitespace around @{verbatim \<open>;\<close>} and @{verbatim \<open>=\<close>}.
\<close>

definition chunk_ext :: abnf where
  \<open>chunk_ext =
    Star (BWS \<odot> ci '';'' \<odot> BWS \<odot> chunk_ext_name \<odot>
          Opt (BWS \<odot> ci ''='' \<odot> BWS \<odot> chunk_ext_val))\<close>

text \<open>
  RFC 9112 \<section>7.1 Chunked Transfer Coding

  @{verbatim \<open>chunk-data     = 1*OCTET ; a sequence of chunk-size octets\<close>}

  Note: Appendix A gives @{verbatim \<open>chunk-data = 1*OCTET\<close>} without the comment. As ABNF the rule is any non-empty octet string; the comment ``a sequence of chunk-size octets''
  is NOT part of the grammar. Hence the ABNF alone accepts a chunk whose data length differs from the numeric value of its @{text chunk_size}; the length
  consistency is the non-ABNF relation @{text chunked_body_decodes} of section "Chunked_Body_Semantics". Because the rule is @{verbatim \<open>1*OCTET\<close>}, a chunk of size zero
  cannot be a @{text chunk}: a chunk with chunk-size zero is the @{text last_chunk}. Defined before @{text chunk}, which uses it (the RFC lists @{verbatim \<open>chunk\<close>} first).
\<close>

definition chunk_data :: abnf where
  \<open>chunk_data =
    Plus1 OCTET\<close>

text \<open>
  RFC 9112 \<section>7.1 Chunked Transfer Coding

  @{verbatim \<open>chunk          = chunk-size [ chunk-ext ] CRLF\<close>}
  @{verbatim \<open>                 chunk-data CRLF\<close>}

  Note: Appendix A has the same rule on one line: @{verbatim \<open>chunk = chunk-size [ chunk-ext ] CRLF chunk-data CRLF\<close>}.
  @{verbatim \<open>[ chunk-ext ]\<close>} is redundant (@{verbatim \<open>chunk-ext\<close>} can already be empty) but is transcribed as written.
\<close>

definition chunk :: abnf where
  \<open>chunk =
    chunk_size \<odot> Opt chunk_ext \<odot> CRLF \<odot>
    chunk_data \<odot> CRLF\<close>

text \<open>
  RFC 9112 \<section>7.1 Chunked Transfer Coding

  @{verbatim \<open>last-chunk     = 1*("0") [ chunk-ext ] CRLF\<close>}

  Context: ``The chunked transfer coding is complete when a chunk with a chunk-size of zero is received, possibly followed by a trailer section, and finally terminated by an empty line.''

  Note: Appendix A writes @{verbatim \<open>last-chunk = 1*"0" [ chunk-ext ] CRLF\<close>} (no parentheses): the same rule. The size of the last chunk is one or more @{verbatim \<open>"0"\<close>}, i.e.\ chunk-size zero
  with any number of leading zeros (@{verbatim \<open>00\<close>} is a last-chunk). Defined before @{text chunked_body}, which uses it.
\<close>

definition last_chunk :: abnf where
  \<open>last_chunk =
    Plus1 (ci ''0'') \<odot> Opt chunk_ext \<odot> CRLF\<close>

text \<open>
  RFC 9112 \<section>7.1.2 Chunked Trailer Section

  @{verbatim \<open>trailer-section   = *( field-line CRLF )\<close>}

  Context: ``A trailer section allows the sender to include additional fields at the end of a chunked message in order to supply metadata that might be dynamically generated while the content is sent, such as a message integrity check, digital signature, or post-processing status.''

  Note: the rule is used by @{text chunked_body}, which is defined first of the two in the RFC (\<section>7.1) but after this one here.
\<close>

definition trailer_section :: abnf where
  \<open>trailer_section =
    Star (field_line \<odot> CRLF)\<close>

text \<open>
  RFC 9112 \<section>7.1 Chunked Transfer Coding

  @{verbatim \<open>chunked-body   = *chunk\<close>}
  @{verbatim \<open>                 last-chunk\<close>}
  @{verbatim \<open>                 trailer-section\<close>}
  @{verbatim \<open>                 CRLF\<close>}

  Note: Appendix A has the same rule on one line: @{verbatim \<open>chunked-body = *chunk last-chunk trailer-section CRLF\<close>}. The final @{verbatim \<open>CRLF\<close>} is the empty line that ends the trailer section;
  without trailer fields the body ends with @{verbatim \<open>0 CRLF CRLF\<close>}. This is the ABNF only: it does not require chunk-data lengths to match chunk-sizes (see @{text chunk_data}).
\<close>

definition chunked_body :: abnf where
  \<open>chunked_body =
    Star chunk \<odot>
    last_chunk \<odot>
    trailer_section \<odot>
    CRLF\<close>

section \<open>\<section>2.1 Message Format\<close>

text \<open>
  RFC 9112 \<section>2.1 Message Format

  @{verbatim \<open>start-line     = request-line / status-line\<close>}

  Context: ``A message can be either a request from client to server or a response from server to client. Syntactically, the two types of messages differ only in the start-line, which is either a request-line (for requests) or a status-line (for responses), and in the algorithm for determining the length of the message body (Section 6).''

  Note: defined here, after the rules it uses (\<section>3 and \<section>4); the RFC states it in \<section>2.1, before them. Appendix A has the same rule.
\<close>

definition start_line :: abnf where
  \<open>start_line =
    request_line \<oplus> status_line\<close>

text \<open>
  RFC 9112 \<section>2.1 Message Format

  @{verbatim \<open>HTTP-message   = start-line CRLF\<close>}
  @{verbatim \<open>                 *( field-line CRLF )\<close>}
  @{verbatim \<open>                 CRLF\<close>}
  @{verbatim \<open>                 [ message-body ]\<close>}

  Context: ``An HTTP/1.1 message consists of a start-line followed by a CRLF and a sequence of octets in a format similar to the Internet Message Format [RFC5322]: zero or more header field lines (collectively referred to as the "headers" or the "header section"), an empty line indicating the end of the header section, and an optional message body.''
  Context: ``When a server listening only for HTTP request messages, or processing what appears from the start-line to be an HTTP request message, receives a sequence of octets that does not match the HTTP-message grammar aside from the robustness exceptions listed above, the server SHOULD respond with a 400 (Bad Request) response and close the connection.'' (\<section>2.2)

  Note: Appendix A has the same rule on two lines: @{verbatim \<open>HTTP-message = start-line CRLF *( field-line CRLF ) CRLF [\<close>} @{verbatim \<open>message-body ]\<close>}.
  This is exactly the RFC rule, covering requests and responses. It is the strict grammar: the robustness exceptions of \<section>2.2 (bare LF, leading empty lines, whitespace-preceded lines after the start-line)
  are not part of it. Defined here, after the rules it uses.
\<close>

definition HTTP_message :: abnf where
  \<open>HTTP_message =
    start_line \<odot> CRLF \<odot>
    Star (field_line \<odot> CRLF) \<odot>
    CRLF \<odot>
    Opt message_body\<close>

section \<open>Requests only\<close>

text \<open>
  This is the requests-only specialisation of @{text HTTP_message}. It is NOT a rule of RFC 9112; it is derived from \<section>2.1 by one change:

  @{verbatim \<open>HTTP-message   = start-line CRLF\<close>}
  @{verbatim \<open>                 *( field-line CRLF )\<close>}
  @{verbatim \<open>                 CRLF\<close>}
  @{verbatim \<open>                 [ message-body ]\<close>}
  @{verbatim \<open>start-line     = request-line / status-line\<close>}

  becomes

  @{verbatim \<open>HTTP-message_request = request-line CRLF\<close>}
  @{verbatim \<open>                      *( field-line CRLF )\<close>}
  @{verbatim \<open>                      CRLF\<close>}
  @{verbatim \<open>                      [ message-body ]\<close>}

  Note: the only deviation from @{text HTTP_message} is that @{text start_line} is replaced by @{text request_line}, i.e.\ the alternative @{text status_line} is dropped
  (RFC 9112 \<section>2.1: ``In practice, servers are implemented to only expect a request (a response is interpreted as an unknown or invalid request method)'').
  Everything else (CRLF terminators, field lines, the empty line, the optional body) is the RFC rule unchanged. This is the strict grammar; the robustness exceptions of \<section>2.2 and \<section>3
  (bare LF, leading empty lines, lenient request-line whitespace, obs-fold) are not part of it. Whether a message with this syntax is acceptable also depends on prose requirements
  (the method/request-target pairing of \<section>3.2.3 and \<section>3.2.4, the Host header field of \<section>3.2, framing); none of them is modelled here.
\<close>

definition HTTP_message_request :: abnf where
  \<open>HTTP_message_request =
    request_line \<odot> CRLF \<odot>
    Star (field_line \<odot> CRLF) \<odot>
    CRLF \<odot>
    Opt message_body\<close>

lemma lang_Seq_mono_left: \<open>lang a \<subseteq> lang a' \<Longrightarrow> lang (a \<odot> b) \<subseteq> lang (a' \<odot> b)\<close>
  by auto

lemma lang_HTTP_message_request_subset: \<open>lang HTTP_message_request \<subseteq> lang HTTP_message\<close>
  unfolding HTTP_message_request_def HTTP_message_def start_line_def
  by (rule lang_Seq_mono_left) simp

section \<open>Chunked_Body_Semantics\<close>

text \<open>
  This section is NOT ABNF. The ABNF rules @{text chunk_size} (@{verbatim \<open>1*HEXDIG\<close>}) and @{text chunk_data} (@{verbatim \<open>1*OCTET\<close>}) do not say that the length of the
  chunk-data equals the value of the chunk-size: the RFC states this only in a comment (@{verbatim \<open>; a sequence of chunk-size octets\<close>}) and in prose:

  RFC 9112 \<section>7.1 Chunked Transfer Coding

  Context: ``The chunk-size field is a string of hex digits indicating the size of the chunk-data in octets. The chunked transfer coding is complete when a chunk with a chunk-size of zero is received, possibly followed by a trailer section, and finally terminated by an empty line.''
  Context: ``Therefore, recipients MUST anticipate potentially large hexadecimal numerals and prevent parsing errors due to integer conversion overflows or precision loss due to integer representation.''

  RFC 9112 \<section>7.1.3 Decoding Chunked (pseudo-code, abbreviated):

  @{verbatim \<open>length := 0\<close>}
  @{verbatim \<open>read chunk-size, chunk-ext (if any), and CRLF\<close>}
  @{verbatim \<open>while (chunk-size > 0) {\<close>}
  @{verbatim \<open>   read chunk-data and CRLF\<close>}
  @{verbatim \<open>   append chunk-data to content\<close>}
  @{verbatim \<open>   length := length + chunk-size\<close>}
  @{verbatim \<open>   read chunk-size, chunk-ext (if any), and CRLF\<close>}
  @{verbatim \<open>}\<close>}
  @{verbatim \<open>read trailer field\<close>}
  @{verbatim \<open>while (trailer field is not empty) { ... read trailer field }\<close>}

  The relation @{text \<open>chunked_body_decodes body content trailer\<close>} formalises this procedure: @{text body} is a sequence of octets that the procedure reads completely,
  @{text content} is the concatenation of the chunk-data read, and @{text trailer} is the trailer section (the octets of @{text trailer_section}, without the final empty line).
  It holds iff @{text body} is a sequence of chunks followed by a last chunk, a trailer section and an empty line such that

  \<^item> each @{text chunk} is a @{text chunk_size}, optionally a @{text chunk_ext}, CRLF, @{text chunk_data} and CRLF, where the number of octets of the chunk-data equals the value of the
    chunk-size, read as a hexadecimal numeral of unbounded length with natural numbers of unbounded size (@{text hex_value}), of either letter case;
  \<^item> the @{text last_chunk} has a chunk-size of value zero (@{text \<open>1*"0"\<close>} in the ABNF; any number of zeros), an optional @{text chunk_ext} and CRLF, and the @{text trailer_section} and the final CRLF follow.

  Because @{text chunk_data} is @{verbatim \<open>1*OCTET\<close>}, a non-last chunk always has at least one octet of data and hence a positive size: a chunk with chunk-size zero is the last chunk
  (a sequence like @{verbatim \<open>0 CRLF CRLF\<close>} is never a non-last chunk, see @{text chunk_data_size_pos}).

  Note: soundness (@{text chunked_body_decodes_sound}): every body so decoded is in @{term \<open>lang chunked_body\<close>}, and its trailer is in @{term \<open>lang trailer_section\<close>}.
  The reverse direction does not hold for the ABNF as written: @{term \<open>lang chunked_body\<close>} also contains bodies whose chunk-data length differs from the chunk-size value.
  A body is in the language and decodes iff, in addition, every chunk satisfies the length-consistency requirement of the comment on @{text chunk_data}; that requirement is exactly the
  difference between the two (see the examples). Since only RFC 9112 \<section>7.1.3 and the comment describe it, this relation is the definition of the intended meaning of those lines and is not an ABNF rule.
  The octet list @{text trailer} contains the CRLF of every trailer field, so its last octets are CRLF unless there is no trailer field.
\<close>

abbreviation crlf_octets :: \<open>octet list\<close> where
  \<open>crlf_octets \<equiv> [CHR 0x0D, CHR 0x0A]\<close>

text \<open>
  The value of a hexadecimal digit: @{verbatim \<open>HEXDIG\<close>} is @{verbatim \<open>DIGIT / "A" / "B" / "C" / "D" / "E" / "F"\<close>} with case-insensitive letters (RFC 5234 \<section>2.3),
  so @{verbatim \<open>0\<close>}..@{verbatim \<open>9\<close>} are 0..9 and both @{verbatim \<open>A\<close>}..@{verbatim \<open>F\<close>} and @{verbatim \<open>a\<close>}..@{verbatim \<open>f\<close>} are 10..15. The value of an octet that is not a HEXDIG is irrelevant (it is 0).
  @{text hex_value} reads the digits from the left, as in the pseudo-code, with natural numbers of unbounded size
  (RFC 9112 \<section>7.1: ``recipients MUST anticipate potentially large hexadecimal numerals'').
\<close>

definition hexdig_val :: \<open>octet \<Rightarrow> nat\<close> where
  \<open>hexdig_val c =
    (if 0x30 \<le> octet_code c \<and> octet_code c \<le> 0x39 then octet_code c - 0x30
     else if 0x41 \<le> octet_code c \<and> octet_code c \<le> 0x46 then octet_code c - 0x41 + 10
     else if 0x61 \<le> octet_code c \<and> octet_code c \<le> 0x66 then octet_code c - 0x61 + 10
     else 0)\<close>

definition hex_value :: \<open>octet list \<Rightarrow> nat\<close> where
  \<open>hex_value digits = foldl (\<lambda>acc c. 16 * acc + hexdig_val c) 0 digits\<close>

text \<open>
  The relation. The first rule is the exit of the first loop: a chunk-size of value zero (the @{text last_chunk}) followed by the trailer section and the empty line.
  The second rule is one iteration of the loop: a chunk whose data length is the chunk-size value, followed by the decoding of the rest.
\<close>

inductive chunked_body_decodes :: \<open>octet list \<Rightarrow> octet list \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  decodes_last:
    \<open>\<lbrakk> digits \<in> lang chunk_size;
       hex_value digits = 0;
       ext \<in> lang chunk_ext;
       trailer \<in> lang trailer_section \<rbrakk> \<Longrightarrow>
     chunked_body_decodes (digits @ ext @ crlf_octets @ trailer @ crlf_octets) [] trailer\<close>
| decodes_chunk:
    \<open>\<lbrakk> digits \<in> lang chunk_size;
       ext \<in> lang chunk_ext;
       data \<in> lang chunk_data;
       length data = hex_value digits;
       chunked_body_decodes rest content trailer \<rbrakk> \<Longrightarrow>
     chunked_body_decodes (digits @ ext @ crlf_octets @ data @ crlf_octets @ rest) (data @ content) trailer\<close>

subsection \<open>Facts about the ABNF fragments used\<close>

lemma lang_Seq_eq: \<open>w = u @ v \<Longrightarrow> u \<in> lang a \<Longrightarrow> v \<in> lang b \<Longrightarrow> w \<in> lang (a \<odot> b)\<close>
  by auto

lemma lang_Star_Nil: \<open>[] \<in> lang (Star a)\<close>
  by (auto simp: Star_def intro: exI[of _ \<open>[]\<close>])

lemma lang_Star_Cons: \<open>x \<in> lang a \<Longrightarrow> xs \<in> lang (Star a) \<Longrightarrow> x @ xs \<in> lang (Star a)\<close>
proof -
  assume \<open>x \<in> lang a\<close> \<open>xs \<in> lang (Star a)\<close>
  then obtain ws where \<open>xs = concat ws\<close> \<open>set ws \<subseteq> lang a\<close> by (auto simp: Star_def)
  then show ?thesis
    using \<open>x \<in> lang a\<close> by (auto simp: Star_def intro!: exI[of _ \<open>x # ws\<close>])
qed

lemma lang_Opt_I: \<open>u \<in> lang a \<Longrightarrow> u \<in> lang (Opt a)\<close>
  by (auto simp: Opt_def intro: exI[of _ \<open>[u]\<close>])

lemma lang_CRLF: \<open>lang CRLF = {crlf_octets}\<close>
  by (auto simp: CRLF_def CR_def LF_def lang_Octet)

lemma lang_Plus1_singletons:
  assumes \<open>\<And>w. w \<in> lang a \<Longrightarrow> \<exists>c. w = [c]\<close>
  shows \<open>s \<in> lang (Plus1 a) \<longleftrightarrow> s \<noteq> [] \<and> (\<forall>c \<in> set s. [c] \<in> lang a)\<close>
proof
  assume \<open>s \<in> lang (Plus1 a)\<close>
  then obtain ws where ws: \<open>s = concat ws\<close> \<open>set ws \<subseteq> lang a\<close> \<open>1 \<le> length ws\<close>
    by (auto simp: Plus1_def)
  have singles: \<open>\<forall>w \<in> set ws. \<exists>c. w = [c]\<close> using ws(2) assms by auto
  from ws(3) obtain w ws' where \<open>ws = w # ws'\<close> by (cases ws) auto
  with singles obtain c where \<open>w = [c]\<close> by auto
  with \<open>ws = w # ws'\<close> ws(1) have nonempty: \<open>s \<noteq> []\<close> by simp
  have \<open>\<forall>c \<in> set s. [c] \<in> lang a\<close>
  proof
    fix c assume \<open>c \<in> set s\<close>
    then obtain w where \<open>w \<in> set ws\<close> \<open>c \<in> set w\<close> using ws(1) by auto
    with singles have \<open>w = [c]\<close> by auto
    with \<open>w \<in> set ws\<close> ws(2) show \<open>[c] \<in> lang a\<close> by auto
  qed
  with nonempty show \<open>s \<noteq> [] \<and> (\<forall>c \<in> set s. [c] \<in> lang a)\<close> by simp
next
  assume \<open>s \<noteq> [] \<and> (\<forall>c \<in> set s. [c] \<in> lang a)\<close>
  then have \<open>s \<noteq> []\<close> \<open>\<forall>c \<in> set s. [c] \<in> lang a\<close> by auto
  then show \<open>s \<in> lang (Plus1 a)\<close>
    by (auto simp: Plus1_def Suc_le_eq intro!: exI[of _ \<open>map (\<lambda>c. [c]) s\<close>])
qed

lemma lang_ci_octet_singleton: \<open>w \<in> lang (ci_octet c) \<Longrightarrow> \<exists>x. w = [x]\<close>
  by (auto simp: ci_octet_def lang_Octet split: if_splits)

lemma lang_HEXDIG_singleton:
  assumes \<open>w \<in> lang HEXDIG\<close>
  shows \<open>\<exists>c. w = [c]\<close>
  using assms
  by (auto simp: HEXDIG_def DIGIT_def lang_Octet dest: lang_ci_octet_singleton)

lemma lang_OCTET_singleton: \<open>w \<in> lang OCTET \<Longrightarrow> \<exists>c. w = [c]\<close>
  by (auto simp: OCTET_def)

lemma lang_ci_0_singleton: \<open>w \<in> lang (ci ''0'') \<Longrightarrow> \<exists>c. w = [c]\<close>
  by (auto dest: lang_ci_octet_singleton)

lemma lang_chunk_size_iff: \<open>s \<in> lang chunk_size \<longleftrightarrow> s \<noteq> [] \<and> (\<forall>c \<in> set s. [c] \<in> lang HEXDIG)\<close>
  unfolding chunk_size_def by (rule lang_Plus1_singletons[OF lang_HEXDIG_singleton])

lemma lang_chunk_data_iff: \<open>data \<in> lang chunk_data \<longleftrightarrow> data \<noteq> []\<close>
proof -
  have \<open>\<forall>c. [c] \<in> lang OCTET\<close>
    by (simp only: lang_iff_rm) eval
  then show ?thesis
    unfolding chunk_data_def by (simp add: lang_Plus1_singletons[OF lang_OCTET_singleton])
qed

lemma hexdig_zero_is_0: \<open>\<forall>c. [c] \<in> lang HEXDIG \<and> hexdig_val c = 0 \<longrightarrow> [c] \<in> lang (ci ''0'')\<close>
  unfolding hexdig_val_def by (simp only: lang_iff_rm) eval

lemma foldl_hex_zero:
  \<open>foldl (\<lambda>acc c. 16 * acc + hexdig_val c) acc digits = 0 \<longleftrightarrow> acc = 0 \<and> (\<forall>c \<in> set digits. hexdig_val c = 0)\<close>
  by (induction digits arbitrary: acc) auto

lemma hex_value_zero_zeros:
  assumes \<open>digits \<in> lang chunk_size\<close> \<open>hex_value digits = 0\<close>
  shows \<open>digits \<in> lang (Plus1 (ci ''0''))\<close>
proof -
  have \<open>\<forall>c \<in> set digits. hexdig_val c = 0\<close>
    using assms(2) unfolding hex_value_def foldl_hex_zero by simp
  moreover have \<open>digits \<noteq> []\<close> \<open>\<forall>c \<in> set digits. [c] \<in> lang HEXDIG\<close>
    using assms(1) by (simp_all add: lang_chunk_size_iff)
  ultimately have \<open>\<forall>c \<in> set digits. [c] \<in> lang (ci ''0'')\<close>
    using hexdig_zero_is_0 by (metis (no_types, lifting))
  with \<open>digits \<noteq> []\<close> show ?thesis
    by (subst lang_Plus1_singletons[OF lang_ci_0_singleton]) auto
qed

lemma chunk_data_size_pos:
  \<open>data \<in> lang chunk_data \<Longrightarrow> length data = hex_value digits \<Longrightarrow> 0 < hex_value digits\<close>
  by (cases data) (auto simp: lang_chunk_data_iff)

subsection \<open>Soundness\<close>

text \<open>Introduction and elimination rules for the right-nested sequences used by the chunk rules.\<close>

lemma lang_Seq3_I:
  \<open>u1 \<in> lang a \<Longrightarrow> u2 \<in> lang b \<Longrightarrow> u3 \<in> lang c \<Longrightarrow> u1 @ u2 @ u3 \<in> lang (a \<odot> b \<odot> c)\<close>
  by (auto intro!: lang_Seq_eq[OF refl])

lemma lang_Seq4_I:
  \<open>u1 \<in> lang a \<Longrightarrow> u2 \<in> lang b \<Longrightarrow> u3 \<in> lang c \<Longrightarrow> u4 \<in> lang d \<Longrightarrow> u1 @ u2 @ u3 @ u4 \<in> lang (a \<odot> b \<odot> c \<odot> d)\<close>
  by (rule lang_Seq_eq[OF refl _ lang_Seq3_I]) assumption+

lemma lang_Seq5_I:
  \<open>u1 \<in> lang a \<Longrightarrow> u2 \<in> lang b \<Longrightarrow> u3 \<in> lang c \<Longrightarrow> u4 \<in> lang d \<Longrightarrow> u5 \<in> lang e \<Longrightarrow>
    u1 @ u2 @ u3 @ u4 @ u5 \<in> lang (a \<odot> b \<odot> c \<odot> d \<odot> e)\<close>
  by (rule lang_Seq_eq[OF refl _ lang_Seq4_I]) assumption+

lemma lang_Seq4_E:
  assumes \<open>w \<in> lang (a \<odot> b \<odot> c \<odot> d)\<close>
  obtains u1 u2 u3 u4 where \<open>w = u1 @ u2 @ u3 @ u4\<close> \<open>u1 \<in> lang a\<close> \<open>u2 \<in> lang b\<close> \<open>u3 \<in> lang c\<close> \<open>u4 \<in> lang d\<close>
  using assms by auto

theorem chunked_body_decodes_sound:
  assumes \<open>chunked_body_decodes body content trailer\<close>
  shows \<open>body \<in> lang chunked_body \<and> trailer \<in> lang trailer_section\<close>
  using assms
proof induction
  case (decodes_last digits ext trailer)
  have last: \<open>digits @ ext @ crlf_octets \<in> lang last_chunk\<close>
    unfolding last_chunk_def
    by (rule lang_Seq_eq[OF refl hex_value_zero_zeros[OF decodes_last(1,2)]],
        rule lang_Seq_eq[OF refl lang_Opt_I[OF decodes_last(3)]]) (simp add: lang_CRLF)
  have \<open>[] @ (digits @ ext @ crlf_octets) @ trailer @ crlf_octets \<in> lang chunked_body\<close>
    unfolding chunked_body_def
    by (rule lang_Seq4_I[OF lang_Star_Nil last decodes_last(4)]) (simp add: lang_CRLF)
  with decodes_last(4) show ?case by simp
next
  case (decodes_chunk digits ext data rest content trailer)
  then have rest: \<open>rest \<in> lang chunked_body\<close> and trailer: \<open>trailer \<in> lang trailer_section\<close> by blast+
  from rest obtain u1 u2 u3 u4 where split: \<open>rest = u1 @ u2 @ u3 @ u4\<close> \<open>u1 \<in> lang (Star chunk)\<close>
    \<open>u2 \<in> lang last_chunk\<close> \<open>u3 \<in> lang trailer_section\<close> \<open>u4 \<in> lang CRLF\<close>
    unfolding chunked_body_def by (rule lang_Seq4_E)
  have one: \<open>digits @ ext @ crlf_octets @ data @ crlf_octets \<in> lang chunk\<close>
    unfolding chunk_def
    by (rule lang_Seq5_I[OF decodes_chunk(1) lang_Opt_I[OF decodes_chunk(2)] _ decodes_chunk(3)])
       (simp_all add: lang_CRLF)
  have \<open>((digits @ ext @ crlf_octets @ data @ crlf_octets) @ u1) @ u2 @ u3 @ u4 \<in> lang chunked_body\<close>
    unfolding chunked_body_def
    by (rule lang_Seq4_I[OF lang_Star_Cons[OF one split(2)] split(3,4,5)])
  with trailer split(1) show ?case by simp
qed

subsection \<open>An executable decoder\<close>

text \<open>
  @{text chunked_body_decodes} is an inductive relation, which cannot be evaluated directly. @{text chunked_decode_exec} computes the same relation
  with the matcher @{const rm}, so that both acceptance and rejection of concrete bodies can be proved with @{method eval}.
  @{text chunk_heads} lists, for every way of reading a @{text \<open>chunk-size [ chunk-ext ] CRLF\<close>} at the start of the input, the value of the chunk-size and the remaining input.
  The fuel is only there to make the recursion structural; every chunk consumes at least one octet, so the length of the input is enough.
\<close>

definition chunk_heads :: \<open>octet list \<Rightarrow> (nat \<times> octet list) list\<close> where
  \<open>chunk_heads input =
    [(hex_value (take (length input - length r1) input), r3). r1 \<leftarrow> rm chunk_size input, r2 \<leftarrow> rm chunk_ext r1, r3 \<leftarrow> rm CRLF r2]\<close>

definition chunk_last_steps :: \<open>octet list \<Rightarrow> (octet list \<times> octet list) list\<close> where
  \<open>chunk_last_steps input =
    [([], take (length h - length t) h). (v, h) \<leftarrow> chunk_heads input, v = 0, t \<leftarrow> rm trailer_section h, t = crlf_octets]\<close>

definition chunk_more_steps :: \<open>(octet list \<Rightarrow> (octet list \<times> octet list) list) \<Rightarrow> octet list \<Rightarrow> (octet list \<times> octet list) list\<close> where
  \<open>chunk_more_steps f input =
    [(take v h @ fst p, snd p). (v, h) \<leftarrow> chunk_heads input, 0 < v, v \<le> length h, r \<leftarrow> rm CRLF (drop v h), p \<leftarrow> f r]\<close>

primrec chunked_decode_exec :: \<open>nat \<Rightarrow> octet list \<Rightarrow> (octet list \<times> octet list) list\<close> where
  \<open>chunked_decode_exec 0 input = []\<close>
| \<open>chunked_decode_exec (Suc n) input = chunk_last_steps input @ chunk_more_steps (chunked_decode_exec n) input\<close>

lemma chunk_heads_iff:
  \<open>(v, h) \<in> set (chunk_heads input) \<longleftrightarrow>
    (\<exists>d ext. input = d @ ext @ crlf_octets @ h \<and> d \<in> lang chunk_size \<and> ext \<in> lang chunk_ext \<and> v = hex_value d)\<close>
proof
  assume \<open>(v, h) \<in> set (chunk_heads input)\<close>
  then obtain r1 r2 where r1: \<open>r1 \<in> set (rm chunk_size input)\<close> and r2: \<open>r2 \<in> set (rm chunk_ext r1)\<close>
    and r3: \<open>h \<in> set (rm CRLF r2)\<close> and v: \<open>v = hex_value (take (length input - length r1) input)\<close>
    by (auto simp: chunk_heads_def)
  from r1 obtain d where d: \<open>d @ r1 = input\<close> \<open>d \<in> lang chunk_size\<close> by (auto simp: rm_iff)
  from r2 obtain ext where ext: \<open>ext @ r2 = r1\<close> \<open>ext \<in> lang chunk_ext\<close> by (auto simp: rm_iff)
  from r3 have \<open>crlf_octets @ h = r2\<close> by (auto simp: rm_iff lang_CRLF)
  moreover from d have tk: \<open>take (length input - length r1) input = d\<close> by (auto simp flip: d(1))
  ultimately have eqs: \<open>input = d @ ext @ crlf_octets @ h\<close> using d(1) ext(1) by simp
  show \<open>\<exists>d ext. input = d @ ext @ crlf_octets @ h \<and> d \<in> lang chunk_size \<and> ext \<in> lang chunk_ext \<and> v = hex_value d\<close>
    by (rule exI[of _ d], rule exI[of _ ext], intro conjI eqs d(2) ext(2)) (simp only: v tk)
next
  assume \<open>\<exists>d ext. input = d @ ext @ crlf_octets @ h \<and> d \<in> lang chunk_size \<and> ext \<in> lang chunk_ext \<and> v = hex_value d\<close>
  then obtain d ext where in1: \<open>input = d @ ext @ crlf_octets @ h\<close> \<open>d \<in> lang chunk_size\<close> \<open>ext \<in> lang chunk_ext\<close>
    \<open>v = hex_value d\<close> by blast
  have m1: \<open>ext @ crlf_octets @ h \<in> set (rm chunk_size input)\<close> using in1 by (auto simp: rm_iff)
  have m2: \<open>crlf_octets @ h \<in> set (rm chunk_ext (ext @ crlf_octets @ h))\<close> using in1 by (auto simp: rm_iff)
  have m3: \<open>h \<in> set (rm CRLF (crlf_octets @ h))\<close> by (auto simp: rm_iff lang_CRLF)
  have \<open>\<exists>r1 \<in> set (rm chunk_size input). \<exists>r2 \<in> set (rm chunk_ext r1). \<exists>r3 \<in> set (rm CRLF r2).
      (v, h) = (hex_value (take (length input - length r1) input), r3)\<close>
    by (rule bexI[OF _ m1], rule bexI[OF _ m2], rule bexI[OF _ m3]) (simp add: in1)
  then show \<open>(v, h) \<in> set (chunk_heads input)\<close>
    unfolding chunk_heads_def by auto
qed

lemma chunked_body_decodes_Nil: \<open>\<not> chunked_body_decodes [] c tr\<close>
  by (auto elim: chunked_body_decodes.cases simp: lang_chunk_size_iff)

lemma chunk_last_steps_iff:
  \<open>(c, tr) \<in> set (chunk_last_steps input) \<longleftrightarrow>
    (\<exists>h. (0, h) \<in> set (chunk_heads input) \<and> crlf_octets \<in> set (rm trailer_section h) \<and> c = [] \<and> tr = take (length h - length crlf_octets) h)\<close>
  unfolding chunk_last_steps_def by (auto simp: image_iff split: prod.splits)

lemma chunk_more_steps_iff:
  \<open>(c, tr) \<in> set (chunk_more_steps f input) \<longleftrightarrow>
    (\<exists>v h r c'. (v, h) \<in> set (chunk_heads input) \<and> 0 < v \<and> v \<le> length h \<and> r \<in> set (rm CRLF (drop v h)) \<and>
       (c', tr) \<in> set (f r) \<and> c = take v h @ c')\<close>
  proof
  assume \<open>(c, tr) \<in> set (chunk_more_steps f input)\<close>
  then show \<open>\<exists>v h r c'. (v, h) \<in> set (chunk_heads input) \<and> 0 < v \<and> v \<le> length h \<and> r \<in> set (rm CRLF (drop v h)) \<and>
      (c', tr) \<in> set (f r) \<and> c = take v h @ c'\<close>
    unfolding chunk_more_steps_def by (auto simp: image_iff split: prod.splits) blast
next
  assume \<open>\<exists>v h r c'. (v, h) \<in> set (chunk_heads input) \<and> 0 < v \<and> v \<le> length h \<and> r \<in> set (rm CRLF (drop v h)) \<and>
      (c', tr) \<in> set (f r) \<and> c = take v h @ c'\<close>
  then obtain v h r c' where *: \<open>(v, h) \<in> set (chunk_heads input)\<close> \<open>0 < v\<close> \<open>v \<le> length h\<close>
    \<open>r \<in> set (rm CRLF (drop v h))\<close> \<open>(c', tr) \<in> set (f r)\<close> \<open>c = take v h @ c'\<close> by blast
  have \<open>(take v h @ fst (c', tr), snd (c', tr)) \<in> set (chunk_more_steps f input)\<close>
    unfolding chunk_more_steps_def using * by (auto simp: image_iff intro!: bexI[of _ \<open>(v, h)\<close>] bexI[of _ r] bexI[of _ \<open>(c', tr)\<close>])
  with *(6) show \<open>(c, tr) \<in> set (chunk_more_steps f input)\<close> by simp
qed

lemma chunked_decode_exec_Suc_iff:
  \<open>(c, tr) \<in> set (chunked_decode_exec (Suc n) input) \<longleftrightarrow>
    (\<exists>h. (0, h) \<in> set (chunk_heads input) \<and> crlf_octets \<in> set (rm trailer_section h) \<and> c = [] \<and> tr = take (length h - length crlf_octets) h) \<or>
    (\<exists>v h r c'. (v, h) \<in> set (chunk_heads input) \<and> 0 < v \<and> v \<le> length h \<and> r \<in> set (rm CRLF (drop v h)) \<and>
       (c', tr) \<in> set (chunked_decode_exec n r) \<and> c = take v h @ c')\<close>
  by (simp only: chunked_decode_exec.simps set_append Un_iff chunk_last_steps_iff chunk_more_steps_iff)

theorem chunked_decode_exec_iff:
  \<open>length input \<le> n \<Longrightarrow> (c, tr) \<in> set (chunked_decode_exec n input) \<longleftrightarrow> chunked_body_decodes input c tr\<close>
proof (induction n arbitrary: input c tr)
  case 0
  then show ?case by (simp add: chunked_body_decodes_Nil)
next
  case (Suc n)
  show ?case
  proof
    assume \<open>(c, tr) \<in> set (chunked_decode_exec (Suc n) input)\<close>
    then show \<open>chunked_body_decodes input c tr\<close> unfolding chunked_decode_exec_Suc_iff
    proof (elim disjE exE conjE)
      fix h
      assume h: \<open>(0, h) \<in> set (chunk_heads input)\<close> \<open>crlf_octets \<in> set (rm trailer_section h)\<close> \<open>c = []\<close>
        \<open>tr = take (length h - length crlf_octets) h\<close>
      from h(1) obtain d ext where in1: \<open>input = d @ ext @ crlf_octets @ h\<close> \<open>d \<in> lang chunk_size\<close>
        \<open>ext \<in> lang chunk_ext\<close> \<open>0 = hex_value d\<close> by (auto simp: chunk_heads_iff)
      from h(2) obtain pre where pre: \<open>pre @ crlf_octets = h\<close> \<open>pre \<in> lang trailer_section\<close> by (auto simp: rm_iff)
      have \<open>tr = pre\<close> by (simp add: h(4) flip: pre(1))
      have \<open>chunked_body_decodes (d @ ext @ crlf_octets @ pre @ crlf_octets) [] pre\<close>
        by (rule chunked_body_decodes.decodes_last[OF in1(2) in1(4)[symmetric] in1(3) pre(2)])
      then show \<open>chunked_body_decodes input c tr\<close> using in1(1) pre(1) h(3) \<open>tr = pre\<close> by simp
    next
      fix v h r c'
      assume m: \<open>(v, h) \<in> set (chunk_heads input)\<close> \<open>0 < v\<close> \<open>v \<le> length h\<close> \<open>r \<in> set (rm CRLF (drop v h))\<close>
        \<open>(c', tr) \<in> set (chunked_decode_exec n r)\<close> \<open>c = take v h @ c'\<close>
      from m(1) obtain d ext where in1: \<open>input = d @ ext @ crlf_octets @ h\<close> \<open>d \<in> lang chunk_size\<close>
        \<open>ext \<in> lang chunk_ext\<close> \<open>v = hex_value d\<close> by (auto simp: chunk_heads_iff)
      from m(4) have hr: \<open>drop v h = crlf_octets @ r\<close> by (auto simp: rm_iff lang_CRLF)
      have h_split: \<open>h = take v h @ crlf_octets @ r\<close> using hr by (metis append_take_drop_id)
      have len: \<open>length r < length input\<close>
        using arg_cong[OF h_split, of length] in1(1) by simp
      have dec_r: \<open>chunked_body_decodes r c' tr\<close>
        using Suc.IH[of r c' tr] m(5) len Suc.prems by simp
      have data: \<open>take v h \<in> lang chunk_data\<close>
        using m(2,3) by (cases h) (auto simp: lang_chunk_data_iff)
      have \<open>length (take v h) = hex_value d\<close> using m(3) in1(4) by simp
      then have \<open>chunked_body_decodes (d @ ext @ crlf_octets @ take v h @ crlf_octets @ r) (take v h @ c') tr\<close>
        by (rule chunked_body_decodes.decodes_chunk[OF in1(2,3) data _ dec_r])
      then show \<open>chunked_body_decodes input c tr\<close>
        using in1(1) h_split m(6) by metis
    qed
  next
    assume \<open>chunked_body_decodes input c tr\<close>
    then show \<open>(c, tr) \<in> set (chunked_decode_exec (Suc n) input)\<close> unfolding chunked_decode_exec_Suc_iff
    proof cases
      case (decodes_last digits ext)
      have \<open>(0, tr @ crlf_octets) \<in> set (chunk_heads input)\<close>
        unfolding chunk_heads_iff using decodes_last by auto
      moreover have \<open>crlf_octets \<in> set (rm trailer_section (tr @ crlf_octets))\<close>
        using decodes_last(6) by (auto simp: rm_iff)
      ultimately show \<open>(\<exists>h. (0, h) \<in> set (chunk_heads input) \<and> crlf_octets \<in> set (rm trailer_section h) \<and> c = [] \<and>
          tr = take (length h - length crlf_octets) h) \<or> (\<exists>v h r c'. (v, h) \<in> set (chunk_heads input) \<and> 0 < v \<and> v \<le> length h \<and>
          r \<in> set (rm CRLF (drop v h)) \<and> (c', tr) \<in> set (chunked_decode_exec n r) \<and> c = take v h @ c')\<close>
        using decodes_last(2) by (auto intro!: disjI1)
    next
      case (decodes_chunk digits ext data rest content')
      have hd: \<open>(length data, data @ crlf_octets @ rest) \<in> set (chunk_heads input)\<close>
        unfolding chunk_heads_iff using decodes_chunk by auto
      have pos: \<open>0 < length data\<close> using decodes_chunk(5,4) by (auto simp: lang_chunk_data_iff)
      have \<open>length rest \<le> n\<close> using decodes_chunk(1) Suc.prems pos by simp
      then have \<open>(content', tr) \<in> set (chunked_decode_exec n rest)\<close>
        using Suc.IH[of rest content' tr] decodes_chunk(7) by simp
      moreover have \<open>rest \<in> set (rm CRLF (drop (length data) (data @ crlf_octets @ rest)))\<close>
        by (auto simp: rm_iff lang_CRLF)
      ultimately show \<open>(\<exists>h. (0, h) \<in> set (chunk_heads input) \<and> crlf_octets \<in> set (rm trailer_section h) \<and> c = [] \<and>
          tr = take (length h - length crlf_octets) h) \<or> (\<exists>v h r c'. (v, h) \<in> set (chunk_heads input) \<and> 0 < v \<and> v \<le> length h \<and>
          r \<in> set (rm CRLF (drop v h)) \<and> (c', tr) \<in> set (chunked_decode_exec n r) \<and> c = take v h @ c')\<close>
        by (intro disjI2 exI[of _ \<open>length data\<close>] exI[of _ \<open>data @ crlf_octets @ rest\<close>] exI[of _ rest] exI[of _ content'] conjI)
           (use hd pos decodes_chunk in simp_all)
    qed
  qed
qed

corollary chunked_body_decodes_iff_exec:
  \<open>chunked_body_decodes body content trailer \<longleftrightarrow> (content, trailer) \<in> set (chunked_decode_exec (length body) body)\<close>
  by (simp add: chunked_decode_exec_iff)

corollary chunked_body_decodable_iff_exec:
  \<open>(\<exists>content trailer. chunked_body_decodes body content trailer) \<longleftrightarrow> chunked_decode_exec (length body) body \<noteq> []\<close>
proof
  assume \<open>\<exists>content trailer. chunked_body_decodes body content trailer\<close>
  then show \<open>chunked_decode_exec (length body) body \<noteq> []\<close>
    by (auto simp: chunked_body_decodes_iff_exec)
next
  assume \<open>chunked_decode_exec (length body) body \<noteq> []\<close>
  then obtain content trailer rest where \<open>chunked_decode_exec (length body) body = (content, trailer) # rest\<close>
    by (cases \<open>chunked_decode_exec (length body) body\<close>) auto
  then show \<open>\<exists>content trailer. chunked_body_decodes body content trailer\<close>
    by (intro exI[of _ content] exI[of _ trailer]) (simp add: chunked_body_decodes_iff_exec)
qed

section \<open>Examples\<close>

text \<open>
  Complete request messages from RFC 9112 \<section>3.2, checked against the strict requests-only grammar. CRLF is written @{term crlf_octets}.
\<close>

text \<open>RFC 9112 \<section>3.2.1 origin-form: ``GET /where?q=now HTTP/1.1'' followed by ``Host: www.example.org''.\<close>

lemma \<open>''GET /where?q=now HTTP/1.1'' @ crlf_octets @ ''Host: www.example.org'' @ crlf_octets @ crlf_octets \<in> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

text \<open>RFC 9112 \<section>3.2.2 absolute-form.\<close>

lemma \<open>''GET http://www.example.org/pub/WWW/TheProject.html HTTP/1.1'' @ crlf_octets @ crlf_octets \<in> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

text \<open>RFC 9112 \<section>3.2.3 authority-form.\<close>

lemma \<open>''CONNECT www.example.com:80 HTTP/1.1'' @ crlf_octets @ crlf_octets \<in> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

text \<open>RFC 9112 \<section>3.2.4 asterisk-form.\<close>

lemma \<open>''OPTIONS * HTTP/1.1'' @ crlf_octets @ crlf_octets \<in> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

text \<open>
  RFC 9112 \<section>3 request-line = method SP request-target SP HTTP-version: exactly one SP between the components.
  A missing SP, or a doubled SP (the second SP would have to start the request-target), is rejected by the strict grammar
  (the lenient parsing of \<section>3 is not part of it).
\<close>

lemma \<open>''GET /HTTP/1.1'' @ crlf_octets @ crlf_octets \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''GET  / HTTP/1.1'' @ crlf_octets @ crlf_octets \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

text \<open>RFC 9112 \<section>3.1: the method is a token and the grammar does not restrict its case (``The request method is case-sensitive'' concerns its interpretation), so a lowercase method is accepted.\<close>

lemma \<open>''get / HTTP/1.1'' @ crlf_octets @ crlf_octets \<in> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

text \<open>
  RFC 9112 \<section>2.3 HTTP-version = HTTP-name "/" DIGIT "." DIGIT, with the case-sensitive HTTP-name %s"HTTP": ``HTTP-version is case-sensitive.''
  Exactly one digit on each side of the dot is allowed.
\<close>

lemma \<open>''GET / http/1.1'' @ crlf_octets @ crlf_octets \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''GET / HTTP/1.10'' @ crlf_octets @ crlf_octets \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''GET / HTTP/11'' @ crlf_octets @ crlf_octets \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

text \<open>RFC 9112 \<section>3.2: no alternative of request-target contains SP, so a request-target with a space makes the request-line malformed.\<close>

lemma \<open>''GET /a b HTTP/1.1'' @ crlf_octets @ crlf_octets \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

text \<open>
  RFC 9112 \<section>2.2 allows a recipient to accept a bare LF as a line terminator, but the strict grammar requires CRLF; a bare LF or a bare CR is rejected.
\<close>

lemma \<open>''GET / HTTP/1.1'' @ [CHR 0x0A] @ ''Host: a'' @ crlf_octets @ crlf_octets \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''GET / HTTP/1.1'' @ [CHR 0x0A] @ [CHR 0x0A] \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''GET / HTTP/1.1'' @ [CHR 0x0D] @ [CHR 0x0D] \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

text \<open>
  RFC 9112 \<section>5 field-line = field-name ":" OWS field-value OWS, with no whitespace allowed between the field-name and the colon
  (\<section>5.1: ``No whitespace is allowed between the field name and colon''), and field-name = token, which is non-empty.
\<close>

lemma \<open>''GET / HTTP/1.1'' @ crlf_octets @ ''Host : a'' @ crlf_octets @ crlf_octets \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''GET / HTTP/1.1'' @ crlf_octets @ '': a'' @ crlf_octets @ crlf_octets \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

text \<open>
  RFC 9112 \<section>5.2 obs-fold: the strict grammar never matches obs-fold (see the Note on @{text obs_fold}). A continuation line starting with SP
  would have to be a field-line, whose field-name cannot start with SP, so a folded field is rejected. Whitespace around the field-value is allowed (OWS).
\<close>

lemma \<open>''GET / HTTP/1.1'' @ crlf_octets @ ''X: a'' @ crlf_octets @ '' b'' @ crlf_octets @ crlf_octets \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''GET / HTTP/1.1'' @ crlf_octets @ ''X:  a  '' @ crlf_octets @ crlf_octets \<in> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

text \<open>RFC 9112 \<section>2.2 allows a recipient to ignore at least one empty line received before the request-line, but the strict grammar does not.\<close>

lemma \<open>crlf_octets @ ''GET / HTTP/1.1'' @ crlf_octets @ crlf_octets \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

text \<open>RFC 9112 \<section>6: the message-body is any sequence of octets after the empty line; a request-line alone, without the empty line ending the header section, is not a message.\<close>

lemma \<open>''POST / HTTP/1.1'' @ crlf_octets @ ''Content-Length: 5'' @ crlf_octets @ crlf_octets @ ''hello'' \<in> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''GET / HTTP/1.1'' @ crlf_octets \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>''GET / HTTP/1.1'' @ crlf_octets @ ''Host: a'' @ crlf_octets \<notin> lang HTTP_message_request\<close>
  by (subst lang_iff_rm, eval)

text \<open>
  RFC 9112 \<section>7.1 chunked-body: a chunk with a chunk-extension and data, the last chunk, a trailer field and the final empty line.
\<close>

lemma \<open>''5;a=b'' @ crlf_octets @ ''hello'' @ crlf_octets @ ''0'' @ crlf_octets @ ''T: v'' @ crlf_octets @ crlf_octets \<in> lang chunked_body\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>chunked_body_decodes (''5;a=b'' @ crlf_octets @ ''hello'' @ crlf_octets @ ''0'' @ crlf_octets @ ''T: v'' @ crlf_octets @ crlf_octets)
    ''hello'' (''T: v'' @ crlf_octets)\<close>
  by (subst chunked_body_decodes_iff_exec, eval)

text \<open>RFC 9112 \<section>7.1: the chunked transfer coding ends with a last chunk, here with neither extension nor trailer: ``0 CRLF CRLF''.\<close>

lemma \<open>''0'' @ crlf_octets @ crlf_octets \<in> lang chunked_body\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>chunked_body_decodes (''0'' @ crlf_octets @ crlf_octets) [] []\<close>
  by (subst chunked_body_decodes_iff_exec, eval)

text \<open>The last chunk is 1*"0", so any number of zeros is allowed.\<close>

lemma \<open>''00'' @ crlf_octets @ crlf_octets \<in> lang chunked_body\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>chunked_body_decodes (''00'' @ crlf_octets @ crlf_octets) [] []\<close>
  by (subst chunked_body_decodes_iff_exec, eval)

text \<open>
  RFC 9112 \<section>7.1: the chunk-size is the number of octets of chunk-data, which the ABNF alone does not enforce: the body below is in the chunked-body language
  (the chunk-data "hi" is 1*OCTET) but has no decoding, since the chunk-size 5 differs from its length 2.
\<close>

lemma \<open>''5'' @ crlf_octets @ ''hi'' @ crlf_octets @ ''0'' @ crlf_octets @ crlf_octets \<in> lang chunked_body\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>\<nexists>content trailer. chunked_body_decodes (''5'' @ crlf_octets @ ''hi'' @ crlf_octets @ ''0'' @ crlf_octets @ crlf_octets) content trailer\<close>
  by (subst chunked_body_decodable_iff_exec, eval)

text \<open>RFC 9112 \<section>7.1 / RFC 5234 \<section>2.3: HEXDIG letters are case-insensitive; ``A'' and ``a'' both denote ten.\<close>

lemma \<open>chunked_body_decodes (''A'' @ crlf_octets @ ''0123456789'' @ crlf_octets @ ''0'' @ crlf_octets @ crlf_octets) ''0123456789'' []\<close>
  by (subst chunked_body_decodes_iff_exec, eval)

lemma \<open>chunked_body_decodes (''a'' @ crlf_octets @ ''0123456789'' @ crlf_octets @ ''0'' @ crlf_octets @ crlf_octets) ''0123456789'' []\<close>
  by (subst chunked_body_decodes_iff_exec, eval)

text \<open>RFC 9112 \<section>7.1: the empty line ending the chunked body is required; a last chunk alone is incomplete, in the grammar and for the decoder.\<close>

lemma \<open>''0'' @ crlf_octets \<notin> lang chunked_body\<close>
  by (subst lang_iff_rm, eval)

lemma \<open>\<nexists>content trailer. chunked_body_decodes (''0'' @ crlf_octets) content trailer\<close>
  by (subst chunked_body_decodable_iff_exec, eval)  

text \<open>
  RFC 9112 \<section>7.1: ``recipients MUST anticipate potentially large hexadecimal numerals''. The value of a 20-digit chunk-size exceeds every machine word
  (here 2^80 - 1) and is computed exactly. The chunk-size is checked through @{text hex_value} rather than through the ABNF matcher, to keep the example cheap.

  Note: a decoder example with this 20-digit chunk-size was dropped: running the executable matcher on it (@{text chunked_decode_exec}) did not finish within 10 s. The decoder
  example below uses the 4-digit chunk-size FFFF (65535) with one octet of chunk-data, which is rejected because the data is shorter than the chunk-size.
\<close>

lemma \<open>hex_value ''FFFFFFFFFFFFFFFFFFFF'' = 2 ^ 80 - 1\<close>
  by (simp add: hex_value_def hexdig_val_def octet_code_def)

lemma \<open>\<nexists>content trailer. chunked_body_decodes (''FFFF'' @ crlf_octets @ ''x'' @ crlf_octets @ ''0'' @ crlf_octets @ crlf_octets) content trailer\<close>
  by (subst chunked_body_decodable_iff_exec, eval)

end
