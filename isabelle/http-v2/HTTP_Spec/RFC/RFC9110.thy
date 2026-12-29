theory RFC9110
  imports RFC3986
begin

section \<open>RFC 9110: HTTP Semantics (rules reachable from an HTTP/1.1 request)\<close>

text \<open>
  The ABNF rules of RFC 9110 that matter for an HTTP/1.1 request header section and for message framing are transcribed:
  \<section>4.1 URI references, \<section>5.1 field names, \<section>5.5 field values, \<section>5.6 common rules (lists, tokens, whitespace,
  quoted strings, parameters), \<section>6.6.2 Trailer, \<section>7.2 Host, \<section>7.6.1 Connection, \<section>8.6 Content-Length,
  \<section>9.1 method, \<section>10.1.4 TE with transfer-coding, \<section>12.4.2 weight and qvalue, and RFC 9112 \<section>6.1 Transfer-Encoding
  (which is defined in RFC 9112 but is built from the RFC 9110 rule @{text transfer_coding}).

  Names are the RFC names with @{verbatim \<open>-\<close>} replaced by @{verbatim \<open>_\<close>}. @{text method} and @{text token} do not clash
  with a HOL constant or keyword here; no renaming was necessary. Rules are defined before use, so the order differs from the RFC
  where a rule is used by an earlier rule; every such rule has a Note.

  Aliases of \<section>4.1: URI-reference, absolute-URI, relative-part, authority, port, path-abempty, segment and query are
  adopted from RFC 3986 under the same names, so they are not redefined: the constants @{text URI_reference},
  @{text absolute_URI}, @{text relative_part}, @{text authority}, @{text port}, @{text path_abempty}, @{text segment},
  @{text query} of theory @{text RFC3986} are used. Only @{text uri_host} (= @{text host}) has a new name.

  List rules (#rule, \<section>5.6.1) are Isabelle functions @{typ \<open>abnf \<Rightarrow> abnf\<close>} in two families: for a sender
  (@{text hash1_list_sender}, @{text hash_list_sender}, @{text list_sender}) and for a recipient (@{text hash_list_recipient},
  @{text hash1_list_recipient}, @{text list_recipient}). Every field whose value is a list is given as @{text \<open>X_sender\<close>} and
  @{text \<open>X_recipient\<close>}. The cardinality that the recipient syntax cannot express is the predicate @{text list_min_one_nonempty}.
\<close>

text \<open>
  Rules of RFC 9110 Appendix A "Collected ABNF" that are NOT transcribed (the Appendix A list was parsed mechanically; every rule of the Appendix is either transcribed or listed here, with the reason):


  \<^item> value grammar of a request header field that takes no part in message framing, request-target or Host validation (content negotiation, conditionals, credentials, ranges, product/protocol identification, representation metadata); can be added with the same method if a requirement needs it:
    @{verbatim \<open>Accept\<close>}, @{verbatim \<open>Accept-Charset\<close>}, @{verbatim \<open>Accept-Encoding\<close>}, @{verbatim \<open>Accept-Language\<close>}, @{verbatim \<open>Authorization\<close>}, @{verbatim \<open>Content-Encoding\<close>}, @{verbatim \<open>Content-Language\<close>}, @{verbatim \<open>Content-Location\<close>}, @{verbatim \<open>Content-Type\<close>}, @{verbatim \<open>Expect\<close>}, @{verbatim \<open>From\<close>}, @{verbatim \<open>If-Match\<close>}, @{verbatim \<open>If-Modified-Since\<close>}, @{verbatim \<open>If-None-Match\<close>}, @{verbatim \<open>If-Range\<close>}, @{verbatim \<open>If-Unmodified-Since\<close>}, @{verbatim \<open>Max-Forwards\<close>}, @{verbatim \<open>Proxy-Authorization\<close>}, @{verbatim \<open>Range\<close>}, @{verbatim \<open>Referer\<close>}, @{verbatim \<open>Upgrade\<close>}, @{verbatim \<open>User-Agent\<close>}, @{verbatim \<open>Via\<close>}, @{verbatim \<open>auth-param\<close>}, @{verbatim \<open>auth-scheme\<close>}, @{verbatim \<open>codings\<close>}, @{verbatim \<open>content-coding\<close>}, @{verbatim \<open>credentials\<close>}, @{verbatim \<open>entity-tag\<close>}, @{verbatim \<open>etagc\<close>}, @{verbatim \<open>expectation\<close>}, @{verbatim \<open>first-pos\<close>}, @{verbatim \<open>int-range\<close>}, @{verbatim \<open>language-range\<close>}, @{verbatim \<open>language-tag\<close>}, @{verbatim \<open>last-pos\<close>}, @{verbatim \<open>mailbox\<close>}, @{verbatim \<open>media-range\<close>}, @{verbatim \<open>media-type\<close>}, @{verbatim \<open>opaque-tag\<close>}, @{verbatim \<open>other-range\<close>}, @{verbatim \<open>product\<close>}, @{verbatim \<open>product-version\<close>}, @{verbatim \<open>protocol\<close>}, @{verbatim \<open>protocol-name\<close>}, @{verbatim \<open>protocol-version\<close>}, @{verbatim \<open>pseudonym\<close>}, @{verbatim \<open>range-set\<close>}, @{verbatim \<open>range-spec\<close>}, @{verbatim \<open>range-unit\<close>}, @{verbatim \<open>ranges-specifier\<close>}, @{verbatim \<open>received-by\<close>}, @{verbatim \<open>received-protocol\<close>}, @{verbatim \<open>subtype\<close>}, @{verbatim \<open>suffix-length\<close>}, @{verbatim \<open>suffix-range\<close>}, @{verbatim \<open>token68\<close>}, @{verbatim \<open>type\<close>}, @{verbatim \<open>weak\<close>}

  \<^item> response-only field (or only meaningful in responses):
    @{verbatim \<open>Accept-Ranges\<close>}, @{verbatim \<open>Allow\<close>}, @{verbatim \<open>Authentication-Info\<close>}, @{verbatim \<open>Content-Range\<close>}, @{verbatim \<open>ETag\<close>}, @{verbatim \<open>Last-Modified\<close>}, @{verbatim \<open>Location\<close>}, @{verbatim \<open>Proxy-Authenticate\<close>}, @{verbatim \<open>Proxy-Authentication-Info\<close>}, @{verbatim \<open>Retry-After\<close>}, @{verbatim \<open>Server\<close>}, @{verbatim \<open>Vary\<close>}, @{verbatim \<open>WWW-Authenticate\<close>}, @{verbatim \<open>acceptable-ranges\<close>}, @{verbatim \<open>challenge\<close>}, @{verbatim \<open>complete-length\<close>}, @{verbatim \<open>incl-range\<close>}, @{verbatim \<open>range-resp\<close>}, @{verbatim \<open>unsatisfied-range\<close>}

  \<^item> date/time format, used only by date-valued fields (Date, If-*-Since, If-Range, Retry-After, Last-Modified) which are not needed for framing or request-target validation:
    @{verbatim \<open>Date\<close>}, @{verbatim \<open>GMT\<close>}, @{verbatim \<open>HTTP-date\<close>}, @{verbatim \<open>IMF-fixdate\<close>}, @{verbatim \<open>asctime-date\<close>}, @{verbatim \<open>date1\<close>}, @{verbatim \<open>date2\<close>}, @{verbatim \<open>date3\<close>}, @{verbatim \<open>day\<close>}, @{verbatim \<open>day-name\<close>}, @{verbatim \<open>day-name-l\<close>}, @{verbatim \<open>delay-seconds\<close>}, @{verbatim \<open>hour\<close>}, @{verbatim \<open>minute\<close>}, @{verbatim \<open>month\<close>}, @{verbatim \<open>obs-date\<close>}, @{verbatim \<open>rfc850-date\<close>}, @{verbatim \<open>second\<close>}, @{verbatim \<open>time-of-day\<close>}, @{verbatim \<open>year\<close>}

  \<^item> adopted from RFC 3986 with the same name; used directly as the constant of theory RFC3986 (see \<section>4.1 below):
    @{verbatim \<open>URI-reference\<close>}, @{verbatim \<open>absolute-URI\<close>}, @{verbatim \<open>authority\<close>}, @{verbatim \<open>path-abempty\<close>}, @{verbatim \<open>port\<close>}, @{verbatim \<open>query\<close>}, @{verbatim \<open>relative-part\<close>}, @{verbatim \<open>segment\<close>}

  \<^item> recursive (a comment may contain comments) and used only by User-Agent, Server and Via, which do not take part in framing or request validity; the recursion would need a fixpoint, contrary to README decision 1:
    @{verbatim \<open>comment\<close>}, @{verbatim \<open>ctext\<close>}

  \<^item> URI scheme specific syntax (http and https); the request grammar of RFC 9112 uses the generic URI rules (absolute-form = absolute-URI, authority-form = authority) and never refers to these:
    @{verbatim \<open>http-URI\<close>}, @{verbatim \<open>https-URI\<close>}
\<close>

text \<open>
  Coverage of RFC 9110 Appendix A (142 rules). Transcribed in this theory (32): @{verbatim \<open>BWS\<close>}, @{verbatim \<open>Connection\<close>}, @{verbatim \<open>Content-Length\<close>}, @{verbatim \<open>Host\<close>}, @{verbatim \<open>OWS\<close>}, @{verbatim \<open>RWS\<close>}, @{verbatim \<open>TE\<close>}, @{verbatim \<open>Trailer\<close>}, @{verbatim \<open>absolute-path\<close>}, @{verbatim \<open>connection-option\<close>}, @{verbatim \<open>field-content\<close>}, @{verbatim \<open>field-name\<close>}, @{verbatim \<open>field-value\<close>}, @{verbatim \<open>field-vchar\<close>}, @{verbatim \<open>method\<close>}, @{verbatim \<open>obs-text\<close>}, @{verbatim \<open>parameter\<close>}, @{verbatim \<open>parameter-name\<close>}, @{verbatim \<open>parameter-value\<close>}, @{verbatim \<open>parameters\<close>}, @{verbatim \<open>partial-URI\<close>}, @{verbatim \<open>qdtext\<close>}, @{verbatim \<open>quoted-pair\<close>}, @{verbatim \<open>quoted-string\<close>}, @{verbatim \<open>qvalue\<close>}, @{verbatim \<open>t-codings\<close>}, @{verbatim \<open>tchar\<close>}, @{verbatim \<open>token\<close>}, @{verbatim \<open>transfer-coding\<close>}, @{verbatim \<open>transfer-parameter\<close>}, @{verbatim \<open>uri-host\<close>}, @{verbatim \<open>weight\<close>}.

  Provided by theory RFC3986 under the RFC 3986 name (8): @{verbatim \<open>URI-reference\<close>}, @{verbatim \<open>absolute-URI\<close>}, @{verbatim \<open>relative-part\<close>}, @{verbatim \<open>authority\<close>}, @{verbatim \<open>path-abempty\<close>}, @{verbatim \<open>port\<close>}, @{verbatim \<open>query\<close>}, @{verbatim \<open>segment\<close>}.

  Not transcribed: 102 rules, listed above. Note that in Appendix A the list rules are already expanded for senders (\<section>5.6.1.1); the recipient expansion is given by @{text hash_list_recipient}. Transfer-Encoding is not in the RFC 9110 appendix (it is in RFC 9112 Appendix A) and is transcribed from there.
\<close>
text \<open>
  RFC 9110 \<section>4.1 URI References

  @{verbatim \<open>authority     = <authority, see [URI], Section 3.2>\<close>}
  @{verbatim \<open>uri-host      = <host, see [URI], Section 3.2.2>\<close>}

  Context: ``The definitions of "URI-reference", "absolute-URI", "relative-part", "authority", "port", "host", "path-abempty", "segment", and "query" are adopted from the URI generic syntax.''

  Note: @{text uri_host} is the RFC 9110 name for the RFC 3986 rule @{text host}; it is defined as an alias.
\<close>

definition uri_host :: abnf where
  \<open>uri_host =
    host\<close>

text \<open>
  RFC 9110 \<section>4.1 URI References

  @{verbatim \<open>absolute-path = 1*( "/" segment )\<close>}

  Context: ``An "absolute-path" rule is defined for protocol elements that can contain a non-empty path component. (This rule differs slightly from the path-abempty rule of RFC 3986, which allows for an empty path, and path-absolute rule, which does not allow paths that begin with "//".)''

  Note: the other rules of \<section>4.1 (@{verbatim \<open>URI-reference\<close>}, @{verbatim \<open>absolute-URI\<close>}, @{verbatim \<open>relative-part\<close>}, @{verbatim \<open>authority\<close>}, @{verbatim \<open>port\<close>}, @{verbatim \<open>path-abempty\<close>}, @{verbatim \<open>segment\<close>}, @{verbatim \<open>query\<close>}) are definitions by reference to RFC 3986; they are not redefined but used directly as the constants @{text URI_reference}, @{text absolute_URI}, @{text relative_part}, @{text authority}, @{text port}, @{text path_abempty}, @{text segment} and @{text query} of theory @{text RFC3986} (a second constant of the same name would make every use ambiguous).
\<close>

definition absolute_path :: abnf where
  \<open>absolute_path =
    Plus1 (ci ''/'' \<odot> segment)\<close>

text \<open>
  RFC 9110 \<section>4.1 URI References

  @{verbatim \<open>partial-URI   = relative-part [ "?" query ]\<close>}

  Context: ``A "partial-URI" rule is defined for protocol elements that can contain a relative URI but not a fragment component.''
\<close>

definition partial_URI :: abnf where
  \<open>partial_URI =
    relative_part \<odot> Opt (ci ''?'' \<odot> query)\<close>

text \<open>
  RFC 9110 \<section>5.6.2 Tokens

  @{verbatim \<open>tchar          = "!" / "#" / "$" / "%" / "&" / "'" / "*"\<close>}
  @{verbatim \<open>               / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"\<close>}
  @{verbatim \<open>               / DIGIT / ALPHA\<close>}
  @{verbatim \<open>               ; any VCHAR, except delimiters\<close>}

  Context: ``Delimiters are chosen from the set of US-ASCII visual characters not allowed in a token (DQUOTE and "(),/:;<=>?@[\]{}").''

  Note: the apostrophe is written @{text \<open>[CHR 0x27]\<close>} (it cannot appear in an Isabelle string literal).

  Note: defined before @{text field_name} (\<section>5.1), which uses @{text token}; RFC 9110 defines it later, in \<section>5.6.2.
\<close>

definition tchar :: abnf where
  \<open>tchar =
    ci ''!'' \<oplus> ci ''#'' \<oplus> ci ''$'' \<oplus> ci ''%'' \<oplus> ci ''&'' \<oplus> ci [CHR 0x27] \<oplus> ci ''*'' \<oplus>
    ci ''+'' \<oplus> ci ''-'' \<oplus> ci ''.'' \<oplus> ci ''^'' \<oplus> ci ''_'' \<oplus> ci ''`'' \<oplus> ci ''|'' \<oplus> ci ''~'' \<oplus>
    DIGIT \<oplus> ALPHA\<close>

text \<open>
  RFC 9110 \<section>5.6.2 Tokens

  @{verbatim \<open>token          = 1*tchar\<close>}

  Context: ``Tokens are short textual identifiers that do not include whitespace or delimiters.''
\<close>

definition token :: abnf where
  \<open>token =
    Plus1 tchar\<close>

text \<open>
  RFC 9110 \<section>5.1 Field Names

  @{verbatim \<open>field-name     = token\<close>}

  Context: ``A field name labels the corresponding field value as having the semantics defined by that name.''

  Note: @{text token} is case-sensitive as a language (it matches each letter case); the case-insensitive comparison of field names is a semantic requirement, not part of the grammar.
\<close>

definition field_name :: abnf where
  \<open>field_name =
    token\<close>

text \<open>
  RFC 9110 \<section>5.5 Field Values

  @{verbatim \<open>obs-text       = %x80-FF\<close>}

  Note: defined first: RFC 9110 lists @{verbatim \<open>obs-text\<close>} last in \<section>5.5, after @{verbatim \<open>field-vchar\<close>} which uses it.
\<close>

definition obs_text :: abnf where
  \<open>obs_text =
    Range 0x80 0xFF\<close>

text \<open>
  RFC 9110 \<section>5.5 Field Values

  @{verbatim \<open>field-vchar    = VCHAR / obs-text\<close>}

  Note: defined before @{text field_content}, which uses it (RFC 9110 order: @{verbatim \<open>field-value\<close>}, @{verbatim \<open>field-content\<close>}, @{verbatim \<open>field-vchar\<close>}, @{verbatim \<open>obs-text\<close>}).
\<close>

definition field_vchar :: abnf where
  \<open>field_vchar =
    VCHAR \<oplus> obs_text\<close>

text \<open>
  RFC 9110 \<section>5.5 Field Values

  @{verbatim \<open>field-content  = field-vchar\<close>}
  @{verbatim \<open>                 [ 1*( SP / HTAB / field-vchar ) field-vchar ]\<close>}

  Context: ``A field value does not include leading or trailing whitespace. When a specific version of HTTP allows such whitespace to appear in a message, a field parsing implementation MUST exclude such whitespace prior to evaluating the field value.''
  Context: ``A recipient SHOULD treat other allowed octets in field content (i.e., obs-text) as opaque data.''

  Note: a @{text field_content} starts and ends with a @{text field_vchar}, so leading and trailing SP/HTAB are excluded; interior SP and HTAB are allowed. Literally as written, the optional part needs at least one character between the first and last @{text field_vchar}, so a two-character value such as @{verbatim \<open>ab\<close>} is NOT a @{text field_content} (a known quirk of the RFC 9110 grammar, which is transcribed faithfully here; see the example below).
\<close>

definition field_content :: abnf where
  \<open>field_content =
    field_vchar \<odot>
    Opt (Plus1 (SP \<oplus> HTAB \<oplus> field_vchar) \<odot> field_vchar)\<close>

text \<open>
  RFC 9110 \<section>5.5 Field Values

  @{verbatim \<open>field-value    = *field-content\<close>}

  Context: ``Field values containing CR, LF, or NUL characters are invalid and dangerous, due to the varying ways that implementations might parse and interpret those characters; a recipient of CR, LF, or NUL within a field value MUST either reject the message or replace each of those characters with SP before further processing or forwarding of that message.''

  Note: CR, LF, NUL and all other control characters are not @{text field_vchar} (HTAB is only allowed as interior whitespace), so they are excluded by the grammar; the "reject or replace by SP" choice is a prose requirement (see the requirements theories). The empty string is a @{text field_value} (@{verbatim \<open>*field-content\<close>}).
\<close>

definition field_value :: abnf where
  \<open>field_value =
    Star field_content\<close>

text \<open>
  RFC 9110 \<section>5.6.3 Whitespace

  @{verbatim \<open>OWS            = *( SP / HTAB )\<close>}
  @{verbatim \<open>               ; optional whitespace\<close>}

  Context: ``The OWS rule is used where zero or more linear whitespace octets might appear.''

  Note: defined before the list rules of \<section>5.6.1, which use @{text OWS} (RFC 9110 places \<section>5.6.3 after them).
\<close>

definition OWS :: abnf where
  \<open>OWS =
    Star (SP \<oplus> HTAB)\<close>

text \<open>
  RFC 9110 \<section>5.6.3 Whitespace

  @{verbatim \<open>RWS            = 1*( SP / HTAB )\<close>}
  @{verbatim \<open>               ; required whitespace\<close>}

  Context: ``The RWS rule is used when at least one linear whitespace octet is required to separate field tokens.''
\<close>

definition RWS :: abnf where
  \<open>RWS =
    Plus1 (SP \<oplus> HTAB)\<close>

text \<open>
  RFC 9110 \<section>5.6.3 Whitespace

  @{verbatim \<open>BWS            = OWS\<close>}
  @{verbatim \<open>               ; "bad" whitespace\<close>}

  Context: ``The BWS rule is used where the grammar allows optional whitespace only for historical reasons.''
\<close>

definition BWS :: abnf where
  \<open>BWS =
    OWS\<close>

section \<open>List rules (RFC 9110 \<section>5.6.1)\<close>

text \<open>
  RFC 9110 \<section>5.6.1 Lists (#rule ABNF Extension)

  Context: ``A #rule extension to the ABNF rules of [RFC5234] is used to improve readability in the definitions of some list-based field values. A construct "#" is defined, similar to "*", for defining comma-delimited lists of elements. The full form is "<n>#<m>element" indicating at least <n> and at most <m> elements, each separated by a single comma (",") and optional whitespace (OWS, defined in Section 5.6.3).''

  Note: the #rule is not part of RFC 5234, so it is expressed as functions of type @{typ \<open>abnf \<Rightarrow> abnf\<close>} that build the expansion around an element rule (README decision 6). There are two families: @{text \<open>*_list_sender\<close>} (\<section>5.6.1.1) and @{text \<open>*_list_recipient\<close>} (\<section>5.6.1.2).
\<close>

text \<open>
  RFC 9110 \<section>5.6.1.1 Sender Requirements

  @{verbatim \<open>1#element => element *( OWS "," OWS element )\<close>}
  @{verbatim \<open>#element => [ 1#element ]\<close>}
  @{verbatim \<open><n>#<m>element => element <n-1>*<m-1>( OWS "," OWS element )\<close>}

  Context: ``In any production that uses the list construct, a sender MUST NOT generate empty list elements. In other words, a sender has to generate lists that satisfy the following syntax:''
  Context: ``Appendix A shows the collected ABNF for senders after the list constructs have been expanded.''

  Note: @{text hash1_list_sender} is @{verbatim \<open>1#element\<close>}, @{text hash_list_sender} is @{verbatim \<open>#element\<close>} and @{text \<open>list_sender n m\<close>} is @{verbatim \<open><n>#<m>element\<close>} for @{text \<open>n \<ge> 1\<close>} and @{text \<open>m > 1\<close>}. With natural-number subtraction, @{text \<open>list_sender n m\<close>} is only meaningful under that precondition. The open-ended form @{verbatim \<open><n>#element\<close>} is not given an expansion by the RFC and is not defined.

  Note: the separator is @{verbatim \<open>OWS "," OWS\<close>}, with @{text OWS} defined in \<section>5.6.3 above.
\<close>

definition hash1_list_sender :: \<open>abnf \<Rightarrow> abnf\<close> where
  \<open>hash1_list_sender element =
    element \<odot>
    Star (OWS \<odot> ci '','' \<odot> OWS \<odot> element)\<close>

definition hash_list_sender :: \<open>abnf \<Rightarrow> abnf\<close> where
  \<open>hash_list_sender element =
    Opt (hash1_list_sender element)\<close>

definition list_sender :: \<open>nat \<Rightarrow> nat \<Rightarrow> abnf \<Rightarrow> abnf\<close> where
  \<open>list_sender n m element =
    element \<odot>
    Rep_m_n (n - 1) (m - 1) (OWS \<odot> ci '','' \<odot> OWS \<odot> element)\<close>

text \<open>
  RFC 9110 \<section>5.6.1.2 Recipient Requirements

  @{verbatim \<open>#element => [ element ] *( OWS "," OWS [ element ] )\<close>}

  Context: ``Empty elements do not contribute to the count of elements present. A recipient MUST parse and ignore a reasonable number of empty list elements: enough to handle common mistakes by senders that merge values, but not so much that they could be used as a denial-of-service mechanism. In other words, a recipient MUST accept lists that satisfy the following syntax:''
  Context: ``Note that because of the potential presence of empty list elements, the RFC 5234 ABNF cannot enforce the cardinality of list elements, and consequently all cases are mapped as if there was no cardinality specified.''

  Note: @{text hash_list_recipient} is @{verbatim \<open>#element\<close>} for a recipient: empty elements are accepted.

  Note: the RFC says that "all cases are mapped as if there was no cardinality specified". Hence @{text hash1_list_recipient} (@{verbatim \<open>1#element\<close>}) and @{text \<open>list_recipient n m\<close>} (@{verbatim \<open><n>#<m>element\<close>}) denote the same grammar as @{text hash_list_recipient}: the recipient syntax by itself cannot enforce a minimum count (for instance the empty string and @{verbatim \<open>,\<close>} are accepted by @{text \<open>hash1_list_recipient token\<close>}). The cardinality requirement is recorded separately by the predicate @{text list_min_one_nonempty} below.
\<close>

definition hash_list_recipient :: \<open>abnf \<Rightarrow> abnf\<close> where
  \<open>hash_list_recipient element =
    Opt element \<odot>
    Star (OWS \<odot> ci '','' \<odot> OWS \<odot> Opt element)\<close>

definition hash1_list_recipient :: \<open>abnf \<Rightarrow> abnf\<close> where
  \<open>hash1_list_recipient element = hash_list_recipient element\<close>

definition list_recipient :: \<open>nat \<Rightarrow> nat \<Rightarrow> abnf \<Rightarrow> abnf\<close> where
  \<open>list_recipient n m element = hash_list_recipient element\<close>

text \<open>
  RFC 9110 \<section>5.6.1.2 (the cardinality of the example)

  @{verbatim \<open>  example-list      = 1#example-list-elmt\<close>}
  @{verbatim \<open>  example-list-elmt = token ; see Section 5.6.2\<close>}

  Context: ``Then the following are valid values for example-list (not including the double quotes, which are present for delimitation only): "foo,bar" "foo ,bar," "foo , ,bar,charlie" In contrast, the following values would be invalid, since at least one non-empty element is required by the example-list production: "" "," ",   ,"''

  Note: the invalid values @{verbatim \<open>""\<close>}, @{verbatim \<open>","\<close>} and @{verbatim \<open>",   ,"\<close>} are, however, accepted by
  the recipient grammar @{text \<open>hash_list_recipient token\<close>} (all elements are empty). The RFC itself states that the ABNF
  cannot express this ("the RFC 5234 ABNF cannot enforce the cardinality of list elements"). The requirement "at least one
  non-empty element" is therefore a predicate over the string, not a property of the grammar:

  @{text \<open>list_min_one_nonempty element s\<close>} holds iff @{text s} can be split as @{text \<open>pre @ x @ post\<close>} where
  \<^item> @{text x} is a non-empty string of @{text element}, and
  \<^item> @{text pre} is empty, or is a (possibly empty-element) list followed by the separator @{verbatim \<open>OWS "," OWS\<close>}, and
  \<^item> @{text post} is empty, or is the separator followed by a (possibly empty-element) list.
  That is, @{text s} is accepted by @{text \<open>hash_list_recipient element\<close>} in a way in which at least one
  element is non-empty. The sender syntax @{text hash1_list_sender} already enforces this (it contains no empty elements);
  for the recipient it must be added: @{text \<open>1#element\<close>} for a recipient is
  @{text \<open>s \<in> lang (hash_list_recipient element) \<and> list_min_one_nonempty element s\<close>}  (the grammar and the minimum-count predicate are both required).
\<close>

definition list_before_element :: \<open>abnf \<Rightarrow> abnf\<close> where
  \<open>list_before_element element =
    Eps \<oplus>
    hash_list_recipient element \<odot> OWS \<odot> ci '','' \<odot> OWS\<close>

definition list_after_element :: \<open>abnf \<Rightarrow> abnf\<close> where
  \<open>list_after_element element =
    Eps \<oplus>
    OWS \<odot> ci '','' \<odot> OWS \<odot> hash_list_recipient element\<close>

definition list_min_one_nonempty :: \<open>abnf \<Rightarrow> octet list \<Rightarrow> bool\<close> where
  \<open>list_min_one_nonempty element s \<longleftrightarrow>
    (\<exists>i j. i < j \<and> j \<le> length s \<and>
      take i s \<in> lang (list_before_element element) \<and>
      take (j - i) (drop i s) \<in> lang element \<and>
      drop j s \<in> lang (list_after_element element))\<close>

text \<open>
  An executable form of @{text list_min_one_nonempty}, used by the examples (all splits are tried).
\<close>

lemma list_min_one_nonempty_code:
  \<open>list_min_one_nonempty element s \<longleftrightarrow>
    (\<exists>i \<in> set [0..<length s]. \<exists>j \<in> set [Suc i..<Suc (length s)].
      [] \<in> set (rm (list_before_element element) (take i s)) \<and>
      [] \<in> set (rm element (take (j - i) (drop i s))) \<and>
      [] \<in> set (rm (list_after_element element) (drop j s)))\<close>
  unfolding list_min_one_nonempty_def lang_iff_rm
  by (fastforce simp: Suc_le_eq)

text \<open>
  RFC 9110 \<section>5.6.4 Quoted Strings

  @{verbatim \<open>qdtext         = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text\<close>}

  Note: defined before @{text quoted_string}, which uses it (RFC 9110 lists @{verbatim \<open>quoted-string\<close>} first).
\<close>

definition qdtext :: abnf where
  \<open>qdtext =
    HTAB \<oplus>
    SP \<oplus>
    Octet (CHR 0x21) \<oplus>
    Range 0x23 0x5B \<oplus>
    Range 0x5D 0x7E \<oplus>
    obs_text\<close>

text \<open>
  RFC 9110 \<section>5.6.4 Quoted Strings

  @{verbatim \<open>quoted-pair    = "\" ( HTAB / SP / VCHAR / obs-text )\<close>}

  Context: ``The backslash octet ("\") can be used as a single-octet quoting mechanism within quoted-string and comment constructs.''

  Note: the backslash @{verbatim \<open>"\"\<close>} is written @{text \<open>[CHR 0x5C]\<close>}. Defined before @{text quoted_string}, which uses it.
\<close>

definition quoted_pair :: abnf where
  \<open>quoted_pair =
    ci [CHR 0x5C] \<odot>
    (HTAB \<oplus> SP \<oplus> VCHAR \<oplus> obs_text)\<close>

text \<open>
  RFC 9110 \<section>5.6.4 Quoted Strings

  @{verbatim \<open>quoted-string  = DQUOTE *( qdtext / quoted-pair ) DQUOTE\<close>}

  Context: ``A string of text is parsed as a single value if it is quoted using double-quote marks.''
\<close>

definition quoted_string :: abnf where
  \<open>quoted_string =
    DQUOTE \<odot> Star (qdtext \<oplus> quoted_pair) \<odot> DQUOTE\<close>

text \<open>
  RFC 9110 \<section>5.6.6 Parameters

  @{verbatim \<open>parameter-name  = token\<close>}

  Note: @{text parameter_name}, @{text parameter_value} and @{text parameter} are defined before @{text parameters} (RFC 9110 order: @{verbatim \<open>parameters\<close>}, @{verbatim \<open>parameter\<close>}, @{verbatim \<open>parameter-name\<close>}, @{verbatim \<open>parameter-value\<close>}).
\<close>

definition parameter_name :: abnf where
  \<open>parameter_name =
    token\<close>

text \<open>
  RFC 9110 \<section>5.6.6 Parameters

  @{verbatim \<open>parameter-value = ( token / quoted-string )\<close>}

  Context: ``A parameter value that matches the token production can be transmitted either as a token or within a quoted-string. The quoted and unquoted values are equivalent.''
\<close>

definition parameter_value :: abnf where
  \<open>parameter_value =
    (token \<oplus> quoted_string)\<close>

text \<open>
  RFC 9110 \<section>5.6.6 Parameters

  @{verbatim \<open>parameter       = parameter-name "=" parameter-value\<close>}

  Note: no whitespace is allowed around the @{verbatim \<open>"="\<close>} (RFC 9110 \<section>5.6.6: "Parameters do not allow whitespace (not even "bad" whitespace) around the "=" character.").
\<close>

definition parameter :: abnf where
  \<open>parameter =
    parameter_name \<odot> ci ''='' \<odot> parameter_value\<close>

text \<open>
  RFC 9110 \<section>5.6.6 Parameters

  @{verbatim \<open>parameters      = *( OWS ";" OWS [ parameter ] )\<close>}

  Context: ``Parameters are instances of name/value pairs; they are often used in field values as a common syntax for appending auxiliary information to an item. Each parameter is usually delimited by an immediately preceding semicolon.''
\<close>

definition parameters :: abnf where
  \<open>parameters =
    Star (OWS \<odot> ci '';'' \<odot> OWS \<odot> Opt parameter)\<close>

text \<open>
  RFC 9110 \<section>6.6.2 Trailer; sender syntax (Appendix A)

  @{verbatim \<open>Trailer = #field-name\<close>}
  @{verbatim \<open>Trailer = [ field-name *( OWS "," OWS field-name ) ]\<close>}

  Context: ``The "Trailer" header field provides a list of field names that the sender anticipates sending as trailer fields within that message.''

  Note: the first line is the rule of \<section>6.6.2, the second the Appendix A expansion for senders. @{text Trailer_sender} and @{text Trailer_recipient} use @{text field_name} (\<section>5.1).
\<close>

definition Trailer_sender :: abnf where
  \<open>Trailer_sender =
    Opt (field_name \<odot> Star (OWS \<odot> ci '','' \<odot> OWS \<odot> field_name))\<close>

definition Trailer_recipient :: abnf where
  \<open>Trailer_recipient =
    hash_list_recipient field_name\<close>

text \<open>
  RFC 9110 \<section>7.2 Host and :authority

  @{verbatim \<open>Host = uri-host [ ":" port ] ; Section 4\<close>}

  Context: ``The "Host" header field in a request provides the host and port information from the target URI, enabling the origin server to distinguish among resources while servicing requests for multiple host names.''

  Note: @{text port} is the RFC 3986 rule @{text port}. Because @{text uri_host} may be an empty @{text reg_name}, the empty field value is a @{text Host} (RFC 9112 \<section>3.2 requires exactly this for a missing authority); @{verbatim \<open>:80\<close>} (empty host with a port) is also accepted by the grammar.
\<close>

definition Host :: abnf where
  \<open>Host =
    uri_host \<odot> Opt (ci '':'' \<odot> port)\<close>

text \<open>
  RFC 9110 \<section>7.6.1 Connection

  @{verbatim \<open>connection-option = token\<close>}

  Context: ``Connection options are case-insensitive.''

  Note: defined before @{text Connection_sender} and @{text Connection_recipient}, which use it.
\<close>

definition connection_option :: abnf where
  \<open>connection_option =
    token\<close>

text \<open>
  RFC 9110 \<section>7.6.1 Connection; sender syntax (Appendix A)

  @{verbatim \<open>Connection        = #connection-option\<close>}
  @{verbatim \<open>Connection = [ connection-option *( OWS "," OWS connection-option )\<close>}
  @{verbatim \<open> ]\<close>}

  Context: ``The "Connection" header field allows the sender to list desired control options for the current connection.''

  Note: the first line is the rule of \<section>7.6.1 (@{verbatim \<open>#connection-option\<close>} is the list construct of \<section>5.6.1); the lines after it are the Appendix A expansion for senders (\<section>5.6.1.1), which is what @{text Connection_sender} follows. @{text Connection_recipient} is the recipient expansion (\<section>5.6.1.2).
\<close>

definition Connection_sender :: abnf where
  \<open>Connection_sender =
    Opt (connection_option \<odot> Star (OWS \<odot> ci '','' \<odot> OWS \<odot> connection_option)
    )\<close>

definition Connection_recipient :: abnf where
  \<open>Connection_recipient =
    hash_list_recipient connection_option\<close>

lemma Connection_sender_eq: \<open>Connection_sender = hash_list_sender connection_option\<close>
  by (simp add: Connection_sender_def hash_list_sender_def hash1_list_sender_def)

text \<open>
  RFC 9110 \<section>8.6 Content-Length

  @{verbatim \<open>Content-Length = 1*DIGIT\<close>}

  Context: ``The "Content-Length" header field indicates the associated representation's data length as a decimal non-negative integer number of octets.''

  Note: an unbounded number of digits is accepted by the grammar (there is no maximum); leading zeros are allowed. Sign, whitespace and a decimal point are not.
\<close>

definition Content_Length :: abnf where
  \<open>Content_Length =
    Plus1 DIGIT\<close>

text \<open>
  RFC 9110 \<section>9.1 Overview

  @{verbatim \<open>method = token\<close>}

  Context: ``The method token is case-sensitive because it might be used as a gateway to object-based systems with case-sensitive method names.''
\<close>

definition method :: abnf where
  \<open>method =
    token\<close>

text \<open>
  RFC 9110 \<section>12.4.2 Quality Values

  @{verbatim \<open>qvalue = ( "0" [ "." 0*3DIGIT ] )\<close>}
  @{verbatim \<open>       / ( "1" [ "." 0*3("0") ] )\<close>}

  Context: ``A sender of qvalue MUST NOT generate more than three digits after the decimal point.''

  Note: @{verbatim \<open>0*3DIGIT\<close>} is @{text \<open>Rep_upto 3 DIGIT\<close>}. Appendix A writes the same rule with the default lower bound (@{verbatim \<open>*3DIGIT\<close>}, @{verbatim \<open>*3"0"\<close>}), which denotes the same language. Defined before @{text weight} (RFC 9110 lists @{verbatim \<open>weight\<close>} first).
\<close>

definition qvalue :: abnf where
  \<open>qvalue =
    (ci ''0'' \<odot> Opt (ci ''.'' \<odot> Rep_upto 3 DIGIT)) \<oplus>
    (ci ''1'' \<odot> Opt (ci ''.'' \<odot> Rep_upto 3 (ci ''0'')))\<close>

text \<open>
  RFC 9110 \<section>12.4.2 Quality Values

  @{verbatim \<open>weight = OWS ";" OWS "q=" qvalue\<close>}

  Context: ``The weight is normalized to a real number in the range 0 through 1, where 0.001 is the least preferred and 1 is the most preferred; a value of 0 means "not acceptable". If no "q" parameter is present, the default weight is 1.''

  Note: @{verbatim \<open>"q="\<close>} is case-insensitive (RFC 5234 \<section>2.3), so @{verbatim \<open>Q=1\<close>} is also a weight. The weight syntax also matches a transfer-parameter named @{verbatim \<open>q\<close>} (see @{text t_codings}).
\<close>

definition weight :: abnf where
  \<open>weight =
    OWS \<odot> ci '';'' \<odot> OWS \<odot> ci ''q='' \<odot> qvalue\<close>

text \<open>
  RFC 9110 \<section>10.1.4 TE

  @{verbatim \<open>transfer-parameter = token BWS "=" BWS ( token / quoted-string )\<close>}

  Note: @{text transfer_parameter}, @{text transfer_coding} and @{text t_codings} are defined in the reverse of the RFC order (RFC 9110: @{verbatim \<open>TE\<close>}, @{verbatim \<open>t-codings\<close>}, @{verbatim \<open>transfer-coding\<close>}, @{verbatim \<open>transfer-parameter\<close>}), because each uses the next. @{text BWS} ("bad" whitespace) is allowed around the @{verbatim \<open>"="\<close>} here, unlike in @{text parameter}.
\<close>

definition transfer_parameter :: abnf where
  \<open>transfer_parameter =
    token \<odot> BWS \<odot> ci ''='' \<odot> BWS \<odot> (token \<oplus> quoted_string)\<close>

text \<open>
  RFC 9110 \<section>10.1.4 TE

  @{verbatim \<open>transfer-coding    = token *( OWS ";" OWS transfer-parameter )\<close>}

  Context: ``The TE field value is a list of members, with each member (aside from "trailers") consisting of a transfer coding name token with an optional weight indicating the client's relative preference for that transfer coding (Section 12.4.2) and optional parameters for that transfer coding.''
\<close>

definition transfer_coding :: abnf where
  \<open>transfer_coding =
    token \<odot> Star (OWS \<odot> ci '';'' \<odot> OWS \<odot> transfer_parameter)\<close>

text \<open>
  RFC 9110 \<section>10.1.4 TE

  @{verbatim \<open>t-codings          = "trailers" / ( transfer-coding [ weight ] )\<close>}

  Note: "trailers" is a quoted string and therefore case-insensitive. As a language, @{text \<open>transfer_coding \<odot> Opt weight\<close>} also matches @{verbatim \<open>trailers\<close>} (it is a token) and a weight such as @{verbatim \<open>;q=0.5\<close>} is also a transfer-parameter named @{verbatim \<open>q\<close>}; the ABNF is ambiguous here and the language is the union.
\<close>

definition t_codings :: abnf where
  \<open>t_codings =
    ci ''trailers'' \<oplus>
    (transfer_coding \<odot> Opt weight)\<close>

text \<open>
  RFC 9110 \<section>10.1.4 TE; sender syntax (Appendix A)

  @{verbatim \<open>TE                 = #t-codings\<close>}
  @{verbatim \<open>TE = [ t-codings *( OWS "," OWS t-codings ) ]\<close>}

  Note: the first line is the rule of \<section>10.1.4, the second the Appendix A expansion for senders.
\<close>

definition TE_sender :: abnf where
  \<open>TE_sender =
    Opt (t_codings \<odot> Star (OWS \<odot> ci '','' \<odot> OWS \<odot> t_codings))\<close>

definition TE_recipient :: abnf where
  \<open>TE_recipient =
    hash_list_recipient t_codings\<close>

text \<open>
  RFC 9112 \<section>6.1 Transfer-Encoding; sender syntax (RFC 9112 Appendix A)

  @{verbatim \<open>Transfer-Encoding = #transfer-coding\<close>}
  @{verbatim \<open>                     ; defined in [HTTP], Section 10.1.4\<close>}
  @{verbatim \<open>Transfer-Encoding = [ transfer-coding *( OWS "," OWS transfer-coding\<close>}
  @{verbatim \<open> ) ]\<close>}

  Context: ``The Transfer-Encoding header field lists the transfer coding names corresponding to the sequence of transfer codings that have been (or will be) applied to the content in order to form the message body.''

  Note: Transfer-Encoding is defined in RFC 9112 (not RFC 9110) as @{verbatim \<open>#transfer-coding\<close>}; it is placed here because it builds on @{text transfer_coding}. The first lines are the rule of RFC 9112 \<section>6.1, the last two are its sender expansion in RFC 9112 Appendix A, which @{text Transfer_Encoding_sender} follows. @{text Transfer_Encoding_recipient} is the recipient expansion (RFC 9110 \<section>5.6.1.2), which tolerates empty elements.
\<close>

definition Transfer_Encoding_sender :: abnf where
  \<open>Transfer_Encoding_sender =
    Opt (transfer_coding \<odot> Star (OWS \<odot> ci '','' \<odot> OWS \<odot> transfer_coding)
    )\<close>

definition Transfer_Encoding_recipient :: abnf where
  \<open>Transfer_Encoding_recipient =
    hash_list_recipient transfer_coding\<close>

lemma Transfer_Encoding_sender_eq: \<open>Transfer_Encoding_sender = hash_list_sender transfer_coding\<close>
  by (simp add: Transfer_Encoding_sender_def hash_list_sender_def hash1_list_sender_def)

section \<open>Examples\<close>

text \<open>tchar: every delimiter (DQUOTE and the characters of "(),/:;<=>?@[\]{}") is excluded; so are SP, HTAB, CTL and octets above 0x7F.\<close>

lemma \<open>''!'' \<in> lang tchar\<close>
  and \<open>''#'' \<in> lang tchar\<close>
  and \<open>''$'' \<in> lang tchar\<close>
  and \<open>''%'' \<in> lang tchar\<close>
  and \<open>''&'' \<in> lang tchar\<close>
  and \<open>[CHR 0x27] \<in> lang tchar\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''*'' \<in> lang tchar\<close>
  and \<open>''+'' \<in> lang tchar\<close>
  and \<open>''-'' \<in> lang tchar\<close>
  and \<open>''.'' \<in> lang tchar\<close>
  and \<open>''^'' \<in> lang tchar\<close>
  and \<open>''_'' \<in> lang tchar\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''`'' \<in> lang tchar\<close>
  and \<open>''|'' \<in> lang tchar\<close>
  and \<open>''~'' \<in> lang tchar\<close>
  and \<open>''0'' \<in> lang tchar\<close>
  and \<open>''9'' \<in> lang tchar\<close>
  and \<open>''A'' \<in> lang tchar\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''Z'' \<in> lang tchar\<close>
  and \<open>''a'' \<in> lang tchar\<close>
  and \<open>''z'' \<in> lang tchar\<close>
  and \<open>''"'' \<notin> lang tchar\<close>
  and \<open>''('' \<notin> lang tchar\<close>
  and \<open>'')'' \<notin> lang tchar\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>'','' \<notin> lang tchar\<close>
  and \<open>''/'' \<notin> lang tchar\<close>
  and \<open>'':'' \<notin> lang tchar\<close>
  and \<open>'';'' \<notin> lang tchar\<close>
  and \<open>''<'' \<notin> lang tchar\<close>
  and \<open>''='' \<notin> lang tchar\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''>'' \<notin> lang tchar\<close>
  and \<open>''?'' \<notin> lang tchar\<close>
  and \<open>''@'' \<notin> lang tchar\<close>
  and \<open>''['' \<notin> lang tchar\<close>
  and \<open>[CHR 0x5C] \<notin> lang tchar\<close>
  and \<open>'']'' \<notin> lang tchar\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''{'' \<notin> lang tchar\<close>
  and \<open>''}'' \<notin> lang tchar\<close>
  and \<open>'' '' \<notin> lang tchar\<close>
  and \<open>[CHR 0x09] \<notin> lang tchar\<close>
  and \<open>[CHR 0x7F] \<notin> lang tchar\<close>
  and \<open>[CHR 0x80] \<notin> lang tchar\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>[CHR 0x00] \<notin> lang tchar\<close>
  and \<open>[CHR 0x0D] \<notin> lang tchar\<close>
  and \<open>[CHR 0x0A] \<notin> lang tchar\<close>
  and \<open>'''' \<notin> lang tchar\<close>
  and \<open>''ab'' \<notin> lang tchar\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''GET'' \<in> lang token\<close>
  and \<open>''a'' \<in> lang token\<close>
  and \<open>''Content-Length'' \<in> lang token\<close>
  and \<open>(''!#$%&'' @ [CHR 0x27] @ ''*+-.^_`|~'') \<in> lang token\<close>
  and \<open>''09AZaz'' \<in> lang token\<close>
  and \<open>''chunked'' \<in> lang token\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''x-gzip'' \<in> lang token\<close>
  and \<open>''M-SEARCH'' \<in> lang token\<close>
  and \<open>'''' \<notin> lang token\<close>
  and \<open>''a b'' \<notin> lang token\<close>
  and \<open>(''a'' @ [CHR 0x09] @ ''b'') \<notin> lang token\<close>
  and \<open>'' a'' \<notin> lang token\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a '' \<notin> lang token\<close>
  and \<open>''a,b'' \<notin> lang token\<close>
  and \<open>''a;b'' \<notin> lang token\<close>
  and \<open>''a=b'' \<notin> lang token\<close>
  and \<open>''a"b'' \<notin> lang token\<close>
  and \<open>''a/b'' \<notin> lang token\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a:b'' \<notin> lang token\<close>
  and \<open>''a(b'' \<notin> lang token\<close>
  and \<open>(''a'' @ [CHR 0x7F]) \<notin> lang token\<close>
  and \<open>(''a'' @ [CHR 0x80]) \<notin> lang token\<close>
  and \<open>(''a'' @ [CHR 0x0D]) \<notin> lang token\<close>
  and \<open>(''a'' @ [CHR 0x00]) \<notin> lang token\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a@b'' \<notin> lang token\<close>
  and \<open>''a[b'' \<notin> lang token\<close>
  by (subst lang_iff_rm, eval)+


text \<open>OWS and BWS: zero or more SP and HTAB, nothing else (no CR, LF, VT, FF).\<close>

lemma \<open>'''' \<in> lang OWS\<close>
  and \<open>'' '' \<in> lang OWS\<close>
  and \<open>[CHR 0x09] \<in> lang OWS\<close>
  and \<open>('' '' @ [CHR 0x09] @ '' '') \<in> lang OWS\<close>
  and \<open>''   '' \<in> lang OWS\<close>
  and \<open>([CHR 0x09] @ [CHR 0x09]) \<in> lang OWS\<close>
  and \<open>[CHR 0x0D] \<notin> lang OWS\<close>
  and \<open>[CHR 0x0A] \<notin> lang OWS\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a'' \<notin> lang OWS\<close>
  and \<open>'' a'' \<notin> lang OWS\<close>
  and \<open>''a '' \<notin> lang OWS\<close>
  and \<open>('' '' @ [CHR 0x0D] @ [CHR 0x0A] @ '' '') \<notin> lang OWS\<close>
  and \<open>[CHR 0x0B] \<notin> lang OWS\<close>
  and \<open>[CHR 0x0C] \<notin> lang OWS\<close>
  and \<open>[CHR 0xA0] \<notin> lang OWS\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang BWS\<close>
  and \<open>'' '' \<in> lang BWS\<close>
  and \<open>([CHR 0x09] @ '' '' @ [CHR 0x09]) \<in> lang BWS\<close>
  and \<open>([CHR 0x0D] @ [CHR 0x0A]) \<notin> lang BWS\<close>
  and \<open>''x'' \<notin> lang BWS\<close>
  by (subst lang_iff_rm, eval)+


text \<open>RWS: at least one SP or HTAB.\<close>

lemma \<open>'' '' \<in> lang RWS\<close>
  and \<open>[CHR 0x09] \<in> lang RWS\<close>
  and \<open>('' '' @ [CHR 0x09]) \<in> lang RWS\<close>
  and \<open>''   '' \<in> lang RWS\<close>
  and \<open>'''' \<notin> lang RWS\<close>
  and \<open>''a'' \<notin> lang RWS\<close>
  and \<open>'' a'' \<notin> lang RWS\<close>
  and \<open>([CHR 0x0D] @ [CHR 0x0A]) \<notin> lang RWS\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>[CHR 0x80] \<in> lang obs_text\<close>
  and \<open>[CHR 0xFF] \<in> lang obs_text\<close>
  and \<open>[CHR 0xE9] \<in> lang obs_text\<close>
  and \<open>[CHR 0x7F] \<notin> lang obs_text\<close>
  and \<open>[CHR 0x00] \<notin> lang obs_text\<close>
  and \<open>''a'' \<notin> lang obs_text\<close>
  and \<open>'''' \<notin> lang obs_text\<close>
  and \<open>([CHR 0x80] @ [CHR 0x80]) \<notin> lang obs_text\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''a'' \<in> lang field_vchar\<close>
  and \<open>''~'' \<in> lang field_vchar\<close>
  and \<open>''!'' \<in> lang field_vchar\<close>
  and \<open>[CHR 0x80] \<in> lang field_vchar\<close>
  and \<open>[CHR 0xFF] \<in> lang field_vchar\<close>
  and \<open>'' '' \<notin> lang field_vchar\<close>
  and \<open>[CHR 0x09] \<notin> lang field_vchar\<close>
  and \<open>[CHR 0x7F] \<notin> lang field_vchar\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>[CHR 0x00] \<notin> lang field_vchar\<close>
  and \<open>[CHR 0x0D] \<notin> lang field_vchar\<close>
  and \<open>[CHR 0x0A] \<notin> lang field_vchar\<close>
  and \<open>'''' \<notin> lang field_vchar\<close>
  and \<open>''ab'' \<notin> lang field_vchar\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>([CHR 0x5C] @ ''"'') \<in> lang quoted_pair\<close>
  and \<open>([CHR 0x5C] @ [CHR 0x5C]) \<in> lang quoted_pair\<close>
  and \<open>([CHR 0x5C] @ ''a'') \<in> lang quoted_pair\<close>
  and \<open>([CHR 0x5C] @ '' '') \<in> lang quoted_pair\<close>
  and \<open>([CHR 0x5C] @ [CHR 0x09]) \<in> lang quoted_pair\<close>
  and \<open>([CHR 0x5C] @ [CHR 0x80]) \<in> lang quoted_pair\<close>
  and \<open>([CHR 0x5C] @ ''~'') \<in> lang quoted_pair\<close>
  and \<open>[CHR 0x5C] \<notin> lang quoted_pair\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a'' \<notin> lang quoted_pair\<close>
  and \<open>([CHR 0x5C] @ [CHR 0x00]) \<notin> lang quoted_pair\<close>
  and \<open>([CHR 0x5C] @ [CHR 0x0D]) \<notin> lang quoted_pair\<close>
  and \<open>([CHR 0x5C] @ [CHR 0x0A]) \<notin> lang quoted_pair\<close>
  and \<open>([CHR 0x5C] @ [CHR 0x7F]) \<notin> lang quoted_pair\<close>
  and \<open>([CHR 0x5C] @ ''ab'') \<notin> lang quoted_pair\<close>
  and \<open>'''' \<notin> lang quoted_pair\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''a'' \<in> lang qdtext\<close>
  and \<open>'' '' \<in> lang qdtext\<close>
  and \<open>[CHR 0x09] \<in> lang qdtext\<close>
  and \<open>''!'' \<in> lang qdtext\<close>
  and \<open>''#'' \<in> lang qdtext\<close>
  and \<open>''['' \<in> lang qdtext\<close>
  and \<open>'']'' \<in> lang qdtext\<close>
  and \<open>''~'' \<in> lang qdtext\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>[CHR 0x80] \<in> lang qdtext\<close>
  and \<open>''"'' \<notin> lang qdtext\<close>
  and \<open>[CHR 0x5C] \<notin> lang qdtext\<close>
  and \<open>[CHR 0x7F] \<notin> lang qdtext\<close>
  and \<open>[CHR 0x00] \<notin> lang qdtext\<close>
  and \<open>[CHR 0x0D] \<notin> lang qdtext\<close>
  and \<open>[CHR 0x0A] \<notin> lang qdtext\<close>
  and \<open>'''' \<notin> lang qdtext\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''ab'' \<notin> lang qdtext\<close>
  by (subst lang_iff_rm, eval)+


text \<open>quoted-string with quoted-pair: a backslash may escape a DQUOTE or a backslash (or any HTAB/SP/VCHAR/obs-text), and an unescaped DQUOTE ends the string.\<close>

lemma \<open>''""'' \<in> lang quoted_string\<close>
  and \<open>''"abc"'' \<in> lang quoted_string\<close>
  and \<open>''"a b"'' \<in> lang quoted_string\<close>
  and \<open>(''"a'' @ [CHR 0x5C] @ ''"b"'') \<in> lang quoted_string\<close>
  and \<open>(''"'' @ [CHR 0x5C] @ [CHR 0x5C] @ ''"'') \<in> lang quoted_string\<close>
  and \<open>(''"'' @ [CHR 0x80] @ [CHR 0xFF] @ ''"'') \<in> lang quoted_string\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>(''"a'' @ [CHR 0x09] @ ''b"'') \<in> lang quoted_string\<close>
  and \<open>''"a,b;c=d"'' \<in> lang quoted_string\<close>
  and \<open>(''"'' @ [CHR 0x5C] @ ''a"'') \<in> lang quoted_string\<close>
  and \<open>(''"'' @ [CHR 0x5C] @ ''""'') \<in> lang quoted_string\<close>
  and \<open>'''' \<notin> lang quoted_string\<close>
  and \<open>''"'' \<notin> lang quoted_string\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''"abc'' \<notin> lang quoted_string\<close>
  and \<open>''abc"'' \<notin> lang quoted_string\<close>
  and \<open>''"a"b"'' \<notin> lang quoted_string\<close>
  and \<open>(''"'' @ [CHR 0x5C] @ ''"'') \<notin> lang quoted_string\<close>
  and \<open>(''"a'' @ [CHR 0x0A] @ ''b"'') \<notin> lang quoted_string\<close>
  and \<open>(''"a'' @ [CHR 0x0D] @ ''b"'') \<notin> lang quoted_string\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>(''"'' @ [CHR 0x5C] @ [CHR 0x00] @ ''"'') \<notin> lang quoted_string\<close>
  and \<open>(''"a'' @ [CHR 0x7F] @ ''b"'') \<notin> lang quoted_string\<close>
  and \<open>(''"a'' @ [CHR 0x5C] @ ''"'') \<notin> lang quoted_string\<close>
  and \<open>''""x'' \<notin> lang quoted_string\<close>
  and \<open>''x""'' \<notin> lang quoted_string\<close>
  and \<open>(''"'' @ [CHR 0x5C] @ [CHR 0x5C] @ [CHR 0x5C] @ ''"'') \<notin> lang quoted_string\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''a=b'' \<in> lang parameter\<close>
  and \<open>''q=0.5'' \<in> lang parameter\<close>
  and \<open>''a="b c"'' \<in> lang parameter\<close>
  and \<open>''a=""'' \<in> lang parameter\<close>
  and \<open>''charset=utf-8'' \<in> lang parameter\<close>
  and \<open>''a'' \<notin> lang parameter\<close>
  and \<open>''a='' \<notin> lang parameter\<close>
  and \<open>''=b'' \<notin> lang parameter\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a = b'' \<notin> lang parameter\<close>
  and \<open>''a= b'' \<notin> lang parameter\<close>
  and \<open>''a =b'' \<notin> lang parameter\<close>
  and \<open>''a=b c'' \<notin> lang parameter\<close>
  and \<open>''a=b=c'' \<notin> lang parameter\<close>
  and \<open>'''' \<notin> lang parameter\<close>
  by (subst lang_iff_rm, eval)+


text \<open>parameters: each parameter is preceded by a semicolon; empty parameters are allowed.\<close>

lemma \<open>'''' \<in> lang parameters\<close>
  and \<open>'';a=b'' \<in> lang parameters\<close>
  and \<open>'' ; a=b'' \<in> lang parameters\<close>
  and \<open>'';a=b;c=d'' \<in> lang parameters\<close>
  and \<open>'';'' \<in> lang parameters\<close>
  and \<open>''; ;'' \<in> lang parameters\<close>
  and \<open>'';;a=b'' \<in> lang parameters\<close>
  and \<open>('' ;'' @ [CHR 0x09] @ ''a=b ;c="d"'') \<in> lang parameters\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a=b'' \<notin> lang parameters\<close>
  and \<open>'';a'' \<notin> lang parameters\<close>
  and \<open>'';a='' \<notin> lang parameters\<close>
  and \<open>'';a=b c'' \<notin> lang parameters\<close>
  and \<open>'';a=b;c'' \<notin> lang parameters\<close>
  and \<open>''a'' \<notin> lang parameters\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''Host'' \<in> lang field_name\<close>
  and \<open>''Content-Length'' \<in> lang field_name\<close>
  and \<open>''x'' \<in> lang field_name\<close>
  and \<open>''X-Forwarded-For'' \<in> lang field_name\<close>
  and \<open>'''' \<notin> lang field_name\<close>
  and \<open>''a:'' \<notin> lang field_name\<close>
  and \<open>''a b'' \<notin> lang field_name\<close>
  and \<open>'' a'' \<notin> lang field_name\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>(''a'' @ [CHR 0x09]) \<notin> lang field_name\<close>
  and \<open>'':'' \<notin> lang field_name\<close>
  and \<open>''a:b'' \<notin> lang field_name\<close>
  and \<open>[CHR 0x80] \<notin> lang field_name\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''a'' \<in> lang field_content\<close>
  and \<open>''a b'' \<in> lang field_content\<close>
  and \<open>''a  b'' \<in> lang field_content\<close>
  and \<open>(''a'' @ [CHR 0x09] @ ''b'') \<in> lang field_content\<close>
  and \<open>(''a '' @ [CHR 0x09] @ '' b'') \<in> lang field_content\<close>
  and \<open>[CHR 0x80] \<in> lang field_content\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>(''a'' @ [CHR 0x80] @ ''b'') \<in> lang field_content\<close>
  and \<open>''a b c'' \<in> lang field_content\<close>
  and \<open>'''' \<notin> lang field_content\<close>
  and \<open>'' '' \<notin> lang field_content\<close>
  and \<open>''a '' \<notin> lang field_content\<close>
  and \<open>'' a'' \<notin> lang field_content\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>(''a'' @ [CHR 0x09]) \<notin> lang field_content\<close>
  and \<open>([CHR 0x09] @ ''a'') \<notin> lang field_content\<close>
  and \<open>''ab'' \<notin> lang field_content\<close>
  and \<open>[CHR 0x0D] \<notin> lang field_content\<close>
  and \<open>(''a'' @ [CHR 0x00]) \<notin> lang field_content\<close>
  and \<open>(''a'' @ [CHR 0x0D] @ ''b'') \<notin> lang field_content\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>(''a'' @ [CHR 0x0A] @ ''b'') \<notin> lang field_content\<close>
  and \<open>[CHR 0x7F] \<notin> lang field_content\<close>
  and \<open>''  '' \<notin> lang field_content\<close>
  by (subst lang_iff_rm, eval)+


text \<open>field-value: leading and trailing whitespace are excluded; obs-text is allowed; CR, LF, NUL and other CTLs are not.\<close>

lemma \<open>'''' \<in> lang field_value\<close>
  and \<open>''text/html'' \<in> lang field_value\<close>
  and \<open>''a b'' \<in> lang field_value\<close>
  and \<open>''a  b'' \<in> lang field_value\<close>
  and \<open>(''a'' @ [CHR 0x09] @ ''b'') \<in> lang field_value\<close>
  and \<open>(''a'' @ [CHR 0x80] @ ''b'') \<in> lang field_value\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>[CHR 0xFF] \<in> lang field_value\<close>
  and \<open>''a, b; c="d e"'' \<in> lang field_value\<close>
  and \<open>''gzip, chunked'' \<in> lang field_value\<close>
  and \<open>''3495'' \<in> lang field_value\<close>
  and \<open>([CHR 0xE9] @ ''t'' @ [CHR 0xE9]) \<in> lang field_value\<close>
  and \<open>'' a'' \<notin> lang field_value\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a '' \<notin> lang field_value\<close>
  and \<open>'' '' \<notin> lang field_value\<close>
  and \<open>([CHR 0x09] @ ''a'') \<notin> lang field_value\<close>
  and \<open>(''a'' @ [CHR 0x09]) \<notin> lang field_value\<close>
  and \<open>(''a'' @ [CHR 0x0D]) \<notin> lang field_value\<close>
  and \<open>(''a'' @ [CHR 0x0A]) \<notin> lang field_value\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>(''a'' @ [CHR 0x00]) \<notin> lang field_value\<close>
  and \<open>(''a'' @ [CHR 0x0D] @ [CHR 0x0A] @ ''b'') \<notin> lang field_value\<close>
  and \<open>(''a'' @ [CHR 0x7F]) \<notin> lang field_value\<close>
  and \<open>([CHR 0x0D] @ [CHR 0x0A]) \<notin> lang field_value\<close>
  and \<open>(''a'' @ [CHR 0x0B] @ ''b'') \<notin> lang field_value\<close>
  and \<open>(''a'' @ [CHR 0x01]) \<notin> lang field_value\<close>
  by (subst lang_iff_rm, eval)+


text \<open>absolute-path = 1*( "/" segment ): non-empty, unlike path-abempty, and (unlike path-absolute) a path beginning with "//" is allowed.\<close>

lemma \<open>''/'' \<in> lang absolute_path\<close>
  and \<open>''/a'' \<in> lang absolute_path\<close>
  and \<open>''/a/b'' \<in> lang absolute_path\<close>
  and \<open>''/a%20b'' \<in> lang absolute_path\<close>
  and \<open>''//'' \<in> lang absolute_path\<close>
  and \<open>''/a//b'' \<in> lang absolute_path\<close>
  and \<open>''/a/b/'' \<in> lang absolute_path\<close>
  and \<open>''/a:b'' \<in> lang absolute_path\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>'''' \<notin> lang absolute_path\<close>
  and \<open>''a'' \<notin> lang absolute_path\<close>
  and \<open>''/a?b'' \<notin> lang absolute_path\<close>
  and \<open>''/a#b'' \<notin> lang absolute_path\<close>
  and \<open>''/a b'' \<notin> lang absolute_path\<close>
  and \<open>''a/b'' \<notin> lang absolute_path\<close>
  and \<open>''*'' \<notin> lang absolute_path\<close>
  and \<open>''?a'' \<notin> lang absolute_path\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''/a?b'' \<in> lang partial_URI\<close>
  and \<open>''//host/p'' \<in> lang partial_URI\<close>
  and \<open>''a/b'' \<in> lang partial_URI\<close>
  and \<open>'''' \<in> lang partial_URI\<close>
  and \<open>''/a'' \<in> lang partial_URI\<close>
  and \<open>''?'' \<in> lang partial_URI\<close>
  and \<open>''/a?'' \<in> lang partial_URI\<close>
  and \<open>''/a?b=c'' \<in> lang partial_URI\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''/a#f'' \<notin> lang partial_URI\<close>
  and \<open>''a:b'' \<notin> lang partial_URI\<close>
  and \<open>''/a b'' \<notin> lang partial_URI\<close>
  and \<open>''/a?b#c'' \<notin> lang partial_URI\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''example.org'' \<in> lang uri_host\<close>
  and \<open>''[::1]'' \<in> lang uri_host\<close>
  and \<open>''192.0.2.1'' \<in> lang uri_host\<close>
  and \<open>'''' \<in> lang uri_host\<close>
  and \<open>''a%20b'' \<in> lang uri_host\<close>
  and \<open>''a:80'' \<notin> lang uri_host\<close>
  and \<open>''[::1'' \<notin> lang uri_host\<close>
  and \<open>''a b'' \<notin> lang uri_host\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a@b'' \<notin> lang uri_host\<close>
  by (subst lang_iff_rm, eval)+


text \<open>Host = uri-host [ ":" port ] (the example of RFC 9110 \<section>7.2 is Host: www.example.org). The empty value is a Host (empty reg-name), as RFC 9112 \<section>3.2 requires for a missing authority.\<close>

lemma \<open>''example.org'' \<in> lang Host\<close>
  and \<open>''example.org:8080'' \<in> lang Host\<close>
  and \<open>''[::1]:80'' \<in> lang Host\<close>
  and \<open>''[::1]'' \<in> lang Host\<close>
  and \<open>''192.0.2.1:80'' \<in> lang Host\<close>
  and \<open>''www.example.org'' \<in> lang Host\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''example.org:'' \<in> lang Host\<close>
  and \<open>'''' \<in> lang Host\<close>
  and \<open>'':80'' \<in> lang Host\<close>
  and \<open>''EXAMPLE.ORG:1'' \<in> lang Host\<close>
  and \<open>''[2001:db8::7]:8080'' \<in> lang Host\<close>
  and \<open>''localhost'' \<in> lang Host\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''[::1]:'' \<in> lang Host\<close>
  and \<open>''exa mple.org'' \<notin> lang Host\<close>
  and \<open>''example.org:80a'' \<notin> lang Host\<close>
  and \<open>''example.org:80:80'' \<notin> lang Host\<close>
  and \<open>''user@example.org'' \<notin> lang Host\<close>
  and \<open>''[::1'' \<notin> lang Host\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''[1::2::3]'' \<notin> lang Host\<close>
  and \<open>''[::1]x'' \<notin> lang Host\<close>
  and \<open>''example.org/path'' \<notin> lang Host\<close>
  and \<open>'' example.org'' \<notin> lang Host\<close>
  and \<open>''example.org '' \<notin> lang Host\<close>
  and \<open>''a:b:c'' \<notin> lang Host\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''example.org:-1'' \<notin> lang Host\<close>
  and \<open>''[::1]:x'' \<notin> lang Host\<close>
  and \<open>''http://example.org'' \<notin> lang Host\<close>
  by (subst lang_iff_rm, eval)+


text \<open>Content-Length = 1*DIGIT (the RFC example is 3495).\<close>

lemma \<open>''3495'' \<in> lang Content_Length\<close>
  and \<open>''0'' \<in> lang Content_Length\<close>
  and \<open>''007'' \<in> lang Content_Length\<close>
  and \<open>''1'' \<in> lang Content_Length\<close>
  and \<open>''18446744073709551616'' \<in> lang Content_Length\<close>
  and \<open>''00000000000000000000'' \<in> lang Content_Length\<close>
  and \<open>'''' \<notin> lang Content_Length\<close>
  and \<open>''-1'' \<notin> lang Content_Length\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''1 2'' \<notin> lang Content_Length\<close>
  and \<open>''+1'' \<notin> lang Content_Length\<close>
  and \<open>''1.0'' \<notin> lang Content_Length\<close>
  and \<open>'' 1'' \<notin> lang Content_Length\<close>
  and \<open>''1 '' \<notin> lang Content_Length\<close>
  and \<open>''0x10'' \<notin> lang Content_Length\<close>
  and \<open>''1,2'' \<notin> lang Content_Length\<close>
  and \<open>''a'' \<notin> lang Content_Length\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>[CHR 0x80] \<notin> lang Content_Length\<close>
  and \<open>(''1'' @ [CHR 0x0D]) \<notin> lang Content_Length\<close>
  by (subst lang_iff_rm, eval)+


text \<open>method = token: case-sensitive but any token, not only the registered methods.\<close>

lemma \<open>''GET'' \<in> lang method\<close>
  and \<open>''POST'' \<in> lang method\<close>
  and \<open>''M-SEARCH'' \<in> lang method\<close>
  and \<open>''get'' \<in> lang method\<close>
  and \<open>''PATCH'' \<in> lang method\<close>
  and \<open>(''!#$%&'' @ [CHR 0x27] @ ''*+-.^_`|~'') \<in> lang method\<close>
  and \<open>'''' \<notin> lang method\<close>
  and \<open>''GE T'' \<notin> lang method\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''G@T'' \<notin> lang method\<close>
  and \<open>''GET '' \<notin> lang method\<close>
  and \<open>'' GET'' \<notin> lang method\<close>
  and \<open>(''GET'' @ [CHR 0x09]) \<notin> lang method\<close>
  and \<open>''G,T'' \<notin> lang method\<close>
  and \<open>(''G'' @ [CHR 0x80]) \<notin> lang method\<close>
  and \<open>''"GET"'' \<notin> lang method\<close>
  by (subst lang_iff_rm, eval)+


text \<open>qvalue: at most three digits after the decimal point; 1 allows only zeros.\<close>

lemma \<open>''0'' \<in> lang qvalue\<close>
  and \<open>''0.'' \<in> lang qvalue\<close>
  and \<open>''0.5'' \<in> lang qvalue\<close>
  and \<open>''0.123'' \<in> lang qvalue\<close>
  and \<open>''0.000'' \<in> lang qvalue\<close>
  and \<open>''1'' \<in> lang qvalue\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''1.'' \<in> lang qvalue\<close>
  and \<open>''1.0'' \<in> lang qvalue\<close>
  and \<open>''1.000'' \<in> lang qvalue\<close>
  and \<open>''0.0'' \<in> lang qvalue\<close>
  and \<open>''0.12'' \<in> lang qvalue\<close>
  and \<open>''1.001'' \<notin> lang qvalue\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''2'' \<notin> lang qvalue\<close>
  and \<open>'''' \<notin> lang qvalue\<close>
  and \<open>''.5'' \<notin> lang qvalue\<close>
  and \<open>''0.1234'' \<notin> lang qvalue\<close>
  and \<open>''1.1'' \<notin> lang qvalue\<close>
  and \<open>''00'' \<notin> lang qvalue\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''0.5a'' \<notin> lang qvalue\<close>
  and \<open>''-0.5'' \<notin> lang qvalue\<close>
  and \<open>''1.0000'' \<notin> lang qvalue\<close>
  and \<open>''1.00 '' \<notin> lang qvalue\<close>
  and \<open>''0,5'' \<notin> lang qvalue\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'';q=1'' \<in> lang weight\<close>
  and \<open>'' ; q=0.5'' \<in> lang weight\<close>
  and \<open>'';Q=1.000'' \<in> lang weight\<close>
  and \<open>([CHR 0x09] @ '';'' @ [CHR 0x09] @ ''q=0'') \<in> lang weight\<close>
  and \<open>'';q=0.001'' \<in> lang weight\<close>
  and \<open>'';q=0.'' \<in> lang weight\<close>
  and \<open>'' ;q=1.0'' \<in> lang weight\<close>
  and \<open>'''' \<notin> lang weight\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''q=1'' \<notin> lang weight\<close>
  and \<open>'';q='' \<notin> lang weight\<close>
  and \<open>'';q=1.001'' \<notin> lang weight\<close>
  and \<open>'';q = 1'' \<notin> lang weight\<close>
  and \<open>'';q=2'' \<notin> lang weight\<close>
  and \<open>'';p=1'' \<notin> lang weight\<close>
  and \<open>'';q=0.5 '' \<notin> lang weight\<close>
  and \<open>'';q=1 ;q=1'' \<notin> lang weight\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>'';q=.5'' \<notin> lang weight\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''a=b'' \<in> lang transfer_parameter\<close>
  and \<open>''a = b'' \<in> lang transfer_parameter\<close>
  and \<open>''a="b c"'' \<in> lang transfer_parameter\<close>
  and \<open>''q=1.001'' \<in> lang transfer_parameter\<close>
  and \<open>(''a'' @ [CHR 0x09] @ ''='' @ [CHR 0x09] @ ''b'') \<in> lang transfer_parameter\<close>
  and \<open>''a=""'' \<in> lang transfer_parameter\<close>
  and \<open>''a'' \<notin> lang transfer_parameter\<close>
  and \<open>''a='' \<notin> lang transfer_parameter\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''=b'' \<notin> lang transfer_parameter\<close>
  and \<open>''a=b c'' \<notin> lang transfer_parameter\<close>
  and \<open>''a;b=c'' \<notin> lang transfer_parameter\<close>
  and \<open>'''' \<notin> lang transfer_parameter\<close>
  by (subst lang_iff_rm, eval)+


text \<open>transfer-coding: a token with optional ";" parameters; the parameter name and value are separated by "=" (BWS allowed).\<close>

lemma \<open>''chunked'' \<in> lang transfer_coding\<close>
  and \<open>''gzip'' \<in> lang transfer_coding\<close>
  and \<open>''x-gzip'' \<in> lang transfer_coding\<close>
  and \<open>''gzip;q=1'' \<in> lang transfer_coding\<close>
  and \<open>''chunked ; foo=bar'' \<in> lang transfer_coding\<close>
  and \<open>''x;a="b c"'' \<in> lang transfer_coding\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''x;a = b'' \<in> lang transfer_coding\<close>
  and \<open>''x ;a=b'' \<in> lang transfer_coding\<close>
  and \<open>''x; a=b'' \<in> lang transfer_coding\<close>
  and \<open>''x;a=b;c=d'' \<in> lang transfer_coding\<close>
  and \<open>''x;a=b ; c=d'' \<in> lang transfer_coding\<close>
  and \<open>''x;q=1.001'' \<in> lang transfer_coding\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''trailers'' \<in> lang transfer_coding\<close>
  and \<open>'''' \<notin> lang transfer_coding\<close>
  and \<open>'';a=b'' \<notin> lang transfer_coding\<close>
  and \<open>''x;'' \<notin> lang transfer_coding\<close>
  and \<open>''x;a'' \<notin> lang transfer_coding\<close>
  and \<open>''x;a='' \<notin> lang transfer_coding\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''x a=b'' \<notin> lang transfer_coding\<close>
  and \<open>''x;a=b c'' \<notin> lang transfer_coding\<close>
  and \<open>''x,y'' \<notin> lang transfer_coding\<close>
  and \<open>''x;a=b;'' \<notin> lang transfer_coding\<close>
  and \<open>''x '' \<notin> lang transfer_coding\<close>
  and \<open>'' x'' \<notin> lang transfer_coding\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''x;;a=b'' \<notin> lang transfer_coding\<close>
  and \<open>''x;a=b,c=d'' \<notin> lang transfer_coding\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''trailers'' \<in> lang t_codings\<close>
  and \<open>''TRAILERS'' \<in> lang t_codings\<close>
  and \<open>''gzip'' \<in> lang t_codings\<close>
  and \<open>''gzip;q=0.5'' \<in> lang t_codings\<close>
  and \<open>''gzip ; q=1'' \<in> lang t_codings\<close>
  and \<open>''deflate;q=0'' \<in> lang t_codings\<close>
  and \<open>''x;a=b;q=1'' \<in> lang t_codings\<close>
  and \<open>''chunked;q=1.000'' \<in> lang t_codings\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>'''' \<notin> lang t_codings\<close>
  and \<open>'';q=1'' \<notin> lang t_codings\<close>
  and \<open>''gzip;q='' \<notin> lang t_codings\<close>
  and \<open>''gzip;;q=1'' \<notin> lang t_codings\<close>
  and \<open>''gzip,deflate'' \<notin> lang t_codings\<close>
  and \<open>''trailers;'' \<notin> lang t_codings\<close>
  and \<open>'' trailers'' \<notin> lang t_codings\<close>
  by (subst lang_iff_rm, eval)+


text \<open>List rules, sender and recipient syntax, with the examples of RFC 9110 \<section>5.6.1.2 (@{verbatim \<open>example-list = 1#example-list-elmt\<close>}, @{verbatim \<open>example-list-elmt = token\<close>}).\<close>

text \<open>The recipient grammar accepts all the valid values of the RFC and, since it cannot count elements, also the three values the RFC calls invalid (every element is empty).\<close>

lemma \<open>''foo,bar'' \<in> lang (hash_list_recipient token)\<close>
  and \<open>''foo ,bar,'' \<in> lang (hash_list_recipient token)\<close>
  and \<open>''foo , ,bar,charlie'' \<in> lang (hash_list_recipient token)\<close>
  and \<open>'''' \<in> lang (hash_list_recipient token)\<close>
  and \<open>'','' \<in> lang (hash_list_recipient token)\<close>
  and \<open>'',   ,'' \<in> lang (hash_list_recipient token)\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''foo'' \<in> lang (hash_list_recipient token)\<close>
  and \<open>''foo,'' \<in> lang (hash_list_recipient token)\<close>
  and \<open>'',foo'' \<in> lang (hash_list_recipient token)\<close>
  and \<open>'',,foo,,'' \<in> lang (hash_list_recipient token)\<close>
  and \<open>'' , '' \<in> lang (hash_list_recipient token)\<close>
  and \<open>(''foo,'' @ [CHR 0x09] @ ''bar'') \<in> lang (hash_list_recipient token)\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''foo ,  , bar'' \<in> lang (hash_list_recipient token)\<close>
  and \<open>''foo bar'' \<notin> lang (hash_list_recipient token)\<close>
  and \<open>''foo;bar'' \<notin> lang (hash_list_recipient token)\<close>
  and \<open>''foo, bar baz'' \<notin> lang (hash_list_recipient token)\<close>
  and \<open>'' foo'' \<notin> lang (hash_list_recipient token)\<close>
  and \<open>''foo '' \<notin> lang (hash_list_recipient token)\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''"foo",bar'' \<notin> lang (hash_list_recipient token)\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang (hash1_list_recipient token)\<close>
  and \<open>'','' \<in> lang (hash1_list_recipient token)\<close>
  and \<open>'',   ,'' \<in> lang (hash1_list_recipient token)\<close>
  by (subst lang_iff_rm, eval)+


text \<open>The predicate @{text list_min_one_nonempty} models the cardinality of @{verbatim \<open>1#element\<close>}: the RFC's valid values satisfy it, its invalid values do not.\<close>

lemma \<open>list_min_one_nonempty token ''foo,bar''\<close>
  and \<open>list_min_one_nonempty token ''foo ,bar,''\<close>
  and \<open>list_min_one_nonempty token ''foo , ,bar,charlie''\<close>
  and \<open>list_min_one_nonempty token ''foo''\<close>
  and \<open>list_min_one_nonempty token '',foo''\<close>
  and \<open>list_min_one_nonempty token ''foo,''\<close>
  by (simp only: list_min_one_nonempty_code, eval)+

lemma \<open>list_min_one_nonempty token '',,foo,,''\<close>
  and \<open>list_min_one_nonempty token '' , foo''\<close>
  and \<open>list_min_one_nonempty token ''foo ,  , bar ,''\<close>
  and \<open>\<not> list_min_one_nonempty token ''''\<close>
  and \<open>\<not> list_min_one_nonempty token '',''\<close>
  and \<open>\<not> list_min_one_nonempty token '',   ,''\<close>
  by (simp only: list_min_one_nonempty_code, eval)+

lemma \<open>\<not> list_min_one_nonempty token '' , ''\<close>
  and \<open>\<not> list_min_one_nonempty token '',,,''\<close>
  and \<open>\<not> list_min_one_nonempty token '' ,  , ,''\<close>
  by (simp only: list_min_one_nonempty_code, eval)+


text \<open>Sender syntax: no empty elements are generated, so the RFC's valid values with empty elements are not sender syntax and the empty list is only a @{text hash_list_sender}.\<close>

lemma \<open>''foo'' \<in> lang (hash1_list_sender token)\<close>
  and \<open>''foo,bar'' \<in> lang (hash1_list_sender token)\<close>
  and \<open>''foo , bar'' \<in> lang (hash1_list_sender token)\<close>
  and \<open>''a,b,c'' \<in> lang (hash1_list_sender token)\<close>
  and \<open>(''a'' @ [CHR 0x09] @ '','' @ [CHR 0x09] @ ''b'') \<in> lang (hash1_list_sender token)\<close>
  and \<open>'''' \<notin> lang (hash1_list_sender token)\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>'','' \<notin> lang (hash1_list_sender token)\<close>
  and \<open>''foo ,bar,'' \<notin> lang (hash1_list_sender token)\<close>
  and \<open>''foo , ,bar,charlie'' \<notin> lang (hash1_list_sender token)\<close>
  and \<open>'',foo'' \<notin> lang (hash1_list_sender token)\<close>
  and \<open>''foo,'' \<notin> lang (hash1_list_sender token)\<close>
  and \<open>'' foo'' \<notin> lang (hash1_list_sender token)\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''foo '' \<notin> lang (hash1_list_sender token)\<close>
  and \<open>''foo,,bar'' \<notin> lang (hash1_list_sender token)\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang (hash_list_sender token)\<close>
  and \<open>''foo'' \<in> lang (hash_list_sender token)\<close>
  and \<open>''foo,bar'' \<in> lang (hash_list_sender token)\<close>
  and \<open>'','' \<notin> lang (hash_list_sender token)\<close>
  and \<open>''foo,'' \<notin> lang (hash_list_sender token)\<close>
  and \<open>'' '' \<notin> lang (hash_list_sender token)\<close>
  by (subst lang_iff_rm, eval)+


text \<open>@{verbatim \<open><n>#<m>element\<close>} for a sender: @{verbatim \<open>2#3element\<close>} is two or three elements, @{verbatim \<open>1#2element\<close>} one or two.\<close>

lemma \<open>''a,b'' \<in> lang (list_sender 2 3 token)\<close>
  and \<open>''a,b,c'' \<in> lang (list_sender 2 3 token)\<close>
  and \<open>''a , b , c'' \<in> lang (list_sender 2 3 token)\<close>
  and \<open>'''' \<notin> lang (list_sender 2 3 token)\<close>
  and \<open>''a'' \<notin> lang (list_sender 2 3 token)\<close>
  and \<open>''a,b,c,d'' \<notin> lang (list_sender 2 3 token)\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a,,b'' \<notin> lang (list_sender 2 3 token)\<close>
  and \<open>''a,'' \<notin> lang (list_sender 2 3 token)\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''a'' \<in> lang (list_sender 1 2 token)\<close>
  and \<open>''a,b'' \<in> lang (list_sender 1 2 token)\<close>
  and \<open>'''' \<notin> lang (list_sender 1 2 token)\<close>
  and \<open>''a,b,c'' \<notin> lang (list_sender 1 2 token)\<close>
  and \<open>'',a'' \<notin> lang (list_sender 1 2 token)\<close>
  by (subst lang_iff_rm, eval)+


text \<open>Transfer-Encoding, TE, Connection and Trailer in sender and recipient syntax.\<close>

lemma \<open>'''' \<in> lang Transfer_Encoding_sender\<close>
  and \<open>''chunked'' \<in> lang Transfer_Encoding_sender\<close>
  and \<open>''gzip, chunked'' \<in> lang Transfer_Encoding_sender\<close>
  and \<open>''gzip,chunked'' \<in> lang Transfer_Encoding_sender\<close>
  and \<open>''chunked;x=y, gzip'' \<in> lang Transfer_Encoding_sender\<close>
  and \<open>(''gzip ,'' @ [CHR 0x09] @ ''chunked'') \<in> lang Transfer_Encoding_sender\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''x;a="b,c",y'' \<in> lang Transfer_Encoding_sender\<close>
  and \<open>'','' \<notin> lang Transfer_Encoding_sender\<close>
  and \<open>''chunked,'' \<notin> lang Transfer_Encoding_sender\<close>
  and \<open>'',chunked'' \<notin> lang Transfer_Encoding_sender\<close>
  and \<open>''gzip,,chunked'' \<notin> lang Transfer_Encoding_sender\<close>
  and \<open>''gzip chunked'' \<notin> lang Transfer_Encoding_sender\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>'' chunked'' \<notin> lang Transfer_Encoding_sender\<close>
  and \<open>''chunked '' \<notin> lang Transfer_Encoding_sender\<close>
  and \<open>''gzip;'' \<notin> lang Transfer_Encoding_sender\<close>
  and \<open>'' , chunked'' \<notin> lang Transfer_Encoding_sender\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang Transfer_Encoding_recipient\<close>
  and \<open>''chunked'' \<in> lang Transfer_Encoding_recipient\<close>
  and \<open>''gzip, chunked'' \<in> lang Transfer_Encoding_recipient\<close>
  and \<open>'','' \<in> lang Transfer_Encoding_recipient\<close>
  and \<open>''chunked,'' \<in> lang Transfer_Encoding_recipient\<close>
  and \<open>'',chunked'' \<in> lang Transfer_Encoding_recipient\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''gzip,,chunked'' \<in> lang Transfer_Encoding_recipient\<close>
  and \<open>'' , chunked'' \<in> lang Transfer_Encoding_recipient\<close>
  and \<open>''chunked , ,'' \<in> lang Transfer_Encoding_recipient\<close>
  and \<open>''x;a="b,c",y'' \<in> lang Transfer_Encoding_recipient\<close>
  and \<open>''gzip chunked'' \<notin> lang Transfer_Encoding_recipient\<close>
  and \<open>'' chunked'' \<notin> lang Transfer_Encoding_recipient\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''chunked '' \<notin> lang Transfer_Encoding_recipient\<close>
  and \<open>''gzip;'' \<notin> lang Transfer_Encoding_recipient\<close>
  and \<open>''gzip;;a=b'' \<notin> lang Transfer_Encoding_recipient\<close>
  and \<open>''a b,c'' \<notin> lang Transfer_Encoding_recipient\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang Connection_sender\<close>
  and \<open>''close'' \<in> lang Connection_sender\<close>
  and \<open>''keep-alive, Upgrade'' \<in> lang Connection_sender\<close>
  and \<open>''TE,close'' \<in> lang Connection_sender\<close>
  and \<open>''close,'' \<notin> lang Connection_sender\<close>
  and \<open>'',close'' \<notin> lang Connection_sender\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a b'' \<notin> lang Connection_sender\<close>
  and \<open>''close;x=y'' \<notin> lang Connection_sender\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang Connection_recipient\<close>
  and \<open>''close'' \<in> lang Connection_recipient\<close>
  and \<open>''close,'' \<in> lang Connection_recipient\<close>
  and \<open>'',close'' \<in> lang Connection_recipient\<close>
  and \<open>'','' \<in> lang Connection_recipient\<close>
  and \<open>''keep-alive ,, Upgrade'' \<in> lang Connection_recipient\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a b'' \<notin> lang Connection_recipient\<close>
  and \<open>''close;x=y'' \<notin> lang Connection_recipient\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang Trailer_sender\<close>
  and \<open>''Expires'' \<in> lang Trailer_sender\<close>
  and \<open>''ETag, Expires'' \<in> lang Trailer_sender\<close>
  and \<open>''Expires,'' \<notin> lang Trailer_sender\<close>
  and \<open>''a b'' \<notin> lang Trailer_sender\<close>
  and \<open>'',Expires'' \<notin> lang Trailer_sender\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang Trailer_recipient\<close>
  and \<open>''Expires'' \<in> lang Trailer_recipient\<close>
  and \<open>''Expires,,ETag'' \<in> lang Trailer_recipient\<close>
  and \<open>'','' \<in> lang Trailer_recipient\<close>
  and \<open>''a b'' \<notin> lang Trailer_recipient\<close>
  and \<open>''Ex:pires'' \<notin> lang Trailer_recipient\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang TE_sender\<close>
  and \<open>''trailers'' \<in> lang TE_sender\<close>
  and \<open>''trailers, deflate;q=0.5'' \<in> lang TE_sender\<close>
  and \<open>''gzip;q=1.000,chunked'' \<in> lang TE_sender\<close>
  and \<open>''deflate;q=0'' \<in> lang TE_sender\<close>
  and \<open>''trailers,'' \<notin> lang TE_sender\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>'';q=1'' \<notin> lang TE_sender\<close>
  and \<open>''gzip;q='' \<notin> lang TE_sender\<close>
  and \<open>'',gzip'' \<notin> lang TE_sender\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang TE_recipient\<close>
  and \<open>''trailers'' \<in> lang TE_recipient\<close>
  and \<open>'',trailers,'' \<in> lang TE_recipient\<close>
  and \<open>''gzip;q=1 , , deflate'' \<in> lang TE_recipient\<close>
  and \<open>''gzip;q='' \<notin> lang TE_recipient\<close>
  and \<open>'';q=1'' \<notin> lang TE_recipient\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a b'' \<notin> lang TE_recipient\<close>
  by (subst lang_iff_rm, eval)+

end
