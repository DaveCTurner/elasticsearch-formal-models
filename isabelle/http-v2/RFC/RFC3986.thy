theory RFC3986
  imports RFC5234_Core
begin

section \<open>RFC 3986: Uniform Resource Identifier (URI): Generic Syntax\<close>

text \<open>
  RFC 3986 Appendix A "Collected ABNF for URI" is transcribed in full: all 36 rules, one Isabelle constant per rule.
  The constant name is the RFC rule name with @{verbatim \<open>-\<close>} replaced by @{verbatim \<open>_\<close>} (@{text URI_reference},
  @{text hier_part}, @{text path_abempty}, @{text IPv6address}, @{text dec_octet}, ...). No rule name clashes with a
  HOL constant or keyword, so no renaming was needed.

  Note: Appendix A lists the rules top-down (@{text URI} first). An Isabelle constant must be defined before it is used,
  so the rules are transcribed bottom-up, with the lexical rules first. The theory follows the order of Appendix A
  within each group where this is possible; a rule that is listed in Appendix A only after one of its users is
  marked with a Note naming its Appendix A position (1..36). Each rule cites the section that defines it and
  Appendix A (the text of the rule is quoted from Appendix A; where \<section>3.2.2 adds comments that Appendix A omits, the
  section text is quoted).

  Order used: \<section>2 characters (@{text pct_encoded}, @{text unreserved}, @{text gen_delims}, @{text sub_delims},
  @{text reserved}), \<section>3.3 path and segments (@{text pchar} first), \<section>3.4 and \<section>3.5, then
  \<section>3.1 scheme, \<section>3.2.1 userinfo, \<section>3.2.3 port, \<section>3.2.2 host (@{text dec_octet} up to @{text host}),
  \<section>3.2 authority, and finally the references of \<section>3 and \<section>4 (@{text hier_part}, @{text URI},
  @{text relative_part}, @{text relative_ref}, @{text URI_reference}, @{text absolute_URI}).
\<close>

text \<open>
  RFC 3986 \<section>2.1 Percent-Encoding; Appendix A (position 32 of 36)

  @{verbatim \<open>pct-encoded   = "%" HEXDIG HEXDIG\<close>}

  Context: ``A percent-encoded octet is encoded as a character triplet, consisting of the percent character "%" followed by the two hexadecimal digits representing that octet's numeric value.''
  Context: ``The uppercase hexadecimal digits 'A' through 'F' are equivalent to the lowercase digits 'a' through 'f', respectively.''

  Note: @{text HEXDIG} is case-insensitive (RFC 5234 \<section>B.1), so @{verbatim \<open>%2f\<close>} and @{verbatim \<open>%2F\<close>} are both @{text pct_encoded}.

  Note: Appendix A lists this rule at position 32, after its users @{text userinfo}, @{text reg_name}, @{text segment_nz_nc}, @{text pchar}; it is defined here, before use.
\<close>

definition pct_encoded :: abnf where
  \<open>pct_encoded =
    ci ''%'' \<odot>
    HEXDIG \<odot>
    HEXDIG\<close>

text \<open>
  RFC 3986 \<section>2.3 Unreserved Characters; Appendix A (position 33 of 36)

  @{verbatim \<open>unreserved    = ALPHA / DIGIT / "-" / "." / "_" / "~"\<close>}

  Context: ``Characters that are allowed in a URI but do not have a reserved purpose are called unreserved. These include uppercase and lowercase letters, decimal digits, hyphen, period, underscore, and tilde.''

  Note: Appendix A lists this rule at position 33, after its users @{text userinfo}, @{text IPvFuture}, @{text reg_name}, @{text segment_nz_nc}, @{text pchar}; it is defined here, before use.
\<close>

definition unreserved :: abnf where
  \<open>unreserved =
    ALPHA \<oplus>
    DIGIT \<oplus>
    ci ''-'' \<oplus>
    ci ''.'' \<oplus>
    ci ''_'' \<oplus>
    ci ''~''\<close>

text \<open>
  RFC 3986 \<section>2.2 Reserved Characters; Appendix A (position 35 of 36)

  @{verbatim \<open>gen-delims    = ":" / "/" / "?" / "#" / "[" / "]" / "@"\<close>}

  Context: ``A subset of the reserved characters (gen-delims) is used as delimiters of the generic URI components described in Section 3.''

  Note: a quoted one-character string is case-insensitive (RFC 5234 \<section>2.3), which makes no difference for these punctuation characters.

  Note: Appendix A lists this rule at position 35, after its user @{text reserved}; it is defined here, before use.
\<close>

definition gen_delims :: abnf where
  \<open>gen_delims =
    ci '':'' \<oplus>
    ci ''/'' \<oplus>
    ci ''?'' \<oplus>
    ci ''#'' \<oplus>
    ci ''['' \<oplus>
    ci '']'' \<oplus>
    ci ''@''\<close>

text \<open>
  RFC 3986 \<section>2.2 Reserved Characters; Appendix A (position 36 of 36)

  @{verbatim \<open>sub-delims    = "!" / "$" / "&" / "'" / "(" / ")"\<close>}
  @{verbatim \<open>              / "*" / "+" / "," / ";" / "="\<close>}

  Note: the apostrophe @{verbatim \<open>"'"\<close>} cannot be written inside an Isabelle string literal, so it is written @{text \<open>[CHR 0x27]\<close>}.

  Note: Appendix A lists this rule at position 36, after its users @{text userinfo}, @{text IPvFuture}, @{text reg_name}, @{text segment_nz_nc}, @{text pchar}, @{text reserved}; it is defined here, before use.
\<close>

definition sub_delims :: abnf where
  \<open>sub_delims =
    ci ''!'' \<oplus>
    ci ''$'' \<oplus>
    ci ''&'' \<oplus>
    ci [CHR 0x27] \<oplus>
    ci ''('' \<oplus>
    ci '')'' \<oplus>
    ci ''*'' \<oplus>
    ci ''+'' \<oplus>
    ci '','' \<oplus>
    ci '';'' \<oplus>
    ci ''=''\<close>

text \<open>
  RFC 3986 \<section>2.2 Reserved Characters; Appendix A (position 34 of 36)

  @{verbatim \<open>reserved      = gen-delims / sub-delims\<close>}

  Context: ``URIs include components and subcomponents that are delimited by characters in the "reserved" set.''

  Note: @{text gen_delims} and @{text sub_delims} are defined first.
\<close>

definition reserved :: abnf where
  \<open>reserved =
    gen_delims \<oplus>
    sub_delims\<close>

text \<open>
  RFC 3986 \<section>3.3 Path; Appendix A (position 29 of 36)

  @{verbatim \<open>pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"\<close>}

  Note: Appendix A lists this rule at position 29, after its users @{text path_empty}, @{text segment}, @{text segment_nz}; it is defined here, before use.
\<close>

definition pchar :: abnf where
  \<open>pchar =
    unreserved \<oplus>
    pct_encoded \<oplus>
    sub_delims \<oplus>
    ci '':'' \<oplus>
    ci ''@''\<close>

text \<open>
  RFC 3986 \<section>3.3 Path; Appendix A (position 26 of 36)

  @{verbatim \<open>segment       = *pchar\<close>}

  Note: Appendix A lists this rule at position 26, after its users @{text path_abempty}, @{text path_absolute}, @{text path_noscheme}, @{text path_rootless}; it is defined here, before use.
\<close>

definition segment :: abnf where
  \<open>segment =
    Star pchar\<close>

text \<open>
  RFC 3986 \<section>3.3 Path; Appendix A (position 27 of 36)

  @{verbatim \<open>segment-nz    = 1*pchar\<close>}

  Note: Appendix A lists this rule at position 27, after its users @{text path_absolute}, @{text path_rootless}; it is defined here, before use.
\<close>

definition segment_nz :: abnf where
  \<open>segment_nz =
    Plus1 pchar\<close>

text \<open>
  RFC 3986 \<section>3.3 Path; Appendix A (position 28 of 36)

  @{verbatim \<open>segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )\<close>}
  @{verbatim \<open>              ; non-zero-length segment without any colon ":"\<close>}

  Note: Appendix A lists this rule at position 28, after its user @{text path_noscheme}; it is defined here, before use.
\<close>

definition segment_nz_nc :: abnf where
  \<open>segment_nz_nc =
    Plus1 (unreserved \<oplus>
      pct_encoded \<oplus>
      sub_delims \<oplus>
      ci ''@'')\<close>

text \<open>
  RFC 3986 \<section>3.3 Path; Appendix A (position 21 of 36)

  @{verbatim \<open>path-abempty  = *( "/" segment )\<close>}

  Note: Appendix A lists this rule at position 21, after its users @{text hier_part}, @{text relative_part}, @{text path}; it is defined here, before use.
\<close>

definition path_abempty :: abnf where
  \<open>path_abempty =
    Star (ci ''/'' \<odot> segment)\<close>

text \<open>
  RFC 3986 \<section>3.3 Path; Appendix A (position 22 of 36)

  @{verbatim \<open>path-absolute = "/" [ segment-nz *( "/" segment ) ]\<close>}

  Note: Appendix A lists this rule at position 22, after its users @{text hier_part}, @{text relative_part}, @{text path}; it is defined here, before use.
\<close>

definition path_absolute :: abnf where
  \<open>path_absolute =
    ci ''/'' \<odot>
    Opt (segment_nz \<odot> Star (ci ''/'' \<odot> segment))\<close>

text \<open>
  RFC 3986 \<section>3.3 Path; Appendix A (position 23 of 36)

  @{verbatim \<open>path-noscheme = segment-nz-nc *( "/" segment )\<close>}

  Note: Appendix A lists this rule at position 23, after its users @{text relative_part}, @{text path}; it is defined here, before use.
\<close>

definition path_noscheme :: abnf where
  \<open>path_noscheme =
    segment_nz_nc \<odot> Star (ci ''/'' \<odot> segment)\<close>

text \<open>
  RFC 3986 \<section>3.3 Path; Appendix A (position 24 of 36)

  @{verbatim \<open>path-rootless = segment-nz *( "/" segment )\<close>}

  Note: Appendix A lists this rule at position 24, after its users @{text hier_part}, @{text path}; it is defined here, before use.
\<close>

definition path_rootless :: abnf where
  \<open>path_rootless =
    segment_nz \<odot> Star (ci ''/'' \<odot> segment)\<close>

text \<open>
  RFC 3986 \<section>3.3 Path; Appendix A (position 25 of 36)

  @{verbatim \<open>path-empty    = 0<pchar>\<close>}

  Note: @{verbatim \<open>0<pchar>\<close>} is the zero-times repetition (RFC 5234 \<section>3.7), which matches only the empty string.

  Note: Appendix A lists this rule at position 25, after its users @{text hier_part}, @{text relative_part}, @{text path}; it is defined here, before use.
\<close>

definition path_empty :: abnf where
  \<open>path_empty =
    Times 0 pchar\<close>

text \<open>
  RFC 3986 \<section>3.3 Path; Appendix A (position 20 of 36)

  @{verbatim \<open>path          = path-abempty    ; begins with "/" or is empty\<close>}
  @{verbatim \<open>              / path-absolute   ; begins with "/" but not "//"\<close>}
  @{verbatim \<open>              / path-noscheme   ; begins with a non-colon segment\<close>}
  @{verbatim \<open>              / path-rootless   ; begins with a segment\<close>}
  @{verbatim \<open>              / path-empty      ; zero characters\<close>}

  Context: ``If a URI contains an authority component, then the path component must either be empty or begin with a slash ("/") character. Non-validating parsers (those that merely separate a URI reference into its major components) will often ignore the subcomponent structure of authority, treating it as an opaque string from the double-slash to the first terminating delimiter, until such time as the URI is dereferenced. 3.2.1. User Information The userinfo subcomponent may consist of a user name and, optionally, scheme-specific information about how to gain authorization to access the resource. The user information, if present, is followed by a commercial at-sign ("@") that delimits it from the host. userinfo = *( unreserved / pct-encoded / sub-delims / ":" ) Use of the format "user:password" in the userinfo field is deprecated. Applications should not render as clear text any data after the first colon (":") character found within a userinfo subcomponent unless the data after the colon is the empty string (indicating no password). Applications may choose to ignore or reject such data when it is received as part of a reference and should reject the storage of such data in unencrypted form. The passing of authentication information in clear text has proven to be a security risk in almost every case where it has been used. Applications that render a URI for the sake of user feedback, such as in graphical hypertext browsing, should render userinfo in a way that is distinguished from the rest of a URI, when feasible. Such rendering will assist the user in cases where the userinfo has been misleadingly crafted to look like a trusted domain name (Section 7.6). 3.2.2. Host The host subcomponent of authority is identified by an IP literal encapsulated within square brackets, an IPv4 address in dotted-decimal form, or a registered name. The host subcomponent is case-insensitive. The presence of a host subcomponent within a URI does not imply that the scheme requires access to the given host on the Internet. In many cases, the host syntax is used only for the sake of reusing the existing registration process created and deployed for DNS, thus obtaining a globally unique name without the cost of deploying another registry. However, such use comes with its own costs: domain name ownership may change over time for reasons not anticipated by the URI producer. In other cases, the data within the host component identifies a registered name that has nothing to do with an Internet host. We use the name "host" for the ABNF rule because that is its most common purpose, not its only purpose. host = IP-literal / IPv4address / reg-name The syntax rule for host is ambiguous because it does not completely distinguish between an IPv4address and a reg-name. In order to disambiguate the syntax, we apply the "first-match-wins" algorithm: If host matches the rule for IPv4address, then it should be considered an IPv4 address literal and not a reg-name. Although host is case-insensitive, producers and normalizers should use lowercase for registered names and hexadecimal addresses for the sake of uniformity, while only using uppercase letters for percent-encodings. A host identified by an Internet Protocol literal address, version 6 [RFC3513] or later, is distinguished by enclosing the IP literal within square brackets ("[" and "]"). This is the only place where square bracket characters are allowed in the URI syntax. In anticipation of future, as-yet-undefined IP literal address formats, an implementation may use an optional version flag to indicate such a format explicitly rather than rely on heuristic determination. IP-literal = "[" ( IPv6address / IPvFuture ) "]" IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" ) The version flag does not indicate the IP version; rather, it indicates future versions of the literal format. As such, implementations must not provide the version flag for the existing IPv4 and IPv6 literal address forms described below. If a URI containing an IP-literal that starts with "v" (case-insensitive), indicating that the version flag is present, is dereferenced by an application that does not know the meaning of that version flag, then the application should return an appropriate error for "address mechanism not supported". A host identified by an IPv6 literal address is represented inside the square brackets without a preceding version flag. The ABNF provided here is a translation of the text definition of an IPv6 literal address provided in [RFC3513]. This syntax does not support IPv6 scoped addressing zone identifiers. A 128-bit IPv6 address is divided into eight 16-bit pieces. Each piece is represented numerically in case-insensitive hexadecimal, using one to four hexadecimal digits (leading zeroes are permitted). The eight encoded pieces are given most-significant first, separated by colon characters. Optionally, the least-significant two pieces may instead be represented in IPv4 address textual format. A sequence of one or more consecutive zero-valued 16-bit pieces within the address may be elided, omitting all their digits and leaving exactly two consecutive colons in their place to mark the elision. IPv6address = 6( h16 ":" ) ls32 / "::" 5( h16 ":" ) ls32 / [ h16 ] "::" 4( h16 ":" ) ls32 / [ *1( h16 ":" ) h16 ] "::" 3( h16 ":" ) ls32 / [ *2( h16 ":" ) h16 ] "::" 2( h16 ":" ) ls32 / [ *3( h16 ":" ) h16 ] "::" h16 ":" ls32 / [ *4( h16 ":" ) h16 ] "::" ls32 / [ *5( h16 ":" ) h16 ] "::" h16 / [ *6( h16 ":" ) h16 ] "::" ls32 = ( h16 ":" h16 ) / IPv4address ; least-significant 32 bits of address h16 = 1*4HEXDIG ; 16 bits of address represented in hexadecimal A host identified by an IPv4 literal address is represented in dotted-decimal notation (a sequence of four decimal numbers in the range 0 to 255, separated by "."), as described in [RFC1123] by reference to [RFC0952]. Note that other forms of dotted notation may be interpreted on some platforms, as described in Section 7.4, but only the dotted-decimal form of four octets is allowed by this grammar. IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet dec-octet = DIGIT ; 0-9 / %x31-39 DIGIT ; 10-99 / "1" 2DIGIT ; 100-199 / "2" %x30-34 DIGIT ; 200-249 / "25" %x30-35 ; 250-255 A host identified by a registered name is a sequence of characters usually intended for lookup within a locally defined host or service name registry, though the URI's scheme-specific semantics may require that a specific registry (or fixed name table) be used instead. The most common name registry mechanism is the Domain Name System (DNS). A registered name intended for lookup in the DNS uses the syntax defined in Section 3.5 of [RFC1034] and Section 2.1 of [RFC1123]. Such a name consists of a sequence of domain labels separated by ".", each domain label starting and ending with an alphanumeric character and possibly also containing "-" characters. The rightmost domain label of a fully qualified domain name in DNS may be followed by a single "." and should be if it is necessary to distinguish between the complete domain name and some local domain. reg-name = *( unreserved / pct-encoded / sub-delims ) If the URI scheme defines a default for host, then that default applies when the host subcomponent is undefined or when the registered name is empty (zero length). For example, the "file" URI scheme is defined so that no authority, an empty host, and "localhost" all mean the end-user's machine, whereas the "http" scheme considers a missing authority or empty host invalid. This specification does not mandate a particular registered name lookup technology and therefore does not restrict the syntax of reg-name beyond what is necessary for interoperability. Instead, it delegates the issue of registered name syntax conformance to the operating system of each application performing URI resolution, and that operating system decides what it will allow for the purpose of host identification. A URI resolution implementation might use DNS, host tables, yellow pages, NetInfo, WINS, or any other system for lookup of registered names. However, a globally scoped naming system, such as DNS fully qualified domain names, is necessary for URIs intended to have global scope. URI producers should use names that conform to the DNS syntax, even when use of DNS is not immediately apparent, and should limit these names to no more than 255 characters in length. The reg-name syntax allows percent-encoded octets in order to represent non-ASCII registered names in a uniform way that is independent of the underlying name resolution technology. Non-ASCII characters must first be encoded according to UTF-8 [STD63], and then each octet of the corresponding UTF-8 sequence must be percent-encoded to be represented as URI characters. URI producing applications must not use percent-encoding in host unless it is used to represent a UTF-8 character sequence. When a non-ASCII registered name represents an internationalized domain name intended for resolution via the DNS, the name must be transformed to the IDNA encoding [RFC3490] prior to name lookup. URI producers should provide these registered names in the IDNA encoding, rather than a percent-encoding, if they wish to maximize interoperability with legacy URI resolvers. 3.2.3. Port The port subcomponent of authority is designated by an optional port number in decimal following the host and delimited from it by a single colon (":") character. port = *DIGIT A scheme may define a default port. For example, the "http" scheme defines a default port of "80", corresponding to its reserved TCP port number. The type of port designated by the port number (e.g., TCP, UDP, SCTP) is defined by the URI scheme. URI producers and normalizers should omit the port component and its ":" delimiter if port is empty or if its value would be the same as that of the scheme's default. 3.3. Path The path component contains data, usually organized in hierarchical form, that, along with data in the non-hierarchical query component (Section 3.4), serves to identify a resource within the scope of the URI's scheme and naming authority (if any). The path is terminated by the first question mark ("?") or number sign ("#") character, or by the end of the URI. If a URI contains an authority component, then the path component must either be empty or begin with a slash ("/") character. If a URI does not contain an authority component, then the path cannot begin with two slash characters ("//"). In addition, a URI reference (Section 4.1) may be a relative-path reference, in which case the first path segment cannot contain a colon (":") character.''
\<close>

definition path :: abnf where
  \<open>path =
    path_abempty \<oplus>
    path_absolute \<oplus>
    path_noscheme \<oplus>
    path_rootless \<oplus>
    path_empty\<close>

text \<open>
  RFC 3986 \<section>3.4 Query; Appendix A (position 30 of 36)

  @{verbatim \<open>query         = *( pchar / "/" / "?" )\<close>}

  Context: ``The query component is indicated by the first question mark ("?") character and terminated by a number sign ("#") character or by the end of the URI.''
  Context: ``The characters slash ("/") and question mark ("?") may represent data within the query component.''

  Note: Appendix A lists this rule at position 30, after its users @{text URI}, @{text absolute_URI}, @{text relative_ref}; it is defined here, before use.
\<close>

definition query :: abnf where
  \<open>query =
    Star (pchar \<oplus> ci ''/'' \<oplus> ci ''?'')\<close>

text \<open>
  RFC 3986 \<section>3.5 Fragment; Appendix A (position 31 of 36)

  @{verbatim \<open>fragment      = *( pchar / "/" / "?" )\<close>}

  Context: ``A fragment identifier component is indicated by the presence of a number sign ("#") character and terminated by the end of the URI.''

  Note: Appendix A lists this rule at position 31, after its users @{text URI}, @{text relative_ref}; it is defined here, before use.
\<close>

definition fragment :: abnf where
  \<open>fragment =
    Star (pchar \<oplus> ci ''/'' \<oplus> ci ''?'')\<close>

text \<open>
  RFC 3986 \<section>3.1 Scheme; Appendix A (position 7 of 36)

  @{verbatim \<open>scheme        = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )\<close>}

  Context: ``Scheme names consist of a sequence of characters beginning with a letter and followed by any combination of letters, digits, plus ("+"), period ("."), or hyphen ("-").''

  Note: @{text scheme} is case-insensitive (RFC 3986 \<section>3.1 says "Although schemes are case-insensitive"); the ABNF letters @{text ALPHA} already cover both cases.

  Note: Appendix A lists this rule at position 7, after its users @{text URI}, @{text absolute_URI}; it is defined here, before use.
\<close>

definition scheme :: abnf where
  \<open>scheme =
    ALPHA \<odot> Star (ALPHA \<oplus> DIGIT \<oplus> ci ''+'' \<oplus> ci ''-'' \<oplus> ci ''.'')\<close>

text \<open>
  RFC 3986 \<section>3.2.1 User Information; Appendix A (position 9 of 36)

  @{verbatim \<open>userinfo      = *( unreserved / pct-encoded / sub-delims / ":" )\<close>}

  Context: ``The user information, if present, is followed by a commercial at-sign ("@") that delimits it from the host.''

  Note: Appendix A lists this rule at position 9, after its user @{text authority}; it is defined here, before use.
\<close>

definition userinfo :: abnf where
  \<open>userinfo =
    Star (unreserved \<oplus> pct_encoded \<oplus> sub_delims \<oplus> ci '':'')\<close>

text \<open>
  RFC 3986 \<section>3.2.3 Port; Appendix A (position 11 of 36)

  @{verbatim \<open>port          = *DIGIT\<close>}

  Context: ``The port subcomponent of authority is designated by an optional port number in decimal following the host and delimited from it by a single colon (":") character.''

  Note: Appendix A lists this rule at position 11, after its user @{text authority}; it is defined here, before use.
\<close>

definition port :: abnf where
  \<open>port =
    Star DIGIT\<close>

text \<open>
  RFC 3986 \<section>3.2.2 Host; Appendix A (position 18 of 36)

  @{verbatim \<open>dec-octet     = DIGIT                 ; 0-9\<close>}
  @{verbatim \<open>              / %x31-39 DIGIT         ; 10-99\<close>}
  @{verbatim \<open>              / "1" 2DIGIT            ; 100-199\<close>}
  @{verbatim \<open>              / "2" %x30-34 DIGIT     ; 200-249\<close>}
  @{verbatim \<open>              / "25" %x30-35          ; 250-255\<close>}

  Note: the range comments of Appendix A (@{verbatim \<open>; 0-9\<close>} etc.) are not repeated in the Isabelle term.

  Note: Appendix A lists this rule at position 18, after its user @{text IPv4address}; it is defined here, before use.
\<close>

definition dec_octet :: abnf where
  \<open>dec_octet =
    DIGIT \<oplus>
    Range 0x31 0x39 \<odot> DIGIT \<oplus>
    ci ''1'' \<odot> Times 2 DIGIT \<oplus>
    ci ''2'' \<odot> Range 0x30 0x34 \<odot> DIGIT \<oplus>
    ci ''25'' \<odot> Range 0x30 0x35\<close>

text \<open>
  RFC 3986 \<section>3.2.2 Host; Appendix A (position 17 of 36)

  @{verbatim \<open>IPv4address   = dec-octet "." dec-octet "." dec-octet "." dec-octet\<close>}

  Context: ``A host identified by an IPv4 literal address is represented in dotted-decimal notation (a sequence of four decimal numbers in the range 0 to 255, separated by "."), as described in [RFC1123] by reference to [RFC0952]. Note that other forms of dotted notation may be interpreted on some platforms, as described in Section 7.4, but only the dotted-decimal form of four octets is allowed by this grammar.''

  Note: Appendix A lists this rule at position 17, after its users @{text host}, @{text ls32}; it is defined here, before use.
\<close>

definition IPv4address :: abnf where
  \<open>IPv4address =
    dec_octet \<odot> ci ''.'' \<odot> dec_octet \<odot> ci ''.'' \<odot> dec_octet \<odot> ci ''.'' \<odot> dec_octet\<close>

text \<open>
  RFC 3986 \<section>3.2.2 Host; Appendix A (position 15 of 36)

  @{verbatim \<open>h16         = 1*4HEXDIG\<close>}
  @{verbatim \<open>            ; 16 bits of address represented in hexadecimal\<close>}

  Note: quoted from \<section>3.2.2, which carries the comment that Appendix A omits.

  Note: Appendix A lists this rule at position 15, after its user @{text IPv6address}; it is defined here, before use.
\<close>

definition h16 :: abnf where
  \<open>h16 =
    Rep_m_n 1 4 HEXDIG\<close>

text \<open>
  RFC 3986 \<section>3.2.2 Host; Appendix A (position 16 of 36)

  @{verbatim \<open>ls32        = ( h16 ":" h16 ) / IPv4address\<close>}
  @{verbatim \<open>            ; least-significant 32 bits of address\<close>}

  Note: quoted from \<section>3.2.2, which carries the comment that Appendix A omits.

  Note: Appendix A lists this rule at position 16, after its user @{text IPv6address}; it is defined here, before use.
\<close>

definition ls32 :: abnf where
  \<open>ls32 =
    (h16 \<odot> ci '':'' \<odot> h16) \<oplus>
    IPv4address\<close>

text \<open>
  RFC 3986 \<section>3.2.2 Host; Appendix A (position 14 of 36)

  @{verbatim \<open>IPv6address   =                            6( h16 ":" ) ls32\<close>}
  @{verbatim \<open>              /                       "::" 5( h16 ":" ) ls32\<close>}
  @{verbatim \<open>              / [               h16 ] "::" 4( h16 ":" ) ls32\<close>}
  @{verbatim \<open>              / [ *1( h16 ":" ) h16 ] "::" 3( h16 ":" ) ls32\<close>}
  @{verbatim \<open>              / [ *2( h16 ":" ) h16 ] "::" 2( h16 ":" ) ls32\<close>}
  @{verbatim \<open>              / [ *3( h16 ":" ) h16 ] "::"    h16 ":"   ls32\<close>}
  @{verbatim \<open>              / [ *4( h16 ":" ) h16 ] "::"              ls32\<close>}
  @{verbatim \<open>              / [ *5( h16 ":" ) h16 ] "::"              h16\<close>}
  @{verbatim \<open>              / [ *6( h16 ":" ) h16 ] "::"\<close>}

  Context: ``A 128-bit IPv6 address is divided into eight 16-bit pieces. Each piece is represented numerically in case-insensitive hexadecimal, using one to four hexadecimal digits (leading zeroes are permitted). The eight encoded pieces are given most-significant first, separated by colon characters. Optionally, the least-significant two pieces may instead be represented in IPv4 address textual format. A sequence of one or more consecutive zero-valued 16-bit pieces within the address may be elided, omitting all their digits and leaving exactly two consecutive colons in their place to mark the elision.''

  Note: the nine alternatives are in the order of the RFC. The repetition forms are transcribed exactly: @{verbatim \<open>6( h16 ":" )\<close>} is @{text \<open>Times 6 (h16 \<odot> ci :)\<close>}, @{verbatim \<open>*1( h16 ":" )\<close>} is @{text \<open>Rep_upto 1 (h16 \<odot> ci :)\<close>}, and @{verbatim \<open>[ ... ]\<close>} is @{text Opt}.

  Note: the RFC does not support IPv6 zone identifiers (RFC 3986 \<section>3.2.2: "This syntax does not support IPv6 scoped addressing zone identifiers."), so @{verbatim \<open>fe80::1%25eth0\<close>} is not an @{text IPv6address}.

  Note: Appendix A lists this rule at position 14, after its user @{text IP_literal}; it is defined here, before use.
\<close>

definition IPv6address :: abnf where
  \<open>IPv6address =
                              Times 6 (h16 \<odot> ci '':'') \<odot> ls32 \<oplus>
                         ci ''::'' \<odot> Times 5 (h16 \<odot> ci '':'') \<odot> ls32 \<oplus>
    Opt (h16) \<odot> ci ''::'' \<odot> Times 4 (h16 \<odot> ci '':'') \<odot> ls32 \<oplus>
    Opt (Rep_upto 1 (h16 \<odot> ci '':'') \<odot> h16) \<odot> ci ''::'' \<odot> Times 3 (h16 \<odot> ci '':'') \<odot> ls32 \<oplus>
    Opt (Rep_upto 2 (h16 \<odot> ci '':'') \<odot> h16) \<odot> ci ''::'' \<odot> Times 2 (h16 \<odot> ci '':'') \<odot> ls32 \<oplus>
    Opt (Rep_upto 3 (h16 \<odot> ci '':'') \<odot> h16) \<odot> ci ''::'' \<odot> h16 \<odot> ci '':'' \<odot> ls32 \<oplus>
    Opt (Rep_upto 4 (h16 \<odot> ci '':'') \<odot> h16) \<odot> ci ''::'' \<odot> ls32 \<oplus>
    Opt (Rep_upto 5 (h16 \<odot> ci '':'') \<odot> h16) \<odot> ci ''::'' \<odot> h16 \<oplus>
    Opt (Rep_upto 6 (h16 \<odot> ci '':'') \<odot> h16) \<odot> ci ''::''\<close>

text \<open>
  RFC 3986 \<section>3.2.2 Host; Appendix A (position 13 of 36)

  @{verbatim \<open>IPvFuture     = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )\<close>}

  Context: ``In anticipation of future, as-yet-undefined IP literal address formats, an implementation may use an optional version flag to indicate such a format explicitly rather than rely on heuristic determination.''

  Note: the leading @{verbatim \<open>"v"\<close>} is case-insensitive (RFC 5234 \<section>2.3 and RFC 3986 \<section>3.2.2: "starts with \"v\" (case-insensitive)").

  Note: Appendix A lists this rule at position 13, after its user @{text IP_literal}; it is defined here, before use.
\<close>

definition IPvFuture :: abnf where
  \<open>IPvFuture =
    ci ''v'' \<odot> Plus1 HEXDIG \<odot> ci ''.'' \<odot> Plus1 (unreserved \<oplus> sub_delims \<oplus> ci '':'')\<close>

text \<open>
  RFC 3986 \<section>3.2.2 Host; Appendix A (position 12 of 36)

  @{verbatim \<open>IP-literal    = "[" ( IPv6address / IPvFuture  ) "]"\<close>}

  Context: ``A host identified by an Internet Protocol literal address, version 6 [RFC3513] or later, is distinguished by enclosing the IP literal within square brackets ("[" and "]").''

  Note: Appendix A lists this rule at position 12, after its user @{text host}; it is defined here, before use.
\<close>

definition IP_literal :: abnf where
  \<open>IP_literal =
    ci ''['' \<odot> (IPv6address \<oplus> IPvFuture) \<odot> ci '']''\<close>

text \<open>
  RFC 3986 \<section>3.2.2 Host; Appendix A (position 19 of 36)

  @{verbatim \<open>reg-name      = *( unreserved / pct-encoded / sub-delims )\<close>}

  Context: ``This specification does not mandate a particular registered name lookup technology and therefore does not restrict the syntax of reg-name beyond what is necessary for interoperability.''

  Note: Appendix A lists this rule at position 19, after its user @{text host}; it is defined here, before use.
\<close>

definition reg_name :: abnf where
  \<open>reg_name =
    Star (unreserved \<oplus> pct_encoded \<oplus> sub_delims)\<close>

text \<open>
  RFC 3986 \<section>3.2.2 Host; Appendix A (position 10 of 36)

  @{verbatim \<open>host          = IP-literal / IPv4address / reg-name\<close>}

  Context: ``The host subcomponent of authority is identified by an IP literal encapsulated within square brackets, an IPv4 address in dotted-decimal form, or a registered name.''
  Context: ``The syntax rule for host is ambiguous because it does not completely distinguish between an IPv4address and a reg-name.''

  Note: the ambiguity between @{text IPv4address} and @{text reg_name} (resolved in the RFC by "first-match-wins") does not matter for the language: a string is a @{text host} if any alternative matches. For instance @{verbatim \<open>256.1.1.1\<close>} is not an @{text IPv4address} but is a @{text reg_name}, hence a @{text host}.

  Note: the constant name @{text host} does not clash with any HOL constant.

  Note: Appendix A lists this rule at position 10, after its user @{text authority}; it is defined here, before use.
\<close>

definition host :: abnf where
  \<open>host =
    IP_literal \<oplus>
    IPv4address \<oplus>
    reg_name\<close>

text \<open>
  RFC 3986 \<section>3.2 Authority; Appendix A (position 8 of 36)

  @{verbatim \<open>authority     = [ userinfo "@" ] host [ ":" port ]\<close>}

  Context: ``The authority component is preceded by a double slash ("//") and is terminated by the next slash ("/"), question mark ("?"), or number sign ("#") character, or by the end of the URI.''

  Note: Appendix A lists this rule at position 8, after its users @{text hier_part}, @{text relative_part}; it is defined here, before use.
\<close>

definition authority :: abnf where
  \<open>authority =
    Opt (userinfo \<odot> ci ''@'') \<odot> host \<odot> Opt (ci '':'' \<odot> port)\<close>

text \<open>
  RFC 3986 \<section>3 Syntax Components; Appendix A (position 2 of 36)

  @{verbatim \<open>hier-part     = "//" authority path-abempty\<close>}
  @{verbatim \<open>              / path-absolute\<close>}
  @{verbatim \<open>              / path-rootless\<close>}
  @{verbatim \<open>              / path-empty\<close>}

  Context: ``The scheme and path components are required, though the path may be empty (no characters). When authority is present, the path must either be empty or begin with a slash ("/") character. When authority is not present, the path cannot begin with two slash characters ("//"). These restrictions result in five different ABNF rules for a path (Section 3.3), only one of which will match any given URI reference.''

  Note: Appendix A lists this rule at position 2, after its user @{text URI}; it is defined here, before use.
\<close>

definition hier_part :: abnf where
  \<open>hier_part =
    ci ''//'' \<odot> authority \<odot> path_abempty \<oplus>
    path_absolute \<oplus>
    path_rootless \<oplus>
    path_empty\<close>

text \<open>
  RFC 3986 \<section>4.2 Relative Reference; Appendix A (position 6 of 36)

  @{verbatim \<open>relative-part = "//" authority path-abempty\<close>}
  @{verbatim \<open>              / path-absolute\<close>}
  @{verbatim \<open>              / path-noscheme\<close>}
  @{verbatim \<open>              / path-empty\<close>}

  Context: ``A relative reference that begins with two slash characters is termed a network-path reference; such references are rarely used. A relative reference that begins with a single slash character is termed an absolute-path reference. A relative reference that does not begin with a slash character is termed a relative-path reference.''
  Context: ``A path segment that contains a colon character (e.g., "this:that") cannot be used as the first segment of a relative-path reference, as it would be mistaken for a scheme name. Such a segment must be preceded by a dot-segment (e.g., "./this:that") to make a relative-path reference.''

  Note: Appendix A lists this rule at position 6, after its user @{text relative_ref}; it is defined here, before use.
\<close>

definition relative_part :: abnf where
  \<open>relative_part =
    ci ''//'' \<odot> authority \<odot> path_abempty \<oplus>
    path_absolute \<oplus>
    path_noscheme \<oplus>
    path_empty\<close>

text \<open>
  RFC 3986 \<section>3 Syntax Components; Appendix A (position 1 of 36)

  @{verbatim \<open>URI           = scheme ":" hier-part [ "?" query ] [ "#" fragment ]\<close>}

  Context: ``The generic URI syntax consists of a hierarchical sequence of components referred to as the scheme, authority, path, query, and fragment.''
\<close>

definition URI :: abnf where
  \<open>URI =
    scheme \<odot> ci '':'' \<odot> hier_part \<odot> Opt (ci ''?'' \<odot> query) \<odot> Opt (ci ''#'' \<odot> fragment)\<close>

text \<open>
  RFC 3986 \<section>4.2 Relative Reference; Appendix A (position 5 of 36)

  @{verbatim \<open>relative-ref  = relative-part [ "?" query ] [ "#" fragment ]\<close>}

  Note: Appendix A lists this rule at position 5, after its user @{text URI_reference}; it is defined here, before use.
\<close>

definition relative_ref :: abnf where
  \<open>relative_ref =
    relative_part \<odot> Opt (ci ''?'' \<odot> query) \<odot> Opt (ci ''#'' \<odot> fragment)\<close>

text \<open>
  RFC 3986 \<section>4.1 URI Reference; Appendix A (position 3 of 36)

  @{verbatim \<open>URI-reference = URI / relative-ref\<close>}

  Context: ``A URI-reference is either a URI or a relative reference. If the URI-reference's prefix does not match the syntax of a scheme followed by its colon separator, then the URI-reference is a relative reference.''

  Note: the RFC's "first-match-wins" rule only disambiguates parsing; as a language a URI-reference is any string matching @{text URI} or @{text relative_ref}.
\<close>

definition URI_reference :: abnf where
  \<open>URI_reference =
    URI \<oplus>
    relative_ref\<close>

text \<open>
  RFC 3986 \<section>4.3 Absolute URI; Appendix A (position 4 of 36)

  @{verbatim \<open>absolute-URI  = scheme ":" hier-part [ "?" query ]\<close>}

  Context: ``Some protocol elements allow only the absolute form of a URI without a fragment identifier.''
\<close>

definition absolute_URI :: abnf where
  \<open>absolute_URI =
    scheme \<odot> ci '':'' \<odot> hier_part \<odot> Opt (ci ''?'' \<odot> query)\<close>

section \<open>Examples\<close>

text \<open>Boundary examples, positive and negative. Strings of RFC 3986 itself are quoted where the RFC gives them.\<close>

text \<open>pct_encoded needs exactly two hex digits after the percent sign; the RFC example @{verbatim \<open>%20\<close>} is the encoding of SP.\<close>

lemma \<open>''%20'' \<in> lang pct_encoded\<close>
  and \<open>''%2F'' \<in> lang pct_encoded\<close>
  and \<open>''%2f'' \<in> lang pct_encoded\<close>
  and \<open>''%aB'' \<in> lang pct_encoded\<close>
  and \<open>''%00'' \<in> lang pct_encoded\<close>
  and \<open>''%FF'' \<in> lang pct_encoded\<close>
  and \<open>''%zz'' \<notin> lang pct_encoded\<close>
  and \<open>''%'' \<notin> lang pct_encoded\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''%2'' \<notin> lang pct_encoded\<close>
  and \<open>''%2g'' \<notin> lang pct_encoded\<close>
  and \<open>''20'' \<notin> lang pct_encoded\<close>
  and \<open>''%%20'' \<notin> lang pct_encoded\<close>
  and \<open>''%20%'' \<notin> lang pct_encoded\<close>
  and \<open>'' %20'' \<notin> lang pct_encoded\<close>
  and \<open>''%20 '' \<notin> lang pct_encoded\<close>
  and \<open>(''%'' @ [CHR 0xE9] @ ''20'') \<notin> lang pct_encoded\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>'''' \<notin> lang pct_encoded\<close>
  by (subst lang_iff_rm, eval)+


text \<open>unreserved: letters, digits and @{verbatim \<open>-._~\<close>}.\<close>

lemma \<open>''a'' \<in> lang unreserved\<close>
  and \<open>''Z'' \<in> lang unreserved\<close>
  and \<open>''0'' \<in> lang unreserved\<close>
  and \<open>''9'' \<in> lang unreserved\<close>
  and \<open>''-'' \<in> lang unreserved\<close>
  and \<open>''.'' \<in> lang unreserved\<close>
  and \<open>''_'' \<in> lang unreserved\<close>
  and \<open>''~'' \<in> lang unreserved\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''!'' \<notin> lang unreserved\<close>
  and \<open>''%'' \<notin> lang unreserved\<close>
  and \<open>'' '' \<notin> lang unreserved\<close>
  and \<open>''/'' \<notin> lang unreserved\<close>
  and \<open>''`'' \<notin> lang unreserved\<close>
  and \<open>[CHR 0x80] \<notin> lang unreserved\<close>
  and \<open>'''' \<notin> lang unreserved\<close>
  and \<open>''ab'' \<notin> lang unreserved\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'':'' \<in> lang gen_delims\<close>
  and \<open>''/'' \<in> lang gen_delims\<close>
  and \<open>''?'' \<in> lang gen_delims\<close>
  and \<open>''#'' \<in> lang gen_delims\<close>
  and \<open>''['' \<in> lang gen_delims\<close>
  and \<open>'']'' \<in> lang gen_delims\<close>
  and \<open>''@'' \<in> lang gen_delims\<close>
  and \<open>''!'' \<notin> lang gen_delims\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''%'' \<notin> lang gen_delims\<close>
  and \<open>''a'' \<notin> lang gen_delims\<close>
  and \<open>'''' \<notin> lang gen_delims\<close>
  and \<open>'':/'' \<notin> lang gen_delims\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''!'' \<in> lang sub_delims\<close>
  and \<open>''$'' \<in> lang sub_delims\<close>
  and \<open>''&'' \<in> lang sub_delims\<close>
  and \<open>[CHR 0x27] \<in> lang sub_delims\<close>
  and \<open>''('' \<in> lang sub_delims\<close>
  and \<open>'')'' \<in> lang sub_delims\<close>
  and \<open>''*'' \<in> lang sub_delims\<close>
  and \<open>''+'' \<in> lang sub_delims\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>'','' \<in> lang sub_delims\<close>
  and \<open>'';'' \<in> lang sub_delims\<close>
  and \<open>''='' \<in> lang sub_delims\<close>
  and \<open>'':'' \<notin> lang sub_delims\<close>
  and \<open>''/'' \<notin> lang sub_delims\<close>
  and \<open>''a'' \<notin> lang sub_delims\<close>
  and \<open>''%'' \<notin> lang sub_delims\<close>
  and \<open>'''' \<notin> lang sub_delims\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''!!'' \<notin> lang sub_delims\<close>
  and \<open>''"'' \<notin> lang sub_delims\<close>
  and \<open>''#'' \<notin> lang sub_delims\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'':'' \<in> lang reserved\<close>
  and \<open>''/'' \<in> lang reserved\<close>
  and \<open>''?'' \<in> lang reserved\<close>
  and \<open>''#'' \<in> lang reserved\<close>
  and \<open>''['' \<in> lang reserved\<close>
  and \<open>'']'' \<in> lang reserved\<close>
  and \<open>''@'' \<in> lang reserved\<close>
  and \<open>''!'' \<in> lang reserved\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''$'' \<in> lang reserved\<close>
  and \<open>''&'' \<in> lang reserved\<close>
  and \<open>[CHR 0x27] \<in> lang reserved\<close>
  and \<open>''('' \<in> lang reserved\<close>
  and \<open>'')'' \<in> lang reserved\<close>
  and \<open>''*'' \<in> lang reserved\<close>
  and \<open>''+'' \<in> lang reserved\<close>
  and \<open>'','' \<in> lang reserved\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>'';'' \<in> lang reserved\<close>
  and \<open>''='' \<in> lang reserved\<close>
  and \<open>''a'' \<notin> lang reserved\<close>
  and \<open>''-'' \<notin> lang reserved\<close>
  and \<open>''%'' \<notin> lang reserved\<close>
  and \<open>'' '' \<notin> lang reserved\<close>
  and \<open>'''' \<notin> lang reserved\<close>
  by (subst lang_iff_rm, eval)+


text \<open>pchar excludes the path/query delimiters.\<close>

lemma \<open>''a'' \<in> lang pchar\<close>
  and \<open>'':'' \<in> lang pchar\<close>
  and \<open>''@'' \<in> lang pchar\<close>
  and \<open>[CHR 0x27] \<in> lang pchar\<close>
  and \<open>''%41'' \<in> lang pchar\<close>
  and \<open>''~'' \<in> lang pchar\<close>
  and \<open>''-'' \<in> lang pchar\<close>
  and \<open>''/'' \<notin> lang pchar\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''?'' \<notin> lang pchar\<close>
  and \<open>''#'' \<notin> lang pchar\<close>
  and \<open>''%'' \<notin> lang pchar\<close>
  and \<open>''%4'' \<notin> lang pchar\<close>
  and \<open>''['' \<notin> lang pchar\<close>
  and \<open>'']'' \<notin> lang pchar\<close>
  and \<open>'' '' \<notin> lang pchar\<close>
  and \<open>'''' \<notin> lang pchar\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang segment\<close>
  and \<open>''a'' \<in> lang segment\<close>
  and \<open>''a%20b:@'' \<in> lang segment\<close>
  and \<open>''a=b;c'' \<in> lang segment\<close>
  and \<open>''..'' \<in> lang segment\<close>
  and \<open>''.'' \<in> lang segment\<close>
  and \<open>''a/b'' \<notin> lang segment\<close>
  and \<open>''a?b'' \<notin> lang segment\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a#b'' \<notin> lang segment\<close>
  and \<open>''a b'' \<notin> lang segment\<close>
  and \<open>''%zz'' \<notin> lang segment\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''a'' \<in> lang segment_nz\<close>
  and \<open>''%20'' \<in> lang segment_nz\<close>
  and \<open>'':'' \<in> lang segment_nz\<close>
  and \<open>'''' \<notin> lang segment_nz\<close>
  and \<open>''/'' \<notin> lang segment_nz\<close>
  and \<open>''a/'' \<notin> lang segment_nz\<close>
  by (subst lang_iff_rm, eval)+


text \<open>segment_nz_nc: non-empty, without a colon (a percent-encoded colon @{verbatim \<open>%3A\<close>} is fine).\<close>

lemma \<open>''a'' \<in> lang segment_nz_nc\<close>
  and \<open>''a@b'' \<in> lang segment_nz_nc\<close>
  and \<open>''.'' \<in> lang segment_nz_nc\<close>
  and \<open>''%3A'' \<in> lang segment_nz_nc\<close>
  and \<open>'''' \<notin> lang segment_nz_nc\<close>
  and \<open>''a:b'' \<notin> lang segment_nz_nc\<close>
  and \<open>'':'' \<notin> lang segment_nz_nc\<close>
  and \<open>''a/b'' \<notin> lang segment_nz_nc\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang path_abempty\<close>
  and \<open>''/'' \<in> lang path_abempty\<close>
  and \<open>''/a/b'' \<in> lang path_abempty\<close>
  and \<open>''//'' \<in> lang path_abempty\<close>
  and \<open>''/a//b/'' \<in> lang path_abempty\<close>
  and \<open>''/a/b/c.txt'' \<in> lang path_abempty\<close>
  and \<open>''a'' \<notin> lang path_abempty\<close>
  and \<open>''a/b'' \<notin> lang path_abempty\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''/a?b'' \<notin> lang path_abempty\<close>
  and \<open>''/a b'' \<notin> lang path_abempty\<close>
  and \<open>''/a#b'' \<notin> lang path_abempty\<close>
  by (subst lang_iff_rm, eval)+


text \<open>path_absolute does not allow a path beginning with @{verbatim \<open>//\<close>}.\<close>

lemma \<open>''/'' \<in> lang path_absolute\<close>
  and \<open>''/a'' \<in> lang path_absolute\<close>
  and \<open>''/a/b'' \<in> lang path_absolute\<close>
  and \<open>''/a/'' \<in> lang path_absolute\<close>
  and \<open>''/a//b'' \<in> lang path_absolute\<close>
  and \<open>'''' \<notin> lang path_absolute\<close>
  and \<open>''//'' \<notin> lang path_absolute\<close>
  and \<open>''//a'' \<notin> lang path_absolute\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a'' \<notin> lang path_absolute\<close>
  and \<open>''/a b'' \<notin> lang path_absolute\<close>
  by (subst lang_iff_rm, eval)+


text \<open>path_noscheme: the first segment has no colon (RFC 3986 \<section>4.2: @{verbatim \<open>this:that\<close>} needs the @{verbatim \<open>./\<close>} prefix).\<close>

lemma \<open>''a'' \<in> lang path_noscheme\<close>
  and \<open>''a/b'' \<in> lang path_noscheme\<close>
  and \<open>''./this:that'' \<in> lang path_noscheme\<close>
  and \<open>''.'' \<in> lang path_noscheme\<close>
  and \<open>''a/'' \<in> lang path_noscheme\<close>
  and \<open>''a/b:c'' \<in> lang path_noscheme\<close>
  and \<open>'''' \<notin> lang path_noscheme\<close>
  and \<open>''this:that'' \<notin> lang path_noscheme\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''/a'' \<notin> lang path_noscheme\<close>
  and \<open>'':'' \<notin> lang path_noscheme\<close>
  and \<open>'':a'' \<notin> lang path_noscheme\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''a'' \<in> lang path_rootless\<close>
  and \<open>''a:b'' \<in> lang path_rootless\<close>
  and \<open>''a/b'' \<in> lang path_rootless\<close>
  and \<open>''a/'' \<in> lang path_rootless\<close>
  and \<open>'':'' \<in> lang path_rootless\<close>
  and \<open>'''' \<notin> lang path_rootless\<close>
  and \<open>''/a'' \<notin> lang path_rootless\<close>
  and \<open>''//'' \<notin> lang path_rootless\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''/'' \<notin> lang path_rootless\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang path_empty\<close>
  and \<open>''a'' \<notin> lang path_empty\<close>
  and \<open>''/'' \<notin> lang path_empty\<close>
  and \<open>'' '' \<notin> lang path_empty\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang path\<close>
  and \<open>''/'' \<in> lang path\<close>
  and \<open>''a'' \<in> lang path\<close>
  and \<open>''/a/b'' \<in> lang path\<close>
  and \<open>''a:b'' \<in> lang path\<close>
  and \<open>''./this:that'' \<in> lang path\<close>
  and \<open>''//'' \<in> lang path\<close>
  and \<open>''a b'' \<notin> lang path\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''/a?b'' \<notin> lang path\<close>
  and \<open>''?'' \<notin> lang path\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang query\<close>
  and \<open>''name=ferret'' \<in> lang query\<close>
  and \<open>''a/b?c'' \<in> lang query\<close>
  and \<open>''a=%20b'' \<in> lang query\<close>
  and \<open>''a+b&c=d'' \<in> lang query\<close>
  and \<open>[CHR 0x27] \<in> lang query\<close>
  and \<open>''a#b'' \<notin> lang query\<close>
  and \<open>''a b'' \<notin> lang query\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''%zz'' \<notin> lang query\<close>
  and \<open>''%'' \<notin> lang query\<close>
  and \<open>''a[b'' \<notin> lang query\<close>
  and \<open>''a]'' \<notin> lang query\<close>
  and \<open>[CHR 0x80] \<notin> lang query\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang fragment\<close>
  and \<open>''nose'' \<in> lang fragment\<close>
  and \<open>''Related'' \<in> lang fragment\<close>
  and \<open>''a/b?c'' \<in> lang fragment\<close>
  and \<open>''%41'' \<in> lang fragment\<close>
  and \<open>''a#b'' \<notin> lang fragment\<close>
  and \<open>''a b'' \<notin> lang fragment\<close>
  and \<open>''%zz'' \<notin> lang fragment\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''#'' \<notin> lang fragment\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''http'' \<in> lang scheme\<close>
  and \<open>''a'' \<in> lang scheme\<close>
  and \<open>''a+b-c.d'' \<in> lang scheme\<close>
  and \<open>''HTTP'' \<in> lang scheme\<close>
  and \<open>''x1'' \<in> lang scheme\<close>
  and \<open>''urn'' \<in> lang scheme\<close>
  and \<open>''mailto'' \<in> lang scheme\<close>
  and \<open>'''' \<notin> lang scheme\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''1a'' \<notin> lang scheme\<close>
  and \<open>''-a'' \<notin> lang scheme\<close>
  and \<open>''+a'' \<notin> lang scheme\<close>
  and \<open>''a_b'' \<notin> lang scheme\<close>
  and \<open>''a b'' \<notin> lang scheme\<close>
  and \<open>''a:'' \<notin> lang scheme\<close>
  and \<open>[CHR 0xE9] \<notin> lang scheme\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang userinfo\<close>
  and \<open>''user'' \<in> lang userinfo\<close>
  and \<open>''user:pass'' \<in> lang userinfo\<close>
  and \<open>''a%40b'' \<in> lang userinfo\<close>
  and \<open>''a;b=c'' \<in> lang userinfo\<close>
  and \<open>''@'' \<notin> lang userinfo\<close>
  and \<open>''a@b'' \<notin> lang userinfo\<close>
  and \<open>''a b'' \<notin> lang userinfo\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''a/b'' \<notin> lang userinfo\<close>
  and \<open>''['' \<notin> lang userinfo\<close>
  and \<open>''a%zz'' \<notin> lang userinfo\<close>
  and \<open>''?'' \<notin> lang userinfo\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang port\<close>
  and \<open>''80'' \<in> lang port\<close>
  and \<open>''8080'' \<in> lang port\<close>
  and \<open>''0'' \<in> lang port\<close>
  and \<open>''007'' \<in> lang port\<close>
  and \<open>''99999999999999999999'' \<in> lang port\<close>
  and \<open>'' 80'' \<notin> lang port\<close>
  and \<open>''80a'' \<notin> lang port\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''-1'' \<notin> lang port\<close>
  and \<open>'':80'' \<notin> lang port\<close>
  and \<open>''8 0'' \<notin> lang port\<close>
  and \<open>''+1'' \<notin> lang port\<close>
  by (subst lang_iff_rm, eval)+


text \<open>dec_octet: 0..255 without leading zeros.\<close>

lemma \<open>''0'' \<in> lang dec_octet\<close>
  and \<open>''9'' \<in> lang dec_octet\<close>
  and \<open>''10'' \<in> lang dec_octet\<close>
  and \<open>''99'' \<in> lang dec_octet\<close>
  and \<open>''100'' \<in> lang dec_octet\<close>
  and \<open>''199'' \<in> lang dec_octet\<close>
  and \<open>''200'' \<in> lang dec_octet\<close>
  and \<open>''249'' \<in> lang dec_octet\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''250'' \<in> lang dec_octet\<close>
  and \<open>''255'' \<in> lang dec_octet\<close>
  and \<open>''256'' \<notin> lang dec_octet\<close>
  and \<open>''260'' \<notin> lang dec_octet\<close>
  and \<open>''300'' \<notin> lang dec_octet\<close>
  and \<open>''00'' \<notin> lang dec_octet\<close>
  and \<open>''01'' \<notin> lang dec_octet\<close>
  and \<open>''09'' \<notin> lang dec_octet\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''000'' \<notin> lang dec_octet\<close>
  and \<open>''1000'' \<notin> lang dec_octet\<close>
  and \<open>'''' \<notin> lang dec_octet\<close>
  and \<open>''a'' \<notin> lang dec_octet\<close>
  and \<open>''-1'' \<notin> lang dec_octet\<close>
  and \<open>''25a'' \<notin> lang dec_octet\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''0'' \<in> lang h16\<close>
  and \<open>''a'' \<in> lang h16\<close>
  and \<open>''ABCD'' \<in> lang h16\<close>
  and \<open>''1234'' \<in> lang h16\<close>
  and \<open>''fF'' \<in> lang h16\<close>
  and \<open>''00'' \<in> lang h16\<close>
  and \<open>'''' \<notin> lang h16\<close>
  and \<open>''12345'' \<notin> lang h16\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''g'' \<notin> lang h16\<close>
  and \<open>''-1'' \<notin> lang h16\<close>
  and \<open>'':'' \<notin> lang h16\<close>
  and \<open>''1:2'' \<notin> lang h16\<close>
  by (subst lang_iff_rm, eval)+


text \<open>IPv4address: @{verbatim \<open>256.1.1.1\<close>} and @{verbatim \<open>01.2.3.4\<close>} are not IPv4 addresses (but are @{text reg_name}s, see below).\<close>

lemma \<open>''0.0.0.0'' \<in> lang IPv4address\<close>
  and \<open>''255.255.255.255'' \<in> lang IPv4address\<close>
  and \<open>''192.0.2.16'' \<in> lang IPv4address\<close>
  and \<open>''127.0.0.1'' \<in> lang IPv4address\<close>
  and \<open>''10.100.200.249'' \<in> lang IPv4address\<close>
  and \<open>''256.1.1.1'' \<notin> lang IPv4address\<close>
  and \<open>''1.2.3'' \<notin> lang IPv4address\<close>
  and \<open>''1.2.3.4.5'' \<notin> lang IPv4address\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''01.2.3.4'' \<notin> lang IPv4address\<close>
  and \<open>''1.2.3.256'' \<notin> lang IPv4address\<close>
  and \<open>''1.2.3.'' \<notin> lang IPv4address\<close>
  and \<open>''.1.2.3'' \<notin> lang IPv4address\<close>
  and \<open>''1..2.3'' \<notin> lang IPv4address\<close>
  and \<open>''a.b.c.d'' \<notin> lang IPv4address\<close>
  and \<open>''1.2.3.04'' \<notin> lang IPv4address\<close>
  and \<open>'''' \<notin> lang IPv4address\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''1.2.3.4 '' \<notin> lang IPv4address\<close>
  by (subst lang_iff_rm, eval)+


text \<open>IPv6address: each of the nine alternatives, and the boundaries between them.\<close>

lemma \<open>''1:2:3:4:5:6:7:8'' \<in> lang IPv6address\<close>
  and \<open>''1:2:3:4:5:6:1.2.3.4'' \<in> lang IPv6address\<close>
  and \<open>''::1:2:3:4:5:6:7'' \<in> lang IPv6address\<close>
  and \<open>''1::2:3:4:5:6:7'' \<in> lang IPv6address\<close>
  and \<open>''::1'' \<in> lang IPv6address\<close>
  and \<open>''::'' \<in> lang IPv6address\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''1::'' \<in> lang IPv6address\<close>
  and \<open>''2001:db8::7'' \<in> lang IPv6address\<close>
  and \<open>''1:2:3:4:5:6:7::'' \<in> lang IPv6address\<close>
  and \<open>''::ffff:192.0.2.128'' \<in> lang IPv6address\<close>
  and \<open>''1::1.2.3.4'' \<in> lang IPv6address\<close>
  and \<open>''FE80::1'' \<in> lang IPv6address\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''1:2::3:4:5:6:7'' \<in> lang IPv6address\<close>
  and \<open>''1:2:3::4:5:6:7'' \<in> lang IPv6address\<close>
  and \<open>''1:2:3:4:5::6:7'' \<in> lang IPv6address\<close>
  and \<open>''1:2:3:4:5:6::7'' \<in> lang IPv6address\<close>
  and \<open>''1:2:3:4:5::1.2.3.4'' \<in> lang IPv6address\<close>
  and \<open>''abcd:EF01::'' \<in> lang IPv6address\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''0:0:0:0:0:0:0:1'' \<in> lang IPv6address\<close>
  and \<open>'''' \<notin> lang IPv6address\<close>
  and \<open>'':'' \<notin> lang IPv6address\<close>
  and \<open>'':::'' \<notin> lang IPv6address\<close>
  and \<open>''1::2::3'' \<notin> lang IPv6address\<close>
  and \<open>''1:2:3:4:5:6:7'' \<notin> lang IPv6address\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''1:2:3:4:5:6:7:8:9'' \<notin> lang IPv6address\<close>
  and \<open>''12345::'' \<notin> lang IPv6address\<close>
  and \<open>''1:2:3:4:5:6:7:8::'' \<notin> lang IPv6address\<close>
  and \<open>''::1:2:3:4:5:6:7:8'' \<notin> lang IPv6address\<close>
  and \<open>''g::1'' \<notin> lang IPv6address\<close>
  and \<open>''1:2'' \<notin> lang IPv6address\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''::1.2.3'' \<notin> lang IPv6address\<close>
  and \<open>''::256.1.1.1'' \<notin> lang IPv6address\<close>
  and \<open>'':1::2'' \<notin> lang IPv6address\<close>
  and \<open>''1::2:3:4:5:6:7:8'' \<notin> lang IPv6address\<close>
  and \<open>''1:2:3:4:5:6:7::8'' \<notin> lang IPv6address\<close>
  and \<open>''fe80::1%25eth0'' \<notin> lang IPv6address\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''::1.2.3.4:5'' \<notin> lang IPv6address\<close>
  and \<open>''1.2.3.4'' \<notin> lang IPv6address\<close>
  and \<open>''1:2:3:4:5:6:7:'' \<notin> lang IPv6address\<close>
  and \<open>''::1 '' \<notin> lang IPv6address\<close>
  and \<open>''1:::2'' \<notin> lang IPv6address\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''1:2'' \<in> lang ls32\<close>
  and \<open>''a:b'' \<in> lang ls32\<close>
  and \<open>''1.2.3.4'' \<in> lang ls32\<close>
  and \<open>''0:0'' \<in> lang ls32\<close>
  and \<open>''1'' \<notin> lang ls32\<close>
  and \<open>''1:2:3'' \<notin> lang ls32\<close>
  and \<open>''256.1.1.1'' \<notin> lang ls32\<close>
  and \<open>'''' \<notin> lang ls32\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''1:'' \<notin> lang ls32\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''v1.a'' \<in> lang IPvFuture\<close>
  and \<open>''vF.x:y'' \<in> lang IPvFuture\<close>
  and \<open>''V9.~'' \<in> lang IPvFuture\<close>
  and \<open>''v1a2.b'' \<in> lang IPvFuture\<close>
  and \<open>''v123.fe80'' \<in> lang IPvFuture\<close>
  and \<open>''v.a'' \<notin> lang IPvFuture\<close>
  and \<open>''v1.'' \<notin> lang IPvFuture\<close>
  and \<open>''v1'' \<notin> lang IPvFuture\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''x1.a'' \<notin> lang IPvFuture\<close>
  and \<open>''v1.a b'' \<notin> lang IPvFuture\<close>
  and \<open>''vg.a'' \<notin> lang IPvFuture\<close>
  and \<open>''1.a'' \<notin> lang IPvFuture\<close>
  and \<open>''v1.a/'' \<notin> lang IPvFuture\<close>
  by (subst lang_iff_rm, eval)+


text \<open>IP_literal: the RFC example host @{verbatim \<open>[2001:db8::7]\<close>} (\<section>1.1.2, ldap URI); @{verbatim \<open>[::1]\<close>}; @{verbatim \<open>[1::2::3]\<close>} has two elisions.\<close>

lemma \<open>''[::1]'' \<in> lang IP_literal\<close>
  and \<open>''[2001:db8::7]'' \<in> lang IP_literal\<close>
  and \<open>''[v1.fe80]'' \<in> lang IP_literal\<close>
  and \<open>''[::]'' \<in> lang IP_literal\<close>
  and \<open>''[1:2:3:4:5:6:1.2.3.4]'' \<in> lang IP_literal\<close>
  and \<open>''::1'' \<notin> lang IP_literal\<close>
  and \<open>''[::1'' \<notin> lang IP_literal\<close>
  and \<open>''::1]'' \<notin> lang IP_literal\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''[]'' \<notin> lang IP_literal\<close>
  and \<open>''[1::2::3]'' \<notin> lang IP_literal\<close>
  and \<open>''[[::1]]'' \<notin> lang IP_literal\<close>
  and \<open>''[::1]x'' \<notin> lang IP_literal\<close>
  and \<open>''[1.2.3.4]'' \<notin> lang IP_literal\<close>
  and \<open>''[fe80::1%25eth0]'' \<notin> lang IP_literal\<close>
  and \<open>''[ ::1]'' \<notin> lang IP_literal\<close>
  and \<open>'''' \<notin> lang IP_literal\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>'''' \<in> lang reg_name\<close>
  and \<open>''example.org'' \<in> lang reg_name\<close>
  and \<open>''EXAMPLE'' \<in> lang reg_name\<close>
  and \<open>''a-b_c~d.e'' \<in> lang reg_name\<close>
  and \<open>''a%20b'' \<in> lang reg_name\<close>
  and \<open>(''!$&'' @ [CHR 0x27] @ ''()*+,;='') \<in> lang reg_name\<close>
  and \<open>''256.1.1.1'' \<in> lang reg_name\<close>
  and \<open>''www.ietf.org'' \<in> lang reg_name\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''1.2.3'' \<in> lang reg_name\<close>
  and \<open>''a b'' \<notin> lang reg_name\<close>
  and \<open>''a%zz'' \<notin> lang reg_name\<close>
  and \<open>''a%2'' \<notin> lang reg_name\<close>
  and \<open>''a%'' \<notin> lang reg_name\<close>
  and \<open>''a:b'' \<notin> lang reg_name\<close>
  and \<open>''a/b'' \<notin> lang reg_name\<close>
  and \<open>''a@b'' \<notin> lang reg_name\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''['' \<notin> lang reg_name\<close>
  and \<open>''a?b'' \<notin> lang reg_name\<close>
  and \<open>''a#b'' \<notin> lang reg_name\<close>
  and \<open>[CHR 0x80] \<notin> lang reg_name\<close>
  and \<open>'']'' \<notin> lang reg_name\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''[::1]'' \<in> lang host\<close>
  and \<open>''192.0.2.1'' \<in> lang host\<close>
  and \<open>''example.org'' \<in> lang host\<close>
  and \<open>''256.1.1.1'' \<in> lang host\<close>
  and \<open>'''' \<in> lang host\<close>
  and \<open>''[v1.x]'' \<in> lang host\<close>
  and \<open>''localhost'' \<in> lang host\<close>
  and \<open>''a.b.c.d.e'' \<in> lang host\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''[::1'' \<notin> lang host\<close>
  and \<open>''1.2.3.4:80'' \<notin> lang host\<close>
  and \<open>''a b'' \<notin> lang host\<close>
  and \<open>''[1.2.3.4]'' \<notin> lang host\<close>
  and \<open>'':80'' \<notin> lang host\<close>
  and \<open>''a@b'' \<notin> lang host\<close>
  and \<open>''a/b'' \<notin> lang host\<close>
  by (subst lang_iff_rm, eval)+


text \<open>authority: optional userinfo, host, optional port. The empty string is an authority (empty reg-name); @{verbatim \<open>a@b@c\<close>} has two userinfo delimiters.\<close>

lemma \<open>''example.org'' \<in> lang authority\<close>
  and \<open>''example.org:8080'' \<in> lang authority\<close>
  and \<open>''user@example.org'' \<in> lang authority\<close>
  and \<open>''user:pw@example.org:80'' \<in> lang authority\<close>
  and \<open>''[::1]:80'' \<in> lang authority\<close>
  and \<open>''[2001:db8::7]'' \<in> lang authority\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''192.0.2.16:80'' \<in> lang authority\<close>
  and \<open>'''' \<in> lang authority\<close>
  and \<open>''example.org:'' \<in> lang authority\<close>
  and \<open>''@example.org'' \<in> lang authority\<close>
  and \<open>'':80'' \<in> lang authority\<close>
  and \<open>''www.example.com'' \<in> lang authority\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''ftp.is.co.za'' \<in> lang authority\<close>
  and \<open>''John.Doe@example.com'' \<in> lang authority\<close>
  and \<open>''%41%42'' \<in> lang authority\<close>
  and \<open>''a:b@c:1'' \<in> lang authority\<close>
  and \<open>''a@b@c'' \<notin> lang authority\<close>
  and \<open>''example.org:80:80'' \<notin> lang authority\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''[::1'' \<notin> lang authority\<close>
  and \<open>''a b'' \<notin> lang authority\<close>
  and \<open>''example.org/'' \<notin> lang authority\<close>
  and \<open>''[::1]80'' \<notin> lang authority\<close>
  and \<open>''example.org:80a'' \<notin> lang authority\<close>
  and \<open>''a/b@c'' \<notin> lang authority\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''[::1]:80:'' \<notin> lang authority\<close>
  and \<open>''exa mple'' \<notin> lang authority\<close>
  and \<open>''?'' \<notin> lang authority\<close>
  and \<open>''#'' \<notin> lang authority\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''//example.com:8042/over/there'' \<in> lang hier_part\<close>
  and \<open>''/over/there'' \<in> lang hier_part\<close>
  and \<open>''info'' \<in> lang hier_part\<close>
  and \<open>'''' \<in> lang hier_part\<close>
  and \<open>''//a'' \<in> lang hier_part\<close>
  and \<open>''//'' \<in> lang hier_part\<close>
  and \<open>''//a/'' \<in> lang hier_part\<close>
  and \<open>''a:b'' \<in> lang hier_part\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''/'' \<in> lang hier_part\<close>
  and \<open>''example:animal:ferret:nose'' \<in> lang hier_part\<close>
  and \<open>''//a b'' \<notin> lang hier_part\<close>
  and \<open>''/ a'' \<notin> lang hier_part\<close>
  and \<open>''//a?b'' \<notin> lang hier_part\<close>
  and \<open>''//a#b'' \<notin> lang hier_part\<close>
  and \<open>''?'' \<notin> lang hier_part\<close>
  by (subst lang_iff_rm, eval)+


lemma \<open>''//a/b'' \<in> lang relative_part\<close>
  and \<open>''/a'' \<in> lang relative_part\<close>
  and \<open>''a/b'' \<in> lang relative_part\<close>
  and \<open>'''' \<in> lang relative_part\<close>
  and \<open>''//'' \<in> lang relative_part\<close>
  and \<open>''./this:that'' \<in> lang relative_part\<close>
  and \<open>''g;x'' \<in> lang relative_part\<close>
  and \<open>''a:b'' \<notin> lang relative_part\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''//a?b'' \<notin> lang relative_part\<close>
  and \<open>'':'' \<notin> lang relative_part\<close>
  and \<open>''this:that'' \<notin> lang relative_part\<close>
  and \<open>''//a b'' \<notin> lang relative_part\<close>
  by (subst lang_iff_rm, eval)+


text \<open>relative_ref: the normal examples of RFC 3986 \<section>5.4.1 (all relative references), and the colon restriction of \<section>4.2.\<close>

lemma \<open>''g'' \<in> lang relative_ref\<close>
  and \<open>''./g'' \<in> lang relative_ref\<close>
  and \<open>''g/'' \<in> lang relative_ref\<close>
  and \<open>''/g'' \<in> lang relative_ref\<close>
  and \<open>''//g'' \<in> lang relative_ref\<close>
  and \<open>''?y'' \<in> lang relative_ref\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''g?y'' \<in> lang relative_ref\<close>
  and \<open>''#s'' \<in> lang relative_ref\<close>
  and \<open>''g?y#s'' \<in> lang relative_ref\<close>
  and \<open>'';x'' \<in> lang relative_ref\<close>
  and \<open>''g;x'' \<in> lang relative_ref\<close>
  and \<open>''g;x?y#s'' \<in> lang relative_ref\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>'''' \<in> lang relative_ref\<close>
  and \<open>''.'' \<in> lang relative_ref\<close>
  and \<open>''./'' \<in> lang relative_ref\<close>
  and \<open>''..'' \<in> lang relative_ref\<close>
  and \<open>''../'' \<in> lang relative_ref\<close>
  and \<open>''../g'' \<in> lang relative_ref\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''../..'' \<in> lang relative_ref\<close>
  and \<open>''../../'' \<in> lang relative_ref\<close>
  and \<open>''../../g'' \<in> lang relative_ref\<close>
  and \<open>''./this:that'' \<in> lang relative_ref\<close>
  and \<open>''?#'' \<in> lang relative_ref\<close>
  and \<open>''this:that'' \<notin> lang relative_ref\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''g:h'' \<notin> lang relative_ref\<close>
  and \<open>'':'' \<notin> lang relative_ref\<close>
  and \<open>''a b'' \<notin> lang relative_ref\<close>
  and \<open>''g?y?z#s#t'' \<notin> lang relative_ref\<close>
  and \<open>''#%'' \<notin> lang relative_ref\<close>
  and \<open>''g#s#t'' \<notin> lang relative_ref\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''g:?y'' \<notin> lang relative_ref\<close>
  by (subst lang_iff_rm, eval)+


text \<open>URI: the example URIs of RFC 3986 \<section>1.1.2 and \<section>3, then boundary cases.\<close>

lemma \<open>''foo://example.com:8042/over/there?name=ferret#nose'' \<in> lang URI\<close>
  and \<open>''urn:example:animal:ferret:nose'' \<in> lang URI\<close>
  and \<open>''ftp://ftp.is.co.za/rfc/rfc1808.txt'' \<in> lang URI\<close>
  and \<open>''http://www.ietf.org/rfc/rfc2396.txt'' \<in> lang URI\<close>
  and \<open>''ldap://[2001:db8::7]/c=GB?objectClass?one'' \<in> lang URI\<close>
  and \<open>''mailto:John.Doe@example.com'' \<in> lang URI\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''news:comp.infosystems.www.servers.unix'' \<in> lang URI\<close>
  and \<open>''tel:+1-816-555-1212'' \<in> lang URI\<close>
  and \<open>''telnet://192.0.2.16:80/'' \<in> lang URI\<close>
  and \<open>''urn:oasis:names:specification:docbook:dtd:xml:4.1.2'' \<in> lang URI\<close>
  and \<open>''mailto:fred@example.com'' \<in> lang URI\<close>
  and \<open>''foo://info.example.com?fred'' \<in> lang URI\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''http://www.ics.uci.edu/pub/ietf/uri/#Related'' \<in> lang URI\<close>
  and \<open>''http://'' \<in> lang URI\<close>
  and \<open>''http:/'' \<in> lang URI\<close>
  and \<open>''http:'' \<in> lang URI\<close>
  and \<open>''http://a/b?c?d#e'' \<in> lang URI\<close>
  and \<open>''this:that'' \<in> lang URI\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''g:h'' \<in> lang URI\<close>
  and \<open>''http://a/b/c/d;p?q'' \<in> lang URI\<close>
  and \<open>''a:'' \<in> lang URI\<close>
  and \<open>'''' \<notin> lang URI\<close>
  and \<open>''//a/b'' \<notin> lang URI\<close>
  and \<open>''1http://a'' \<notin> lang URI\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''http://a b'' \<notin> lang URI\<close>
  and \<open>''http://a/b#f#g'' \<notin> lang URI\<close>
  and \<open>''g'' \<notin> lang URI\<close>
  and \<open>''./g'' \<notin> lang URI\<close>
  and \<open>'':'' \<notin> lang URI\<close>
  and \<open>'':a'' \<notin> lang URI\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''http://[::1'' \<notin> lang URI\<close>
  and \<open>''http://a:b:c/'' \<notin> lang URI\<close>
  and \<open>''http//a'' \<notin> lang URI\<close>
  and \<open>''http://a/%zz'' \<notin> lang URI\<close>
  and \<open>''http://a/b c'' \<notin> lang URI\<close>
  and \<open>([CHR 0xE9] @ ''://a'') \<notin> lang URI\<close>
  by (subst lang_iff_rm, eval)+


text \<open>URI_reference is a URI or a relative_ref; the empty string is a relative reference (the "same document" reference).\<close>

lemma \<open>'''' \<in> lang URI_reference\<close>
  and \<open>''g'' \<in> lang URI_reference\<close>
  and \<open>''./g'' \<in> lang URI_reference\<close>
  and \<open>''this:that'' \<in> lang URI_reference\<close>
  and \<open>''./this:that'' \<in> lang URI_reference\<close>
  and \<open>''http://a/b'' \<in> lang URI_reference\<close>
  and \<open>''//g'' \<in> lang URI_reference\<close>
  and \<open>''?y'' \<in> lang URI_reference\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''#s'' \<in> lang URI_reference\<close>
  and \<open>''http://a/b/c/d;p?q'' \<in> lang URI_reference\<close>
  and \<open>''g:h'' \<in> lang URI_reference\<close>
  and \<open>''a b'' \<notin> lang URI_reference\<close>
  and \<open>''http://a b'' \<notin> lang URI_reference\<close>
  and \<open>''%zz'' \<notin> lang URI_reference\<close>
  and \<open>''g#s#t'' \<notin> lang URI_reference\<close>
  and \<open>''http://[::1'' \<notin> lang URI_reference\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>'' '' \<notin> lang URI_reference\<close>
  by (subst lang_iff_rm, eval)+


text \<open>absolute_URI: a URI without fragment.\<close>

lemma \<open>''http://a/b?c'' \<in> lang absolute_URI\<close>
  and \<open>''http://a/b'' \<in> lang absolute_URI\<close>
  and \<open>''g:h'' \<in> lang absolute_URI\<close>
  and \<open>''urn:x'' \<in> lang absolute_URI\<close>
  and \<open>''http://'' \<in> lang absolute_URI\<close>
  and \<open>''a:'' \<in> lang absolute_URI\<close>
  and \<open>''http://a/b#f'' \<notin> lang absolute_URI\<close>
  and \<open>''g'' \<notin> lang absolute_URI\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>'''' \<notin> lang absolute_URI\<close>
  and \<open>''//a/b'' \<notin> lang absolute_URI\<close>
  and \<open>''?y'' \<notin> lang absolute_URI\<close>
  and \<open>''http://a/b#'' \<notin> lang absolute_URI\<close>
  by (subst lang_iff_rm, eval)+


end
