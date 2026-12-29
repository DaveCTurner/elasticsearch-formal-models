theory RFC5234_Core
  imports "../ABNF/ABNF"
begin

section \<open>RFC 5234 Appendix B: Core ABNF of ABNF\<close>

text \<open>
  RFC 5234 \<section>B.1 Core Rules: ``Certain basic rules are in uppercase, such as SP, HTAB, CRLF, DIGIT, ALPHA, etc.''

  Note: the rules are transcribed in the order of the RFC, except that a rule is defined before it is used:
  @{text LF} precedes @{text CRLF}, and @{text WSP} (with @{text LWSP}) comes last. A quoted string such as
  @{verbatim \<open>"0"\<close>} is case-insensitive (RFC 5234 \<section>2.3) and is written @{term \<open>ci ''0''\<close>}.
\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z\<close>}
\<close>

definition ALPHA :: abnf where
  \<open>ALPHA =
    Range 0x41 0x5A \<oplus>
    Range 0x61 0x7A\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>BIT            =  "0" / "1"\<close>}
\<close>

definition BIT :: abnf where
  \<open>BIT =
    ci ''0'' \<oplus>
    ci ''1''\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>CHAR           =  %x01-7F\<close>}
  @{verbatim \<open>                       ; any 7-bit US-ASCII character,\<close>}
  @{verbatim \<open>                       ;  excluding NUL\<close>}

  Note: renamed @{text CHAR_rule} (suffix @{verbatim \<open>_rule\<close>}) because @{text CHAR} is reserved syntax in HOL
  (@{text \<open>CHAR('a)\<close>}) and cannot be used as a constant name.
\<close>

definition CHAR_rule :: abnf where
  \<open>CHAR_rule =
    Range 0x01 0x7F\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>CR             =  %x0D\<close>}
  @{verbatim \<open>                       ; carriage return\<close>}
\<close>

definition CR :: abnf where
  \<open>CR =
    Octet (CHR 0x0D)\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>LF             =  %x0A\<close>}
  @{verbatim \<open>                       ; linefeed\<close>}

  Note: defined before @{text CRLF}, which uses it.
\<close>

definition LF :: abnf where
  \<open>LF =
    Octet (CHR 0x0A)\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>CRLF           =  CR LF\<close>}
  @{verbatim \<open>                       ; Internet standard newline\<close>}
\<close>

definition CRLF :: abnf where
  \<open>CRLF =
    CR \<odot> LF\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>CTL            =  %x00-1F / %x7F\<close>}
  @{verbatim \<open>                       ; controls\<close>}
\<close>

definition CTL :: abnf where
  \<open>CTL =
    Range 0x00 0x1F \<oplus>
    Octet (CHR 0x7F)\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>DIGIT          =  %x30-39\<close>}
  @{verbatim \<open>                       ; 0-9\<close>}
\<close>

definition DIGIT :: abnf where
  \<open>DIGIT =
    Range 0x30 0x39\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>DQUOTE         =  %x22\<close>}
  @{verbatim \<open>                       ; " (Double Quote)\<close>}
\<close>

definition DQUOTE :: abnf where
  \<open>DQUOTE =
    Octet (CHR 0x22)\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>HEXDIG         =  DIGIT / "A" / "B" / "C" / "D" / "E" / "F"\<close>}

  Note: the quoted letters are case-insensitive (RFC 5234 \<section>2.3), so lower-case @{verbatim \<open>a\<close>}..@{verbatim \<open>f\<close>}
  are also @{text HEXDIG}.
\<close>

definition HEXDIG :: abnf where
  \<open>HEXDIG =
    DIGIT \<oplus>
    ci ''A'' \<oplus>
    ci ''B'' \<oplus>
    ci ''C'' \<oplus>
    ci ''D'' \<oplus>
    ci ''E'' \<oplus>
    ci ''F''\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>HTAB           =  %x09\<close>}
  @{verbatim \<open>                       ; horizontal tab\<close>}
\<close>

definition HTAB :: abnf where
  \<open>HTAB =
    Octet (CHR 0x09)\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>OCTET          =  %x00-FF\<close>}
  @{verbatim \<open>                       ; 8 bits of data\<close>}
\<close>

definition OCTET :: abnf where
  \<open>OCTET =
    Range 0x00 0xFF\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>SP             =  %x20\<close>}
\<close>

definition SP :: abnf where
  \<open>SP =
    Octet (CHR 0x20)\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>VCHAR          =  %x21-7E\<close>}
  @{verbatim \<open>                       ; visible (printing) characters\<close>}
\<close>

definition VCHAR :: abnf where
  \<open>VCHAR =
    Range 0x21 0x7E\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>WSP            =  SP / HTAB\<close>}
  @{verbatim \<open>                       ; white space\<close>}
\<close>

definition WSP :: abnf where
  \<open>WSP =
    SP \<oplus>
    HTAB\<close>

text \<open>
  RFC 5234 \<section>B.1

  @{verbatim \<open>LWSP           =  *(WSP / CRLF WSP)\<close>}
  @{verbatim \<open>                       ; Use of this linear-white-space rule\<close>}
  @{verbatim \<open>                       ;  permits lines containing only white\<close>}
  @{verbatim \<open>                       ;  space that are no longer legal in\<close>}
  @{verbatim \<open>                       ;  mail headers and have caused\<close>}
  @{verbatim \<open>                       ;  interoperability problems in other\<close>}
  @{verbatim \<open>                       ;  contexts.\<close>}
  @{verbatim \<open>                       ; Do not use when defining mail\<close>}
  @{verbatim \<open>                       ;  headers and use with caution in\<close>}
  @{verbatim \<open>                       ;  other contexts.\<close>}

  Note: defined after @{text WSP}, which it uses.
\<close>

definition LWSP :: abnf where
  \<open>LWSP =
    Star (WSP \<oplus> CRLF \<odot> WSP)\<close>

section \<open>Examples\<close>

text \<open>ALPHA: %x41-5A / %x61-7A; the neighbouring codes 0x40, 0x5B, 0x60 and 0x7B are not letters.\<close>

lemma \<open>[CHR 0x40] \<notin> lang ALPHA\<close>
  by (subst lang_iff_rm) (eval)

lemma \<open>[CHR 0x41] \<in> lang ALPHA\<close>
  by (subst lang_iff_rm) eval

lemma \<open>[CHR 0x5A] \<in> lang ALPHA\<close>
  by (subst lang_iff_rm) eval

lemma \<open>[CHR 0x5B] \<notin> lang ALPHA\<close>
  by (subst lang_iff_rm) eval

lemma \<open>[CHR 0x60] \<notin> lang ALPHA\<close>
  by (subst lang_iff_rm) eval

lemma \<open>[CHR 0x61] \<in> lang ALPHA\<close>
  by (subst lang_iff_rm) eval

lemma \<open>[CHR 0x7A] \<in> lang ALPHA\<close>
  by (subst lang_iff_rm) eval

lemma \<open>[CHR 0x7B] \<notin> lang ALPHA\<close>
  by (subst lang_iff_rm) eval

lemma \<open>[CHR 0x41, CHR 0x42] \<notin> lang ALPHA\<close>
  by (subst lang_iff_rm) eval

lemma \<open>[] \<notin> lang ALPHA\<close>
  by (subst lang_iff_rm) eval

lemma \<open>[CHR 0x30] \<in> lang BIT\<close> and \<open>[CHR 0x31] \<in> lang BIT\<close> and \<open>[CHR 0x32] \<notin> lang BIT\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>[CHR 0x00] \<notin> lang CHAR_rule\<close> and \<open>[CHR 0x01] \<in> lang CHAR_rule\<close> and \<open>[CHR 0x7F] \<in> lang CHAR_rule\<close>
  and \<open>[CHR 0x80] \<notin> lang CHAR_rule\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>[CHR 0x0D, CHR 0x0A] \<in> lang CRLF\<close>
  by (subst lang_iff_rm) eval

lemma \<open>[CHR 0x0A, CHR 0x0D] \<notin> lang CRLF\<close>
  by (subst lang_iff_rm) eval

lemma \<open>[CHR 0x0D] \<notin> lang CRLF\<close> and \<open>[CHR 0x0A] \<notin> lang CRLF\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>[CHR 0x00] \<in> lang CTL\<close> and \<open>[CHR 0x1F] \<in> lang CTL\<close> and \<open>[CHR 0x7F] \<in> lang CTL\<close>
  and \<open>[CHR 0x20] \<notin> lang CTL\<close> and \<open>[CHR 0x7E] \<notin> lang CTL\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>[CHR 0x2F] \<notin> lang DIGIT\<close> and \<open>[CHR 0x30] \<in> lang DIGIT\<close> and \<open>[CHR 0x39] \<in> lang DIGIT\<close>
  and \<open>[CHR 0x3A] \<notin> lang DIGIT\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''"'' \<in> lang DQUOTE\<close> and \<open>'''' \<notin> lang DQUOTE\<close>
  by (subst lang_iff_rm, eval)+

text \<open>HEXDIG: digits, and both cases of A..F (quoted strings are case-insensitive).\<close>

lemma \<open>''0'' \<in> lang HEXDIG\<close> and \<open>''9'' \<in> lang HEXDIG\<close> and \<open>''A'' \<in> lang HEXDIG\<close>
  and \<open>''F'' \<in> lang HEXDIG\<close> and \<open>''a'' \<in> lang HEXDIG\<close> and \<open>''f'' \<in> lang HEXDIG\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>''G'' \<notin> lang HEXDIG\<close> and \<open>''g'' \<notin> lang HEXDIG\<close> and \<open>''@'' \<notin> lang HEXDIG\<close>
  and \<open>''`'' \<notin> lang HEXDIG\<close> and \<open>''FF'' \<notin> lang HEXDIG\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>[CHR 0x09] \<in> lang HTAB\<close> and \<open>[CHR 0x20] \<notin> lang HTAB\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>[CHR 0x00] \<in> lang OCTET\<close> and \<open>[CHR 0xFF] \<in> lang OCTET\<close> and \<open>[] \<notin> lang OCTET\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>[CHR 0x20] \<in> lang SP\<close> and \<open>[CHR 0x09] \<notin> lang SP\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>[CHR 0x20] \<notin> lang VCHAR\<close> and \<open>[CHR 0x21] \<in> lang VCHAR\<close> and \<open>[CHR 0x7E] \<in> lang VCHAR\<close>
  and \<open>[CHR 0x7F] \<notin> lang VCHAR\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>[CHR 0x20] \<in> lang WSP\<close> and \<open>[CHR 0x09] \<in> lang WSP\<close> and \<open>[CHR 0x0D] \<notin> lang WSP\<close>
  by (subst lang_iff_rm, eval)+

text \<open>LWSP permits a line break only when followed by white space.\<close>

lemma \<open>'''' \<in> lang LWSP\<close> and \<open>'' '' \<in> lang LWSP\<close>
  by (subst lang_iff_rm, eval)+

lemma \<open>[CHR 0x20, CHR 0x0D, CHR 0x0A, CHR 0x09] \<in> lang LWSP\<close>
  by (subst lang_iff_rm) eval

lemma \<open>[CHR 0x20, CHR 0x0D, CHR 0x0A] \<notin> lang LWSP\<close>
  by (subst lang_iff_rm) eval

lemma \<open>''a'' \<notin> lang LWSP\<close>
  by (subst lang_iff_rm) eval

end
