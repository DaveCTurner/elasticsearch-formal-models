# HTTP/1.1 request grammar and conformance requirements (Isabelle/HOL)

Session `Elasticsearch_HTTP`. Goal: a definition of "malformed HTTP/1.1 request" that is faithful to
RFC 9112 (and the RFCs it imports) and traceable to the standards text, as the basis of a proof that
Elasticsearch answers a malformed request with `400 Bad Request` and closes the connection.

A request is *malformed* iff it is not *well-formed*: it is not in the ABNF language, or it violates
one of the enabled prose requirements (MUST, MUST NOT, SHOULD, SHOULD NOT).

The anchor for this definition is RFC 9112 §2.2 (https://www.rfc-editor.org/info/rfc9112/#section-2.2-9):

> When a server listening only for HTTP request messages, or processing what appears from the start-line to be
> an HTTP request message, receives a sequence of octets that does not match the HTTP-message grammar aside from
> the robustness exceptions listed above, the server SHOULD respond with a 400 (Bad Request) response and close
> the connection.

So "malformed by grammar" means: not in the `HTTP-message` language, **modulo the robustness exceptions** listed in
§2.2 (bare LF as line terminator, ignoring leading empty lines, whitespace-preceded lines after the start-line) and
§3 / §5.2 (lenient request-line whitespace, obs-fold); these are modelled as explicit, individually switchable
leniency options. Rejections that are prose requirements rather than grammar failures (Host, whitespace before the
colon, framing errors) are tagged individually; "400 *and close*" for those is an extension of this sentence unless
the RFC itself says close (see `REQUIREMENTS.md`, A-12).

Scope: HTTP/1.1 **requests only**. Responses, caching, TLS and HTTP/2+ are out of scope.

Sources (pinned): RFC 9112 (HTTP/1.1), RFC 9110 (HTTP semantics), RFC 5234 (ABNF), RFC 7405 (`%s`/`%i`),
RFC 3986 (URI). Plain text copies are used for quotation and line references.

## Layout

| Directory       | Contents |
|-----------------|----------|
| `ABNF/`         | Deep embedding of ABNF, its language semantics, an executable matcher proved correct against it. |
| `RFC/`          | Hand transcription of the grammar rules, one theory per RFC, in the order of the RFC. |
| `Requirements/` | Prose (non-ABNF) requirements as individually tagged predicates; the framing/stream model. |
| `wip/`          | Unfinished theories, not listed in `ROOT`. |
| `REQUIREMENTS.md` | Triage of every MUST/SHOULD sentence: how each is handled. |

## Design decisions

1. **Rules are Isabelle constants, not a name→rule environment.** Everything in scope is non-recursive
   (the only recursive rule in RFC 9110, `comment`, is not on the request path), so each ABNF rule is a
   `definition` of type `abnf`, referring to other rules by constant name. No fixpoints or fuel.
2. **Names follow the RFC**, with `-` replaced by `_` and case kept: `HTTP_message`, `request_line`,
   `Content_Length`, `obs_text`, `IPv6address`. This deliberately departs from the usual snake_case rule
   for terms in other models, because a reader checking against the RFC must be able to match names by eye.
3. **Core `abnf` datatype** (`ABNF/ABNF.thy`): `Eps`, `Range lo hi` (octet range, `%xLO-HI`), `Alt`, `Seq`,
   `Rep min max` (`min*max`; `max = None` means unbounded). String literals are abbreviations over these
   (`str` for case-sensitive `%s"..."`, `ci` for case-insensitive `"..."`, per RFC 5234 §2.3 / RFC 7405).
   Semantics `lang :: abnf ⇒ octet list set` is defined by direct structural recursion and mirrors RFC 5234
   §3 operator by operator. An executable matcher is proved equivalent so that examples can be proved by
   `eval`, both positive and negative.
4. **Octets** are `char` (Isabelle's 8-bit char); string literals `''GET''` are octet lists, `CHR 0x0D` is CR.
5. **Traceability convention.** For every rule, immediately before its definition, a `text ‹…›` block gives
   (a) the RFC and section, e.g. `RFC 9112 §3 Request Line`, (b) the rule **verbatim** from the RFC, and
   (c) any deviation, expansion or interpretation, labelled `Note:`. The Isabelle term then follows the RFC
   text token by token, one RFC line per Isabelle line, so a reader can compare them side by side.
   Rules that are imported get the originating RFC section too (`RFC 9110 §5.6.2`, `RFC 3986 App. A`).
6. **Deviations are explicit.**
   - `HTTP-message` is specialised to requests (`start-line = request-line`); documented where defined.
   - RFC 9112 §2.3 gives `HTTP-name = %s"HTTP"` while Appendix A gives `%x48.54.54.50`; both denote the same
     language; transcribe §2.3 and record the Appendix A form in a `Note:`.
   - List rules `#element` are expanded as in RFC 9112 Appendix A (sender syntax) **and** as in RFC 9110
     §5.6.1.2 (recipient syntax, empty elements allowed). Both are defined and named distinctly.
7. **Prose requirements** (`Requirements/`): each is a predicate with an id, RFC, section, level
   (`MUST`, `MUST_NOT`, `SHOULD`, `SHOULD_NOT`) and quoted sentence, so the set of enabled requirements can
   be chosen case by case. Default: all MUST/SHOULD requirements that apply to a server receiving a request.
   Allowances (MAY, e.g. bare LF as line terminator) are recorded as explicit leniency options, never silently.
8. **Stream vs message.** The grammar defines one message; framing (Content-Length / chunked) is a function of
   the parsed headers; the stream-level relation separates *malformed*, *incomplete* (a prefix of a
   well-formed request) and *well-formed*.

## Conventions for contributors

- Use Isabelle2025-2 and the Isabelle/jEdit MCP tooling (see the tooling worktree's `CLAUDE.md`).
- `isabelle build -d isabelle/http Elasticsearch_HTTP` must succeed with no `sorry`.
- Quote RFC text verbatim (copy, do not retype). Section numbers must be exact.
