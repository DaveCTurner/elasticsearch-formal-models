# Server-side obligations (re-triage, step B1) - request handling first

`REQUIREMENTS.md` triages what a server must do on *receiving* a request and marks response/connection sentences
`NOT-APPLICABLE`. This file re-triages the obligations on a **server** (RFC 9112 and RFC 9110, HTTP/1.1, plain-text).
Current scope is **request handling only**: rows that a request (malformed input, Host, Expect, framing errors, size/method/version
limits) triggers are given in full (Part A); response framing, keep-alive/close mechanics, pipelining order, method/status semantics
of responses are listed briefly as `DEFERRED` (Part B) and not analysed. Quotes are verbatim, line breaks unwrapped; `[...]` = omission.

Columns: `ID` (`S<rfc>-<section>-<nn>`) · `Level` (`NONE` = normative with no BCP 14 keyword) · `Fam.` · `Class` · `Prior` (row in
`REQUIREMENTS.md`, unchanged) · `Note` · `Text`.

`Class`: `TRACE` = predicate over a connection trace (octets in/out plus close events; server parameters fixed; a required status
means: if the input prefix has the property, the output contains such a response, and "close" where stated); `CONTRACT` =
obligation on the REST layer; `OUT` = out of scope (reason in note); `DEFERRED` = response-side or otherwise postponed (Part B).

`Fam.`: **i** malformed request => 4xx and close (close origin per A-12 of `REQUIREMENTS.md`: explicit in §6.1/§6.3-04/-06, otherwise
a modelling extension of S9112-2.2-01); **ii** response framing, close/keep-alive, pipelining; **iii** Expect, Host, status codes;
**iv** method/header semantics ES implements; **v** rest. `ES:` notes are hypotheses to check, not findings.

## Part A. Request-triggered obligations (full detail)

| ID | Level | Fam. | Class | Prior | Note | Text |
|---|---|---|---|---|---|---|
| S9112-2.2-01 | SHOULD | i | TRACE | R9112-2.2-10 | Anchor rule: input outside HTTP-message (modulo leniencies) => 400 and close. | When a server listening only for HTTP request messages, or processing what appears from the start-line to be an HTTP request message, receives a sequence of octets that does not match the HTTP-message grammar aside from the robustness exceptions listed above, the server SHOULD respond with a 400 (Bad Request) response and close the connection. |
| S9112-2.2-02 | MUST | i | TRACE | R9112-2.2-04 | Bare CR: reject (400) unless leniency `bare_CR_to_SP`. | A recipient of such a bare CR MUST consider that element to be invalid or replace each bare CR with SP before processing the element or forwarding the message. |
| S9112-2.2-03 | MUST | i | TRACE | R9112-2.2-09 | Whitespace-preceded line after start-line: 400 unless leniency `ignore_ws_lines_after_start_line`. | A recipient that receives whitespace between the start-line and the first header field MUST either reject the message as invalid or consume each whitespace-preceded line without further processing of it (i.e., ignore the entire line, along with any subsequent lines preceded by whitespace, until a properly formed header field is received or the header section is terminated). |
| S9112-3-01 | SHOULD | iii | TRACE | R9112-3-02 | Method longer than any implemented: 501. Parameter: longest implemented method. | A server that receives a method longer than any that it implements SHOULD respond with a 501 (Not Implemented) status code. |
| S9112-3-02 | MUST | iii | TRACE | R9112-3-03 | Request-target over the limit: 414 (ES `http.max_initial_line_length`). | A server that receives a request-target longer than any URI it wishes to parse MUST respond with a 414 (URI Too Long) status code (see Section 15.5.15 of [HTTP]). |
| S9112-3-03 | RECOMMENDED | iii | TRACE | R9112-3-04 | Constraint on the limit parameter (>= 8000). ES: default 4096, likely discrepancy to log. | It is RECOMMENDED that all HTTP senders and recipients support, at a minimum, request-line lengths of 8000 octets. |
| S9112-3.2-01 | SHOULD | i | TRACE | R9112-3.2-01 | Invalid request-line: 400 (or 301 with encoded target; model allows 400 or 301). | Recipients of an invalid request-line SHOULD respond with either a 400 (Bad Request) error or a 301 (Moved Permanently) redirect with the request-target properly encoded. |
| S9112-3.2-02 | SHOULD_NOT | i | TRACE | R9112-3.2-02 | Safety form: no 2xx for a request whose request-line was invalid. | A recipient SHOULD NOT attempt to autocorrect and then process the request without a redirect, since the invalid request-line might be deliberately crafted to bypass security filters along the request chain. |
| S9112-3.2-03 | MUST | iii | TRACE | R9112-3.2-06 | HTTP/1.1 request with no Host, several Host lines, or invalid Host value: 400 (close per A-12). | A server MUST respond with a 400 (Bad Request) status code to any HTTP/1.1 request message that lacks a Host header field and to any request message that contains more than one Host header field line or a Host header field with an invalid field value. |
| S9112-5.1-01 | MUST | i | TRACE | R9112-5.1-01 | Whitespace before colon: 400 (close per A-12). | A server MUST reject, with a response status code of 400 (Bad Request), any received request message that contains whitespace between a header field name and colon. |
| S9112-5.2-01 | MUST | i | TRACE | R9112-5.2-02 | obs-fold: 400, or leniency `obs_fold_to_SP`. | A server that receives an obs-fold in a request message that is not within a "message/http" container MUST either reject the message by sending a 400 (Bad Request), preferably with a representation explaining that obsolete line folding is unacceptable, or replace each received obs-fold with one or more SP octets prior to interpreting the field value or forwarding the message downstream. |
| S9112-6.1-01 | MUST | i | TRACE | R9112-6.1-01 | Positive form: a well-formed chunked request is decoded, not rejected. | A recipient MUST be able to parse the chunked transfer coding (Section 7.1) because it plays a crucial role in framing messages when the content size is not known in advance. |
| S9112-6.1-07 | SHOULD | i | TRACE | R9112-6.1-09 | Unknown transfer coding: 501 (close per A-12, framing unreliable). | A server that receives a request message with a transfer coding it does not understand SHOULD respond with 501 (Not Implemented). |
| S9112-6.1-09 | MAY | i | TRACE | R9112-6.1-12 | TE+CL: reject (400) or process by TE alone; a parameter. | A server MAY reject a request that contains both Content-Length and Transfer-Encoding or process such a request in accordance with the Transfer-Encoding alone. |
| S9112-6.1-10 | MUST | i | TRACE | R9112-6.1-13 | After TE+CL request, explicit close. | Regardless, the server MUST close the connection after responding to such a request to avoid the potential attacks. |
| S9112-6.1-11 | MUST | i | TRACE | R9112-6.1-14 | HTTP/1.0 request with Transfer-Encoding: faulty framing, close. | A server or client that receives an HTTP/1.0 message containing a Transfer-Encoding header field MUST treat the message as if the framing is faulty, even if a Content-Length is present, and close the connection after processing the message. |
| S9112-6.3-01 | OUGHT | i | TRACE | R9112-6.3-02 | TE+CL "handled as an error": concrete outcome is S9112-6.1-09/-10. | Such a message might indicate an attempt to perform request smuggling (Section 11.2) or response splitting (Section 11.1) and ought to be handled as an error. |
| S9112-6.3-02 | MUST | i | TRACE | R9112-6.3-04 | Request TE without chunked last: 400 then close (explicit). | If a Transfer-Encoding header field is present in a request and the chunked transfer coding is not the final encoding, the message body length cannot be determined reliably; the server MUST respond with the 400 (Bad Request) status code and then close the connection. |
| S9112-6.3-03 | MUST | i | TRACE | R9112-6.3-05 | Invalid Content-Length without TE (unless list of identical valid values): unrecoverable error. | If a message is received without Transfer-Encoding and with an invalid Content-Length header field, then the message framing is invalid and the recipient MUST treat it as an unrecoverable error, unless the field value can be successfully parsed as a comma-separated list (Section 5.6.1 of [HTTP]), all values in the list are valid, and all values in the list are the same (in which case, the message is processed with that single value used as the Content-Length field value). |
| S9112-6.3-04 | MUST | i | TRACE | R9112-6.3-06 | The unrecoverable request error: 400 then close (explicit). | If the unrecoverable error is in a request message, the server MUST respond with a 400 (Bad Request) status code and then close the connection. |
| S9112-6.3-05 | MUST | i | TRACE | R9112-6.3-09 | Body shorter than Content-Length at close/timeout: incomplete, no processing as complete request; close (A-18). | If the sender closes the connection or the recipient times out before the indicated number of octets are received, the recipient MUST consider the message to be incomplete and close the connection. |
| S9112-6.3-06 | NONE | i | TRACE | — | Request with neither CL nor TE has no body: needed for request boundaries. | If this is a request message and none of the above are true, then the message body length is zero (no message body is present). |
| S9112-6.3-07 | MAY | iii | TRACE | R9112-6.3-11 | 411 for a body with no Content-Length; a parameter (ES accepts chunked; likely never). | A server MAY reject a request that contains a message body but not a Content-Length by responding with 411 (Length Required). |
| S9112-7.1-01 | MUST | i | TRACE | R9112-7.1-03 | Chunk-size overflow: decoded exactly or rejected 4xx, never wrapped. | Therefore, recipients MUST anticipate potentially large hexadecimal numerals and prevent parsing errors due to integer conversion overflows or precision loss due to integer representation. |
| S9112-7.1.1-01 | MUST | iv | TRACE | R9112-7.1.1-01 | Unrecognised chunk extensions do not change the decoded body. | A recipient MUST ignore unrecognized chunk extensions. |
| S9112-7.1.1-02 | OUGHT | i | TRACE | R9112-7.1.1-02 | Over-long chunk extensions: 4xx (parameter: limit). | A server ought to limit the total length of chunk extensions received in a request to an amount reasonable for the services provided, in the same way that it applies length limitations and timeouts for other parts of a message, and generate an appropriate 4xx (Client Error) response if that amount is exceeded. |
| S9112-7.1.2-03 | MUST | i | TRACE | — | A trailer line that is not a field-line (a body-phase defect): 4xx and close (AF-09; K-EARLY applies, provisional T2). | trailer-section = *( field-line CRLF ) |
| S9110-6.2-01 | SHOULD | i | TRACE | R9110-6.2-07 | `HTTP/1.9` processed as 1.1, not rejected (A-15). | A recipient that receives a message with a major version number that it implements and a minor version number higher than what it implements SHOULD process the message as if it were in the highest minor version within that major version to which the recipient is conformant. |
| S9110-8.6-01 | MUST | i | TRACE | R9110-8.6-08 | Content-Length overflow: exact or 4xx; never wrap. | Since there is no predefined limit to the length of content, a recipient MUST anticipate potentially large decimal numerals and prevent parsing errors due to integer conversion overflows or precision loss due to integer conversion (Section 17.5). |
| S9110-8.6-02 | MAY | i | TRACE | R9110-8.6-10 | `Content-Length: 42, 42`: reject (400) or treat as 42 (leniency). | a recipient of a Content-Length header field value consisting of the same decimal value repeated as a comma-separated list (e.g, "Content-Length: 42, 42") MAY either reject the message as invalid or replace that invalid field value with a single instance of the decimal value, since this likely indicates that a duplicate was generated or combined by an upstream message processor. |
| S9110-9.1-01 | SHOULD | iii | TRACE | R9110-9.1-02 | Unknown method token: 501. ES: REST layer may answer 400/405 instead (check). | An origin server that receives a request method that is unrecognized or not implemented SHOULD respond with the 501 (Not Implemented) status code. |
| S9110-9.1-02 | SHOULD | iii | CONTRACT | R9110-9.1-03 | Known method not allowed on resource: 405, decided by REST handler lookup. | An origin server that receives a request method that is recognized and implemented, but not allowed for the target resource, SHOULD respond with the 405 (Method Not Allowed) status code. |
| S9110-9.3.6-01 | MUST | iii | TRACE | R9110-9.3.6-01 | CONNECT with empty/invalid port: 400. ES: CONNECT likely rejected earlier (then S9110-9.1-01). | A server MUST reject a CONNECT request that targets an empty or invalid port number, typically by responding with a 400 (Bad Request) status code. |
| S9110-10.1.1-01 | MAY | iii | TRACE | R9110-10.1.1-04a | Unknown Expect member: 417 allowed. | A server that receives an Expect field value containing a member other than 100-continue MAY respond with a 417 (Expectation Failed) status code to indicate that the unexpected expectation cannot be met. |
| S9110-10.1.1-02 | MUST | iii | TRACE | R9110-10.1.1-05 | HTTP/1.0 request with Expect: ignored (no 100, no 417). | A server that receives a 100-continue expectation in an HTTP/1.0 request MUST ignore that expectation. |
| S9110-10.1.1-03 | MAY | iii | TRACE | R9110-10.1.1-05 | 100 may be omitted if content already arrived or none follows. | A server MAY omit sending a 100 (Continue) response if it has already received some or all of the content for the corresponding request, or if the framing indicates that there is no content. |
| S9110-10.1.1-04 | MUST | iii | TRACE | R9110-10.1.1-08 | Complete header section with Expect: 100-continue and body to follow: immediate final status or 100. | Upon receiving an HTTP/1.1 (or later) request that has a method, target URI, and complete header section that contains a 100-continue expectation and an indication that request content will follow, an origin server MUST send either: * an immediate response with a final status code, if that status can be determined by examining just the method, target URI, and header fields, or * an immediate 100 (Continue) response to encourage the client to send the request content. |
| S9110-10.1.1-05 | MUST_NOT | iii | TRACE | R9110-10.1.1-08 | The 100 is not delayed until content arrives. | The origin server MUST NOT wait for the content before sending the 100 (Continue) response. |
| S9110-15.5.1-01 | NONE | i | TRACE | — | 400 is the status for family (i). | The 400 (Bad Request) status code indicates that the server cannot or will not process the request due to something that is perceived to be a client error (e.g., malformed request syntax, invalid request message framing, or deceptive request routing). |
| S9110-15.5.12-01 | NONE | iii | TRACE | R9112-6.3-11 | 411: no defined Content-Length (rule S9112-6.3-07). | The 411 (Length Required) status code indicates that the server refuses to accept the request without a defined Content-Length (Section 8.6). |
| S9110-15.5.14-01 | NONE | iii | TRACE | — | 413: content over limit (ES `http.max_content_length`); parameter. | The 413 (Content Too Large) status code indicates that the server is refusing to process a request because the request content is larger than the server is willing or able to process. |
| S9110-15.5.15-01 | NONE | iii | TRACE | R9112-3-03 | 414: target URI over limit (rule S9112-3-02). | The 414 (URI Too Long) status code indicates that the server is refusing to service the request because the target URI is longer than the server is willing to interpret. |
| S9110-15.5.18-01 | NONE | iii | TRACE | — | 417: Expect could not be met (rule S9110-10.1.1-01). | The 417 (Expectation Failed) status code indicates that the expectation given in the request's Expect header field (Section 10.1.1) could not be met by at least one of the inbound servers. |
| S9110-15.6.2-01 | NONE | iii | TRACE | — | 501: unsupported functionality (methods S9110-9.1-01, codings S9112-6.1-07). | The 501 (Not Implemented) status code indicates that the server does not support the functionality required to fulfill the request. |
| S9110-15.6.6-01 | NONE | iii | TRACE | — | 505: unsupported major version (e.g. `HTTP/2.0`); A-15. | The 505 (HTTP Version Not Supported) status code indicates that the server does not support, or refuses to support, the major version of HTTP that was used in the request message. |

`431 Request Header Fields Too Large` is defined by RFC 6585 §5, not in the pinned corpus (RFC 9110/9112 have no 431 text), so it has no row.
Header-size/count limits belong with S9112-3-02 and S9110-15.5.14-01 as a size-limit 4xx predicate; add RFC 6585 to the corpus before E4.

## Part B. DEFERRED (response-side / connection / method semantics; no analysis yet)

Section and level only; the quote is in the RFC section named. Fam. as in the legend. `OUT?` = likely out of scope when picked up.

| ID | RFC § | Level | Fam. | Topic |
|---|---|---|---|---|
| S9112-2.3-01 | 2.3 | MAY | iv | 1.0 response to 1.1 request |
| S9112-2.3-02 | 2.3 | SHOULD_NOT | iv | version downgrade |
| S9112-3.2-04 | 3.3 | MAY | v | default authority (OUT?) |
| S9112-4-01 | 4 | MUST | ii | SP after status-code |
| S9112-4-02 | 4 | NONE | ii | status-line shape |
| S9112-6.1-02 | 6.1 | MUST_NOT | ii | chunked applied once |
| S9112-6.1-03 | 6.1 | MUST | ii | chunked final or close (response) |
| S9112-6.1-04 | 6.1 | MAY | ii | TE on HEAD/304 (OUT?) |
| S9112-6.1-05 | 6.1 | MUST_NOT | ii | no TE on 1xx/204 |
| S9112-6.1-06 | 6.1 | MUST_NOT | ii | no TE on CONNECT 2xx |
| S9112-6.1-08 | 6.1 | MUST_NOT | ii | no TE to HTTP/1.0 |
| S9112-6.2-01 | 6.2 | MUST_NOT | ii | no CL with TE |
| S9112-6.3-08 | 6.3 | NONE | ii | HEAD/1xx/204/304 end at first empty line |
| S9112-6.3-09 | 6.3 | NONE | ii | chunked-final response framing |
| S9112-6.3-10 | 6.3 | NONE | ii | close-delimited response |
| S9112-6.3-11 | 6.3 | SHOULD | ii | prefer delimited responses |
| S9112-7.1.2-01 | 7.1.2 | MUST | v | retain trailers separately/merge (CONTRACT?) |
| S9112-7.1.2-02 | 7.1.2 | MUST_NOT | v | trailer merge (CONTRACT?) |
| S9112-7.2-01 | 7.2 | SHOULD | v | compression-coding parameters (OUT?) |
| S9112-8-01 | 8 | MAY | ii | error response before closing incomplete request |
| S9112-9.2-01 | 9.2 | NONE | ii | positional response association |
| S9112-9.2-02 | 9.2 | NONE | ii | 1xx before final response |
| S9112-9.3-01 | 9.3 | SHOULD | ii | persistent connections |
| S9112-9.3-02 | 9.3 | MUST | ii | non-persistent server sends close |
| S9112-9.3-03 | 9.3 | MUST | ii | read whole body or close |
| S9112-9.3.2-01 | 9.3.2 | MAY | ii | parallel processing of safe pipelined requests |
| S9112-9.3.2-02 | 9.3.2 | MUST | ii | responses in request order |
| S9112-9.5-01 | 9.5 | SHOULD | ii | graceful close on timeout (OUT?) |
| S9112-9.5-02 | 9.5 | SHOULD | ii | monitor closure (OUT?) |
| S9112-9.5-03 | 9.5 | MAY | ii | close at any time |
| S9112-9.5-04 | 9.5 | SHOULD | ii | sustain persistent connections |
| S9112-9.6-01 | 9.6 | SHOULD | ii | send close when intending to close |
| S9112-9.6-02 | 9.6 | MUST | ii | close after request with close |
| S9112-9.6-03 | 9.6 | SHOULD | ii | final response carries close |
| S9112-9.6-04 | 9.6 | MUST_NOT | ii | no further requests after close |
| S9112-9.6-05 | 9.6 | MUST | ii | close after response with close |
| S9112-9.6-06 | 9.6 | MUST_NOT | ii | no processing after sent close |
| S9110-6.1-01 | 6.1 | NONE | ii | message completeness (OUT?) |
| S9110-6.2-02 | 6.2 | SHOULD | iv | response version |
| S9110-6.2-03 | 6.2 | MUST_NOT | iv | unconformant version |
| S9110-6.4-01 | 6.4.1 | NONE | ii | HEAD never has content |
| S9110-6.4-02 | 6.4.1 | NONE | ii | 1xx/204/304 no content |
| S9110-6.4-03 | 6.4.1 | NONE | ii | other responses have content |
| S9110-6.4-04 | 6.4.1 | NONE | ii | CONNECT tunnel (OUT?) |
| S9110-6.5-01 | 6.5.1 | MUST_NOT | v | trailer generation (OUT?) |
| S9110-6.5-02 | 6.5.1 | SHOULD_NOT | v | trailers necessary to client (OUT?) |
| S9110-6.6-01 | 6.6.1 | MUST | iv | Date on 2xx/3xx/4xx (ES may not send; check) |
| S9110-6.6-02 | 6.6.1 | MUST_NOT | iv | no Date without clock |
| S9110-7.2-01 | 7.2 | MUST | iii | UA generates Host (client; OUT?) |
| S9110-7.2-02 | 7.2 | SHOULD | iii | Host first (client; OUT?) |
| S9110-7.6.1-01 | 7.6.1 | MUST | ii | list connection fields in Connection |
| S9110-7.6.1-02 | 7.6.1 | MUST_NOT | ii | connection options for end-to-end fields |
| S9110-7.8-01 | 7.8 | MUST | iii | 101 carries Upgrade |
| S9110-7.8-02 | 7.8 | MUST_NOT | iii | no switch unless requested |
| S9110-7.8-03 | 7.8 | MUST | iii | 426 carries Upgrade |
| S9110-7.8-04 | 7.8 | MUST | iii | ignore Upgrade in HTTP/1.0 |
| S9110-7.8-05 | 7.8 | MUST | iii | 100 before 101 |
| S9110-8.6-03 | 8.6 | MUST_NOT | ii | HEAD CL equals GET CL (CONTRACT?) |
| S9110-8.6-04 | 8.6 | MUST_NOT | ii | 304 CL (CONTRACT?) |
| S9110-8.6-05 | 8.6 | MUST_NOT | ii | no CL on 1xx/204 |
| S9110-8.6-06 | 8.6 | MUST_NOT | ii | no CL on CONNECT 2xx |
| S9110-8.6-07 | 8.6 | SHOULD | ii | send CL when size known |
| S9110-8.6-08 | 8.6 | MUST_NOT | ii | CL equals body length |
| S9110-9.1-03 | 9.1 | MUST | iv | support GET and HEAD (CONTRACT?) |
| S9110-9.2.1-01 | 9.2.1 | MUST | iv | safe methods side-effect free (CONTRACT?) |
| S9110-9.3.1-01 | 9.3.1 | SHOULD_NOT | iv | GET with body (ES deviates by design) |
| S9110-9.3.2-01 | 9.3.2 | MUST_NOT | ii | no content in HEAD response |
| S9110-9.3.2-02 | 9.3.2 | SHOULD | iv | HEAD headers as GET (CONTRACT?) |
| S9110-9.3.3-01 | 9.3.3 | SHOULD | iv | POST 201 + Location (CONTRACT?) |
| S9110-9.3.4-01 | 9.3.4 | MUST | iv | PUT create 201 (CONTRACT?) |
| S9110-9.3.4-02 | 9.3.4 | MUST | iv | PUT modify 200/204 (CONTRACT?) |
| S9110-9.3.4-03 | 9.3.4 | MUST_NOT | iv | PUT validators (CONTRACT?) |
| S9110-9.3.5-01 | 9.3.5 | SHOULD | iv | DELETE 202/204/200 (CONTRACT?) |
| S9110-9.3.6-02 | 9.3.6 | MAY | iv | accept CONNECT (OUT?) |
| S9110-9.3.7-01 | 9.3.7 | SHOULD | iv | OPTIONS Allow (CONTRACT?) |
| S9110-9.3.8-01 | 9.3.8 | SHOULD | iv | TRACE reflection (OUT?) |
| S9110-10.1.1-06 | 10.1.1 | MUST | iii | final status after 100 |
| S9110-10.1.1-07 | 10.1.1 | SHOULD | iii | final status before body read says close/continue |
| S9110-10.2.1-01 | 10.2.1 | MUST | iii | 405 carries Allow (CONTRACT?) |
| S9110-15.2-01 | 15.2 | MUST_NOT | iii | no 1xx to HTTP/1.0 |
| S9110-15.3-01 | 15.3.1 | SHOULD | v | 200 validators (CONTRACT?) |
| S9110-15.3-02 | 15.3.6 | MUST_NOT | ii | 205 no content |
| S9110-15.4-01 | 15.4.5 | MUST | v | 304 headers (CONTRACT?) |
| S9110-15.5-01 | 15.5 | SHOULD | v | 4xx explanatory body (CONTRACT?) |
| S9110-15.5.2-01 | 15.5.2 | MUST | iv | 401 WWW-Authenticate (CONTRACT?) |
| S9110-15.5.6-01 | 15.5.6 | MUST | iii | 405 Allow (CONTRACT?) |
| S9110-15.5.14-02 | 15.5.14 | MAY | ii | close after 413 |
| S9110-15.5.14-03 | 15.5.14 | SHOULD | v | Retry-After on temporary 413 |
| S9110-15.5.22-01 | 15.5.22 | MUST | iii | 426 carries Upgrade |
| S9110-15.6-01 | 15.6 | SHOULD | v | 5xx explanatory body (CONTRACT?) |
| S9110-15.6.4-01 | 15.6.4 | MAY | v | Retry-After on 503 (OUT?) |
| S9110-15.6.6-02 | 15.6.6 | SHOULD | v | 505 body (CONTRACT?) |

## Counts

Part A (44 rows, full detail): family i 24 (TRACE 24); family iii 19 (TRACE 18, CONTRACT 1); family iv 1 (TRACE 1); no OUT rows.
Part B (92 rows, DEFERRED): family ii 47, iii 13, iv 19, v 13.
