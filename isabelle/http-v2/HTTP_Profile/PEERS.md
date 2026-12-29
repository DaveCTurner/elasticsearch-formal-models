# Peers: every permitted reading of the same octets (stage S3)

Theories: `Peer_Reading.thy` (definitions, examples; checked, 0 errors), `Peer_Boundary_Statements.thy` (statements T1-T3, closed with `oops`, **not proved**).

## 1. The question

Elasticsearch (ES) accepts exactly the streams of the profile (`expected_outcome`, S2). A *peer* is any other HTTP/1.x implementation reading the same octets.
For every stream the profile accepts and every RFC-permitted peer reading, peer and ES must agree where the first request ends and what its body is, and, for a sequence, on every boundary.
A peer may make a different choice at **every** SHOULD/MAY/robustness allowance, independently at each occurrence and for each request of the connection, may be strict, may reject, may wait.
Limits are out of scope (a limit is a right to reject).

Rules of the model (owner's decisions):

* MUST / MUST NOT rows are forced on peers (`peer_forced`); SHOULD / SHOULD NOT / MAY rows and the robustness allowances are free choices.
* Repairs only where the RFC defines them (the script fields below). No invented repair: if the repaired message is not in the strict grammar the peer rejects.
* **Assumption G (grammatical input is read correctly):** a message the grammar accepts is read by every peer as the grammar and the MUST rows say. This is built into `peer_complete`
  (`complete_request` of the *strict* configuration on the repaired message) and is the only place where "no other reading" is assumed.
* HTTP/1.0 and HTTP/1.1 requests.
* The statement is restricted to profile-accepted streams (an unrestricted statement is false: `mixed_acceptance_example`, example lemmas `ignoring_peer_mixed` / `ignoring_lf_peer_mixed`).

## 2. Design

**Peer = script** (`peer_script`, a record of choice functions indexed by the place of the occurrence: offset of the octet / of the line in the message as received):

| field | choice | row |
|---|---|---|
| `skip_lead off` | ignore an empty line before the request-line at that offset | R9112-2.2-07 |
| `lf_term off` | a bare LF at that offset ends a line (preceding CR ignored) | R9112-2.2-02 |
| `ctl_sp c off i` | CR / LF / NUL at (line offset, index) replaced by SP, else reject | R9112-2.2-04, R9110-5.5-04 |
| `ws_block off` | block of whitespace-preceded lines after the request-line ignored, else reject | R9112-2.2-09 |
| `fold_sp off` | obs-fold joined with `Suc m` SP (`Some m`) or rejected (`None`) | R9112-5.2-02 |
| `start_ws`, `start_sep i` | request-line parsed on whitespace-delimited words; which of HTAB/VT/FF/CR separate at index `i` | R9112-3-01 |
| `cl_list_ok` | list of equal Content-Length values read as that value | R9112-6.3-05 |
| `te_cl_reject` | reject Transfer-Encoding + Content-Length (else TE alone) | R9112-6.1-12 / 6.3-02 |

`strict_peer` has every choice "no / reject". Choices are per occurrence: the same script can fold the first obs-fold with one SP and reject the second.

**Reading** (all executable, `eval` is used in the examples):

* `peer_normalise s msg :: octet list option`: skip leading empty lines (`peer_skip`), split lines with the peer's own terminator choice (`peer_split`, `peer_take_line`), drop/reject a whitespace block (`peer_headers`), fold (`peer_fold`), leniently re-split the request-line (`peer_start_line`), replace CR/LF/NUL (`peer_fix_ctl`), render with CRLF.
  Repairs touch **head lines only**; the body (everything after the empty line) is copied unchanged. `None` = the peer rejected, or has not seen the empty line.
* `peer_complete s msg req`: `peer_normalise s msg = Some m'`, `complete_request (peer_config s) peer_forced m'` (strict grammar + all MUST/MUST NOT rows, body framed by CL/TE, `CL_list_of_equal_values := cl_list_ok s`), `parses_request m' req`, and not (`te_cl_reject s` and TE and CL both present).
* `peer_reads s raw out` with `out :: Peer_reject | Peer_wait | Peer_complete n req` (n = **raw** octets, including skipped leading empty lines):
  `Peer_complete n req` iff `n <= length raw` and `peer_complete s (take n raw) req`;
  `Peer_wait` iff no prefix of raw is complete **under the same s** and some proper extension is; `Peer_reject` otherwise. Same `s` on prefix and extension is the "same choices" coupling; choice functions are indexed by offsets, which are stable under extension.
* Sequences: `peer_chain ps rs raw` (script `ps i` for the i-th request; the next request starts at offset n of the previous one, offsets restart at 0), `es_chain rs raw` (via `expected_outcome`). Choices are made afresh at each request.
* `script_of_config cfg`: the constant-choice script for a fixed `leniency` + `CL_list_of_equal_values`; statement `peer_instance_of_config`.

Deviations from the suggested design: (1) relation is defined through a deterministic reading per script instead of a free relation, the nondeterminism being in the universally quantified script; (2) the request line, folds and CTLs are indexed by (line offset, index in the repaired line), because folding changes positions; (3) for fixed-leniency embedding only the direction "complete for the flags => peer reading" is stated (the converse is not needed for safety and the lexical rows are checked on the repaired message here).

## 3. Statements (Isabelle syntax; in `Peer_Boundary.thy`; all proved except `peer_instance_of_config`, see section 6)

```isabelle
theorem boundary_unambiguous:                     (* T1 *)
  assumes "expected_outcome raw = Outcome_complete n req" "peer_reads s raw (Peer_complete n' req')"
  shows "n' = n & req_body req' = req_body req"

theorem head_agrees:                              (* T1b: same method/target/version/names; values equal up to runs of SP *)
  assumes (same) shows "head_agree req' req"   (* Peer_Body.head_agree *)

theorem no_desync_by_waiting:                     (* T2 *)
  assumes "expected_outcome raw = Outcome_complete n req" shows "~ peer_reads s raw Peer_wait"

theorem no_early_completion:                      (* T2' *)
  assumes "expected_outcome raw = Outcome_incomplete" shows "~ peer_reads s raw (Peer_complete n' req')"

theorem sequence_boundaries_agree:                (* T3 *)
  assumes "es_chain rs raw" "peer_chain ps rs' raw" "i < length rs" "i < length rs'"
  shows "request_agree (rs ! i) (rs' ! i)"
theorem sequence_no_wait:
  assumes "es_chain rs raw" "peer_chain ps rs' raw" "length rs' < length rs"
  shows "~ peer_reads (ps (length rs')) (drop (sum_list (map fst rs')) raw) Peer_wait"
theorem sequence_no_early_completion:
  assumes "es_chain rs raw" "expected_outcome (drop (sum_list (map fst rs)) raw) = Outcome_incomplete" "peer_chain ps rs' raw"
  shows "length rs' <= length rs"

theorem peer_instance_of_config:
  assumes "cfg = default_config(| lenient := L, CL_list_of_equal_values := b |)" "complete_request cfg peer_forced msg" "parses_request (normalise (lenient cfg) msg) req"
  shows "peer_complete (script_of_config cfg) msg req"
```

T2' follows from T1 applied to `raw @ ext` (the peer's `take n' (raw @ ext) = take n' raw`). T3 is induction on the chains using T1/T2/T2'. Nothing is claimed where ES rejects (`Outcome_malformed`): ES closes the connection.

Proof sketch for phase 2: a profile-complete head is *inert* for every script except at three places: leading CRLFs (peer skips j >= 0 of them, more => reject), the request-line (the unique 3-word reading; a narrower separator set merges words and the grammar rejects), obs-fold lines (reject or SP count change). The head contains no bare LF/CR/NUL outside the request line separators and no whitespace-led first header line; so every script rejects or produces a head equal up to SP runs; framing depends only on the (identical) header names and values, so boundary and body are identical.

## 4. Catalogue of allowances (RFC 9112 §2.2, 3, 3.2, 3.3, 5.2, 6.1-6.3, 7.1-7.1.3, 8, 9; RFC 9110 §2.3, 2.4, 5.x, 6.x, 7.6, 7.8, 8.6, 9.3.6)

Legend: **M** modelled (script field / rule); **G** covered by assumption G (the construct is grammatical, so no repair); **N** not modelled, reason given.

| Row | Quote (shortened), section | Choice for a request recipient | Status |
|---|---|---|---|
| R9112-2.2-02 | "a recipient MAY recognize a single LF as a line terminator and ignore any preceding CR." §2.2 | bare LF ends start-line/field lines | **M** `lf_term`, `peer_take_line` (start-line and header lines; body untouched). Chunk-size lines/trailers: see D3 |
| R9112-2.2-04 | "MUST consider that element to be invalid or replace each bare CR with SP" §2.2 | reject / CR->SP | **M** `ctl_sp` |
| R9112-2.2-07 | "a server ... SHOULD ignore at least one empty line (CRLF) received prior to the request-line" §2.2 | skip 0..k leading empty lines | **M** `skip_lead`, `peer_skip` |
| R9112-2.2-09 | "MUST either reject the message as invalid or consume each whitespace-preceded line without further processing" §2.2 | reject / ignore block | **M** `ws_block`, `peer_headers` |
| R9112-2.2-10 | SHOULD respond 400 to a sequence of octets that does not match the HTTP-message grammar §2.2 | reject (allowed). *No repair*: only "SHOULD respond", so ungrammatical => reject | **G** |
| R9112-3-01 | "recipients MAY instead parse on whitespace-delimited word boundaries and, aside from the CRLF terminator, treat any form of whitespace as the SP separator" §3 | 3 words by any whitespace | **M** `start_ws`, `start_sep` |
| R9112-3.2-01/-02 | invalid request-line: SHOULD 400 or 301; SHOULD NOT autocorrect | reject; autocorrect is discouraged, **no RFC-defined repair** | **G** |
| R9112-3.3-01/-02 | empty authority: reject, or use default authority | semantic (target resolution), no effect on framing | N (no boundary effect) |
| R9112-3-02/-03/-04, R9110-4.1-01, -5.4-02 | limits | right to reject | N (limits) |
| R9112-5.2-02 | "MUST either reject the message by sending a 400 (Bad Request), preferably with a representation explaining that obs-fold is not acceptable, or replace each received obs-fold with one or more SP octets" §5.2 | reject / fold with 1+ SP | **M** `fold_sp`, `peer_fold` |
| R9110-5.5-04 | CR, LF, NUL in a field value: "a recipient of CR, LF, or NUL within a field value MUST either reject the message or replace each of those characters with SP" §5.5 | reject / replace | **M** `ctl_sp` (all three octets) |
| R9110-5.5-05 | "recipients MAY retain such [other CTL] characters ... within a safe context" §5.5 | keep CTLs other than CR/LF/NUL | N: not grammatical, retention would be a repair outside the grammar, and the strict reading of it is "reject"; no effect on framing unless the CTL is in Content-Length/TE value (then the peer may accept more but the value is not profile-grammatical) - see D5 |
| R9110-5.5-03 | obs-text treated as opaque | grammar | G |
| R9110-5.1-04, -5.1-02 | "SHOULD ignore unrecognized header and trailer fields" | ignoring | G (unknown fields have no framing effect) |
| R9110-5.6.1.2-01 | "MUST parse and ignore a reasonable number of empty list elements" | empty elements in TE / Content-Length lists | G/M: `complete_request` list semantics (`list_members`) are forced; not a choice |
| R9110-5.6.3-03/-06 | OWS/RWS/BWS "MAY be replaced with a single SP / removed" | whitespace normalisation | G: field values are compared after OWS trimming, request has OWS excluded (R9110-5.5-01, MUST) |
| R9110-5.1 (case) | field names case-insensitive | `ci_equal` in `field_values` | G |
| R9110-5.3-01 | combine same-name field lines | semantic; framing fields use list semantics (forced) | G |
| R9112-6.1-05/-06 | decode/apply transfer codings downstream | forwarding | N (forwarding) |
| R9112-6.1-09 | "A server that receives a request message with a transfer coding it does not understand SHOULD respond with 501" | reject (501) / close; *no alternative reading* | G (reject) |
| R9112-6.1-12 | "A server MAY reject a request that contains both Content-Length and Transfer-Encoding or process such a request in accordance with the Transfer-Encoding alone." §6.1 | reject / TE alone | **M** `te_cl_reject` |
| R9112-6.3-02 | such a message "ought to be handled as an error" | reject | **M** (same field, OUGHT) |
| R9112-6.3-05 | invalid/several Content-Length: unrecoverable error; list of equal values: MAY replace by the single value | reject / single value | **M** `cl_list_ok` |
| R9112-6.1-14 | HTTP/1.0 + Transfer-Encoding: framing is faulty | forced (MUST) | forced (peer_forced) |
| R9112-6.3-11 | "MAY reject a request that contains a message body but not a Content-Length by responding with 411" | reject (only for bodies with no framing; a request with no CL/TE has no body) | G (reject) |
| R9112-7.1-04, 7.2-01 | parameters on `chunked` / compression codings: SHOULD be an error | reject (no accept alternative) | G |
| R9112-7.1.1-01 | "A recipient MUST ignore unrecognized chunk extensions." | forced; the strict `chunked_body_decodes` accepts any ext | forced |
| R9112-7.1.2-01 | trailer fields: "MAY selectively retain or discard" | no framing effect (the trailer is consumed either way) | G; bare-LF/obs-fold in trailer lines: see D3 |
| R9112-7.1-03, R9110-8.6-08 | large hex/length numerals | limit-like (reject) | N (limits); ES rejects >= 2^63 (profile) |
| R9112-8-01 | incomplete request: MAY send an error before closing | response behaviour | N (response) |
| R9112-9.3.x, 9.6 | persistent connections, `close`: server MUST NOT process further requests after `close` | peer stops reading | modelled as the peer reading fewer requests (`peer_chain` stops); D4 |
| R9112-9.3.2-x | pipelining | sender/response side | N |
| R9112-9.5-03 | "MAY close the transport connection at any time" | reject/stop at any time | covered: reject is always allowed (not a *different* reading) |
| R9112-9.7, 9.8 | TLS | | N (TLS) |
| R9110-2.4-00 | "a recipient MAY attempt to recover a usable protocol element from an invalid construct." | general recovery, "unless noted otherwise" | **Not modelled as a repair**: the RFC defines no repair, and where it defines one (above) it is modelled. Assumption: only RFC-defined repairs (owner's rule). D2 |
| R9110-2.3-01, 2.2-03, 2.4-01 | parse defensively; workarounds for known-faulty implementations | | same as 2.4-00 |
| R9110-6.2-06, -07 | 505 for other major; "HTTP/1.x higher minor processed as the highest implemented minor" | reject / read as 1.1 | G for framing (version text does not change CL/TE framing for 1.1; ES accepts exactly 1.0 and 1.1). HTTP/1.0 differences (no TE) are forced (R9112-6.1-14) |
| R9112-C.1-01 | HTTP/0.9 ought to be disabled | request-line without version is not grammatical | G (reject) |
| R9110-7.8-03, -11 | Upgrade may be ignored; MUST ignore in HTTP/1.0 | | see D1 (protocol switch) |
| R9110-7.6.1-05 | connection-specific field without option: ignore | no framing effect | G |
| R9110-9.3.6-x | CONNECT | | D1 |
| R9110-9.3.1-01 etc. | body on GET/HEAD/DELETE: may reject or ignore | "might ... reject": a peer that *ignores the body* would be a desync; the RFC (§6.3) frames every request by CL/TE regardless of method | G (framing is method independent, forced by §6.3); D1 for CONNECT |
| R9110-10.1.1 (Expect), R9112-9.5 | 100-continue | no boundary effect | N |
| response-only rows (R9112-6.1-07, 6.3-10, R9110-8.6-03/-05/-07/-10, 6.6.1, 9.3.6-05, If-*/Range) | | | N (response-only / semantic) |
| R9112-3.2-06, R9110-4.2.x, Host | observations of the profile | peers may reject more | N (reject) |

## 5. Decisions and findings for the owner

* **D1 (candidate finding, CONNECT / Upgrade).** RFC 9110 §9.3.6: "A CONNECT request message does not have content. The interpretation of data sent after the header section of the CONNECT request message is specific to the version of HTTP in use." RFC 9112 §6.3 frames a request by Content-Length/Transfer-Encoding for every method. The profile accepts `CONNECT host:443 HTTP/1.1` + `Content-Length: n` + n octets (method token is not checked, O-4/O-5 left out of the selection). A peer that reads CONNECT as bodyless (and then tunnels the n octets) ends the request at the empty line; ES consumes n more octets. If you count that as a permitted reading it is a counterexample to T1; the model currently does **not** include it (peers are not permitted to ignore §6.3). Likewise a peer that switches protocol after 101 (Upgrade) is no longer an HTTP reader (assumption). Proposed narrowing if you want it excluded: profile rejects CONNECT requests with CL/TE (and, optionally, requests with `Upgrade`).
* **D2** `R9110-2.4-00` ("MAY attempt to recover") is not a repair rule; peers are only allowed the repairs the RFC defines. Confirm.
* **D3 (trailers / chunk lines).** §2.2's leniencies apply to "the start-line and fields". Trailer fields are fields, so a peer MAY take bare LF / obs-fold in a trailer line; `peer_normalise` does not repair trailers (they are body octets). Bare LF in a chunk-size line is *not* covered by §2.2 (not start-line or field). If a peer reads a trailer with bare LF as terminator, the end of the chunked body differs from ES's (the profile's trailer is grammatical, CRLF only, so the peer's reading is: same boundary or reject, since a CRLF-terminated trailer has no LF without CR). I believe T1 holds, but the trailer repair should be modelled for completeness; propose to add it in phase 2 (a `trailer_repairs` step on the last chunk) - decision wanted.
* **D4** `Connection: close`/HTTP/1.0 non-persistence: a peer that stops after request k is modelled as `peer_chain` ending; T3 quantifies over the requests the peer does read.
* **D5** CTLs other than CR/LF/NUL (R9110-5.5-05) not modelled (see table).
* **D6** Equality of heads is up to runs of SP in values (T1b) because a fold may use several SP.
* No counterexample on profile-accepted streams found so far apart from the D1 question. Non-profile disagreement: `mixed_acceptance_example` (`ignoring_peer` vs `ignoring_lf_peer`).

## 6. Phase 2: results

**Decisions applied.** D1 accepted: `es_profile_request_ok` rejects CONNECT with Content-Length > 0 or any Transfer-Encoding (assumed fix **AF-26**, RFC 9110 9.3.6, documented in `Expected_Outcome.thy`; row in `PROFILE.md`). D3: trailer repairs (bare LF, obs-fold, bare CR, NUL) are in the model (`peer_chunked`), and T1 holds with them.

**Proved** (`Peer_Boundary.thy`, built on `Peer_Body.peer_complete_agrees`): T1 `boundary_unambiguous`, T1b `head_agrees` (argument order: peer first), T2 `no_desync_by_waiting`, T2' `no_early_completion`, and the three sequence theorems by induction. No counterexample on a profile-accepted stream was found.

**Proof structure.** `profile_complete q` fixes the shape of `q` (`Peer_ES_Shape.es_shape`: leading CRLFs, CRLF-terminated lines without bare LF/CR/NUL, a start line with exactly three words, field lines whose obs-fold is the only whitespace-start line, a body that is exactly framed). Then, for every script, "a repair never changes the reading of a profile-accepted stream, except that it can reject":
`Peer_Lexical/Squash/Shape/Lines` (line splitting and SP-run lemmas), `Peer_Head/Start/Fields/Head_Profile` (`peer_head_exact`: the repaired head equals the profile head up to runs of SP in folded values, and the offset of the body is the same), `Peer_Chunked` (`peer_chunked_agrees`: the repaired chunked body, trailers included, ends where the profile body ends), `Peer_Body` (`framing_invariant`: framing looks only at names and at values up to SP runs; `peer_complete_agrees`: any peer-complete message that is a prefix or an extension of a profile-complete one is equal to it, with the same body). T1, T2, T2' are then arithmetic on prefixes; T3 is induction.

**Not proved: `peer_instance_of_config`** (kept as `oops`). It is a statement about *all* messages, not only profile-accepted ones: that the old `normalise`/`head_lines` pipeline and the `complete_request cfg peer_forced` check on the unrepaired message imply the peer reading of the repaired message. It needs (a) an equivalence of `split_head_n`/`fold_obs`/`repair_lines` with the offset-tagged `peer_split`/`peer_fold`/`peer_fix_ctl` for constant scripts, (b) a transfer of every MUST/MUST NOT row from the raw lines to the repaired lines (the old predicates look at `head_lines` of the raw message, the peer's at the repaired one), a case analysis over the requirement table, and (c) trailer repairs of the peer where the old model repairs none. None of this is needed by T1-T3 (the examples `*_peer_*` in `Peer_Reading.thy` show the constant scripts reading the repaired heads as the old flags do on the tested streams).

**Assumptions list.** (1) Grammatical input is read correctly by every peer. (2) A peer does not switch protocol (Upgrade; CONNECT is handled by AF-26). (3) Only RFC-defined repairs exist (R9110-2.4-00 is not one, D2). (4) Limits are ignored. (5) HTTP/1.0 / Connection: close: the peer stops after that request (the sequence theorems quantify over the requests the peer reads). (6) Repairs of other CTL octets (R9110-5.5-05) are not modelled; this is sound for the theorem because *a repair that never fires on profile-accepted input does not matter*: the profile accepts no stream with such octets in a line, so the repaired message equals the original. The same argument disposes of rows for response-only matters, bare CR/LF/NUL repairs outside lines, etc.

## 7. Phase 3: narrowing, the disagreement corollary, per-occurrence scope

**Profile narrowed** (each verified against `HttpObjectDecoder.java`, see PROFILE.md section 3): **AF-27** request line ending in SP/HT (octet 0x00-0x20) is rejected (L1121-1129); **AF-28** a control octet (0x00-0x1F, 0x7F-0x9F) before the method is rejected (L1398-1416; leading SP is not); **AF-29** chunk sizes above 2^31-1 are rejected (L1073-1107). In `Expected_Outcome.thy`: `chunk_sizes_bounded` (inside `es_profile_request_ok`) and the raw-line conjunct `es_profile_head_ok` of `profile_complete`. T1-T3 are unchanged and still proved; the narrowing only shrinks the set of accepted streams (and moves such streams from "complete" to "malformed" in `expected_outcome`).

**Corollary** (`Peer_Boundary.thy`, prominent in its header): `framing_disagree o1 o2` holds when both outcomes are complete with different boundary or body, or one is complete and the other waits. Rejecting against completing is *not* a disagreement: a rejecting peer closes the connection (or errors and stops reading), so it never takes a different request boundary. Theorem `framing_disagreement_implies_es_rejects`: if `peer_reads s1 raw o1`, `peer_reads s2 raw o2` and `framing_disagree o1 o2`, then `expected_outcome raw = Outcome_malformed` (case split over T1, T2, T2'). Sequence versions `chain_disagreement_implies_es_rejects` (two peer chains differ at position i) and `chain_wait_disagreement_implies_es_rejects` (one chain has a request where the other waits): Elasticsearch, reading the same stream (`es_chain rs0 raw`), reaches an offset where `expected_outcome` is malformed.

**Per-occurrence `cl_list_ok`, `te_cl_reject`, `start_ws`: not done (cost).** `te_cl_reject` and `start_ws` are choices that occur once per message, and scripts already differ from request to request (`peer_chain` takes a script per request), so a per-occurrence version would add nothing for them within a message. `cl_list_ok` is in `peer_config` (the spec's global flag, used by `complete_request`); making it per-line needs a new repair stage in `peer_head` (replacing a list of equal values by one value, indexed by line offset), and then a new "never fires on profile-accepted input" lemma in each of Peer_Head, Peer_Head_Profile, Peer_Fields, Peer_Body (`framing_invariant`). That is more than a moderate effort for a small gain (only messages with several Content-Length lines, where a peer would repair one list and not another), so it was stopped as instructed.
