# Naming conventions

## Prefixes

| Prefix | Meaning |
|---|---|
| `netty_` | Modelled behaviour of Netty (class and method names follow the Java: `netty_decode_read_chunk_size` is `READ_CHUNK_SIZE`, `netty_get_chunk_size` is `getChunkSize`). Constants ending in `_assumed_fix_af_NN` are the assumed fixes of `ASSUMED_FIXES.md`. |
| `es_` | Modelled behaviour of Elasticsearch: the pipeline handlers (`es_decompressor_step` = `HttpContentDecompressor`, `es_content_size_step` = `Netty4HttpContentSizeHandler`, `es_empty_chunk_step` = `Netty4EmptyChunkHandler`, `es_pipelining_step` = `Netty4HttpPipeliningHandler`), their composition (`es_step`, `es_run`, `es_events`) and the configurations (`es_cfg_*`). `es_profile_*` is the HTTP profile ES is held to. |
| `peer_` | The model of a peer (another HTTP recipient) reading a stream (`peer_reads`, `peer_outcome`). |
| `profile_` | The profile's own judgements (`profile_complete`, `profile_malformed`, ...). |
| `soundness_` | Proof machinery of the decoder soundness proof (`Netty_Contract/Proofs`). Never part of a statement a reader needs: invariants (`soundness_invariant`: the decoder's output so far agrees with the profile on the consumed octets; `soundness_pending_invariant`: the per-state invariant of the message in progress), step results (`soundness_step_result`, `soundness_step_continues`, `soundness_step_finishes`), and helpers for each stage (`soundness_header_field_*`, `soundness_header_stage_*`, `soundness_trailer_*`, `soundness_read_initial_*`, `soundness_framing_bridge_*`, `soundness_chunk_ext_*` and `soundness_chunk_line_*` for the chunk-size line and extension automaton). |
| `dispatch_` | Proof machinery of `dispatch_safe` (`dispatch_invariant`, `dispatch_message_ok`, `dispatch_group_step`, ...). |
| `segmentation_` | Helpers of `Segmentation_Reduction` (coalescing reads, the unproved `segmentation_resumable`). |
| `contract_part_*` | The per-part statements of the decoder contract (leading lines, request line, header fields, framing selection, Content-Length body, chunked body, chunk extensions, trailers). |

## Lemma names

`<subject>_<property>`: the name says what is concluded. Lemmas about a definition start with that definition's name. `_def`, `.simps`, `.induct` follow Isabelle conventions. Requirement-id names (`lex_5_1_01`, `pred_R9112_...`, `rq_R9112_...`) refer to rows of `REQUIREMENTS.md`.

## Abbreviations that remain

| Name | Meaning |
|---|---|
| `dm_*` | fields of `decoded_message` (`dm_head`, `dm_data`, `dm_trailers`, `dm_last`); `dm_complete`, `dm_failure` are the decoded-message predicates |
| `req_*` | fields of `http_request` (`req_method`, `req_target`, `req_version`, `req_fields`, `req_body`) |
| `AF-NN` | assumed fix NN (`ASSUMED_FIXES.md`); `ES-AF1` is the Elasticsearch fix |
| `D1`..`D6` | divergences between the decoder and the profile (`Netty_Contract/CONTRACT.md`) |
| `HOD`, `HRD`, `N4` | in docs, short for `HttpObjectDecoder`, `HttpRequestDecoder`, `Netty4HttpServerTransport` file names |
| `cfg`, `segs` | configuration; the list of reads (segmentation) of the input |
| `ms`, `evs`, `objs` | messages, ES events, decoder objects (lists) |
| `st`, `st1`, `st2`; `o1`, `o2` | decoder states and outputs, numbered in order of occurrence |
| `ows`, `bws`, `sp`, `ctl`, `lf`, `crlf` | RFC 9110/9112 terms: optional/bad whitespace, space, control octet, line feed, CR LF |
| `ext` | chunk extension |
| `input_closed` | parameter: the channel's input has ended (`channelInputClosed`) |
| `pending`, `unconsumed`, `closed_messages`, `pending_objs`, `closed_objs` | in the soundness proof, the octets of the message in progress, the buffered octets not yet consumed, the messages already closed, and the objects emitted for the message in progress and for the closed ones |
