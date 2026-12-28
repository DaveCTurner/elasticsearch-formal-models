#!/usr/bin/env python3
"""Generate conformance/COVERAGE_MATRIX.md (plan step E5) and check that it is accurate.

Usage (from isabelle/http):  python3 conformance/coverage_matrix.py [--check]

* The requirement rows (ids, levels, predicate names, check kinds) are read from Requirements/Predicates.thy
  (`requirement_table`) and the Part A rows (ids, levels, classes, prior rows, notes) from conformance/REQUIREMENTS_SERVER.md.
* The judgement columns (implementation model, proof, assumed fix, status) are the hand-written tables PART_A and TABLE_ONLY below.
  When a proof, an exception or a contract changes (`es_c1_row_exceptions`, CONTRACTS.md), edit them here.
* Every identifier written in backticks in a judgement cell that looks like an Isabelle name (letters, digits, underscores, at least one
  underscore) must occur as a whole word in some .thy file; the script fails otherwise.  Java names contain dots and are not checked.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Status vocabulary (K-EARLY-blocked = decoder-level proof possible, trace-level blocked by K-EARLY; see es_row_status): proved / partial (part proved, part exception) / exception / contract / out of scope.
# Row format: (spec predicate, implementation model, proof, assumed fix, status)

REQ_LINE_PROOFS = (
    "`es_c1_trace_of_request_line_outside_grammar` and its corollaries in `Conformance_C1_Rows` (bad method: `es_c1_trace_of_bad_method_row_for_all_segmentations`, "
    "bad target: `es_c1_trace_of_bad_request_target_row_for_all_segmentations`, bad version: `es_c1_trace_of_bad_http_version_row_for_all_segmentations`), "
    "`es_c1_trace_of_bad_visible_request_line_assumed_fixes`. "
    "Characterisation (arbitrary bytes, delimited defects): `es_c1_headline_for_delimited_head_defects`, `es_decoder_fails_first_head_of_delimited_head_defect`, "
    "`es_delimited_head_defect_stream_malformed`, `es_hc_leading_cr_first_head` (leading CR, AF-20), AF-21 separators. "
    "Timeliness exceptions (unterminated first line, bad last header line, FIN in skip/READ_INITIAL): malformed but not answered promptly, never accepted. "
    "Exception: a bare LF in the first line or inside a header line (not attempted), a defect followed by lines but no empty line yet, body-phase failures (K-EARLY)")

DECODER_FAILURE_IMPL = (
    "`netty_decode_read_initial`, `netty_request_decoder_create_message`, `netty_read_headers`; "
    "`es_pipelining_read_rejection`, `es_handle_incoming_request`, `es_rest_controller_dispatch_bad_request`, `es_default_rest_channel_send_response`; "
    "machine `es_machine_failed_head_answered_and_closed`")

PART_A = {
    "S9112-2.2-01": ("`rq_R9112_2_2_10` (Grammar); C1 `malformed_input_rejected`", DECODER_FAILURE_IMPL, REQ_LINE_PROOFS +
                     "; header-line defects: see S9112-5.1-01, S9112-2.2-03 and R9110-5.5-04; framework `es_c1_trace_of_violated_row`, `es_c1_of_covered_streams`",
                     "AF-01, AF-03, AF-06, AF-08, AF-09", "partial"),
    "S9112-2.2-02": ("`pred_R9112_2_2_04`", "request line: `netty_split_initial_line` (CR is a separator); header: `netty_split_header`, `es_value_rejected_validator`",
                     "strict policy: a CR in a header value: `es_c1_trace_of_bare_cr_in_value_row_for_all_segmentations`, `es_c1_trace_of_bare_cr_in_request_line_row_for_all_segmentations` (no_leniency, AF-21); "
                     "exception: a CR in a header name",
                     "AF-21, AF-19", "partial"),
    "S9112-2.2-03": ("`pred_R9112_2_2_09`", "`netty_split_header`, `netty_read_headers_loop`",
                     "`es_header_line_with_whitespace_name_rejected` (first-line case, decoder-loop level); exception: no trace theorem (not in `es_c1_trace_of_...` form)",
                     "AF-01", "partial"),
    "S9112-3-01": ("`pred_R9112_3_02`", "`netty_http_method_value_of` accepts any token; the REST layer answers (405)",
                   "exception: not attempted (status 501, not 400; needs a model of the implemented methods)", "AF-05, AF-17", "exception"),
    "S9112-3-02": ("`pred_R9112_3_03`", "`netty_config_max_initial_line_length`, `netty_split_initial_line` (too-long line is a decoder failure, answered 400)",
                   "exception: limits are outside the C1 scope (`es_limits_hypothesis`); status 414 not 400; segmentation dependence shown by `netty_exact_limit_line_split_between_cr_and_lf`",
                   "AF-05, AF-18", "exception"),
    "S9112-3-03": ("none (constraint on the limit parameter)", "`netty_elasticsearch_decoder_config` (default 4096)",
                   "out of scope: a recommendation on configuration, not a property of a trace", "AF-05", "out of scope"),
    "S9112-3.2-01": ("`rq_R9112_2_2_10` (Grammar row; the 301 alternative is not modelled)", DECODER_FAILURE_IMPL, REQ_LINE_PROOFS,
                     "AF-03, AF-10", "partial"),
    "S9112-3.2-02": ("none (a 'no 2xx' predicate is not defined)", "as S9112-3.2-01",
                     "exception: no separate predicate; implied where the C1 theorems apply (the first response is the 4xx)", "AF-03", "exception"),
    "S9112-3.2-03": ("`pred_R9112_3_2_06`", "`netty_check_host_header_assumed_fix_af_04` (switch `netty_fix_host_header`); nothing in the REST layer model",
                     "exception: not attempted (decoder check exists only as an assumed fix; rows needing AF-04)", "AF-04", "exception"),
    "S9112-5.1-01": ("`pred_R9112_5_1_01`", "`netty_split_header`, `netty_header_parser_step`, `netty_read_headers_loop`",
                     "`es_c1_trace_of_ws_before_colon_row_for_all_segmentations` (delimited head, every segmentation; `es_ws_before_colon_outside_grammar`), `es_c1_trace_of_ws_before_colon_row_assumed_fixes`; "
                     "loop level: `es_header_line_with_whitespace_name_rejected`", "AF-01 (the close)", "proved"),
    "S9112-5.2-01": ("`pred_R9112_5_2_02`", "`netty_read_headers_handle_line_checked` (AF-22 rejects continuation lines), `netty_read_headers_handle_line`",
                     "exception: strict policy, the decoder rejects obs-fold under AF-22 (`netty_fix_obs_fold`, examples in the decoder theory); "
                     "trace theorem pending (needs pending-header head invariants)", "AF-22, AF-19", "exception"),
    "S9112-6.1-01": ("C2 `well_formed_input_not_rejected_by_syntax`", "`netty_decode_read_chunk_size`, `netty_decode_read_chunked_content`",
                     "exception: C2 is not yet proved for the machine (phase E3)", "AF-08", "exception"),
    "S9112-6.1-07": ("`pred_R9112_6_1_09`", "`netty_read_headers_transfer_encoding` (switch `netty_fix_unknown_transfer_coding`)",
                     "exception: not attempted (status 501; framing rows)", "AF-16", "exception"),
    "S9112-6.1-09": ("`pred_R9112_6_1_12` (MAY, off in `enabled_default`)", "`netty_handle_transfer_encoding_chunked_with_content_length`",
                     "out of scope: MAY, not in the default selection (Netty removes Content-Length and decodes chunked)", "", "out of scope"),
    "S9112-6.1-10": ("none (prior row R9112-6.1-13 is not in the table; the close is the nearest row `pred_R9112_6_3_02`)", "`netty_handle_transfer_encoding_chunked_with_content_length`; close: `es_http_utils_should_close_connection`",
                     "exception: not attempted (the request is accepted; a close after it is not modelled as a row)", "AF-01", "exception"),
    "S9112-6.1-11": ("none (prior row R9112-6.1-14 is not in the table)", "`netty_read_headers_transfer_encoding` (HTTP/1.0 with Transfer-Encoding)",
                     "exception: no spec row; a by-eval example in Framing_Lift (HTTP/1.0 + Transfer-Encoding gives 400 and close) only", "AF-06", "exception"),
    "S9112-6.3-01": ("`pred_R9112_6_3_02` (OUGHT, off in `enabled_default`)", "`netty_handle_transfer_encoding_chunked_with_content_length`, `netty_read_headers_transfer_encoding`",
                     "`es_transfer_encoding_with_content_length_decoder_fails` (Framing_Agreement); `es_decoder_fails_first_head_of_framing_failure`, `es_c1_trace_of_transfer_encoding_with_content_length` (Framing_Lift; conditional on the row being selected and its close origin being closing)", "AF-01, AF-16", "partial"),
    "S9112-6.3-02": ("`pred_R9112_6_3_04`", "`netty_read_headers_transfer_encoding`", "`es_decoder_fails_first_head_of_framing_defect` (all segmentations), `es_c1_trace_of_framing_defect`, `es_c1_headline_for_framing_defects` (Framing_Lift); decoder step: `es_framing_defect_fails_content_length_then_transfer_encoding` (spec side `es_framing_defect_stream_malformed`)", "AF-01, AF-16, AF-24", "proved"),
    "S9112-6.3-03": ("`pred_R9112_6_3_05`", "`netty_read_headers_content_length`", "`es_decoder_fails_first_head_of_framing_defect` (all segmentations), `es_c1_trace_of_framing_defect`, `es_c1_headline_for_framing_defects` (Framing_Lift); decoder step: `es_framing_defect_fails_content_length_then_transfer_encoding` (spec side `es_framing_defect_stream_malformed`)", "AF-01", "proved"),
    "S9112-6.3-04": ("`pred_R9112_6_3_05` (row `rq_R9112_6_3_06`)", "`netty_read_headers_content_length`", "`es_decoder_fails_first_head_of_framing_defect` (all segmentations), `es_c1_trace_of_framing_defect`, `es_c1_headline_for_framing_defects` (Framing_Lift); decoder step: `es_framing_defect_fails_content_length_then_transfer_encoding` (spec side `es_framing_defect_stream_malformed`)", "AF-01", "proved"),
    "S9112-6.3-05": ("C3 `incomplete_input_not_answered` (prior row R9112-6.3-09 is not in the table)", "`es_machine_step_client_input_closed`; `es_machine_execution_input_closed_shape`",
                     "exception: C3 is not yet proved for the machine (phase E3); the FIN is modelled (`es_machine_behaviour_input_closed_is_last_input`)", "", "exception"),
    "S9112-6.3-06": ("framing (`Framing`): no Content-Length and no Transfer-Encoding means no body", "`netty_fix_websocket_content_length`, `netty_decode_read_fixed_length_content`",
                     "exception: not attempted", "AF-07", "exception"),
    "S9112-6.3-07": ("`pred_R9112_6_3_11` (MAY, off in `enabled_default`)", "no 411 path in the model", "out of scope: MAY, not in the default selection", "", "out of scope"),
    "S9112-7.1-01": ("none (overflow of the chunk size)", "`netty_decode_read_chunk_size`, `netty_get_chunk_size`", "decoder step (size part): `es_chunk_size_of_digits`, `es_chunk_size_line_iff`, `es_chunk_size_fails_without_digits` (Chunk_Size_Agreement); trace level K-EARLY-blocked (body phase); body-phase pipeline level (T2, PROVISIONAL): `es_pipelining_receive_failed_content_writes_400_and_closes`, `es_body_defect_closed` (Body_Phase_Rejection)", "AF-02", "partial"),
    "S9112-7.1.1-01": ("C2 (extensions do not change the body)", "`netty_decode_read_chunk_size` (switch `netty_fix_chunk_extension`)", "decoder step: `es_ext_automaton_iff_chunk_ext` (automaton = `chunk_ext`), `es_chunk_size_line_with_extensions_iff` (Chunk_Extension_Agreement), under the AF-08 variant; trace level K-EARLY-blocked; body-phase pipeline level (T2, PROVISIONAL): `es_pipelining_receive_failed_content_writes_400_and_closes`, `es_body_defect_closed` (Body_Phase_Rejection)", "AF-02, AF-08", "partial"),
    "S9112-7.1.2-03": ("none (no predicate in the table; the spec side is `parses_field_line`)", "`netty_read_trailing_headers`, `netty_validate_dropped_trailer_assumed_fix_af_09`",
                       "decoder step: `es_add_pending_trailer_unacceptable_fails`, `es_read_trailing_headers_throws_on_line_outside_grammar` (Trailer_Agreement), under AF-09 and AF-22; trace level K-EARLY-blocked; body-phase pipeline level (T2, PROVISIONAL): `es_pipelining_receive_failed_content_writes_400_and_closes`, `es_body_defect_closed` (Body_Phase_Rejection)", "AF-02, AF-09", "partial"),
    "S9112-7.1.1-02": ("`pred_R9112_7_1_1_02` (OUGHT, off in `enabled_default`)", "`netty_config_max_chunk_size`",
                       "out of scope: OUGHT, not in the default selection", "AF-18", "out of scope"),
    "S9110-6.2-01": ("`pred_R9110_6_2_07`", "`netty_http_version_value_of_assumed_fix_af_06`", "exception: C2-type, not attempted", "AF-06", "exception"),
    "S9110-8.6-01": ("none (overflow of Content-Length)", "`netty_read_headers_content_length`", "exception: not attempted", "", "exception"),
    "S9110-8.6-02": ("`pred_R9112_6_3_05` (`CL_list_of_equal_values`)", "`netty_read_headers_content_length`", "exception: not attempted", "", "exception"),
    "S9110-9.1-01": ("`pred_R9110_9_1_02`", "`netty_http_method_value_of` (any token); REST layer", "exception: not attempted (the REST layer decides; status 405 instead of 501)", "AF-17", "exception"),
    "S9110-9.1-02": ("none (REST handler lookup)", "REST layer, a black box", "contract: K-STATUS (`es_rest_response_contract`); the 405 is the REST layer's", "AF-17", "contract"),
    "S9110-9.3.6-01": ("`pred_R9110_9_3_6_02`", "not modelled (no CONNECT handling)", "exception: not attempted", "", "exception"),
    "S9110-10.1.1-01": ("`pred_R9110_10_1_1_04a` (MAY, off in `enabled_default`)", "`es_content_size_handle_request`, `es_expectation_failed_close_response`",
                        "out of scope: MAY, not in the default selection; the 417 behaviour is modelled in `Netty4HttpContentSizeHandler`", "AF-14, AF-15", "out of scope"),
    "S9110-10.1.1-02": ("none (trace predicate not defined)", "`es_content_size_expect_value` (switch `es_fix_expect_handling`)", "exception: examples only (`es_ex_expect_request`)", "AF-15", "exception"),
    "S9110-10.1.1-03": ("none", "`es_content_size_sends_continue`", "out of scope: MAY (a permission)", "AF-15", "out of scope"),
    "S9110-10.1.1-04": ("none (trace predicate not defined)", "`es_content_size_sends_continue`, `es_continue_response`", "exception: examples only (`es_ex_expect_request`); the 100 is an interim response outside the REST contract (CONTRACTS.md)", "AF-14, AF-15", "exception"),
    "S9110-10.1.1-05": ("none (trace predicate not defined)", "`es_content_size_handle_request`", "exception: as S9110-10.1.1-04", "AF-14, AF-15", "exception"),
    "S9110-15.5.1-01": ("`rq_status` of the rows; C1 `malformed_input_rejected`", "`es_bad_request_response_has_status_400`",
                        "`es_first_response_has_status_of_line`, `es_bad_request_response_has_status_400` (the transport's 400); the status of each row is the one proved in its C1 theorem", "", "proved"),
    "S9110-15.5.12-01": ("see S9112-6.3-07", "no 411 path", "out of scope: see S9112-6.3-07", "", "out of scope"),
    "S9110-15.5.14-01": ("none (limit parameter `http.max_content_length`)", "`es_content_size_reject`, `es_too_large_close_response`, `es_content_size_state_after_too_large_content`",
                         "exception: not attempted (413 is chosen by the handler; the examples are `es_ex_content_size_run`)", "AF-13, AF-14", "exception"),
    "S9110-15.5.15-01": ("see S9112-3-02", "see S9112-3-02", "exception: see S9112-3-02", "AF-05", "exception"),
    "S9110-15.5.18-01": ("see S9110-10.1.1-01", "see S9110-10.1.1-01", "out of scope: see S9110-10.1.1-01", "", "out of scope"),
    "S9110-15.6.2-01": ("see S9112-6.1-07, S9110-9.1-01", "see there", "exception: see S9112-6.1-07, S9110-9.1-01", "AF-16, AF-17", "exception"),
    "S9110-15.6.6-01": ("`pred_R9110_6_2_06` (MAY, off in `enabled_default`)", "`netty_http_version_value_of_assumed_fix_af_06` (505 for a major version other than 1)",
                        "out of scope: MAY, not in the default selection; the version decoding is proved only as a C1 side condition (`es_version_accepted_is_http_version`)", "AF-06", "out of scope"),
}

# Requirement-table rows that no Part A row names as its prior row: (implementation model, proof, assumed fix, status)
TABLE_ONLY = {
    "R9110-5.5-04": ("`netty_split_header`, `es_value_rejected_validator`, `es_add_pending_header_fails`",
                     "`es_c1_trace_of_control_in_value_row_for_all_segmentations` with `es_c1_trace_of_nul_in_value_row_for_all_segmentations`, `es_c1_trace_of_cr_in_value_row_for_all_segmentations`; "
                     "exception: continuation lines (trimmed by `String.trim`, a finding)", "AF-19", "partial"),
    "R9112-7.1-02": ("`netty_decode_read_chunk_size`, `netty_decode_read_chunked_content`, `es_pipelining_reject_failed_content_assumed_fix_af_02`, `es_reject_inflight_request_assumed_fix_af_02`",
                     "K-EARLY-blocked: the strong C1 needs a stronger contract (the REST layer may answer before the body is parsed); body-phase pipeline level (T2, PROVISIONAL): `es_pipelining_receive_failed_content_writes_400_and_closes`, `es_body_defect_closed` (Body_Phase_Rejection); the all-segmentation trace lift is not proved", "AF-02, AF-08", "exception"),
    "R9112-7.1-04": ("`netty_read_headers_transfer_encoding`", "exception: not attempted", "AF-16", "exception"),
    "R9112-7.2-01": ("`netty_read_headers_transfer_encoding`", "exception: not attempted", "AF-16", "exception"),
    "R9110-6.2-06": ("`netty_http_version_value_of_assumed_fix_af_06`", "out of scope: MAY, not in the default selection", "AF-06", "out of scope"),
    "R9110-7.1-01": ("not modelled (authority and asterisk form; REST layer)", "exception: not attempted", "AF-03", "exception"),
    "R9110-9.3.6-02": ("not modelled (no CONNECT handling)", "exception: not attempted", "", "exception"),
    "R9112-3.3-01": ("none", "out of scope: MAY, not in the default selection", "AF-03", "out of scope"),
    "R9112-C.1-01": ("`netty_split_initial_line` (two words), `netty_request_decoder_create_message`, `netty_http_version_value_of_assumed_fix_af_06` (the empty version is refused)",
                     "`es_c1_trace_of_http_09_row_for_all_segmentations`, `es_c1_trace_of_http_09_row_assumed_fixes` (via `es_http_09_line_outside_grammar`); the row is OUGHT, so it needs a selection that enables it", "AF-06", "proved"),
    "R9110-4.2.1-02": ("`netty_check_request_target_assumed_fix_af_03` (the decoder accepts absolute-form targets unchecked as shipped)", "exception: semantic URI check, not attempted", "AF-03", "exception"),
    "R9110-4.2.2-02": ("as R9110-4.2.1-02", "exception: semantic URI check, not attempted", "AF-03", "exception"),
    "R9110-4.2.4-02": ("as R9110-4.2.1-02", "exception: semantic URI check, not attempted", "AF-03", "exception"),
    "R9110-5.4-02": ("`netty_config_max_header_size`, `netty_read_headers`", "exception: limits are outside the C1 scope (`es_limits_hypothesis`, `netty_limits_ok_initial`)", "AF-05, AF-18", "exception"),
    "R9110-9.3.1-01": ("none (the REST layer sees the content)", "out of scope: MAY, not in the default selection; a method-semantics question for the REST layer", "", "out of scope"),
    "R9110-9.3.2-03": ("none (the REST layer sees the content)", "out of scope: as R9110-9.3.1-01", "", "out of scope"),
    "R9110-9.3.5-01": ("none (the REST layer sees the content)", "out of scope: as R9110-9.3.1-01", "", "out of scope"),
    "R9110-10.1.1-04a": ("`es_content_size_handle_request`, `es_expectation_failed_close_response`", "out of scope: MAY, not in the default selection", "AF-14, AF-15", "out of scope"),
}


def theory_text():
    return {p: p.read_text() for p in sorted(ROOT.glob("**/*.thy")) if "wip" not in p.parts}


def read_table():
    text = (ROOT / "Requirements/Predicates.thy").read_text()
    start = text.index("definition requirement_table")
    entries = re.findall(r"\(rq_(\w+), (Lexical|Semantic|Grammar)(?: (pred_\w+))?\)", text[start:start + 4000])
    result = []
    for name, kind, pred in entries:
        m = re.search(r"rq_%s = mkreq ''([^']+)'' ''[^']*'' ''[^']*'' (\w+)" % name, text)
        if m:
            rid, level = m.group(1), m.group(2)
        else:
            m = re.search(r"rq_%s = mkreq_content_on ''([^']+)''" % name, text)
            rid, level = m.group(1), "MAY"
        result.append((rid, level, kind, pred or "(the language itself)", "rq_" + name))
    return result


def read_part_a():
    text = (ROOT / "conformance/REQUIREMENTS_SERVER.md").read_text()
    part = text[text.index("## Part A"):text.index("## Part B")]
    rows = []
    for line in part.splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if cells and cells[0].startswith("S9") and len(cells) >= 7:
            rows.append(dict(id=cells[0], level=cells[1], fam=cells[2], cls=cells[3], prior=cells[4], note=cells[5]))
    return rows


def cell(s):
    return s.replace("|", "\\|")


def build():
    table = read_table()
    part_a = read_part_a()
    by_prior = {}
    for row in part_a:
        by_prior.setdefault(row["prior"], []).append(row["id"])
    out = []
    w = out.append
    w("# Requirement-indexed coverage matrix (plan step E5)\n")
    w("Generated by `conformance/coverage_matrix.py` from `Requirements/Predicates.thy` (`requirement_table`), `conformance/REQUIREMENTS_SERVER.md` (Part A) and the judgement tables in the script; "
      "every Isabelle name cited here is checked to exist in a theory (`--check`). Do not edit by hand: edit the script and regenerate.\n")
    w("**Statuses.** `proved`: a theorem states it for the machine, within the scope named; `partial`: part is proved, the rest is an exception; `exception`: not proved, reason given "
      "(a counterexample, a finding, or work not yet attempted); `contract`: assumed of the REST layer (CONTRACTS.md, `K-...`); `out of scope`: not a claim of the model (reason given; "
      "includes MAY and OUGHT rows, which are off in `enabled_default`).\n")
    w("**Conventions.** C1 theorems quantify over every cutting of the client bytes into reads and are stated for the assumed-fixes machine `es_machine_assumed_fixes` "
      "(`es_variant_assumed_fixes`, decoder variant with all fixes), against the strict `no_leniency` and the REST contract; the scope is a *delimited head defect* (`es_delimited_head_defect`, Head_Characterisation; per-row corollaries in `Conformance_C1_Rows`). "
      " Assumed fixes are in `ASSUMED_FIXES.md`; the as-shipped behaviour is reproducible with the variant switches and demonstrated by examples.\n")
    w("## Table 1. Part A: request-triggered obligations (`REQUIREMENTS_SERVER.md`)\n")
    w("| Requirement id | Level | Spec predicate | Implementation model | Proof | Assumed fix | Status |")
    w("|---|---|---|---|---|---|---|")
    for row in part_a:
        spec, impl, proof, af, status = PART_A[row["id"]]
        w("| %s (prior %s) | %s | %s | %s | %s | %s | **%s** |" % (row["id"], row["prior"], row["level"], cell(spec), cell(impl), cell(proof), af or "-", status))
    w("\n## Table 2. The rows of `requirement_table` (the `malformed_request` rows)\n")
    w("One line per row of the table. A row that is the prior row of a Part A requirement inherits the judgement of that row.\n")
    w("| Row id | Level | Kind | Spec predicate | Part A rows | Implementation model | Proof | Assumed fix | Status |")
    w("|---|---|---|---|---|---|---|---|---|")
    for rid, level, kind, pred, rq in table:
        linked = by_prior.get(rid, [])
        if rid == "R9112-6.3-06":
            linked = by_prior.get("R9112-6.3-06", [])
        if linked:
            spec, impl, proof, af, status = PART_A[linked[0]]
            proof = "see " + ", ".join(linked)
            statuses = {PART_A[x][4] for x in linked}
            status = status if len(statuses) == 1 else "partial"
            w("| %s | %s | %s | `%s` (`%s`) | %s | %s | %s | %s | **%s** |" % (rid, level, kind, pred, rq, ", ".join(linked), cell(impl), proof, af or "-", status))
        else:
            impl, proof, af, status = TABLE_ONLY[rid]
            w("| %s | %s | %s | `%s` (`%s`) | - | %s | %s | %s | **%s** |" % (rid, level, kind, pred, rq, cell(impl), cell(proof), af or "-", status))
    w("\n## Counts\n")
    counts = {}
    for row in part_a:
        counts[PART_A[row["id"]][4]] = counts.get(PART_A[row["id"]][4], 0) + 1
    w("Table 1 (%d rows): %s.\n" % (len(part_a), ", ".join("%d %s" % (n, s) for s, n in sorted(counts.items()))))
    return "\n".join(out) + "\n", table, part_a


def check(markdown, table, part_a):
    texts = "\n".join(theory_text().values())
    words = set(re.findall(r"[A-Za-z0-9_']+", texts))
    problems = []
    for name in set(re.findall(r"`([A-Za-z][A-Za-z0-9_']*_[A-Za-z0-9_']*)`", markdown)):
        if name not in words:
            problems.append("unknown Isabelle name: " + name)
    ids = {r["id"] for r in part_a}
    for key in PART_A:
        if key not in ids:
            problems.append("PART_A has a row not in REQUIREMENTS_SERVER.md: " + key)
    for key in ids:
        if key not in PART_A:
            problems.append("Part A row without judgement: " + key)
    linked = {r["prior"] for r in part_a}
    for rid, *_ in table:
        if rid not in linked and rid not in TABLE_ONLY:
            problems.append("table row without judgement: " + rid)
    for key in TABLE_ONLY:
        if key not in {t[0] for t in table}:
            problems.append("TABLE_ONLY has a row not in the table: " + key)
    for key, (_, _, _, _, status) in PART_A.items():
        if status not in ("proved", "partial", "exception", "contract", "out of scope"):
            problems.append("bad status " + key)
    return problems


def main():
    markdown, table, part_a = build()
    problems = check(markdown, table, part_a)
    for p in problems:
        print(p, file=sys.stderr)
    if problems:
        sys.exit(1)
    target = ROOT / "conformance/COVERAGE_MATRIX.md"
    if "--check" in sys.argv:
        if not target.exists() or target.read_text() != markdown:
            print("COVERAGE_MATRIX.md is out of date", file=sys.stderr)
            sys.exit(1)
    else:
        target.write_text(markdown)
        print("wrote", target)


if __name__ == "__main__":
    main()
