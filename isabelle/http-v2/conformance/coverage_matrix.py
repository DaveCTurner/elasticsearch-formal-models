#!/usr/bin/env python3
"""Generate conformance/COVERAGE_MATRIX.md from REQUIREMENTS.md and the Isabelle sources.

Reads the requirement rows of ../REQUIREMENTS.md, the requirement table and levels of
HTTP_Spec/Requirements/Predicates.thy, and the observation / extra sets of
HTTP_Profile/Profile_Choices.thy. Run from anywhere: python3 conformance/coverage_matrix.py
"""
import re, pathlib, collections

root = pathlib.Path(__file__).resolve().parent.parent
req_md = (root / "REQUIREMENTS.md").read_text().splitlines()
pred = (root / "HTTP_Spec/Requirements/Predicates.thy").read_text()
prof = (root / "HTTP_Profile/Profile_Choices.thy").read_text()

levels = {}
for m in re.finditer(r"mkreq ''([^']+)'' ''[^']*'' ''[^']*'' (\w+)", pred):
    levels[m.group(1)] = m.group(2)
tbl = re.search(r"definition requirement_table.*?\]\\<close>", pred, re.S).group(0)
in_table = set()
for m in re.finditer(r"\(rq_(R\d+)_([\w]+), ", tbl):
    rfc, rest = m.group(1), m.group(2)
    parts = rest.split("_")
    # rest like 2_2_04 / 3_02 / 6_1_12 / 9_3_6_02 / 10_1_1_04a ; id = R<rfc>-<sec dotted>-<nn>
    in_table.add((rfc, tuple(parts)))
ids_table = {}
for rfc, parts in in_table:
    ids_table["%s-%s-%s" % (rfc, ".".join(parts[:-1]), parts[-1])] = True


def set_of(name):
    m = re.search(r"definition %s ::.*?=\s*\{(.*?)\}\\<close>" % name, prof, re.S)
    return set(re.findall(r"''([^']+)''", m.group(1)))


observations = set_of("es_profile_observations")
extra = set_of("es_profile_enforced_extra")
obs_no = {"R9112-2.2-04": "O-1", "R9112-3.2-06": "O-2", "R9112-7.2-01": "O-3", "R9110-7.1-01": "O-4",
          "R9110-9.3.6-02": "O-5", "R9110-4.2.1-02": "O-6", "R9110-4.2.2-02": "O-6", "R9110-4.2.4-02": "O-7"}
strict = {"MUST", "MUST_NOT", "SHOULD", "SHOULD_NOT"}

# framing rows: the boundary theorems (HTTP_Profile.Peer_Boundary) are about these
framing = ("R9112-6.", "R9112-7.1", "R9112-2.2-0", "R9112-2.2-10", "R9112-3-0", "R9112-5.", "R9110-5.5")

rows = []
for ln in req_md:
    if not re.match(r"^\| R\d+-", ln):
        continue
    c = [x.strip() for x in ln.strip().strip("|").split(" | ")]
    rid = c[0]
    if len(c) >= 6 and not c[1].startswith("§"):
        rows.append(dict(id=rid, level=c[1], disp=c[3], resp=c[4], note=c[5] if len(c) > 5 else ""))
    elif len(c) >= 4:
        rows.append(dict(id=rid, level="NK", disp=c[2], resp="-", note=c[3]))

out = collections.OrderedDict()
reasons = collections.defaultdict(list)


vacuous = {"R9112-3-02": "max_method_length", "R9112-3-03": "max_target_length", "R9112-6.1-09": "known_codings",
           "R9110-5.4-02": "max_field_*_length", "R9110-9.1-02": "known_methods"}
rejection_only = {"R9112-6.3-04", "R9112-6.3-05", "R9112-6.3-06"}
deviation = {"R9112-3.2-06", "R9110-9.3.6-02", "R9110-4.2.1-02", "R9110-4.2.2-02"}


def classify(r):
    rid, lvl, disp = r["id"], levels.get(r["id"], r["level"]), r["disp"]
    fr = rid.startswith(framing)
    if rid in vacuous:
        return "VACUOUS (parameter None)", "selected, but the check is `False` because `%s = None` in `es_profile_config` (limits / known sets out of scope); no theorem content" % vacuous[rid]
    if rid == "R9110-6.2-07":
        return "DELIBERATE DEVIATION", "SHOULD process HTTP/1.2+ as 1.1: the check is vacuous (`False`) and the profile REJECTS every version except exactly HTTP/1.0 and HTTP/1.1 (`es_profile_request_ok`, AF-06)"
    if rid in deviation:
        return "KNOWN DEVIATION (MUST accepted)", "%s: a MUST-level rejection that the profile ACCEPTS (ES does not check it); not framing, but affects routing; a future profile-narrowing candidate (PROFILE.md section 4)" % obs_no[rid]
    if rid in rejection_only:
        return "ENFORCED (rejection only; status/close not modelled)", "the profile rejects (`expected_outcome`; `dispatch_safe`); the required 400 + close is not modelled (out of scope); peers: `boundary_unambiguous`"
    if rid in ids_table:
        if rid in observations:
            return "OBSERVATION", "%s: checked by the spec, left out of `es_profile_selection`; ES tolerates it (PROFILE.md section 4); milder than the known deviations" % obs_no.get(rid, "O-n")
        if rid in extra:
            return "ENFORCED+", "enforced beyond the default selection (`es_profile_enforced_extra`); `expected_outcome`, `decoder_sound_proved`, `boundary_unambiguous`"
        if lvl in strict:
            t = "`expected_outcome` rejects violations; decoder: `decoder_sound_proved`; ES: `dispatch_safe`"
            if fr:
                t += "; peers: `boundary_unambiguous`, `sequence_boundaries_agree`"
            return "ENFORCED", t
        return "TABLE, NOT SELECTED", "level %s: not in `es_profile_selection`; the profile accepts what the check would flag (Netty reading)" % lvl
    if disp.startswith("GRAMMAR"):
        return "GRAMMAR", "part of the strict language (`HTTP_message_request`, row R9112-2.2-10 `Grammar`); same theorems as ENFORCED"
    if disp == "LENIENCY":
        return "LENIENCY", "recipient allowance: one choice fixed per `es_profile_leniency` (PROFILE.md section 1); permitted peers may choose either (`Peer_Reading`)"
    if disp in ("SENDER-ONLY", "NOT-APPLICABLE"):
        return "N/A", "%s: no obligation on a server reading a request" % disp.lower()
    if disp.startswith("PREDICATE"):
        if r["resp"] not in ("—", "-", ""):
            reasons["status/close obligation"].append(rid)
            return "NOT COVERED", "obligation on the response/connection (status `%s`, close): out of scope of C1' (dispatch safety)" % r["resp"]
        reasons["no check in the table"].append(rid)
        return "NOT COVERED", "prose predicate with no entry in `requirement_table` (see list below)"
    return "OTHER", disp


cnt = collections.Counter()
lines = []
for r in rows:
    cat, how = classify(r)
    cnt[cat] += 1
    lines.append("| %s | %s | %s | %s | %s |" % (r["id"], levels.get(r["id"], r["level"]), r["disp"], cat, how))

with open(root / "conformance/COVERAGE_MATRIX.md", "w") as f:
    f.write("# Coverage matrix: RFC requirement rows -> profile choice and theorem\n\n")
    f.write("GENERATED by `conformance/coverage_matrix.py` from `REQUIREMENTS.md`, `HTTP_Spec/Requirements/Predicates.thy` (`requirement_table`, levels) and\n")
    f.write("`HTTP_Profile/Profile_Choices.thy` (`es_profile_observations`, `es_profile_enforced_extra`). Do not edit by hand; edit the script. The commentary section is in the script.\n\n")
    f.write("## How rows are covered\n\n")
    f.write("The headline chain for a row that the profile enforces (ENFORCED, ENFORCED+, GRAMMAR):\n\n")
    f.write("1. `HTTP_Profile.Expected_Outcome.expected_outcome` classifies a stream as complete / incomplete / malformed using the row (`es_profile_selection`).\n")
    f.write("2. `Netty_Contract.Decoder_Sound.decoder_sound_proved`: every complete message Netty emits is the profile's request (under the 12 assumed fixes).\n")
    f.write("3. `ES_Model.Dispatch_Safety.dispatch_safe`: what ES dispatches is the profile's parse, in order, nothing complete after the first malformed point (body-complete under ES-AF1).\n")
    f.write("4. Framing rows also: `HTTP_Profile.Peer_Boundary` (`boundary_unambiguous`, `sequence_boundaries_agree`, `framing_disagreement_implies_es_rejects`) and `ES_Model.End_To_End`.\n\n")
    f.write("## Summary\n\n| Category | Rows |\n|---|---|\n")
    for k, v in sorted(cnt.items()):
        f.write("| %s | %d |\n" % (k, v))
    f.write("| total | %d |\n\n" % sum(cnt.values()))
    f.write("""## What is not covered, and why

* **NOT COVERED, status/close obligations.** Rows whose obligation is a status code or closing the connection (400/414/501/505/..., `Connection: close`). The headline (C1') is about what reaches the REST layer;
  status codes, closing and response content are out of scope by the user's decision. They remain as `ASSUMED_FIXES.md` observations (the AF-01, AF-02, AF-05, AF-10 .. AF-17 family of the first development;
  none is modelled in v2).
* **NOT COVERED, no check in the table.** Prose predicates that the HTTP_Spec table does not implement (listed below). Each is either about the response, a proxy, or the target URI's content (O-4..O-7), or
  about a header whose semantic is not framing.
* **KNOWN DEVIATION (MUST accepted).** O-2 (missing/duplicate/invalid `Host`, R9112-3.2-06), O-5 (CONNECT empty port, R9110-9.3.6-02) and O-6 (empty host in an http/https URI, R9110-4.2.1-02 / 4.2.2-02)
  are MUST-level rejections that the profile ACCEPTS. The profile is NOT RFC-conformant there. This is a deliberate scope limit: they do not affect message framing (the anti-smuggling subject) but they do affect
  resource routing. Future profile-narrowing candidates, not harmless observations.
* **DELIBERATE DEVIATION, R9110-6.2-07.** HTTP/1.2+ SHOULD be processed as 1.1; the profile rejects every version other than HTTP/1.0 and HTTP/1.1.
* **VACUOUS (parameter None).** Selected rows whose check is `False` because the parameter (`max_*`, `known_*`) is `None`: the row is in the selection but constrains nothing.
* **ENFORCED (rejection only; status/close not modelled).** The profile rejects the message, which is what the theorems cover; the 400 + close the RFC also requires is outside the model.
* **OBSERVATION rows** (bare CR O-1, parameters on a compression coding O-3, `*`/authority form O-4, userinfo O-7): ES does not enforce them, they cannot move a message boundary, the profile tolerates them.
* **TABLE, NOT SELECTED**: optional ("may reject") rows that Netty does not take; the profile accepts with Netty's reading.
* **Length limits** (R9112-3-02/-03, R9110-5.4-02, 17.5): out of scope; every `max_*` is `None`, the contract is stated for inputs within the limits (`within_limits`), and AF-18 (segmentation-dependent verdict at the limit) is not a theorem premise except through `within_limits`.
* **Decoder completeness** (that every profile request IS delivered) is not proved (D5 open), so coverage of an ENFORCED row means: nothing the profile forbids is dispatched; not that everything it allows is.
* **Compression, Expect, TE codings other than chunked**: the profile has no compression (P0); `Expect` and `Transfer-Encoding` edits by ES are in the ES model (Q2, Q4).

## Rows not covered: details

""")
    for k, v in reasons.items():
        f.write("### %s (%d)\n\n%s\n\n" % (k, len(v), ", ".join(v)))
    f.write("## Matrix\n\n| ID | Level | Disp. | Category | Profile choice / theorem |\n|---|---|---|---|---|\n")
    f.write("\n".join(lines) + "\n")
print(dict(cnt), {k: len(v) for k, v in reasons.items()})
