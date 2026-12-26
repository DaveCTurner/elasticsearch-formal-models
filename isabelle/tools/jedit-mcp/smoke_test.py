#!/usr/bin/env python3
"""Exercise the MCP tools against a running plugin with a scratch HOL theory."""

import argparse
import json
import pathlib
import select
import subprocess
import sys
import tempfile
import time


def poll(call, accept, timeout=20):
    deadline = time.monotonic() + timeout
    while True:
        reply = call()
        if accept(reply):
            return reply
        if time.monotonic() >= deadline:
            raise AssertionError(f"Timed out. Last reply: {reply}")
        time.sleep(0.15)


def test(endpoint, theory, test_clear_required):
    adapter = pathlib.Path(__file__).with_name("stdio.py")
    client = subprocess.Popen(
        [sys.executable, str(adapter), str(endpoint)],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, encoding="utf-8",
    )
    request_id = 0

    def rpc(method, params, *, notification=False):
        nonlocal request_id
        request_id += 1
        request = {"jsonrpc": "2.0", "method": method, "params": params}
        if not notification:
            request["id"] = request_id
        client.stdin.write(json.dumps(request) + "\n")
        client.stdin.flush()
        if notification:
            return None
        if not select.select([client.stdout], [], [], 10)[0]:
            raise AssertionError(f"No response to {method}")
        reply = json.loads(client.stdout.readline())
        assert reply["id"] == request_id and "result" in reply, reply
        return reply["result"]

    def tool(name, **arguments):
        if name not in {"list_theories", "clear_required_theories"} and not {"paths", "root"} & set(arguments):
            arguments.setdefault("path", str(theory))
        return rpc("tools/call", {"name": name, "arguments": arguments})["structuredContent"]

    def replace(text, buffer):
        return tool("apply_edit", revision=buffer["revision"], whole_text=text)

    def utf16(text):
        return len(text.encode("utf-16-le")) // 2

    roots_file = pathlib.Path(endpoint).resolve().parent / "save_roots"
    previous_roots = roots_file.read_text(encoding="utf-8") if roots_file.is_file() else None
    roots_file.write_text(str(theory.parent) + "\n", encoding="utf-8")
    try:
        welcome = rpc("initialize", {
            "protocolVersion": "2025-11-25", "capabilities": {},
            "clientInfo": {"name": "jedit-mcp-smoke", "version": "1"},
        })
        assert welcome["protocolVersion"] == "2025-11-25", welcome
        rpc("notifications/initialized", {}, notification=True)
        names = {entry["name"] for entry in rpc("tools/list", {})["tools"]}
        assert names == {
            "list_theories", "open_theory", "read_theory", "reload_theory", "apply_edit", "check",
            "clear_required_theories", "proof_state", "find_theorems", "cancel", "save_theory",
        }, names

        original = theory.read_text(encoding="utf-8")
        opened = tool("open_theory")
        assert opened["status"] == "ready" and "text" not in opened, opened
        assert opened["length"] == utf16(original) and not opened["dirty"], opened
        with_text = tool("open_theory", include_text=True)
        assert with_text["text"] == original and with_text["revision"] == opened["revision"], with_text
        initial = tool("read_theory")
        assert initial["status"] == "ready" and initial["revision"] == opened["revision"], initial
        assert initial["length"] == utf16(original), initial
        assert initial["text"] == original or initial["truncated"], initial
        capped = tool("read_theory", limit=utf16(original) + 10)
        assert capped["text"] == original and not capped["truncated"] and "hint" not in capped, capped
        small = tool("read_theory", offset=0, limit=1)
        assert small["truncated"] and "find" in small["hint"] and small["length"] == utf16(original), small
        # A buffer longer than the default cap is cut at the cap unless limit is given. This only applies
        # when the theory is long enough (default cap 4000); the buffer text is not changed.
        if utf16(original) > 4000:
            assert initial["truncated"] and len(initial["text"]) <= 4000 and "hint" in initial, initial
        part = tool("read_theory", offset=6, limit=5)
        assert part["text"] == original[6:11] and part["truncated"], part
        found = tool("read_theory", find="n + 0")
        assert "text" not in found and found["matches"][0]["start"] == original.index("n + 0"), found
        assert found["matches"][0]["line"] == 5 and not found["truncated"], found
        assert any(pathlib.Path(item["path"]).resolve() == theory
                   for item in tool("list_theories")["theories"])
        listed = tool("list_theories")["theories"]
        mine = [item for item in listed if pathlib.Path(item["path"]).resolve() == theory]
        assert len(mine) == 1 and set(mine[0]) >= {"path", "revision", "length", "dirty", "status"}, mine
        opened_path = mine[0]["path"]
        assert tool("list_theories", prefix=opened_path)["theories"] == mine
        assert tool("list_theories", prefix=opened_path + "-no-such")["theories"] == []
        assert tool("list_theories", prefix=str(pathlib.Path(opened_path).parent))["theories"] == [
            item for item in listed if item["path"].startswith(str(pathlib.Path(opened_path).parent))]
        only = tool("list_theories", paths_only=True)
        assert set(only) == {"paths"} and only["paths"] == [item["path"] for item in listed], only
        assert tool("list_theories", prefix=opened_path, paths_only=True)["paths"] == [opened_path]
        revision = initial["revision"]
        failed = tool("check", revision=revision)
        assert failed["status"] == "failed" and failed["reason"] == "failed", failed
        assert any(diagnostic["severity"] == "error" for diagnostic in failed["diagnostics"]), failed

        before = poll(lambda: tool("proof_state", revision=revision,
                                   offset=original.index("by"), at="before"),
                      lambda reply: reply["status"] == "ready")
        assert "n" in before["state"] and "0" in before["state"], before
        print("Opened the live theory and inspected its failed proof and preceding goal.", flush=True)

        slow = original.replace("by (rule conjI)", """apply (tactic ‹(OS.Process.sleep (Time.fromSeconds 12); all_tac)›)
  by simp""")
        slow_edit = replace(slow, initial)
        assert slow_edit["dirty"] and slow_edit["revision"] != revision, slow_edit
        assert tool("check", revision=revision)["status"] == "conflict"
        assert theory.read_text(encoding="utf-8") == original
        slow_revision = slow_edit["revision"]
        started = time.monotonic()
        progress = tool("check", revision=slow_revision, slow_ms=250)
        assert progress["reason"] == "slow" and time.monotonic() - started < 10, progress
        assert any(item["slow"] for item in progress["running"]), progress
        running = next(item for item in progress["running"] if item["command"] == "apply")
        assert running["running_ms"] >= 250 and running["execution"], progress
        cancel = tool("cancel", revision=slow_revision, execution=running["execution"])
        assert cancel["status"] == "cancel_requested", cancel
        assert tool("check", revision=slow_revision)["status"] == "canceled"
        print("Tracked a slow unsaved proof step and canceled its execution.", flush=True)

        fixed = original.replace("by (rule conjI)", "by simp")
        fixed_edit = replace(fixed, tool("read_theory"))
        fixed_revision = fixed_edit["revision"]
        checked = tool("check", revision=fixed_revision)
        assert checked["status"] == "checked" and checked["reason"] == "checked", checked
        assert not checked["diagnostics"], checked
        immediate = tool("check", revision=fixed_revision, wait_ms=0)
        assert "reason" in immediate and immediate["status"] in {"checked", "running", "pending"}, immediate
        assert theory.read_text(encoding="utf-8") == original
        saved = tool("save_theory", revision=fixed_revision)
        assert saved["status"] in {"saving", "saved"}, saved
        poll(lambda: tool("read_theory"),
             lambda reply: reply["status"] == "ready" and not reply["dirty"])
        assert theory.read_text(encoding="utf-8") == fixed

        # Search a fact that exists only in the unsaved revision, by name and by subexpression.
        fact_source = fixed.replace("\nend", '''
definition mcp_fact_probe :: "nat ⇒ nat" where "mcp_fact_probe n = n"

lemma mcp_fact_probe_rule: "mcp_fact_probe n + 0 = n"
  by (simp add: mcp_fact_probe_def)

end''')
        fact_revision = replace(fact_source, tool("read_theory"))["revision"]
        assert tool("check", revision=fact_revision)["status"] == "checked"
        before_proof = utf16(fact_source[:fact_source.index("lemma mcp_fact_probe_rule")])
        after_proof = utf16(fact_source[:fact_source.rindex("\nend")])
        fact_location = {"name": "Mcp_Smoke.mcp_fact_probe_rule", "path": opened_path,
                         "line": fact_source.count("\n", 0, before_proof) + 1, "column": 7}
        for criteria in ("name: mcp_fact_probe_rule", '"mcp_fact_probe _ + _"'):
            for offset, marker in ((before_proof, "found nothing"), (after_proof, "mcp_fact_probe_rule:")):
                found = poll(lambda: tool("find_theorems", revision=fact_revision, offset=offset, query=criteria),
                             lambda reply: reply["status"] != "pending")
                assert found["status"] == "ready" and marker in found["output"], found
                assert found["locations"] == ([fact_location] if offset == after_proof else []), found
        imported = tool("find_theorems", revision=fact_revision, offset=after_proof,
                        query="name: List.rev_rev_ident", limit=1)
        assert imported["status"] == "ready" and len(imported["locations"]) == 1, imported
        location = imported["locations"][0]
        source = pathlib.Path(location["path"])
        assert location["name"] == "List.rev_rev_ident" and source.name == "List.thy", imported
        assert source.read_text(encoding="utf-8").splitlines()[location["line"] - 1].startswith(
            "lemma rev_rev_ident "), imported
        bad_query = tool("find_theorems", revision=fact_revision, offset=after_proof, query="name:")
        assert bad_query["status"] == "error" and bad_query["message"], bad_query
        stale = tool("find_theorems", revision=fixed_revision, offset=before_proof, query="name: mcp_fact_probe_rule")
        assert stale["status"] == "conflict", stale
        fixed_revision = replace(fixed, tool("read_theory"))["revision"]
        print("Found an unsaved fact only after its proof and located both live and imported facts.", flush=True)

        absent = theory.with_name("Mcp_Smoke_Missing.thy")
        assert not absent.exists()
        refused_missing = tool("open_theory", path=str(absent))
        assert "does not exist" in refused_missing["message"], refused_missing
        assert not absent.exists()
        outside = pathlib.Path("/tmp/jedit-mcp-outside.thy")
        outside.write_text("theory Outside\n  imports Main\nbegin\nend\n", encoding="utf-8")
        try:
            refused_open = tool("open_theory", path=str(outside))
            assert "save_roots" in refused_open["message"], refused_open
        finally:
            outside.unlink(missing_ok=True)
        print("Opened only an existing theory inside save_roots.", flush=True)
        if test_clear_required:
            second = theory.with_name("Mcp_Smoke_Second.thy")
            second.write_text("theory Mcp_Smoke_Second imports Main begin end\n", encoding="utf-8")
            tool("open_theory", path=str(second))
            second_buffer = poll(lambda: tool("read_theory", path=str(second)),
                                 lambda reply: reply["status"] == "ready")
            poll(lambda: tool("check", path=str(second), revision=second_buffer["revision"]),
                 lambda reply: reply["status"] == "checked")
            cleared = tool("clear_required_theories")["cleared"]
            assert {theory, second} <= {pathlib.Path(path).resolve() for path in cleared}, cleared
            assert tool("clear_required_theories")["cleared"] == []
            assert tool("read_theory")["revision"] == fixed_revision
            print("Cleared Required flags in both buffers without changing the theory revision.", flush=True)

        # Edits by text, with ASCII symbols decoded, and the errors for text that is missing or ambiguous.
        current = tool("read_theory")
        by_text = tool("apply_edit", revision=current["revision"], edits=[
            {"old_text": "lemma smoke", "new_text": "text \\<open>note\\<close>\n\nlemma smoke"},
        ])
        assert by_text["dirty"] and by_text["revision"] != current["revision"], by_text
        assert "text ‹note›\n\nlemma smoke" in tool("read_theory")["text"]
        for edits, message in [
            ([{"old_text": "n", "new_text": "m"}], "more than once"),
            ([{"old_text": "no such text", "new_text": "m"}], "does not occur"),
            ([{"old_text": "n", "text": "m"}], "either"),
        ]:
            refused = tool("apply_edit", revision=tool("read_theory")["revision"], edits=edits)
            assert message in refused["message"], refused
        again = tool("read_theory")
        restored = replace(fixed, again)
        assert tool("read_theory")["text"] == fixed and restored["length"] == utf16(fixed), restored

        # Diagnostics of check: the first failing proof is reported in full, later proofs are counted,
        # warnings are counted but listed only on request, and the list can be filtered, capped and summarized.
        multi = ("theory Mcp_Smoke\n  imports Main\nbegin\n\n"
                 "ML \u2039warning \"smoke warning\"\u203a\n\n"
                 "lemma one: \"True \u2227 True\"\nproof (rule conjI)\n"
                 "  show \"True\" by (rule conjI)\nnext\n  show \"True\" by (rule conjI)\nqed\n\n"
                 "lemma two: \"False\"\n  by simp\n\nend\n")
        multi_revision = replace(multi, tool("read_theory"))["revision"]
        report = tool("check", revision=multi_revision)
        assert report["status"] == "failed" and report["reason"] == "failed", report
        assert report["proof_unfinished"] == 0 and report["later_errors"] == 1, report
        assert report["errors"] >= 3 and report["warnings"] == 1, report
        listed = report["diagnostics"]
        assert len(listed) == report["errors"] - 1 >= 2, report
        assert all(item["severity"] == "error" and item["proof"]["command"] == "lemma"
                   and item["proof"]["start"] == multi.index("lemma one") for item in listed), report
        assert [item["role"] for item in listed] == ["primary"] + ["secondary"] * (len(listed) - 1), report
        assert [item["start"] for item in listed] == sorted(item["start"] for item in listed), report
        assert "truncated" not in report and "total_diagnostics" not in report, report
        assert tool("check", revision=multi_revision, diagnostics="errors_only")["diagnostics"] == listed
        silent = tool("check", revision=multi_revision, diagnostics="none")
        assert silent["status"] == "failed" and silent["diagnostics"] == [], silent
        assert silent["errors"] == report["errors"] and silent["warnings"] == 1, silent
        capped = tool("check", revision=multi_revision, max_diagnostics=1)
        assert capped["diagnostics"] == listed[:1] and capped["truncated"], capped
        assert capped["total_diagnostics"] == len(listed), capped
        brief = tool("check", revision=multi_revision, summary=True)
        assert "diagnostics" not in brief and brief["first_error"] == listed[0], brief
        assert brief["proof_errors"] == listed[1:] and brief["errors"] == report["errors"], brief
        assert "running_steps" in brief and brief["later_errors"] == 1, brief
        only_first = tool("check", revision=multi_revision, summary=True, max_diagnostics=0)
        assert only_first["first_error"] == listed[0] and only_first["proof_errors"] == [], only_first
        # Warnings are listed on request. This looks at the ML command alone, which has no error.
        ml_offset = multi.index("ML")
        quiet = tool("check", revision=multi_revision, offset=ml_offset)
        assert quiet["status"] == "checked" and quiet["warnings"] == 1 and quiet["diagnostics"] == [], quiet
        loud = tool("check", revision=multi_revision, offset=ml_offset, warnings=True)
        assert len(loud["diagnostics"]) == 1 and loud["diagnostics"][0]["severity"] == "warning", loud
        assert "smoke warning" in loud["diagnostics"][0]["message"], loud
        assert "role" not in loud["diagnostics"][0] and "proof" not in loud["diagnostics"][0], loud
        replace(fixed, tool("read_theory"))
        print("Reported the first failing proof in full, with later errors counted and warnings on request.", flush=True)

        # apply_edit with check: the new revision is checked in the same call, with the diagnostics of check.
        stale_revision = tool("read_theory")["revision"]
        refused = tool("apply_edit", revision="no-such-revision", edits=[{"old_text": "lemma smoke", "new_text": "lemma smoke"}],
                       check=True)
        assert refused["status"] == "conflict" and "applied" not in refused, refused
        broken = tool("apply_edit", revision=stale_revision, check=True, warnings=True, whole_text=multi)
        assert broken["applied"] is True and broken["revision"] != stale_revision, broken
        assert broken["status"] == "failed" and broken["reason"] == "failed", broken
        assert broken["later_errors"] == 1 and broken["warnings"] == 1, broken
        assert broken["diagnostics"][0]["role"] == "primary", broken
        assert tool("read_theory")["revision"] == broken["revision"]
        assert tool("read_theory")["text"] == multi
        compact = tool("apply_edit", revision=broken["revision"], check=True, summary=True,
                       edits=[{"old_text": "lemma two: \"False\"\n  by simp", "new_text": "lemma two: \"True\"\n  by simp"}],
                       offset=multi.index("lemma two"))
        assert compact["applied"] is True and compact["revision"] != broken["revision"], compact
        assert compact["status"] == "checked" and "diagnostics" not in compact, compact
        invalid = tool("apply_edit", revision=compact["revision"], check=True, diagnostics="bogus", whole_text=fixed)
        assert "diagnostics" in invalid["message"], invalid
        assert tool("read_theory")["revision"] == compact["revision"], "refused options must not edit"
        plain = tool("apply_edit", revision=compact["revision"], whole_text=fixed)
        assert "applied" not in plain and "later_errors" not in plain, plain
        print("Applied edits and checked the new revision in one call.", flush=True)

        # since_revision: diagnostics already present, unchanged, at an earlier checked revision are omitted.
        # The counts describe the whole state, a new error is listed, and an unchanged failure stays failed.
        base_revision = replace(multi, tool("read_theory"))["revision"]
        settled = poll(lambda: tool("check", revision=base_revision, wait_ms=0),
                       lambda reply: reply["commands"] > 0 and reply["finished"] == reply["commands"])
        assert settled["errors"] >= 3 and "since_revision" not in settled and "baseline" not in settled, settled
        lemma_three = "lemma three: \"False\"\n  by (rule conjI)\n\n"
        grown = tool("apply_edit", revision=base_revision, check=True, since_revision=base_revision,
                     edits=[{"old_text": "\nend\n", "new_text": "\n" + lemma_three + "end\n"}])
        assert grown["applied"] is True and grown["baseline"] == "available", grown
        assert grown["since_revision"] == base_revision and grown["status"] == "failed", grown
        assert grown["reason"] == "failed" and grown["proof_unfinished"] == 0, grown
        new_start = (multi.replace("\nend\n", "\n" + lemma_three + "end\n")).index("lemma three")
        assert grown["diagnostics"] and all(item["proof"]["start"] == new_start for item in grown["diagnostics"]), grown
        assert grown["diagnostics"][0]["role"] == "primary", grown
        assert grown["omitted_unchanged"] == {"errors": settled["errors"], "warnings": settled["warnings"]}, grown
        assert grown["errors"] == settled["errors"] + len(grown["diagnostics"]), grown
        assert grown["later_errors"] == settled["errors"], grown
        # Unknown and current revisions give no baseline, so everything is listed.
        unknown = tool("check", revision=grown["revision"], since_revision="no-such-revision")
        assert unknown["baseline"] == "unknown" and "omitted_unchanged" not in unknown, unknown
        assert unknown["diagnostics"] == grown["diagnostics"], unknown
        same = tool("check", revision=grown["revision"], since_revision=grown["revision"])
        assert same["baseline"] == "current" and same["diagnostics"] == grown["diagnostics"], same
        # Removing the new lemma leaves only unchanged errors: nothing is listed, but the check has failed.
        reverted = tool("apply_edit", revision=grown["revision"], check=True, since_revision=base_revision,
                        edits=[{"old_text": lemma_three, "new_text": ""}])
        assert reverted["baseline"] == "available" and reverted["status"] == "failed", reverted
        assert reverted["reason"] == "failed" and reverted["diagnostics"] == [], reverted
        assert reverted["errors"] == settled["errors"], reverted
        assert reverted["omitted_unchanged"]["errors"] == settled["errors"], reverted
        assert "first_error" not in tool("check", revision=reverted["revision"], since_revision=base_revision,
                                         summary=True), "unchanged errors are not first_error"
        replace(fixed, tool("read_theory"))
        print("Reported only the diagnostics that changed since an earlier revision.", flush=True)

        unsaved = replace(fixed.replace("by simp", "by auto"), tool("read_theory"))
        external = fixed + "\n"
        time.sleep(0.02)
        theory.write_text(external, encoding="utf-8")
        for _ in range(2):
            conflict = tool("save_theory", revision=unsaved["revision"])
            assert conflict["status"] == "disk_conflict", conflict
            assert theory.read_text(encoding="utf-8") == external
        print("Checked the repair and saved the selected revision to the original path.", flush=True)

        # A conflict can be resolved by writing the buffer over the file, or by reloading the file.
        overwritten = tool("save_theory", revision=unsaved["revision"], on_conflict="overwrite")
        assert overwritten["status"] in {"saving", "saved"}, overwritten
        poll(lambda: tool("read_theory"),
             lambda reply: reply["status"] == "ready" and not reply["dirty"])
        assert theory.read_text(encoding="utf-8") == fixed.replace("by simp", "by auto")
        external = fixed + "\n-- external\n"
        time.sleep(0.02)
        theory.write_text(external, encoding="utf-8")
        before_reload = tool("read_theory")["revision"]
        reloaded = tool("reload_theory")
        assert reloaded["status"] == "reloaded" and not reloaded["dirty"], reloaded
        assert reloaded["revision"] != before_reload, reloaded
        assert tool("read_theory")["text"] == external
        dirty = replace(fixed, tool("read_theory"))
        time.sleep(0.02)
        theory.write_text(external + "-- again\n", encoding="utf-8")
        resolved = tool("save_theory", revision=dirty["revision"], on_conflict="reload")
        assert resolved["status"] == "reloading", resolved
        poll(lambda: tool("read_theory"),
             lambda reply: reply["status"] == "ready" and reply["text"] == external + "-- again\n")
        print("Resolved disk conflicts by overwriting and by reloading.", flush=True)

        # A theory whose file changes is reloaded without a dialog, even with unsaved edits.
        stale = tool("read_theory")
        dirty = replace(fixed, stale)
        assert dirty["dirty"], dirty
        time.sleep(0.02)
        automatic = fixed + "-- automatic\n"
        theory.write_text(automatic, encoding="utf-8")
        reloaded = poll(lambda: tool("read_theory"),
                        lambda reply: reply["status"] == "ready" and reply["text"] == automatic, timeout=5)
        assert not reloaded["dirty"] and reloaded["revision"] != dirty["revision"], reloaded
        assert tool("check", revision=dirty["revision"], wait_ms=0)["status"] == "conflict"
        print("Reloaded a changed file without asking, discarding unsaved edits.", flush=True)

        # Bulk check: a small session with a failing theory, one that imports it and one that is independent.
        bulk = theory.parent / "bulk"
        bulk.mkdir()
        names = {"bad": "Mcp_Bulk_Bad", "dep": "Mcp_Bulk_Dep", "free": "Mcp_Bulk_Free", "slow": "Mcp_Bulk_Slow"}
        files = {key: bulk / (name + ".thy") for key, name in names.items()}
        bad_text = ('theory Mcp_Bulk_Bad\n  imports Main\nbegin\n\n'
                    'lemma bad: "n + 0 = (n::nat)"\n  by (rule conjI)\n\nend\n')
        files["bad"].write_text(bad_text, encoding="utf-8")
        files["dep"].write_text('theory Mcp_Bulk_Dep\n  imports "./Mcp_Bulk_Bad"\nbegin\n\n'
                                'lemma dep: "True"\n  by simp\n\nend\n', encoding="utf-8")
        files["free"].write_text('theory Mcp_Bulk_Free\n  imports Main\nbegin\n\n'
                                 'lemma free: "True"\n  by simp\n\nend\n', encoding="utf-8")
        files["slow"].write_text('theory Mcp_Bulk_Slow\n  imports Main\nbegin\n\n'
                                 'lemma slow: "True"\n  apply (tactic \u2039(OS.Process.sleep (Time.fromSeconds 12); all_tac)\u203a)\n'
                                 '  by simp\n\nend\n', encoding="utf-8")
        (bulk / "ROOT").write_text(
            "session Mcp_Bulk_Root = HOL +\n  theories\n    Mcp_Bulk_Bad\n    Mcp_Bulk_Dep\n    Mcp_Bulk_Free\n    Mcp_Bulk_Missing\n",
            encoding="utf-8")
        listed = [str(files[key].resolve()) for key in ("bad", "dep", "free")]

        def statuses(reply):
            return [row["status"] for row in reply["theories"]]

        def assert_compact(reply):
            for row in reply["theories"]:
                assert not {"diagnostics", "text", "running", "later_errors"} & set(row), row
                assert all(isinstance(row.get(key, 0), int) for key in ("errors", "warnings")), row

        first = tool("check", paths=listed)
        assert statuses(first) == ["failed", "skipped", "checked"], first
        assert first["status"] == "failed" and first["reason"] == "complete", first
        assert [row["path"] for row in first["theories"]] == listed, first
        bad_row, dep_row, free_row = first["theories"]
        assert bad_row["errors"] >= 1 and isinstance(bad_row["revision"], str), bad_row
        assert {"message", "command", "start", "end"} <= set(bad_row["first_error"]), bad_row
        assert bad_row["first_error"]["start"] >= bad_text.index("by"), bad_row
        assert dep_row["reason"] == "dependency_failed" and dep_row["dependency"] == listed[0], dep_row
        assert "revision" not in dep_row and "errors" not in dep_row, dep_row
        assert free_row["errors"] == 0 and free_row["warnings"] == 0 and "first_error" not in free_row, free_row
        assert first["counts"] == {"failed": 1, "skipped": 1, "checked": 1}, first
        assert_compact(first)
        stopped = tool("check", paths=listed, on_failure="stop")
        assert statuses(stopped) == ["failed", "skipped", "skipped"], stopped
        assert [row["reason"] for row in stopped["theories"][1:]] == ["stopped", "stopped"], stopped
        assert stopped["status"] == "failed" and stopped["reason"] == "failed", stopped
        from_root = tool("check", root=str(bulk / "ROOT"))
        assert statuses(from_root)[:3] == ["failed", "skipped", "checked"], from_root
        assert from_root["theories"][3] == {"path": "Mcp_Bulk_Missing", "status": "unavailable", "reason": "not_found"}, from_root
        for refused in (dict(paths=listed, path=listed[0]), dict(paths=listed, root=str(bulk / "ROOT")),
                        dict(paths=listed, on_failure="never")):
            assert "message" in tool("check", **refused), refused
        out_of_time = tool("check", paths=listed, timeout_ms=0)
        assert statuses(out_of_time) == ["skipped"] * 3 and out_of_time["reason"] == "timeout", out_of_time
        assert out_of_time["status"] == "incomplete", out_of_time
        assert {row["reason"] for row in out_of_time["theories"]} == {"timeout"}, out_of_time
        # With reload (the default) the files are checked as they are on disk, so the repair is seen at once.
        files["bad"].write_text(bad_text.replace("by (rule conjI)", "by simp"), encoding="utf-8")
        repaired = tool("check", paths=listed)
        assert statuses(repaired) == ["checked"] * 3 and repaired["status"] == "checked", repaired
        assert repaired["reason"] == "complete" and "cleared_required" not in repaired, repaired
        assert all(row["revision"] == tool("read_theory", path=row["path"])["revision"]
                   for row in repaired["theories"]), repaired
        # Without reload the buffers are checked as they are, unsaved edits included.
        current = tool("read_theory", path=listed[0])
        tool("apply_edit", path=listed[0], revision=current["revision"], edits=[
            {"old_text": "by simp", "new_text": "by (rule conjI)"}])
        unsaved_run = tool("check", paths=listed, reload=False)
        assert statuses(unsaved_run) == ["failed", "skipped", "checked"], unsaved_run
        reloaded_run = tool("check", paths=listed, reload=True)
        assert statuses(reloaded_run) == ["checked"] * 3, reloaded_run
        # A slow step stops the call by default and returns the execution to cancel; the rest is skipped.
        slow_listed = [str(files["slow"].resolve()), listed[2]]
        started = time.monotonic()
        slow_run = tool("check", paths=slow_listed, slow_ms=250)
        assert time.monotonic() - started < 10, slow_run
        assert statuses(slow_run) == ["running", "skipped"] and slow_run["reason"] == "slow", slow_run
        assert slow_run["status"] == "incomplete" and slow_run["theories"][1]["reason"] == "stopped", slow_run
        slow_row = slow_run["theories"][0]
        assert slow_row["reason"] == "slow" and slow_row["slow"][0]["command"] == "apply", slow_row
        assert slow_row["slow"][0]["duration_ms"] >= 250 and slow_row["slow"][0]["execution"], slow_row
        canceled = tool("cancel", path=slow_row["path"], revision=slow_row["revision"],
                        execution=slow_row["slow"][0]["execution"])
        assert canceled["status"] == "cancel_requested", canceled
        assert tool("check", path=slow_row["path"], revision=slow_row["revision"])["status"] == "canceled"
        if test_clear_required:
            cleared_run = tool("check", paths=[listed[2]], clear_required_after=True)
            assert cleared_run["status"] == "checked" and cleared_run["cleared_required"] >= 1, cleared_run
            assert tool("clear_required_theories")["cleared"] == []
        # A single-path check is as before: no bulk keys, and the same fields as the first checks of this test.
        free = tool("open_theory", path=listed[2])
        single = tool("check", path=listed[2], revision=free["revision"])
        assert set(single) == {"path", "dirty", "revision", "length", "status", "errors", "warnings", "later_errors",
                               "proof_unfinished", "diagnostics", "running", "commands", "finished", "reason"}, single
        assert single["status"] == "checked" and single["reason"] == "checked" and single["diagnostics"] == [], single
        broken_bad = tool("apply_edit", path=listed[0], revision=tool("open_theory", path=listed[0])["revision"],
                          edits=[{"old_text": "by simp", "new_text": "by (rule conjI)"}])
        bad_single = tool("check", path=listed[0], revision=broken_bad["revision"])
        assert bad_single["status"] == "failed" and bad_single["reason"] == "failed", bad_single
        assert not {"theories", "first_error", "counts", "elapsed_ms"} & set(bad_single), bad_single
        assert bad_single["diagnostics"][0]["role"] == "primary", bad_single
        print("Checked a small session in one call: skipped a dependent of a failed theory, stopped on "
              "failure and on a slow step, and left single-path check unchanged.", flush=True)
    finally:
        if previous_roots is None:
            roots_file.unlink(missing_ok=True)
        else:
            roots_file.write_text(previous_roots, encoding="utf-8")
        client.stdin.close()
        try:
            client.wait(timeout=5)
        except subprocess.TimeoutExpired:
            client.terminate()
            client.wait(timeout=5)
        client.stdout.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("endpoint", type=pathlib.Path)
    parser.add_argument("--test-clear-required", action="store_true",
                        help="Clear Required flags. Run only in a dedicated jEdit test session.")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="jedit-mcp-smoke-") as directory:
        theory = pathlib.Path(directory).resolve() / "Mcp_Smoke.thy"
        theory.write_text(
            'theory Mcp_Smoke\n  imports Main\nbegin\n\n'
            'lemma smoke: "n + 0 = (n::nat)"\n  by (rule conjI)\n\nend\n',
            encoding="utf-8",
        )
        test(args.endpoint, theory, args.test_clear_required)


if __name__ == "__main__":
    main()
