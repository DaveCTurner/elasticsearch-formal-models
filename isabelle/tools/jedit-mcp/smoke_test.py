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
        if name not in {"list_theories", "clear_required_theories"}:
            arguments.setdefault("path", str(theory))
        return rpc("tools/call", {"name": name, "arguments": arguments})["structuredContent"]

    def replace(text, buffer):
        return tool("apply_edit", revision=buffer["revision"], edits=[
            {"start": 0, "end": len(buffer["text"].encode("utf-16-le")) // 2, "text": text},
        ])

    try:
        welcome = rpc("initialize", {
            "protocolVersion": "2025-11-25", "capabilities": {},
            "clientInfo": {"name": "jedit-mcp-smoke", "version": "1"},
        })
        assert welcome["protocolVersion"] == "2025-11-25", welcome
        rpc("notifications/initialized", {}, notification=True)
        names = {entry["name"] for entry in rpc("tools/list", {})["tools"]}
        assert names == {
            "list_theories", "open_theory", "read_theory", "apply_edit", "check",
            "clear_required_theories", "proof_state", "cancel", "save_theory",
        }, names

        original = theory.read_text(encoding="utf-8")
        tool("open_theory")
        initial = poll(lambda: tool("read_theory"), lambda reply: reply["status"] == "ready")
        assert initial["text"] == original, initial
        assert any(pathlib.Path(item["path"]).resolve() == theory
                   for item in tool("list_theories")["theories"])
        revision = initial["revision"]
        failed = poll(lambda: tool("check", revision=revision),
                      lambda reply: reply["status"] == "failed")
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
        progress = poll(lambda: tool("check", revision=slow_revision, slow_ms=250),
                        lambda reply: any(item["slow"] for item in reply.get("running", [])))
        running = next(item for item in progress["running"] if item["command"] == "apply")
        assert running["running_ms"] >= 250 and running["execution"], progress
        cancel = tool("cancel", revision=slow_revision, execution=running["execution"])
        assert cancel["status"] == "cancel_requested", cancel
        poll(lambda: tool("check", revision=slow_revision),
             lambda reply: reply["status"] == "canceled")
        print("Tracked a slow unsaved proof step and canceled its execution.", flush=True)

        fixed = original.replace("by (rule conjI)", "by simp")
        fixed_edit = replace(fixed, tool("read_theory"))
        fixed_revision = fixed_edit["revision"]
        checked = poll(lambda: tool("check", revision=fixed_revision),
                       lambda reply: reply["status"] == "checked")
        assert not checked["diagnostics"], checked
        assert theory.read_text(encoding="utf-8") == original
        saved = tool("save_theory", revision=fixed_revision)
        assert saved["status"] in {"saving", "saved"}, saved
        poll(lambda: tool("read_theory"),
             lambda reply: reply["status"] == "ready" and not reply["dirty"])
        assert theory.read_text(encoding="utf-8") == fixed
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

        unsaved = replace(fixed.replace("by simp", "by auto"), tool("read_theory"))
        external = fixed + "\n"
        time.sleep(0.02)
        theory.write_text(external, encoding="utf-8")
        for _ in range(2):
            conflict = tool("save_theory", revision=unsaved["revision"])
            assert conflict["status"] == "disk_conflict", conflict
            assert theory.read_text(encoding="utf-8") == external
        print("Checked the repair and saved the selected revision to the original path.", flush=True)
    finally:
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
