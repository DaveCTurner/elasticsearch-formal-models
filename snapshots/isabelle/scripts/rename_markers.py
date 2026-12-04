"""Rename the model's 'markers' to the Java's shard snapshot statuses (D64).

usage: rename_markers.py FILE...   (rewrites the files in place)
A word-boundary token mapping: identifiers containing 'marker' (other than the restore's in-use markers) are renamed.
"""
import re, sys

SPECIAL = {"shard_marker": "data_node_status", "Init_marker": "Init_shard_snapshot_status",
           "Abort_marker": "Abort_shard_snapshot_status"}
TOKEN = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")

def rename_token(tok, prose):
    low = tok.lower()
    if "marker" not in low or "restore" in low or tok == "sip_local_event_no_marker":
        return tok
    if tok in SPECIAL:
        return SPECIAL[tok]
    if tok in ("marker", "markers", "Marker", "Markers"):
        word = {"marker": "status", "markers": "statuses", "Marker": "Status", "Markers": "Statuses"}[tok]
        return word
    tok = tok.replace("markers", "snapshot_statuses").replace("marker", "snapshot_status")
    return tok.replace("Markers", "Snapshot_Statuses").replace("Marker", "Snapshot_Status")

RESTORE_FILE = re.compile(r"Restore_marker_sent|Receive_restore_marker|restore_marker|in-use|Restore_in_use")

def rename_line(line, keep_words):
    def sub(m):
        tok = m.group(0)
        if keep_words and tok in ("marker", "markers", "Marker", "Markers"):
            return tok
        return rename_token(tok, False)
    return TOKEN.sub(sub, line)

def rename_status(text):
    """The common base type (D64): SIP's shard_status becomes Shard_Snapshot_Status.shard_snapshot_status."""
    text = text.replace("datatype shard_status =", "datatype shard_snapshot_status =")
    text = re.sub(r"(?<![A-Za-z0-9_'.])(?:Snapshots_In_Progress\.)?shard_status\b", "Shard_Snapshot_Status.shard_snapshot_status", text)
    return re.sub(r"Snapshots_In_Progress\.(Shard_(?:init|success|queued))\b", r"Shard_Snapshot_Status.\1", text)

def rename(text):
    """Standalone 'marker' words (local variables, prose) are renamed only in files that do not mention the restore's in-use markers."""
    keep_words = bool(RESTORE_FILE.search(text))
    text = rename_status(text)
    return "\n".join(rename_line(line, keep_words) for line in text.split("\n"))

if __name__ == "__main__":
    for name in sys.argv[1:]:
        text = open(name).read()
        new = rename(text)
        if new != text:
            open(name, "w").write(new)
