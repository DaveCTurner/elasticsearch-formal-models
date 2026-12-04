#!/usr/bin/env python3
"""Forward MCP stdio to the local Isabelle/jEdit plugin."""

import argparse
import pathlib
import socket
import sys
import threading


def forward_requests(connection):
    try:
        for line in sys.stdin.buffer:
            connection.sendall(line)
        connection.shutdown(socket.SHUT_WR)
    except OSError:
        # The plugin may be stopped while the client is still connected.
        pass


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("endpoint", type=pathlib.Path, help="Path to the plugin's endpoint file")
    args = parser.parse_args()

    try:
        address = args.endpoint.read_text(encoding="utf-8").strip()
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as connection:
            connection.connect(address)
            threading.Thread(target=forward_requests, args=(connection,), daemon=True).start()
            with connection.makefile("rb") as responses:
                for response in responses:
                    sys.stdout.buffer.write(response)
                    sys.stdout.buffer.flush()
    except OSError as error:
        print(f"Isabelle/jEdit MCP: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
