#!/usr/bin/env python3
"""Forward MCP stdio to the local Isabelle/jEdit plugin."""

import argparse
import os
import pathlib
import select
import socket
import sys

CHUNK_SIZE = 64 * 1024


def relay(connection, stdin, stdout):
    """Forward bytes in both directions until the plugin closes its socket."""
    connection.setblocking(False)
    input_open = True
    peer_open = True
    request = b""
    response = b""

    # Bound each pending queue so either side can apply backpressure.
    while peer_open or response:
        readers = []
        writers = []
        if peer_open:
            if input_open and not request:
                readers.append(stdin)
            if not response:
                readers.append(connection)
            if request:
                writers.append(connection)
        if response:
            writers.append(stdout)

        readable, writable, _ = select.select(readers, writers, [])
        try:
            if connection in readable:
                response = memoryview(connection.recv(CHUNK_SIZE))
                peer_open = bool(response)
            if stdout in writable:
                # A ready pipe can accept this much without blocking.
                sent = os.write(stdout, response[:select.PIPE_BUF])
                response = response[sent:]
            if peer_open and connection in writable:
                request = request[connection.send(request):]
            if peer_open and stdin in readable:
                request = memoryview(os.read(stdin, CHUNK_SIZE))
                if not request:
                    input_open = False
                    connection.shutdown(socket.SHUT_WR)
        except BlockingIOError:
            continue
        except (BrokenPipeError, ConnectionResetError):
            return


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("endpoint", type=pathlib.Path, help="Path to the plugin's endpoint file")
    args = parser.parse_args()

    try:
        address = args.endpoint.read_text(encoding="utf-8").strip()
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as connection:
            connection.connect(address)
            relay(connection, sys.stdin.fileno(), sys.stdout.fileno())
    except OSError as error:
        print(f"Isabelle/jEdit MCP: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
