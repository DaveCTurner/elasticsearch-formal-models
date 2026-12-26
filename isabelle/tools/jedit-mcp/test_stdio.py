"""Exercise adapter shutdown with a local socket and a subprocess."""

from contextlib import contextmanager
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import unittest


class StdioTest(unittest.TestCase):
    @contextmanager
    def client(self):
        with tempfile.TemporaryDirectory(dir="/tmp") as directory:
            endpoint = Path(directory) / "endpoint"
            address = str(Path(directory) / "socket")
            endpoint.write_text(address + "\n", encoding="utf-8")
            with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as listener:
                listener.bind(address)
                listener.listen()
                listener.settimeout(5)
                adapter = Path(__file__).with_name("stdio.py")
                with subprocess.Popen(
                    [sys.executable, str(adapter), str(endpoint)],
                    stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                ) as process:
                    try:
                        connection, _ = listener.accept()
                        with connection:
                            connection.settimeout(5)
                            yield process, connection
                    finally:
                        if process.poll() is None:
                            process.kill()

    def test_plugin_closes_while_stdin_is_open(self):
        with self.client() as (process, connection):
            request = b'{"jsonrpc":"2.0","id":1,"method":"ping"}\n'
            process.stdin.write(request)
            process.stdin.flush()
            with connection.makefile("rb") as requests:
                self.assertEqual(requests.readline(), request)

            connection.close()
            status = process.wait(timeout=5)
            self.assertEqual(status, 0, process.stderr.read())
            self.assertFalse(process.stdin.closed)

    def test_stdin_eof_keeps_responses_flowing(self):
        with self.client() as (process, connection):
            process.stdin.close()
            self.assertEqual(connection.recv(1), b"")
            response = b'{"jsonrpc":"2.0","id":1,"result":{}}\n'
            connection.sendall(response)
            connection.shutdown(socket.SHUT_WR)
            status = process.wait(timeout=5)
            self.assertEqual(status, 0, process.stderr.read())
            self.assertEqual(process.stdout.read(), response)


if __name__ == "__main__":
    unittest.main()
