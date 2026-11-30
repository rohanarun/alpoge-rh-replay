"""Check cache metadata retry behavior with Python's HTTP response reader."""
import http.client
import importlib.util
import io
from pathlib import Path
import unittest
from unittest.mock import Mock, patch

script = Path(__file__).resolve().parents[1] / "ci-cache-get.py"
spec = importlib.util.spec_from_file_location("ci_cache_get", script)
cache = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cache)


def response(body, headers=b""):
    socket = Mock()
    socket.makefile.return_value = io.BytesIO(b"HTTP/1.1 200 OK\r\n" + headers + b"\r\n" + body)
    reply = http.client.HTTPResponse(socket)
    reply.begin()
    return reply


class MetadataTransfer(unittest.TestCase):
    def test_partial_http_body_is_retried_before_returning_metadata(self):
        replies = [response(b"ab", b"Content-Length: 3\r\n"), response(b"abc", b"Content-Length: 3\r\n")]
        with patch.object(cache.urllib.request, "urlopen", side_effect=replies) as get, \
                patch.object(cache.time, "sleep"):
            self.assertEqual(cache.fetch("record", 3), b"abc")
            self.assertEqual(get.call_count, 2)

    def test_unframed_body_and_size_limit(self):
        for reply, maximum in [(response(b"abc"), 3), (response(b"abcd", b"Content-Length: 4\r\n"), 3)]:
            with patch.object(cache.urllib.request, "urlopen", return_value=reply) as get:
                if reply.length is None:
                    self.assertEqual(cache.fetch("record", maximum), b"abc")
                else:
                    with self.assertRaisesRegex(ValueError, "size limit"):
                        cache.fetch("record", maximum)
                get.assert_called_once()


if __name__ == "__main__":
    unittest.main()
