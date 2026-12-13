#!/usr/bin/env python3
"""Tests of scripts/grh-guard.py.

Run as `python3 -I scripts/tests/test_grh_guard.py`. The tests build small git repositories and
check the diff scanner, the comment and string stripper, and the rules.
"""
import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "grh-guard.py"
spec = importlib.util.spec_from_file_location("grh_guard", SCRIPT)
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)

PROOF = "grh/src/Lib/Example.lean"


def diff_of(path, *lines):
    """A one-hunk unified diff that adds `lines` to `path`."""
    body = "".join("+%s\n" % line for line in lines)
    return (
        "diff --git a/%s b/%s\n"
        "--- a/%s\n"
        "+++ b/%s\n"
        "@@ -1,0 +1,%d @@\n%s"
    ) % (path, path, path, path, len(lines), body)


def errors(findings):
    return [finding for finding in findings if finding[0] == "error"]


class Stripper(unittest.TestCase):
    def test_line_comment(self):
        self.assertNotIn("sorry", guard.strip_comments_and_strings("x -- sorry"))

    def test_nested_block_comment(self):
        text = "/- a /- sorry -/ b -/"
        self.assertNotIn("sorry", guard.strip_comments_and_strings(text))

    def test_doc_comment_word_admit(self):
        text = "/-- any a, b admit an idempotent e -/\ntheorem t : True := trivial"
        self.assertNotIn("admit", guard.strip_comments_and_strings(text))

    def test_string(self):
        self.assertNotIn("sorry", guard.strip_comments_and_strings('s = "sorry"'))

    def test_string_with_escape(self):
        self.assertNotIn("sorry", guard.strip_comments_and_strings('s = "a\\" sorry"'))

    def test_char_literal_holding_a_quote(self):
        # `'"'` is a character literal, not the start of a string: the rest of the line survives.
        text = 'c = \'"\' theorem t'
        self.assertEqual(guard.strip_comments_and_strings(text).split()[-2:], ["theorem", "t"])

    def test_primes_are_identifiers(self):
        text = "h' s' a'"
        self.assertEqual(guard.strip_comments_and_strings(text), text)

    def test_code_survives(self):
        text = "theorem t : True := trivial"
        self.assertEqual(guard.strip_comments_and_strings(text), text)


class Rules(unittest.TestCase):
    def test_clean_proof(self):
        self.assertEqual(errors(guard.check(diff_of(PROOF, "theorem t : True := trivial"))), [])

    def test_sorry(self):
        findings = errors(guard.check(diff_of(PROOF, "theorem t : True := by sorry")))
        self.assertEqual(len(findings), 1)
        self.assertIn("sorry", findings[0][3])
        self.assertEqual(findings[0][2], 1)

    def test_admit_in_code(self):
        self.assertEqual(len(errors(guard.check(diff_of(PROOF, "  admit")))), 1)

    def test_admit_in_doc_comment_is_allowed(self):
        line = "/-- any a, b admit an idempotent e -/"
        self.assertEqual(errors(guard.check(diff_of(PROOF, line))), [])

    def test_axiom(self):
        self.assertEqual(len(errors(guard.check(diff_of(PROOF, "axiom bad : False")))), 1)

    def test_native_decide(self):
        line = "theorem t : 2 + 2 = 4 := by native_decide"
        self.assertEqual(len(errors(guard.check(diff_of(PROOF, line)))), 1)

    def test_implemented_by(self):
        line = "@[implemented_by foo] def bar := 1"
        self.assertEqual(len(errors(guard.check(diff_of(PROOF, line)))), 1)

    def test_unsafe_and_extern(self):
        self.assertEqual(len(errors(guard.check(diff_of(PROOF, "unsafe def f := 1")))), 1)
        self.assertEqual(len(errors(guard.check(diff_of(PROOF, "extern \"c\" def f := 1")))), 1)

    def test_names_containing_a_banned_word(self):
        line = "theorem not_sorry_free : True := trivial"
        self.assertEqual(errors(guard.check(diff_of(PROOF, line))), [])

    def test_banned_word_outside_src_is_ignored(self):
        self.assertEqual(errors(guard.check(diff_of("notes/a.md", "sorry"))), [])

    def test_non_lean_file_under_src_is_ignored(self):
        self.assertEqual(errors(guard.check(diff_of("grh/src/Lib/notes.md", "sorry"))), [])

    def test_protected_files(self):
        for path in guard.PROTECTED:
            findings = errors(guard.check(diff_of(path, "-- touched")))
            self.assertTrue(findings, path)

    def test_axiom_audit_script(self):
        findings = errors(guard.check(diff_of(guard.PROTECTED_AUDIT, "-- touched")))
        self.assertEqual(len(findings), 1)

    def test_change_outside_grh_is_a_warning(self):
        findings = guard.check(diff_of("verify.sh", "echo hi"))
        self.assertEqual(errors(findings), [])
        self.assertEqual([f[0] for f in findings], ["warning"])

    def test_workflow_change_is_not_a_warning(self):
        self.assertEqual(guard.check(diff_of(".github/workflows/grh-guard.yml", "on: push")), [])

    def test_heartbeat_raise_is_a_warning(self):
        findings = guard.check(diff_of(PROOF, "set_option maxHeartbeats 8000000 in"))
        self.assertEqual(errors(findings), [])
        self.assertEqual([f[0] for f in findings], ["warning"])

    def test_heartbeat_mention_in_comment_is_silent(self):
        self.assertEqual(
            guard.check(diff_of(PROOF, "-- set_option maxHeartbeats 8000000")),
            [],
        )

    def test_renamed_protected_file(self):
        diff = (
            "diff --git a/grh/src/Statements.lean b/grh/src/Moved.lean\n"
            "similarity index 100%%\n"
            "rename from grh/src/Statements.lean\n"
            "rename to grh/src/Moved.lean\n"
        )
        self.assertTrue(errors(guard.check(diff)))


class Tree(unittest.TestCase):
    def test_comment_spanning_lines(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = root / "grh" / "src" / "Lib" / "A.lean"
            lean.parent.mkdir(parents=True)
            lean.write_text(
                "/-!\n# Notes\n\nThe proof admits the following.\n-/\n"
                "theorem t : True := trivial\n"
            )
            self.assertEqual(guard.check_tree(root), [])

    def test_code_is_reported_with_its_line(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = root / "grh" / "src" / "Lib" / "B.lean"
            lean.parent.mkdir(parents=True)
            lean.write_text("theorem t : True := trivial\ntheorem u : True := by sorry\n")
            findings = guard.check_tree(root)
            self.assertEqual(len(findings), 1)
            self.assertEqual(findings[0][1], "grh/src/Lib/B.lean")
            self.assertEqual(findings[0][2], 2)
            self.assertEqual(findings[0][0], "error")


class EndToEnd(unittest.TestCase):
    def test_repository_history(self):
        """The guard runs against a real repository and passes on an unmodified tree."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            run(root, "init", "-q", "-b", "main")
            run(root, "config", "user.email", "t@example.com")
            run(root, "config", "user.name", "t")
            lean = root / PROOF
            lean.parent.mkdir(parents=True)
            lean.write_text("theorem t : True := trivial\n")
            run(root, "add", ".")
            run(root, "commit", "-qm", "base")
            base = run(root, "rev-parse", "HEAD").stdout.strip()

            # An empty diff is clean.
            self.assertEqual(guard.load_diff(base, "HEAD", root), "")
            self.assertEqual(guard.check(guard.load_diff(base, "HEAD", root)), [])

            # A banned construct in a later commit is reported with its line number.
            lean.write_text("theorem t : True := trivial\ntheorem u : True := by sorry\n")
            run(root, "commit", "-qam", "add sorry")
            findings = guard.check(guard.load_diff(base, "HEAD", root))
            self.assertEqual(len(errors(findings)), 1)
            self.assertEqual(errors(findings)[0][1], PROOF)
            self.assertEqual(errors(findings)[0][2], 2)


def run(root, *args):
    return subprocess.run(
        ["git", "-C", str(root), *args], check=True, capture_output=True, text=True
    )


if __name__ == "__main__":
    unittest.main()
