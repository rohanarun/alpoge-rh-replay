#!/usr/bin/env python3
"""Check a change against the frozen rules of `../auto-research.md`.

The rules that a program can decide are: the three protected files are never edited, the axiom
audit script is not edited, and Lean source contains no construct that the rules forbid (`sorry`,
`admit`, `native_decide`, `implemented_by`, `unsafe`, `extern`, `axiom`, `opaque`) and no raised
heartbeat or recursion limit. Comments and strings are ignored. No Lean toolchain is needed and
the check takes a second.

Run from anywhere in the repository, for a change:

    python3 -I grh/scripts/grh-guard.py --base <rev> [--head <rev>]

and for the checkout as a whole:

    python3 -I grh/scripts/grh-guard.py --tree

`--head` defaults to `HEAD`. Prints one line per finding, `error:` or `warning:` first; exits 1
when there is an error. Warnings do not fail the check. `.github/workflows/grh-guard.yml` runs
the diff form on a pull request and both forms on a push to `main`.

What it cannot decide: whether a proof still compiles, whether a statement was weakened, or
whether the five theorems still depend only on the three permitted axioms. Those are decided by
the build, `lake comparator` and `scripts/PrintAxioms.lean`; this script does not replace them.
"""

import argparse
import re
import subprocess
import sys
from pathlib import Path

PROTECTED = (
    "grh/Challenge.lean",
    "grh/src/Statements.lean",
    "grh/comparator.json",
)

# The file that decides the axiom list. Its theorem names must stay the five of `comparator.json`.
PROTECTED_AUDIT = "grh/scripts/PrintAxioms.lean"

# Words that the rules forbid in a proof. A match is reported only outside comments and strings.
BANNED_WORDS = (
    "sorry",
    "admit",
    "native_decide",
    "implemented_by",
    "unsafe",
    "extern",
    "axiom",
    "opaque",
)

BANNED_PATTERN = re.compile(r"(?<![\w'.])(%s)(?![\w'])" % "|".join(BANNED_WORDS))

# `set_option maxHeartbeats 8000000` and the same for `maxRecDepth`. `lakefile.toml` sets
# `maxHeartbeats = 4000000` project-wide; a per-file raise hides a slow proof.
LIMIT_PATTERN = re.compile(r"set_option\s+(maxHeartbeats|maxRecDepth)\b")

DIFF_HEADER = re.compile(r"^diff --git a/(.*?) b/(.*)$")
HUNK_HEADER = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,\d+)? @@")


def strip_comments_and_strings(text):
    """Return `text` with Lean comments, strings and character literals blanked out.

    Keeps newlines and the length of the text, so callers can report positions. Nested block
    comments, which Lean allows, are handled.
    """
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        ch = text[i]
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
        elif ch == '"':
            out.append(" ")
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
                out.append(" ")
            if i < n:
                out.append(" ")
                i += 1
        elif ch == "'" and _is_char_literal(text, i):
            out.append(" ")
            i += 1
            while i < n and text[i] != "'":
                i += 2 if text[i] == "\\" else 1
                out.append(" ")
            if i < n:
                out.append(" ")
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _is_char_literal(text, i):
    """Whether the `'` at `i` opens a character literal rather than closing an identifier."""
    j = i + 1
    if j >= len(text):
        return False
    if text[j] == "\\":
        j += 2
    else:
        j += 1
    return j < len(text) and text[j] == "'"


def added_lines(diff_text):
    """Yield `(path, line_number, text)` for every added line of a unified diff."""
    path = None
    number = 0
    for raw in diff_text.splitlines():
        if raw.startswith("diff --git "):
            match = DIFF_HEADER.match(raw)
            path = match.group(2) if match else None
            number = 0
            continue
        if raw.startswith("+++ "):
            continue
        if raw.startswith("--- "):
            continue
        hunk = HUNK_HEADER.match(raw)
        if hunk:
            number = int(hunk.group(1))
            continue
        if path is None or number == 0:
            continue
        if raw.startswith("+"):
            yield path, number, raw[1:]
            number += 1
        elif raw.startswith(" "):
            number += 1


def changed_paths(diff_text):
    """Return every path in the diff, old and new side of a rename alike."""
    paths = set()
    for raw in diff_text.splitlines():
        if raw.startswith("diff --git "):
            match = DIFF_HEADER.match(raw)
            if match:
                paths.update(match.groups())
    return paths


def check(diff_text):
    """Return the list of `(severity, path, line, message)` findings for one diff."""
    findings = []
    paths = changed_paths(diff_text)

    for path in sorted(paths):
        if path in PROTECTED:
            findings.append((
                "error", path, 0,
                "protected file: the five statements, the challenge or the comparator "
                "configuration must stay byte-for-byte identical (auto-research.md)",
            ))
        if path == PROTECTED_AUDIT:
            findings.append((
                "error", path, 0,
                "the axiom audit decides the axiom list; change it only with a maintainer",
            ))
        if not path.startswith(("grh/", ".github/")):
            findings.append((
                "warning", path, 0,
                "change outside grh/; send only changes to the proof and its notes here",
            ))

    for path, number, text in added_lines(diff_text):
        if not (path.startswith("grh/src/") and path.endswith(".lean")):
            continue
        findings.extend(check_code(path, number, text))
    return findings


def check_code(path, number, text, strip=True):
    """Return the findings for one line of Lean source.

    `text` is a whole line, or a line that has already been stripped of comments and strings when
    `strip` is false and the caller stripped a whole file, which is the only way to keep the state
    of a comment that spans lines.
    """
    findings = []
    code = strip_comments_and_strings(text) if strip else text
    banned = BANNED_PATTERN.search(code)
    if banned:
        findings.append((
            "error", path, number,
            "forbidden construct `%s` (auto-research.md, strict rules)" % banned.group(1),
        ))
    limit = LIMIT_PATTERN.search(code)
    if limit:
        findings.append((
            "warning", path, number,
            "`set_option %s`; do not raise a limit to hide a slow proof" % limit.group(1),
        ))
    return findings


def check_tree(repo):
    """Return the findings for every Lean file of `grh/src` in `repo`, at the current checkout.

    This is the standing check for a branch as a whole, where a diff is not available. It does not
    see the history, so it cannot tell a forbidden construct that a change introduced from one that
    was already there when the file was first added.
    """
    findings = []
    src = Path(repo) / "grh" / "src"
    for path in sorted(src.rglob("*.lean")):
        relative = path.relative_to(Path(repo)).as_posix()
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as error:
            findings.append(("error", relative, 0, "unreadable file: %s" % error))
            continue
        if not any(word in text for word in BANNED_WORDS + ("maxHeartbeats", "maxRecDepth")):
            continue
        code = strip_comments_and_strings(text)
        for number, line in enumerate(code.splitlines(), 1):
            findings.extend(check_code(relative, number, line, strip=False))
    return findings


def load_diff(base, head, repo):
    """Return the unified diff of `base...head` (merge base) in `repo`."""
    proc = subprocess.run(
        ["git", "-C", str(repo), "diff", "--unified=0", "--no-color", "--no-ext-diff",
         "%s...%s" % (base, head)],
        capture_output=True, text=True,
    )
    if proc.returncode:
        raise SystemExit("git diff failed: %s" % proc.stderr.strip())
    return proc.stdout


def main(argv=None):
    """Run the check and print its findings."""
    default_repo = Path(__file__).resolve().parents[2]
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--base", help="revision the change is based on (diff mode)")
    parser.add_argument("--head", default="HEAD", help="revision to check (default: HEAD)")
    parser.add_argument("--tree", action="store_true", help="check every file of grh/src instead")
    parser.add_argument("--repo", default=str(default_repo), help="repository root")
    args = parser.parse_args(argv)

    if args.tree:
        if args.base:
            parser.error("--tree reads the checkout; do not pass --base")
        findings = check_tree(args.repo)
    else:
        if not args.base:
            parser.error("pass --base <rev>, or --tree to check every file")
        findings = check(load_diff(args.base, args.head, args.repo))
    for severity, path, line, message in findings:
        where = "%s:%d" % (path, line) if line else path
        print("%s: %s: %s" % (severity, where, message))

    errors = sum(1 for finding in findings if finding[0] == "error")
    warnings = len(findings) - errors
    print("grh guard: %d error(s), %d warning(s)" % (errors, warnings))
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
