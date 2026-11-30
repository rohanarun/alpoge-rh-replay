"""Stage the modules of a nested Lean project and check the publisher sees the same set."""
import gzip
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


def load(name):
    path = Path(__file__).resolve().parents[1] / (name + ".py")
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


stage = load("ci-cache-stage")
publisher = load("publish-ci-cache")


class NestedProject(unittest.TestCase):
    def test_staging_and_publication_use_the_project_source_tree(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            project = root / "grh"
            files = {"src/Unrelated.lean": "", "grh/src/Proof/Step.lean": "",
                     "grh/lakefile.toml": 'name = "Test"\nsrcDir = "src"\n',
                     "grh/lake-manifest.json": "{}", "grh/lean-toolchain": "leanprover/lean4:v4.37.0-rc1"}
            for name, data in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(data)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            subprocess.run(["git", "-C", str(root), "add", "."], check=True)
            subprocess.run(["git", "-C", str(root), "-c", "user.name=test", "-c", "user.email=test@test",
                            "commit", "-qm", "proof"], check=True)

            key, artifact = "a" * 16, "b" * 16 + ".ltar"
            mapping = root / "outputs.jsonl"
            mapping.write_text(json.dumps(stage.cli.SCHEMA) + "\n" + json.dumps([key, artifact]) + "\n")
            build = project / ".lake/build"
            trace, archive = build / "lib/lean/Proof/Step.trace", build / "ir/Proof/Step.ltar"
            trace.parent.mkdir(parents=True)
            trace.write_text(json.dumps({"depHash": key}))
            archive.parent.mkdir(parents=True)
            archive.write_bytes(b"local archive")
            out = root / "stage"
            with patch.object(sys, "argv", ["stage", str(mapping), str(out), "--project", str(project)]), \
                    patch.object(stage.cli, "published", return_value=False):
                stage.main()
            rows = gzip.decompress((out / "modules.jsonl.gz").read_bytes()).splitlines()
            self.assertEqual([json.loads(row)[0] for row in rows[1:]], ["Proof.Step"])
            self.assertEqual((out / "artifacts" / artifact).read_bytes(), archive.read_bytes())
            self.assertEqual(publisher.source_modules(project, "HEAD"), {"Proof.Step"})


if __name__ == "__main__":
    unittest.main()
