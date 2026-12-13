"""Verify the review workflow in throwaway directories."""
import ast
import json
from pathlib import Path
import re
import tempfile
import unittest

import review


class Reports(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        (self.root / "tasks").mkdir()
        (self.root / "tasks" / "EM-01.md").touch()

    def start(self, task="EM-01", alias="guest", tag="", role="independent-check"):
        return review.start(self.root, task, alias, tag, role, "a" * 40)

    def test_records(self):
        note = self.start()
        with self.assertRaises(ValueError):
            review.entry(self.root, note)
        body = note.read_text(encoding="utf-8").replace("| pending |", "| gap |")
        body = re.sub("^TODO:.*$", "A specific observation.", body, flags=re.M)
        note.write_text(body, encoding="utf-8")
        self.assertEqual(review.entry(self.root, note), ("EM-01", "guest", "independent-check", "gap"))
        with self.assertRaises(FileExistsError):
            self.start()
        self.assertEqual(note.read_text(encoding="utf-8"), body)
        self.assertNotEqual(self.start(tag="second"), note)
        note.write_text(body.replace("## Claim / 命题", "## Missing"), encoding="utf-8")
        with self.assertRaises(ValueError):
            review.entry(self.root, note)

    def test_issue_and_alias(self):
        note = self.start("GH-42", "test-contributor", "v2", "proof")
        self.assertIn("/issues/42", note.read_text(encoding="utf-8"))
        for bad in ("../parent", "@email", "", "a/b", "a b"):
            with self.assertRaises(ValueError):
                self.start(alias=bad)
        for bad in ("EM-99", "GH-0", "../file"):
            with self.assertRaises(ValueError):
                self.start(task=bad)
        with self.assertRaises(ValueError):
            self.start(tag="../other")

    def test_task_input_matches_published_example(self):
        fixture = json.loads((review.ROOT / "tasks" / "EM-01.json").read_text(encoding="utf-8"))
        checker = review.ROOT / "research" / "verify_affine.py"
        tree = ast.parse(checker.read_text(encoding="utf-8"))
        graph = next(ast.literal_eval(node.value) for node in tree.body
                     if isinstance(node, ast.Assign) and node.targets[0].id == "GRAPH")
        self.assertEqual(fixture["rows"], list(graph))
        self.assertEqual(fixture["red_target"], 2)


if __name__ == "__main__":
    unittest.main()
