"""Verify the review workflow in throwaway directories."""
import ast
import json
from pathlib import Path
import re
import subprocess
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
        note.write_text(body.replace("## Claim", "## Missing"), encoding="utf-8")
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

    def test_chinese_alias_and_base(self):
        note = self.start(alias="\u533f\u540d\u7532", tag="check")
        body = re.sub("^TODO:.*$", "A technical note.", note.read_text(encoding="utf-8"), flags=re.M)
        body = body.replace("| pending |", "| inconclusive |")
        note.write_text(body, encoding="utf-8")
        self.assertEqual(review.entry(self.root, note)[1], "\u533f\u540d\u7532")
        note.write_text(body.replace("[aaaaaaaaa]", "[bbbbbbbbb]"), encoding="utf-8")
        with self.assertRaises(ValueError):
            review.entry(self.root, note)

    @unittest.skipUnless((review.ROOT / ".git").exists(), "Requires a Git checkout")
    def test_pinned_briefs(self):
        root = review.ROOT
        sha = review.revision(root, "HEAD")
        # The set of cards and the briefs should come from the same commit.
        paths = subprocess.check_output(
            ["git", "ls-tree", "-r", "--name-only", sha, "--", "tasks"],
            cwd=root, text=True).splitlines()
        cards = [Path(p) for p in paths if re.fullmatch(r"tasks/EM-[0-9]+\.md", p)]
        self.assertTrue(cards)
        for file in cards:
            with self.subTest(card=file.name):
                text = review.brief(root, file.stem, "en", sha)
                self.assertIn(sha, text)
                self.assertIn("Chao Xu", text)
                self.assertNotIn("../research/", text)
                self.assertNotIn("verify_", text)
                if file.stem == "EM-01":
                    self.assertNotIn("192", text.split("~~~json")[0].split("html)")[-1])
                    data = text.split("~~~json")[1].split("~~~")[0]
                    self.assertEqual(len(json.loads(data)["rows"]), 11)
                elif file.stem == "EM-03":
                    data = text.split("~~~csv")[1].split("~~~")[0]
                    self.assertEqual(len(data.strip().splitlines()), 81)
                elif file.stem == "EM-11":
                    self.assertIn("group.find_matching", text)
                elif file.stem == "EM-14":
                    self.assertIn("result.generators", text)
        for bad in ("GH-2", "../other", "EM-99"):
            with self.assertRaises(ValueError):
                review.brief(root, bad, "en", sha)

    def test_working_cards(self):
        for card in (review.ROOT / "tasks").glob("EM-*.md"):
            with self.subTest(card=card.name):
                body = card.read_text(encoding="utf-8")
                self.assertIn("## Question", body)
                self.assertTrue(review.question_text(body, "en"))
                with self.assertRaisesRegex(ValueError, "in English"):
                    review.question_text(body, "zh")
                self.assertIn("CONTRIBUTING.md", body.split("\n---\n")[1])

    def test_legacy_format(self):
        note = self.start()
        body = note.read_text(encoding="utf-8").replace("| pending |", "| gap |")
        body = re.sub("^TODO:.*$", "A finding.", body, flags=re.M)
        # Exercise the old bilingual field and section labels.
        body = re.sub(r"^\| (Contributor|Role|Base|Outcome) \|", r"| \1 / label |", body, flags=re.M)
        body = re.sub(r"^## (.+)$", r"## \1 / label", body, flags=re.M)
        note.write_text(body, encoding="utf-8")
        self.assertEqual(review.entry(self.root, note), ("EM-01", "guest", "independent-check", "gap"))
        card = "# Legacy\n\n## English\n\nFirst\n\n## Second\n\nOther\n\n---\nReference"
        self.assertEqual(review.question_text(card, "en"), "First")
        self.assertEqual(review.question_text(card, "zh"), "Other")
        with self.assertRaises(ValueError):
            review.question_text(card.split("---")[0], "en")

    def test_task_input_matches_published_example(self):
        fixture = json.loads((review.ROOT / "tasks" / "EM-01.json").read_text(encoding="utf-8"))
        page = (review.ROOT / "tasks" / "first-check.md").read_text(encoding="utf-8")
        self.assertEqual(json.loads(page.split("~~~json")[1].split("~~~")[0]), fixture)
        self.assertNotIn("192", page)
        checker = review.ROOT / "research" / "verify_affine.py"
        tree = ast.parse(checker.read_text(encoding="utf-8"))
        graph = next(ast.literal_eval(node.value) for node in tree.body
                     if isinstance(node, ast.Assign) and node.targets[0].id == "GRAPH")
        self.assertEqual(fixture["rows"], list(graph))
        self.assertEqual(fixture["red_target"], 2)


if __name__ == "__main__":
    unittest.main()
