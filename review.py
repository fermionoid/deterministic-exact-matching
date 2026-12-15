"""Optional local tools for attribution and review notes. No network or publishing."""
import argparse
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
REPO = "https://github.com/fermionoid/deterministic-exact-matching"
SLUG = re.compile(r"[a-zA-Z0-9\u3400-\u9fff][a-zA-Z0-9_\u3400-\u9fff-]{0,47}")
ROLES = ("independent-check", "reproduction", "idea", "proof", "counterexample",
         "correction", "code", "exposition")
OUTCOMES = ("supports", "gap", "refutes", "inconclusive", "proposal")
SECTIONS = ("Claim", "Method and scope", "Evidence", "Limits and credit")


def question_text(card, lang):
    """Exclude the comparison footer. Older revisions had a bilingual layout."""
    main, sep, _ = card.partition("\n---\n")
    if not sep:
        raise ValueError("Missing reference footer.")
    if "\n## Question\n" in main:
        if lang != "en":
            raise ValueError("This card is in English. Use --lang en or select a bilingual --base.")
        body = main.split("\n## Question\n", 1)[1]
    else:
        sections = re.split(r"\n## [^\n]+\n", main)
        if len(sections) != 3 or "\n## English\n" not in main:
            raise ValueError("Unknown task card layout.")
        body = sections[1 if lang == "en" else 2]
        if lang == "zh" and "~~~python" not in body and "~~~python" in sections[1]:
            snippet = sections[1].split("~~~python", 1)[1].split("~~~", 1)[0]
            body += "\n\n~~~python" + snippet + "~~~"
    if not body.strip():
        raise ValueError("Missing question.")
    return body.strip()


def revision(root, ref):
    return subprocess.check_output(
        ["git", "rev-parse", "--verify", "--end-of-options", ref + "^{commit}"],
        cwd=root, text=True).strip()


def brief(root, task, lang, base):
    """Read only the task card and its public inputs from a pinned Git tree."""
    if (not re.fullmatch(r"EM-[0-9]+", task) or lang not in ("en", "zh")
            or not re.fullmatch("[0-9a-f]{40}", base)):
        raise ValueError("Expected a listed task, en or zh, and a commit ID.")

    def read(path):
        return subprocess.check_output(
            ["git", "show", base + ":" + path], cwd=root, encoding="utf-8",
            stderr=subprocess.PIPE).strip()

    try:
        card = read(f"tasks/{task}.md")
    except subprocess.CalledProcessError as err:
        raise ValueError(f"No {task} at that commit.") from err
    title = card.splitlines()[0].split(" / ", 1)[0]
    question = question_text(card, lang)
    if task == "EM-12":
        question = question.replace("use the example in Section 7 of the note, then compare",
                                    "use the interface below and compare")
    question = re.sub(r"\[([^\]]+)\]\((?:EM-01.json|\.\./research/degree-five.csv)\)",
                      r"\1", question)
    question = question.replace("[mod3.py](../research/mod3.py)", "`research/mod3.py`")
    inputs = {"EM-01": "tasks/EM-01.json", "EM-03": "research/degree-five.csv"}
    if task in inputs:
        name = inputs[task]
        question += f"\n\n### {name}\n\n~~~{name.split('.')[-1]}\n{read(name)}\n~~~"
    if task in ("EM-02", "EM-11", "EM-12", "EM-14"):
        api = {"EM-02": "mod3", "EM-11": "fixed_group", "EM-12": "small_support",
               "EM-14": "spread"}[task]
        files = [api] if task != "EM-12" else [api, "fixed_group"]
        if api != "mod3":
            files.append("mod3")
        modules = ", ".join(f"`research/{m}.py`" for m in files)
        phase = "Only for a black-box comparison after saving your reference outputs"
        question += f"\n\n{phase} — {modules}."
        if task == "EM-14":
            question += (" Requires NetworkX. Each edge is (row, column, weight). "
                         "Both sides use 0 through n-1. Pass the absolute target. "
                         "Read result.status, result.minimum, result.witness, result.hit "
                         "and result.generators. Status is yes, no or hit.")
        if task == "EM-12":
            question += ("\n\n`Sums(orders).outside(n, edges, forbidden)` • "
                         "`Sums(orders).first(n, edges, limit)`\n\n"
                         "Use tuples of integer labels. Order 0 means an integer coordinate. "
                         "Edges are (row, column, label) with zero-based endpoints. "
                         "Expect one matching or None, and up to limit different sums with witnesses.")
    prompt = ("Try an independent check. Use the question and inputs below first. "
              "Save the result before consulting existing solutions or reviews. "
              "Record the claim, method, evidence, limits, prior work and agent assistance. "
              "Keep your note local for review. Leave the public byline to the contributor.")
    return (f"{title}\n\n[GitHub · {base[:9]}]({REPO}/tree/{base})\n\n"
            f"[Chao Xu · Problem 1](https://chaoxu.prof/pages/open-problems.html)\n\n"
            f"{prompt}\n\n{question}\n")


def target(root, task):
    if re.fullmatch(r"EM-[0-9]+", task) and (root / "tasks" / (task + ".md")).is_file():
        return f"../../tasks/{task}.md"
    if re.fullmatch(r"GH-[1-9][0-9]*", task):
        return f"{REPO}/issues/{task[3:]}"
    raise ValueError("Use a listed EM task or GH-<issue number>.")


def start(root, task, alias, tag, role, base):
    link = target(root, task)
    for token in [alias] + ([tag] if tag else []):
        if not SLUG.fullmatch(token):
            raise ValueError("Use 1 to 48 letters (Latin or Chinese), digits, - or _.")
    if role not in ROLES or not re.fullmatch("[0-9a-f]{40}", base):
        raise ValueError("Invalid role or reviewed commit.")
    name = alias + ("--" + tag if tag else "")
    out = root / "reviews" / task / (name + ".md")
    if out.parent.resolve() != root.resolve() / "reviews" / task:
        raise ValueError("Choose a review directory inside this checkout.")
    out.parent.mkdir(parents=True, exist_ok=True)
    with out.open("x", encoding="utf-8") as handle:
        handle.write(f"""# [{task}]({link}) · {alias}

| Field | Record |
| --- | --- |
| Contributor | {alias} |
| Role | {role} |
| Outcome | pending |
| Base | [{base[:9]}]({REPO}/commit/{base}) |

<!-- Replace pending with one of {', '.join(OUTCOMES)}.
     Write in English and credit authors and tools. -->

## {SECTIONS[0]}

TODO: State the exact claim and source.

## {SECTIONS[1]}

TODO: Describe the approach, tools, prior exposure and coverage.

## {SECTIONS[2]}

TODO: Give a proof, counterexample or repeatable command with input and output.

## {SECTIONS[3]}

TODO: Say what remains open, who did what, and link prior contributions.
""")
    return out


def entry(root, path):
    task = path.parent.name
    target(root, task)
    if path.is_symlink() or path.parent.resolve() != root.resolve() / "reviews" / task:
        raise ValueError("Expected a report in reviews/<task>/.")
    body = path.read_text(encoding="utf-8")
    if re.search(r"^TODO:", body, re.M):
        raise ValueError("Replace the prompts with your findings.")
    fields = {}
    for key in ("Contributor", "Role", "Outcome", "Base"):
        match = re.findall(r"^\| " + key + r"(?: / [^|\n]+)? \| ([^|\n]+) \|$", body, re.M)
        if len(match) != 1:
            raise ValueError(f"Expected one {key} row.")
        fields[key] = match[0].strip()
    if not SLUG.fullmatch(fields["Contributor"]) or fields["Role"] not in ROLES:
        raise ValueError("Check your contributor alias and role.")
    if fields["Outcome"] not in OUTCOMES:
        raise ValueError(f"Choose one outcome from {', '.join(OUTCOMES)}.")
    version = re.fullmatch(r"\[([0-9a-f]{9})\]\(" + re.escape(REPO)
                           + r"/commit/([0-9a-f]{40})\)", fields["Base"])
    if version is None or not version[2].startswith(version[1]):
        raise ValueError("The short and full reviewed commit IDs must agree.")
    for heading in SECTIONS:
        # Accept earlier bilingual headings without changing contributor records.
        parts = re.split(r"^## " + re.escape(heading) + r"(?: / [^\n]+)?\n", body, flags=re.M)
        if len(parts) != 2 or not parts[1].split("\n## ", 1)[0].strip():
            raise ValueError(f"Complete the section {heading}.")
    return task, fields["Contributor"], fields["Role"], fields["Outcome"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("list", help="List tasks")
    export = sub.add_parser("brief", help="Print a first-pass question at a fixed commit")
    export.add_argument("task")
    export.add_argument("--lang", choices=["en", "zh"], default="en",
                        help="Language of the question. zh is available on older bilingual revisions.")
    export.add_argument("--base", default="HEAD", help="Commit you are reviewing")
    add = sub.add_parser("start", help="Start a note without overwriting an existing file")
    add.add_argument("task")
    add.add_argument("alias", help="Public username or pseudonym")
    add.add_argument("--tag", default="", help="Suffix for a second note on the same task")
    add.add_argument("--role", default="independent-check", choices=ROLES)
    add.add_argument("--base", default="HEAD", help="Commit you are reviewing")
    sub.add_parser("check", help="Check report format only")
    sub.add_parser("credits", help="List contributions recorded in this checkout")
    args = parser.parse_args()
    try:
        if args.command == "list":
            for path in sorted((ROOT / "tasks").glob("EM-*.md")):
                print(path.read_text(encoding="utf-8").splitlines()[0].removeprefix("# "))
        elif args.command == "brief":
            print(brief(ROOT, args.task, args.lang, revision(ROOT, args.base)), end="")
        elif args.command == "start":
            base = revision(ROOT, args.base)
            path = start(ROOT, args.task, args.alias, args.tag, args.role, base)
            print("Created", path.relative_to(ROOT))
        else:
            paths = sorted((ROOT / "reviews").glob("*/*.md"))
            if args.command == "credits":
                print("| Task | Contributor | Role | Outcome | Record |")
                print("| --- | --- | --- | --- | --- |")
            for path in paths:
                try:
                    values = entry(ROOT, path)
                except ValueError as error:
                    raise ValueError(f"{path.relative_to(ROOT)} — {error}") from error
                if args.command == "credits":
                    print("| " + " | ".join(values) + f" | [report]({path.relative_to(ROOT).as_posix()}) |")
            if args.command == "check":
                print(f"Checked {len(paths)} report(s). Format only.")
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
