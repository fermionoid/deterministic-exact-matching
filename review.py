"""Optional local tools for attribution and review notes. No network or publishing."""
import argparse
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
REPO = "https://github.com/fermionoid/deterministic-exact-matching"
SLUG = re.compile(r"[a-zA-Z0-9][a-zA-Z0-9_-]{0,47}")
ROLES = ("independent-check", "reproduction", "idea", "proof", "counterexample",
         "correction", "code", "exposition")
OUTCOMES = ("supports", "gap", "refutes", "inconclusive", "proposal")
SECTIONS = ("Claim / 命题", "Method and scope / 方法与范围", "Evidence / 证据",
            "Limits and credit / 局限与贡献")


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
            raise ValueError("Use a short public alias or tag with letters, digits, - or _.")
    if role not in ROLES or not re.fullmatch("[0-9a-f]{40}", base):
        raise ValueError("Invalid role or reviewed commit.")
    name = alias + ("--" + tag if tag else "")
    out = root / "reviews" / task / (name + ".md")
    if out.parent.resolve() != root.resolve() / "reviews" / task:
        raise ValueError("Choose a review directory inside this checkout.")
    out.parent.mkdir(parents=True, exist_ok=True)
    with out.open("x", encoding="utf-8") as handle:
        handle.write(f"""# [{task}]({link}) · {alias}

| Field / 字段 | Record / 记录 |
| --- | --- |
| Contributor / 贡献者 | {alias} |
| Role / 角色 | {role} |
| Outcome / 结论 | pending |
| Base / 复核版本 | [{base[:9]}]({REPO}/commit/{base}) |

<!-- Replace pending with one of {', '.join(OUTCOMES)}.
     可用中文或英文填写。写明工具、已读材料、原始讨论和他人贡献。 -->

## {SECTIONS[0]}

TODO: State the exact claim and source. 写明命题、来源和关联 Issue。

## {SECTIONS[1]}

TODO: Describe the approach, tools, prior exposure and coverage. 写明方法、工具、此前读过的材料和检查范围。

## {SECTIONS[2]}

TODO: Give a proof, counterexample or repeatable command with input and output. 给出证明、反例，或可重跑的命令和输入输出。

## {SECTIONS[3]}

TODO: Say what remains open, who did what, and link prior contributions. 指出未解决之处、本人工作和相关贡献的原始链接。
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
        match = re.findall(r"^\| " + key + r" / [^|\n]+ \| ([^|\n]+) \|$", body, re.M)
        if len(match) != 1:
            raise ValueError(f"Expected one {key} row.")
        fields[key] = match[0].strip()
    if not SLUG.fullmatch(fields["Contributor"]) or fields["Role"] not in ROLES:
        raise ValueError("Check your contributor alias and role.")
    if fields["Outcome"] not in OUTCOMES:
        raise ValueError(f"Choose one outcome from {', '.join(OUTCOMES)}.")
    if not re.fullmatch(r"\[[0-9a-f]{9}\]\(" + re.escape(REPO) + r"/commit/[0-9a-f]{40}\)", fields["Base"]):
        raise ValueError("Include the reviewed commit.")
    for heading in SECTIONS:
        parts = body.split("## " + heading + "\n")
        if len(parts) != 2 or not parts[1].split("\n## ", 1)[0].strip():
            raise ValueError(f"Complete the section {heading}.")
    return task, fields["Contributor"], fields["Role"], fields["Outcome"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("list", help="List tasks")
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
        elif args.command == "start":
            base = subprocess.check_output(
                ["git", "rev-parse", "--verify", "--end-of-options", args.base + "^{commit}"],
                cwd=ROOT, text=True).strip()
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
