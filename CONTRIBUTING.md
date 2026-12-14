# Contributing · 协作说明

[English](#english) · [中文](#中文) · [Tasks / 任务](tasks/README.md) · [Credit / 贡献记录](reviews/README.md)

## English

**A useful contribution can be one sentence.** If a lemma fails on a small graph, link the lemma and post the instance in an [issue](https://github.com/fermionoid/deterministic-exact-matching/issues/new/choose). No fork or report form is needed for that.

### From question to check

1. **Pick a claim.** Use a [task](tasks/README.md), or open a new issue. Reuse the thread for the same claim. Say what method you plan to try. Two people checking the same thing in different ways is useful.
2. **Work independently where possible.** A new argument or separate oracle is an independent check. Running an existing script is a reproduction. If you read the original first, describe which part you derived separately. State the inputs, coverage, and limits of any computation.
3. **Leave evidence.** A short proof, a graph with a witness, or a command with its expected output can all work. Link related issues and earlier work. A negative or inconclusive result can save others time.
4. **Send the change.** [Fork](https://github.com/fermionoid/deterministic-exact-matching/fork), work on a branch in your fork, and [open a pull request](https://docs.github.com/en/pull-requests/collaborating-with-pull-requests/proposing-changes-to-your-work-with-pull-requests/creating-a-pull-request-from-a-fork) to `fermionoid/deterministic-exact-matching:main`. Ask another participant to check the key step. A merged report records evidence. It does not certify the underlying theorem.

### Share a question without the solution

For any task card, `python3 review.py brief EM-01` prints a question pinned to the checked-out commit. Use `--lang zh` for Chinese, or `--base COMMIT` for an earlier version. This reads committed files, so local edits are excluded. EM-01 and EM-03 include the data. For black-box tests save your own expected answers first, then compare in a separate checkout at that commit. For an independent attempt, send just the brief to a fresh conversation. State any previous exposure in your report.

### Optional report helper

Start from the repository root before changing the target. Replace `PUBLIC_ALIAS` with your chosen public username or pseudonym. Chinese characters, Latin letters, digits, hyphens and underscores are accepted. Start with a letter, digit or Chinese character. The helper uses Python 3.10+ and Git. It works locally.

```sh
python3 review.py list
python3 review.py start EM-01 PUBLIC_ALIAS
```

Edit `reviews/EM-01/PUBLIC_ALIAS.md` in English or Chinese. The helper records the current commit. To specify another existing version use `--base COMMIT`. Add `--tag second` for another report. For a new issue number N use `GH-N` in place of `EM-01`. Put supporting code beside the note under a distinct filename.

Choose one primary role with `--role`. Options are `independent-check` (default), `reproduction`, `idea`, `proof`, `counterexample`, `correction`, `code`, or `exposition`. Replace `pending` with `supports`, `gap`, `refutes`, `inconclusive`, or `proposal`. Explain exactly which claim the outcome refers to. A gap alone does not refute a claim.

```sh
python3 review.py check
python3 review.py credits
```

The first command checks the report format. The second prints the [credit index](reviews/README.md). Neither command uploads anything.

### Preserve credit

- Use your own GitHub account and branch. Include the public names and roles people chose, links to their original contributions, and a brief description of any agent assistance. Never share credentials or private chat logs.
- If you build on an idea from an issue, credit the person and link the comment. If two people independently obtain the same result, record both sources. Ask before using a name that has not been made public.
- When merging, prefer retaining the original commits. For genuinely joint commits, use GitHub’s [co-author instructions](https://docs.github.com/en/pull-requests/committing-changes-to-your-project/creating-and-editing-commits/creating-a-commit-with-multiple-authors) with the contributor’s consent and chosen GitHub-linked address, preferably a GitHub no-reply address. Do not paste private addresses into reports. [GitHub’s contribution counts](https://docs.github.com/en/account-and-profile/reference/profile-contributions-reference) have their own criteria and may omit useful work.
- Agree on paper authorship and order with the people involved before external publication. Repository roles alone do not determine authorship.

---

## 中文

**一句话也能贡献。** 例如，发现某条引理在小图上失效，直接在 [Issue](https://github.com/fermionoid/deterministic-exact-matching/issues/new/choose) 里贴上引理链接和输入就可以。无须先 fork 或填表。

### 从命题到复核

1. **挑一个命题。** 从[任务卡](tasks/README.md#中文)开始，也可以自开 Issue。同一命题尽量沿用一条讨论串，写一句打算试的方法。两个人用不同办法算同一件事很有价值。
2. **尽量独立完成第一轮。** 新推导或自写对照程序算独立复核。只运行已有脚本算复现。已经看过原文时，写清哪些部分是独立推出来的。计算结果要附输入、覆盖范围和限制。
3. **留下证据。** 短证明、一张图和见证，或一条命令和预期输出都可以。链接讨论和前人的工作。走不通的方向和暂时没结论的搜索也能帮人节省时间。
4. **提交改动。** [Fork](https://github.com/fermionoid/deterministic-exact-matching/fork) 后在自己仓库的分支工作，再[发 Pull Request](https://docs.github.com/en/pull-requests/collaborating-with-pull-requests/proposing-changes-to-your-work-with-pull-requests/creating-a-pull-request-from-a-fork) 到 `fermionoid/deterministic-exact-matching:main`。邀请另一位参与者检查最关键的一步。合并复核记录只代表收录了这份证据。

### 只分享题目

从克隆的仓库里运行 `python3 review.py brief EM-01 --lang zh`，换成任何已有任务编号都可以。去掉 `--lang zh` 即为英文。命令读取当前提交里的文件，不包含本地未提交的修改。可以用 `--base COMMIT` 指定历史版本。EM-01 与 EM-03 的输出自带输入数据。黑箱任务请先保存独立计算的预期答案，再在指定版本的工作副本比对。想做盲测时，把输出单独交给一个新对话，此前接触过的材料请在记录里交代。

### 可选的记录工具

在改动待测文件之前，从仓库根目录运行下面的命令。把 `PUBLIC_ALIAS` 换成你愿意公开的用户名或笔名。笔名支持常用汉字、英文字母、数字、连字符和下划线，开头用汉字、字母或数字。工具使用 Python 3.10+ 和 Git，在本地运行。

```sh
python3 review.py list
python3 review.py start EM-01 PUBLIC_ALIAS
```

用中文或英文编辑 `reviews/EM-01/PUBLIC_ALIAS.md`。默认记录当前提交，也可用 `--base COMMIT` 指定已有版本。同题再交一份可以加 `--tag second`。自开的第 N 号 Issue 可用 `GH-N` 代替 `EM-01`。配套代码放在记录旁边，用独立文件名。

`--role` 可选 `independent-check` 独立复核（默认）、`reproduction` 复现、`idea` 想法、`proof` 证明、`counterexample` 反例、`correction` 修正、`code` 实现或 `exposition` 讲解。把 `pending` 换成 `supports` 支持、`gap` 证明有缺口、`refutes` 反驳、`inconclusive` 暂无结论或 `proposal` 提案。写清这一判断针对的具体命题。证明有缺口并不能直接反驳结论。

```sh
python3 review.py check
python3 review.py credits
```

第一条只检查记录格式，第二条输出[贡献表](reviews/README.md#中文)。两条都不会上传文件。

### 保留贡献

- 用自己的 GitHub 账号和分支。按本人意愿注明公开名和角色，附上各自的原始链接，并简述 agent 参与了什么。请勿分享凭据和私人聊天记录。
- 沿用 Issue 里的思路，写明提出者并链接原评论。多人独立得到相同结果，就把不同来源都列出来。未公开的姓名先征得本人同意。
- 合并尽量保留原始提交。真正共同完成的提交，征得对方同意后可按 [GitHub 联合署名说明](https://docs.github.com/en/pull-requests/committing-changes-to-your-project/creating-and-editing-commits/creating-a-commit-with-multiple-authors) 使用对方选定、已关联 GitHub 的邮箱，优先使用 GitHub 提供的 no-reply 地址。不要在记录中公开私人邮箱。[GitHub 贡献图](https://docs.github.com/en/account-and-profile/reference/profile-contributions-reference)有自己的统计条件，可能遗漏有价值的工作。
- 如果以后写成论文，公开投稿前由实际参与者共同确认作者和顺序。仓库权限和提交次数不能直接决定论文署名。
