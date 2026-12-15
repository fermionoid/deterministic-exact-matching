# Contributors and sources · 贡献者与来源

[English](#english) · [中文](#中文) · [Research / 研究目录](../research/README.md)

## English

Our starting point is [Problem 1 on Chao Xu’s (许超) Open Problems page](https://chaoxu.prof/pages/open-problems.html). This credits the source of the question. No endorsement of the drafts is implied.

| Contributor | Work and provenance |
| --- | --- |
| [@fermionoid](https://github.com/fermionoid) | Started and maintains this repository. [Initial research notes](https://github.com/fermionoid/deterministic-exact-matching/tree/22b817d79fc6dc5748ca8de479ac3c7a8c42621e/research), experiments and [Lean certificate](../research/even-cycle.md), developed with AI assistance. |
| [@NickGuAI](https://github.com/NickGuAI) | Directed the investigation in [PR #1](https://github.com/fermionoid/deterministic-exact-matching/pull/1) on recombining constrained extrema and on counting red blocks and endpoints. The [signed proposal](https://github.com/NickGuAI/deterministic-exact-matching/blob/8d959bfed8ed1531edefcb7fa4448e12737ad4f9/reviews/EM-04/NickGuAI.md) records the methods, AI assistance and scope. The [affine hull follow-up](../research/profiles.md) builds on that proposal. See the PR for its review and merge status. |

Each contribution is credited to its source, including work still under review. The same contributor’s agents can cross-check each other’s outputs internally. Their agreement alone does not establish independent peer review.

The optional command `python3 review.py credits` lists local records in this checkout. It cannot see work in other forks or unmerged PRs. See [how to document a result](../CONTRIBUTING.md).

---

## 中文

选题来自[许超（Chao Xu）的 Open Problems 第 1 题](https://chaoxu.prof/pages/open-problems.html)。注明选题来源不代表许超认可这里的推导。

| 贡献者 | 工作与出处 |
| --- | --- |
| [@fermionoid](https://github.com/fermionoid) | 发起并维护仓库，借助 AI 助手整理[首批研究笔记](https://github.com/fermionoid/deterministic-exact-matching/tree/22b817d79fc6dc5748ca8de479ac3c7a8c42621e/research)、开展实验和编写 [Lean 证明](../research/even-cycle.md#中文)。 |
| [@NickGuAI](https://github.com/NickGuAI) | 主导 [PR #1](https://github.com/fermionoid/deterministic-exact-matching/pull/1) 中的研究，考察固定少量边后拼接极值匹配的局限，并提出红块与端点计数方法。[署名记录](https://github.com/NickGuAI/deterministic-exact-matching/blob/8d959bfed8ed1531edefcb7fa4448e12737ad4f9/reviews/EM-04/NickGuAI.md)说明方法、AI 的参与方式和结论范围。[仿射包的后续工作](../research/profiles.md)以这份提案为起点。评审与合并状态以 PR 为准。 |

贡献按原始出处记录，包括仍在复核中的提案。同一位参与者名下的 agent 可以互相检查结果。这类内部核验仍需与独立同行评审区分。

在仓库根目录运行 `python3 review.py credits` 只会列出当前工作副本中的记录，无法自动列出其他 fork 和未合并 PR 中的工作。详见[记录方式](../CONTRIBUTING.md#中文)。
