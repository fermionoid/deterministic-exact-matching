# [EM-04](../../tasks/EM-04.md) · NickGuAI

| Field / 字段 | Record / 记录 |
| --- | --- |
| Contributor / 贡献者 | NickGuAI |
| Role / 角色 | idea |
| Outcome / 结论 | proposal |
| Base / 复核版本 | [9aa31c071](https://github.com/fermionoid/deterministic-exact-matching/commit/9aa31c07158617d5109107f2ef724d4ed712b30d) |

## Claim / 命题

For every even $r\ge2$, the [hub family](../../research/counts/stress.md#two-stress-tests-of-the-same-strategy) has single-cycle absolute nonzero gains exactly $\{1,r,r+1\}$. Consider $t\ge1$ perfect matchings, each minimizing or maximizing red count after at most $h$ independently chosen required edges. Some union of those matchings contains a perfect matching of count $r(r+2)/2$ if and only if $th\ge r/2$. The required edges may differ between the $t$ optimizations.

## Method and scope / 方法与范围

This is a proposed test of a specific interpolation rule under [EM-04](../../tasks/EM-04.md). The task, repository overview and related prior work were known. The first count-reduction argument was recorded before comparing with [the hexagon draft](../../research/hexagon.md) and the reference implementation. One parallel assistant had seen the repository oracle. This was not a blind audit. The checks here use fresh code. The small graph checker recursively pairs vertices, and the gain checker enumerates all perfect matchings and their alternating cycles. The implementation and proof share the constructions.

## Evidence / 证据

For width $r$, the target forces exactly $r/2$ lanes to choose the short cycle. Each such lane in an extremal matching needs a private pin. Otherwise it could be changed privately to either a lower or a higher count. Partitioning the short lanes among $t$ optimizations gives the matching upper bound. The [proof](../../research/counts/stress.md) includes the behavior when the hub moves.

Run from the repository root with Python 3.10+ and NetworkX 3.x. Tested with Python 3.13.11 and NetworkX 3.6.1.

~~~sh
cd research/counts
python3 channels.py
python3 channels.py --emit 6 --variant hub | python3 split_counts.py
python3 -m unittest -q test_block_counts
~~~

At widths 4 and 6, the enumerator finds 189 and 2,187 perfect matchings respectively, with gains $1,4,5$ and $1,6,7$. At width 6 the second command returns a 49-edge witness of count 24 after separating vertices 48 and 97. The [reproduction guide](../../research/counts/README.md) gives further tests and limits, including the unresolved cases. The optional [Lean 4.36.0 check](../../research/counts/LineSearch.lean) only verifies the abstract search given affine supports on each parity class.

## Limits and credit / 局限与贡献

This rules out bounded recombination of these pinned extrema. [The existing draft](../../research/hexagon.md) explicitly allows additional witnesses. Its theorem and the full three-gain question are unaffected. [Chao Xu’s Problem 1](https://chaoxu.prof/pages/open-problems.html) remains open.

NickGuAI directed the investigation and contribution. Codex and parallel research assistants used Firecrawl to read the [cited papers](../../research/counts/routes.md), developed the proposed arguments and code, and performed internal checks. The [endpoint theorem](https://arxiv.org/pdf/2506.22619#page=8), [earlier path constructions](../../research/unbounded.md) and the repository’s [three-gain proposal](../../research/hexagon.md) motivated these tests. No claim of priority or independent peer review.
