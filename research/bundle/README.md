# Combining choices of exceptional edges · 合并额外边的选择

[English](#english) · [中文](#中文) · [Proof](proof.md) · [Checks](checks.py)

## English

### Which half of the vertices should stay together?

[Unique matching after an equal split](halves.md) · [Split sizes](partitions.md) · [Code](halves.py) · [Checks](test_halves.py) · [Lean](../Halves.lean)

Every instance reduces in linear size to a graph where a suitable equal split leaves just one perfect matching whenever the old target is feasible. One side consists of blue edges and the other of four-vertex paths. Verification is by leaf removal. Finding the split is still as hard as the original decision problem.

### Which weights work without the construction?

[Hidden switches](hidden.md) · [Assignment generator](hidden.py) · [Checks](hidden-checks.json)

A deterministic rank-two test works even if no old solution has a private edge. It requires polynomially many exchange directions in the smaller graph, which need not be provided. On a 155,508-vertex example a single modular probe and a separate calculation using the construction gave the same nonzero residue at 16 red edges.

[One prime per vertex](blind.md) · [Sharp rank thresholds](rank-table.md) · [Independent cross-check](eliminate.py)

A single rank-two table works for every permutation of the fourteen examples below. It changes all positions. On a different family the least successful rank is exactly one more than the internal parameter in each cell. These are ranks of the multipliers before the graph and colours are applied.

### Identical local tests, opposite answers

[Side-by-side examples](serial.md) · [One common test](transfer.md) · [Two neighboring coefficients](adjacent.md) · [Uniform encoding](template.md) · [Constructor](serial.py) · [Finite checks](test_serial.py)

Three graphs on the same 6,772 labelled vertices have the same 6,998 edge positions and target 933. Their answers are no, yes and yes. Every common change to at most eight multipliers gives identical signed generating polynomials. With the layout known, doubling the same [45 positions](table-45.json) recovers every feasible answer in the fourteen-colouring example. The lower bound applies to tests near the unit table.

### What does full rank tell us about a specific red count?

[Reduction](fullrank.md) · [Fixed-order counterexample](order-trap.md) · [Matrix edits](minrepair.md) · [Graph generator](fullrank.py) · [Check the reduction](test_fullrank.py)

The 286-vertex example has ten attainable counts. Three prescribed tables miss all ten. Minimum edit sets of 9, 4 and 1 entries restore all ten in the respective tests. But a reduction hides an arbitrary target even when the starting matrix is invertible and every edge in a yes instance belongs to a solution at the target.

### What can be recovered after cancellation?

[Main proof](response.md) · [Small alphabets](response-alphabet.md) · [Reverse reduction](response-lift.md) · [Solver](response.py) · [Physical witness](response-192.json)

The first nonzero part of a shifted Pfaffian can have high degree and still admit a deterministic test. In the 192-vertex example the first 23 positive degrees and the constant term vanish, but degree 24 survives. The solver recovered a perfect matching with exactly 32 red edges. The argument requires structure in a homogeneous part. The reverse reduction places an arbitrary input into a single such degree.

### How many edge weights do universal tests need?

[Threshold and proof](palette.md) · [Deterministic construction under a promise](explicit.md) · [Probe](palette.py) · [Tests](test_palette.py) · [Lean arithmetic](../Palette.lean)

Suppose a list of numerical Pfaffian tests must work for every input of order $n$ and is chosen before seeing the graph. The threshold for a polynomial number of tests is $\Theta(\sqrt{n/\log n})$ different weights per test. The general upper bound proves existence. The constructive version reaches the same order when the number of primitive trades is linear. Generating such a list efficiently for general graphs remains open.

### Six-cycle exchanges and a limit on local tests

[Proof and examples](conflicts.md) · [Pair inference](conflicts.py) · [Four-port checks](test_four_ports.py) · [Lower bounds](trade-barrier.md) · [Lean replay](../lean-audit.md)

Six-cycle exchanges reduce the measured rank from 114 to zero on a 256-vertex graph. The proof extends to a family of unbounded treewidth. On a different cubic family, trades smaller than order $\sqrt n$ leave an entire product of solutions untouched. Covering that product by parity tests with affine sign corrections has exponential rate $3/2$ per independent cell. A test that only needs one witness can evade this bound.

### Exact Matching without a budget for exceptional edges

[Proof and limits](leading.md) · [Solver](leading.py) · [Reproduction](test_leading.py) · [Lean lemmas](../Leading.lean)

For a prescribed red count, it suffices to correct signs on the cheapest matching layer. On a 96-vertex example, the earlier correction required rank at least 32 with no exceptions. The new rank was zero. The solver found witnesses for 16 and 24 red edges and ruled out 17. The rank can still grow on other graphs. A capped search can return `unknown`.

### Executable solver for a different restriction

[Exact integer solver](signed.py) · [Sign proof and rank obstruction](signed.md) · [Run instructions and checks](runs.md)

The solver sums over eligible edge choices using a Pfaffian and exterior algebra. Its exponential parameters are the number of exceptional edges used and a binary rank on the requested layer. It returns a checked witness by default on success and explicitly reports unknown at insufficient caps. This implementation is separate from the common-price proof below.

### Common-price approach

**Research draft for independent review.** The red count is enforced exactly. Given a two-colour background graph $H$ of treewidth $t$, allow any set $F$ of extra edges of either colour. The question is whether a perfect matching can use exactly $r$ red edges and **at most $k$ edges from $F$**. The number of candidates in $F$ can be large.

[The proposed algorithm](proof.md) replaces the choice of the $k$ edge IDs by a sum over descriptions of the affected parts of a tree decomposition. Inside a part, a shared price and a short list of offsets replace a list of up to $n$ possible red counts. For a fixed bound $s$ on the number of magnitudes of nonzero conformal cycle gains in $H$, the proposed running time is

$$
 2^{O_s((k+1)(t+1+\log(k+2)))}(P+2)^{O_s(1)} .
$$

Here $P$ includes a supplied decomposition. At three gains of the form $a,b,a+b$ with $0<a<b$ and $b\ne2a$, two prices suffice without offsets and each region needs at most seven coordinate choices. The supporting-price statement in `7 also applies to arbitrary graphs under that gain promise. Efficiently evaluating a non-affine price on an arbitrary graph remains open.

**Scope.** The exceptional class is given. In a proof using pins one may only know that some small set of edges of an unknown matching would be sufficient. This gives no assurance that few edges of a known class are used by that matching. The unrestricted question remains open.

**Sources.** This proposal was developed with Codex for @fermionoid. It extends [@syoummer's tree description and signed filter](https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/blue-width.md) to coloured background edges via a common price argument. It uses the [hexagon](../hexagon.md) and [short-relation](../finite-types.md) drafts. [@NickGuAI's investigation of EM-04](https://github.com/fermionoid/deterministic-exact-matching/pull/1) gives a limitation of simple recombination and a different approach using block and endpoint counts.

### Reproduce the finite checks

Run from this directory with Python 3.13.17, standard library only, assertions enabled. The oracles deliberately enumerate tiny comparison sets. The full signed-filter algorithm and its complexity are not tested by these programs.

~~~sh
python3 -B checks.py isolation 0 729
python3 -B checks.py trees 1622 90
python3 -B checks.py scalar 1632 140
python3 -B checks.py hex 1631 180
~~~

| Check | Observed scope | Result |
| --- | --- | --- |
| Scalar tie breaking | 729 four-vertex inputs, one absent/blue/red choice per pair, plus 90 seeded six-vertex inputs including repeated edges | 14,060 local tie tests passed |
| Scalar price rounding | 140 products of six lists of parallel choices | 4,969 optima checked, including 3,147 whose choices differ from a best response at the selected price |
| Two-coordinate prices | 180 products of six weighted two-hub regions | 6,272 optimal configurations supported, of which 4,324 had no supporting scalar price |

Counts include repeated targets and ties. The third test uses the original integer edge costs before expansion to red/blue paths and allows reversing their signs. The distinction between one and two prices concerns **support without offsets**. It is not a failure of the scalar algorithm with offsets. The scalar isolation checks use direct enumeration of covered sets and independent score comparisons. The vector test directly solves the price inequalities. It does not implement the entire vector-table construction. The run used the checked-in source with one extra trailing newline. Its SHA-256 was `630a87df7658d3545169adcfc3514d60d991afd7704136b65adb2a1fc6111ed1`.

## 中文

### 该把哪一半顶点放在一起？

[等分后只剩一个匹配](halves.md) · [可行的划分大小](partitions.md) · [代码](halves.py) · [核验](test_halves.py) · [Lean](../Halves.lean)

任意输入都能用线性规模的构造变成一道等分题。原题有解时，存在一种等分，删去两组之间的边后，一边只剩互不相交的蓝边，另一边只剩若干条四顶点路径。反复取出度数为 1 的顶点就能核验唯一的完美匹配。找到这种等分仍和原题一样难。

### 不知道构图方式时，哪些赋权管用？

[隐藏的开关结构](hidden.md) · [赋权程序](hidden.py) · [复算结果](hidden-checks.json)

即使每个解都没有独占边，仍有一种确定性的秩 2 测试。条件是底层小图中的换边方向只有多项式种，算法无需拿到这张小图。在一个 155,508 顶点的样例上，单次模素数测试和按结构求和在目标 16 条红边处给出了相同的非零结果。

[每个顶点一个素数](blind.md) · [赋权矩阵的精确秩门槛](rank-table.md) · [独立交叉核验](eliminate.py)

下文的 14 组例子任意重排后，仍可用同一张秩为 2 的表判定，代价是所有位置都改权。另一族图的最低有效秩恰好比每个区块的内部参数大 1。这里计算的是还没套用图的边集和颜色时，赋权表本身的秩。

### 局部测试完全相同，答案却相反

[三图对照](serial.md) · [通用改权](transfer.md) · [相邻两项](adjacent.md) · [统一编码](template.md) · [构图程序](serial.py) · [复核程序](test_serial.py)

三张图的 6,772 个顶点、6,998 个边位置和目标 933 都相同，答案分别是无解、有解、有解。对三张图做同样的改权，只要每次改动不超过 8 条边，整条带符号多项式就完全相同。已知原编号时，把固定的 [45 个位置](table-45.json)同时从 1 改为 2，可以判对这个例子的全部 14 种非单色配色。这个下界只约束从全 1 出发的局部测试。

### 矩阵已经满秩，为什么还看不到指定红边数？

[反向归约](fullrank.md) · [固定顺序的反例](order-trap.md) · [最少改动算法](minrepair.md) · [构图](fullrank.py) · [复核程序](test_fullrank.py)

在一个 286 顶点的例子中，三组赋权都漏掉了所有 10 个可达目标，分别改动 9、4、1 个位置就能全部找回。但另一份归约表明，即使初始矩阵可逆，而且有解时每条边都属于某个目标匹配，判定指定红边数仍然能包含任意原题。

### 所有项相消后，还能找回解吗？

[主要证明](response.md) · [边权种数](response-alphabet.md) · [反向归约](response-lift.md) · [程序](response.py) · [匹配证据](response-192.json)

给边权加上扰动，考察系数从哪一阶开始非零。在 192 顶点的例子里，常数项和前 23 阶都为零，第 24 阶才出现信号。程序找到了恰含 32 条红边的完美匹配。算法仍需某一阶具有特定结构。反向归约说明，任意原题都能完整地藏在其中一阶里。

### 一组通用测试需要多少种边权？

[门槛与证明](palette.md) · [附加条件下的确定性构造](explicit.md) · [判定程序](palette.py) · [对照测试](test_palette.py) · [Lean 算术引理](../Palette.lean)

假设在看到图之前，先选好一组对所有 $n$ 顶点输入都有效的 Pfaffian 测试。若只允许多项式次测试，每次所需的不同权值种数门槛为 $\Theta(\sqrt{n/\log n})$。一般情形目前证明了这组测试存在。若不可再拆的换边方式只有线性多种，可以确定性地构造出来。如何在一般图上高效生成，仍然开放。

### 六边形换边能解决什么，局部方法又卡在哪里

[证明和例子](conflicts.md) · [边对推理](conflicts.py) · [四接口验证](test_four_ports.py) · [下界](trade-barrier.md) · [Lean 复核](../lean-audit.md)

在一张 256 顶点的图上，六边形换边把算出的秩从 114 降到了 0。证明可推广到树宽无界的一族图。另一族三正则图上，小于 $\sqrt n$ 量级的改动无法排除整批候选解。如果要用奇偶条件分组、逐组做线性符号校正，覆盖全部候选的分组数随独立小块数指数增长，指数底数恰为 $3/2$。只需保留一个解的算法仍可能绕开这条下界。

### 不限制例外边数量的精确匹配算法

[证明与局限](leading.md) · [求解器](leading.py) · [复现程序](test_leading.py) · [Lean 引理](../Leading.lean)

给定红边数后，只需校正代价最低的那一层匹配的符号。在一个 96 顶点的例子上，若不准用例外边，原方法要求秩至少为 32，新方法把秩降到了 0。程序找到了恰有 16 条和 24 条红边的匹配，也排除了 17 条。一般图上的秩仍可能增大，设上限的搜索可能返回 `unknown`。

### 可运行的另一种算法

[精确整数求解器](signed.py) · [符号公式与秩的限制](signed.md) · [运行示例和复核结果](runs.md)

程序用 Pfaffian 和外代数同时计算一批候选边的贡献。指数部分取决于实际选用的额外边数和目标层上的二元矩阵秩。找到解时默认返回原图的边编号，搜索不完整时明确返回未知。这套程序与下方的共同定价证明相互独立。

### 共同定价方法

**待独立复核的研究草稿。** 把图分成红蓝两色的底图和一批任意额外边。底图有给定的树分解，如果一份解至多使用 $k$ 条额外边，就可以尝试同时处理它们的选择，直接检验精确红边数。这里限制的是一份解用了多少条额外边，候选边本身可以很多。

方法沿用 [@syoummer 在 PR #2 中的分解和带符号筛法](https://github.com/fermionoid/deterministic-exact-matching/pull/2)，用共同价格压缩各区域可能的红边数。它也接续了 [@NickGuAI 研究的三种变化量问题](https://github.com/fermionoid/deterministic-exact-matching/pull/1)。对 $a,b,a+b$ 这三种变化量，在 $0<a<b$ 且 $b\ne2a$ 时，每个区域至多保留七个坐标选择。小规模测试只检查了定价、偏差和局部并列处理，没有验证完整算法。

仍需要给出合适的底图，并保证目标解只用少量额外边。只知道某份解中有少量边值得固定，还不足以推出这个条件。一般图上的原题仍未解决。
