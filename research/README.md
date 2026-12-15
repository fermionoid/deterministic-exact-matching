# Research notes and reproduction guide · 研究笔记与复现

[English](#english) · [中文](#中文) · [Problem / 原题](../README.md)

## English

> **Research drafts awaiting independent review**
>
> The question comes from [Open Problems, Problem 1 by Chao Xu (许超)](https://chaoxu.prof/pages/open-problems.html). These AI-assisted drafts have not been peer reviewed. We make no claim of priority. The general problem remains open.

[Problem and small-instance oracle](../README.md) · [Report a counterexample or a gap](https://github.com/fermionoid/deterministic-exact-matching/issues/new/choose)

### Reading guide

Most Markdown notes are in Chinese. English PDFs are linked where available.

| Notes | Claim and scope | How to check |
| --- | --- | --- |
| [Fixed finite abelian groups](fixed-group.md) · [English PDF](output/pdf/fixed-group.pdf) · [TeX](fixed-group.tex) | Proposed deterministic algorithm for all attainable sums and witnesses in bipartite graphs. The exponent can depend on the group. Check [terminals](../tasks/EM-09.md), [wall closure](../tasks/EM-10.md) or [adaptive search](../tasks/EM-11.md). | [Code](fixed_group.py) · [Tests](test_fixed_group.py) · [Matching](verify_groups.py) · [Minors](verify_transfer.py) · [Wall](verify_wall.py) |
| [Seven-row construction](affine-family.md) | For every order at least seven and every interior target, find a graph missed by the fixed test. | [Generator](affine_family.py) · [Interpolation](interpolate.py) · [Comparison](verify_interpolation.py) · [Tests](test_interpolate.py) |
| [Determinant weights](affine-slice.md) | A specific weighting cancels all 192 target matchings. The row order matters. | [Integer coefficient check](verify_affine.py) |
| [Bounded changes](bounded-change.md) | Two proofs using search near the extremes when every single alternating-cycle flip has bounded change. | [Code](cycle_step.py) · [Tests](test_cycle_step.py) |
| [Additive relations](additive-blocks.md) | In general graphs, the extreme matchings suffice if nonzero absolute changes obey no relation $a+b=c$. The set covering the changes is a promise. | [Code](cycle_step.py) |
| [Three gains](hexagon.md) | The coordinates fill an integer hexagon. A target needs at most two queries about the slanted sides. These queries may still be expensive. See [EM-04](../tasks/EM-04.md). | [Code](hexagon.py) · [Checks](verify_hexagon.py) · [Tests](test_hexagon.py) |
| [Vector interpolation](vector-projection.md) → [Finitely many changes](finite-types.md) | The vector method fixes the dimension and change bound. The first proof for a fixed number of changes treats bipartite graphs. | [Rank checks and a modified Petersen graph](verify_lift.py) |
| [Six vertices and matching modulo 3](bvn3.md) · [English PDF](output/pdf/bvn3.pdf) · [TeX](bvn3.tex) | A deletion bound, a deterministic algorithm on BvN graphs and an extension to avoiding two group elements. [EM-19](../tasks/EM-19.md) isolates a boundary case. | [Solver](bvn3.py) · [Local tables](verify_ports.py) · [Second implementation](audit_ports.py) · [Small graphs](verify_bvn3.py) · [Tests](test_bvn3.py) |
| [Birkhoff–von Neumann graphs](solid.md) · [English PDF](output/pdf/solid.pdf) · [TeX](solid.tex) | A proposed integral generation theorem and an extension to nonbipartite graphs with a fixed number of changes. [EM-18](../tasks/EM-18.md) asks about 24 permutations. | [Code](solid.py) · [Enumeration](verify_solid.py) · [Smith form](smith_solid.py) · [Tests](test_solid.py) |
| [Two matching decompositions](unbounded.md) · [English PDF](output/pdf/unbounded.pdf) | Edge-coloring reconfiguration and matching toric ideals. Section 4 explains the limitation on one encoding strategy. | [Checks](verify_toric.py) · [5-regular example](degree-five.csv) |
| [Modulo 3](mod3.md) · [English PDF](output/pdf/mod3.pdf) | Decision and construction in bipartite graphs, extended to avoiding two group elements. Exact equality is stronger than congruence. | [Code](mod3.py) · [Small graph check](verify_mod3.py) |
| [Modulo 4](mod4.md) · [English PDF](output/pdf/mod4.pdf) · [TeX](mod4.tex) | A proposed algorithm for bipartite graphs over the cyclic group of order four. The bound is theoretical. Check [selection](../tasks/EM-05.md) and [flow parity](../tasks/EM-06.md). | [Code](mod4.py) · [Finite checks](verify_four.py) |
| [Two parity constraints](klein.md) · [English PDF](output/pdf/klein.pdf) · [TeX](klein.tex) | A proposed algorithm for the Klein four-group. Together with the cyclic case it gives a route to strictly 4-modular feasibility. See [EM-07](../tasks/EM-07.md) and [EM-08](../tasks/EM-08.md). | [Code](klein.py) · [Checks](verify_klein.py) |
| [Two pins modulo 3](two-pins.md) | Try [EM-17](../tasks/EM-17.md) with two independent methods. See the note for the optional SAT run on twelve vertices. | [Five pairs](verify_pins.py) · [CNF](pins_cnf.py) · [Tests](test_pins.py) |
| [Vertex deletions](holes.md) · [English PDF](output/pdf/holes.pdf) · [TeX](holes.tex) | General graphs with a constant-weight remainder. The exponent depends on the deletion count. Check [weights and witnesses](../tasks/EM-15.md) or [the last entrance](../tasks/EM-16.md). | [Code](holes.py) · [Tests](test_holes.py) · [Checks](verify_holes.py) |
| [Birkhoff graph](birkhoff.md) · [English PDF](output/pdf/birkhoff.pdf) · [TeX](birkhoff.tex) | A proposed proof of the base-two conjecture, a [stronger estimate](birkhoff-quant.md) and a variant for additive labels. Try [six rows](../tasks/EM-24.md) or the [character test](../tasks/EM-25.md). | [Code](birkhoff.py) · [Ribbons](verify_birkhoff.py) · [Series](check_characters.py) · [Tests](test_birkhoff.py) · [Figures](draw_birkhoff.py) |
| [Hitting walks](walks.md) · [English PDF](output/pdf/walks.pdf) · [TeX](walks.tex) | A fifth-degree threshold, a common rank bound and a finite-group separator. See [EM-23](../tasks/EM-23.md). | [Base changes](ascent.py) · [Groups](group_walk.py) · [Tests](test_walks.py) · [Checks](verify_walks.py) |
| [Skew corners](skew.md) · [English PDF](output/pdf/skew.pdf) · [TeX](skew.tex) | A near-quadratic lower bound on negative instances, even for simple subcubic inputs. Check [four points](../tasks/EM-22.md). | [Construction](skew.py) · [Tests](test_skew.py) · [Counts and ranks](verify_skew.py) |
| [Matching extensions](layered.md) · [English PDF](output/pdf/layered.pdf) · [TeX](layered.tex) | A sufficient layer-flow test and a rank obstruction. Try the [odd ring](../tasks/EM-20.md) or [restore variables](../tasks/EM-21.md). | [Layers](layered.py) · [Ranks](transfer_cost.py) · [Tests](test_layered.py) · [Flow check](verify_layered.py) · [Coefficient check](verify_cost_rank.py) |
| [Small increments](spread.md) · [English PDF](output/pdf/spread.pdf) | Test [rerouting](../tasks/EM-13.md) or [the hitting set](../tasks/EM-14.md) for bipartite matchings. A nonempty hitting set leaves feasibility undecided. | [Code](spread.py) · [Deterministic selection](reroute.py) · [Tests](test_spread.py) · [Checks](verify_spread.py) |
| [Small sets of forbidden sums](small-support.md) | When the number of forbidden vectors is fixed, coordinates can be integers or residues with growing moduli. Check the [inverse implication](../tasks/EM-12.md). | [Code](small_support.py) · [Tests](test_small_support.py) · [Example](verify_support.py) |
| [Forbidden sets](forbidden.md) → [Sidon sets](sidon.md) | Special forbidden sets and reductions to small groups. The cyclic solver uses the fixed-group algorithm on reduced instances. Set `fallback=False` to inspect a residual case. | [Decision and construction](forbidden.py) · [Helpers](sidon.py) |
| [Thin edges](thin.md) → [Modulo 5](five.md) | Avoiding three specified values modulo 5. The classification proof uses a finite computation. | [Classification check](verify_five.py) · [Tests](test_five.py) |

### Run the tests

Start at the repository root with Python 3.10 or newer. The following commands use only the standard library. Keep Python assertions enabled.

```sh
python3 -m unittest -v test_oracle
cd research
python3 -m unittest -v test_mod3 test_mod4 test_klein test_forbidden test_sidon test_five test_fixed_group test_small_support
python3 verify_affine.py
python3 -m unittest -v test_interpolate
python3 verify_interpolation.py
python3 verify_toric.py
python3 verify_lift.py
python3 verify_five.py
python3 verify_mod3.py
python3 verify_four.py
python3 verify_klein.py
python3 verify_groups.py
python3 verify_transfer.py
python3 verify_wall.py
python3 verify_support.py
python3 -m unittest -v test_pins
python3 verify_pins.py
python3 -m unittest -v test_solid
python3 verify_solid.py
python3 -m unittest -v test_bvn3
python3 verify_ports.py
python3 audit_ports.py
python3 verify_bvn3.py
```

For a first run with several moduli, try the sample in [EM-11](../tasks/EM-11.md). The fixed-group solver enumerates group elements, so start with small orders.

Expected checks include the following.

- `verify_groups.py` compares 10,883 two-row inputs and 168 larger samples with enumeration. `verify_transfer.py` checks 83,340 determinant identities. `verify_wall.py` tests 510 boundary choices and 2,560 winding adjustments.

- `verify_support.py` compares 1,532 choices of blocked sets on two independent switches and illustrates why pair relations alone can fail.
- `verify_interpolation.py` compares every coefficient on seven, eight and eleven rows before and after a swap. Add `--grid` to test both families on 150 inputs.
- `verify_affine.py` finds 192 matchings, 96 of each sign. All 56 integer coefficients vanish.
- `verify_toric.py` checks constructions for $3\le d\le12$. The argument for arbitrary $d$ is in the note.
- `verify_ports.py` and `audit_ports.py` check the same five local claims with different enumerations. Both are internal. `verify_bvn3.py` checks relative weight vectors and larger signed examples.
- `verify_solid.py` checks 4,649 BvN graphs with perfect matchings on eight vertices. With SymPy installed, run `python3 smith_solid.py` for a second implementation on the same graph list.
- `verify_lift.py` covers 65,536 subgraphs of $K_{4,4}$ and 32,768 subgraphs of $K_6$, plus a 12-vertex counterexample.
- `verify_five.py` checks 50,847 candidate extensions. See the [classification table](five.md).
- `verify_mod3.py` reports one exception with three vertices per side and none with four or five, using symmetry to group equivalent cases.
- `verify_four.py` checks 15,625 three-row inputs with a fixed zero diagonal, 36 orders of first and last contacts, and six separator patterns. It cannot test the large-instance cutoff.
- `verify_klein.py` checks 729 link sets, 256 offset choices, 15,625 three-row inputs and 195,632 valid deletion boundaries.

The general graph tests and the small-increment tests also use NetworkX. Run these commands from `research/`, preferably in a virtual environment.

```sh
python3 -m pip install 'networkx>=3,<4'
python3 -m unittest -v test_cycle_step test_hexagon test_spread test_holes test_layered test_skew test_walks test_birkhoff
python3 verify_hexagon.py
python3 verify_spread.py
python3 verify_layered.py
python3 verify_cost_rank.py
python3 verify_skew.py
python3 verify_walks.py
python3 verify_birkhoff.py
python3 check_characters.py
python3 verify_holes.py
```

The fallback algorithms can be exponential. In particular, `cycle_step.exact` may use exponential search without the promise on changes, and `fallback=True` permits exponential search in the forbidden-set solver. Small-instance checks alone cannot prove general claims.

### Check the finite certificate in Lean

[Scope and proof](even-cycle.md) · [Source](EvenCycle.lean) · [Runner](verify_lean.py) · [Audit it on paper](../tasks/EM-26.md)

The optional Lean 4.37.0 check covers the even weighted sum in the Birkhoff graph draft. The graph and character arguments still need review. The full replay requires the checker binaries listed in the guide.

```sh
python3 -B verify_lean.py
python3 -B verify_lean.py --full
```

### Rebuild the English PDFs

The compiled drafts are [bvn3.pdf](output/pdf/bvn3.pdf), [solid.pdf](output/pdf/solid.pdf), [holes.pdf](output/pdf/holes.pdf), [spread.pdf](output/pdf/spread.pdf), [layered.pdf](output/pdf/layered.pdf), [skew.pdf](output/pdf/skew.pdf), [walks.pdf](output/pdf/walks.pdf), [birkhoff.pdf](output/pdf/birkhoff.pdf), [fixed-group.pdf](output/pdf/fixed-group.pdf), [mod3.pdf](output/pdf/mod3.pdf), [mod4.pdf](output/pdf/mod4.pdf), [klein.pdf](output/pdf/klein.pdf) and [unbounded.pdf](output/pdf/unbounded.pdf). To rebuild them with ReportLab and Tectonic, generate the vector illustrations before compiling the TeX files. Run these commands in `research/`.

```sh
python3 -m pip install reportlab
python3 draw_figures.py
python3 draw_detour.py
python3 draw_four.py
python3 draw_klein.py
python3 draw_group.py
python3 draw_spread.py
python3 draw_layered.py
python3 draw_skew.py
python3 draw_birkhoff.py
python3 draw_holes.py
python3 draw_bvn3.py
tectonic --outdir output/pdf bvn3.tex
python3 draw_solid.py
tectonic --outdir output/pdf solid.tex
tectonic --outdir output/pdf holes.tex
tectonic --outdir output/pdf spread.tex
tectonic --outdir output/pdf layered.tex
tectonic --outdir output/pdf skew.tex
tectonic --outdir output/pdf walks.tex
tectonic --outdir output/pdf birkhoff.tex
tectonic --outdir output/pdf fixed-group.tex
tectonic --outdir output/pdf mod3.tex
tectonic --outdir output/pdf mod4.tex
tectonic --outdir output/pdf klein.tex
tectonic --outdir output/pdf unbounded.tex
```

---

## 中文

> **研究草稿 · 待独立复核**
>
> 选题来自[许超（Chao Xu）的 Open Problems 第 1 题](https://chaoxu.prof/pages/open-problems.html)。这些材料由 AI 辅助整理，未经过同行评审，也未完成优先权核查。一般图上的原问题仍然开放。

[回到题目与小图验证器](../README.md#中文) · [提交反例或指出证明缺口](https://github.com/fermionoid/deterministic-exact-matching/issues/new/choose)

### 读哪一篇

| 材料 | 草稿中的结论及限制 | 复核入口 |
| --- | --- | --- |
| [固定有限阿贝尔群](fixed-group.md) · [English PDF](output/pdf/fixed-group.pdf) · [TeX](fixed-group.tex) | 在二分图上确定性地构造每个可达和的匹配。多项式次数可以依赖群。复核[端点引理](../tasks/EM-09.md#中文)、[墙内接路](../tasks/EM-10.md#中文)或[自适应搜索](../tasks/EM-11.md#中文)。 | [程序](fixed_group.py) · [测试](test_fixed_group.py) · [匹配](verify_groups.py) · [子式](verify_transfer.py) · [墙](verify_wall.py) |
| [七行构造](affine-family.md#中文) | 对任意至少七阶的规模和任意内部目标，都有一张图会被该固定判据漏掉。 | [生成器](affine_family.py) · [插值](interpolate.py) · [对照](verify_interpolation.py) · [测试](test_interpolate.py) |
| [行列式赋权](affine-slice.md) | 一个具体的赋权判据会把 192 个解全部消掉。行编号影响结果。 | [整数系数核验](verify_affine.py) |
| [有界改变量](bounded-change.md) | 限制每个可翻转交替环的改变量，两种近端搜索证明。 | [实现](cycle_step.py) · [测试](test_cycle_step.py) |
| [加法关系分块](additive-blocks.md) | 一般图中若所有非零绝对改变量间均无 $a+b=c$，可由极值匹配插值。上界集合是输入承诺。 | [实现](cycle_step.py) |
| [三种改变量](hexagon.md) | 匹配坐标恰好填满整数六边形。一个目标最多需要两次斜边查询。查询本身仍可能很慢。见 [EM-04](../tasks/EM-04.md#中文)。 | [代码](hexagon.py) · [核验](verify_hexagon.py) · [测试](test_hexagon.py) |
| [向量插值](vector-projection.md) → [有限种改变量](finite-types.md) | 固定向量维数和变化界时的一般图方法。限制种数的第一版证明针对二分图。 | [秩检验与 Petersen 变体](verify_lift.py) |
| [两种匹配分解](unbounded.md) · [English PDF](output/pdf/unbounded.pdf) | 边染色重构和 toric ideal 的旁支结果，第 4 节讨论一种编码方案的局限。 | [程序](verify_toric.py) · [五正则样例](degree-five.csv) |
| [模 3](mod3.md) · [English PDF](output/pdf/mod3.pdf) | 二分图的模 3 判定与构造，推广至避开两个群元素。精确等式比同余要求更强。 | [算法](mod3.py) · [小图分类](verify_mod3.py) |
| [模 4](mod4.md) · [English PDF](output/pdf/mod4.pdf) · [TeX](mod4.tex) | 二分图上的四阶循环群算法草稿。复杂度界仅有理论意义。可复核[子族抽取](../tasks/EM-05.md#中文)和[流的奇偶性](../tasks/EM-06.md#中文)。 | [实现](mod4.py) · [有限复核](verify_four.py) |
| [两条奇偶约束](klein.md) · [English PDF](output/pdf/klein.pdf) · [TeX](klein.tex) | Klein 四元群算法草稿。结合循环群情形可研究严格 4 模整数可行性。参见 [EM-07](../tasks/EM-07.md#中文) 和 [EM-08](../tasks/EM-08.md#中文)。 | [程序](klein.py) · [核验](verify_klein.py) |
| [删六个点与模 3 匹配](bvn3.md) · [English PDF](output/pdf/bvn3.pdf) · [TeX](bvn3.tex) | BvN 图上的删点界、确定性算法和避开两个群元素的推广。[EM-19](../tasks/EM-19.md#中文) 单独核对一个临界例子。 | [算法](bvn3.py) · [局部表](verify_ports.py) · [另一实现](audit_ports.py) · [小图](verify_bvn3.py) · [测试](test_bvn3.py) |
| [Birkhoff–von Neumann 图](solid.md) · [English PDF](output/pdf/solid.pdf) · [TeX](solid.tex) | 整数关系的生成定理草稿，以及固定改变量种数时对一类非二分图的推广。可以[从 24 个排列开始](../tasks/EM-18.md#中文)。 | [代码](solid.py) · [枚举](verify_solid.py) · [Smith 标准形](smith_solid.py) · [测试](test_solid.py) |
| [固定两条边的模 3 猜想](two-pins.md) | [EM-17](../tasks/EM-17.md#中文) 可以分两路独立复核。十二点的可选 SAT 检查见笔记。 | [五对边](verify_pins.py) · [公式](pins_cnf.py) · [测试](test_pins.py) |
| [删点后的完美匹配](holes.md) · [English PDF](output/pdf/holes.pdf) · [TeX](holes.tex) | 一般图删点后余图等权，多项式次数依赖删点数。复核[权值与见证](../tasks/EM-15.md#中文)或[放开入口的证明](../tasks/EM-16.md#中文)。 | [程序](holes.py) · [测试](test_holes.py) · [核验](verify_holes.py) |
| [Birkhoff 图](birkhoff.md) · [English PDF](output/pdf/birkhoff.pdf) · [TeX](birkhoff.tex) | 指数底数为二的猜想的候选证明、[定量加强](birkhoff-quant.md)与加法标号变体。可以先做[六行小题](../tasks/EM-24.md#中文)，或[复核特征标](../tasks/EM-25.md#中文)。 | [代码](birkhoff.py) · [边条](verify_birkhoff.py) · [级数](check_characters.py) · [测试](test_birkhoff.py) · [插图](draw_birkhoff.py) |
| [截住游走](walks.md) · [English PDF](output/pdf/walks.pdf) · [TeX](walks.tex) | 五次流量界、公共秩界和有限群分隔集，见 [EM-23](../tasks/EM-23.md#中文)。 | [换基](ascent.py) · [有限群](group_walk.py) · [测试](test_walks.py) · [核验](verify_walks.py) |
| [斜角](skew.md) · [English PDF](output/pdf/skew.pdf) · [TeX](skew.tex) | 无解实例的近二次下界，适用于最大度为 3 的简单图。从[四点小题](../tasks/EM-22.md#中文)开始复核。 | [构图](skew.py) · [测试](test_skew.py) · [计数与秩](verify_skew.py) |
| [匹配扩展](layered.md) · [English PDF](output/pdf/layered.pdf) · [TeX](layered.tex) | 分层流量的充分条件与秩上界。可以从[奇数环](../tasks/EM-20.md#中文)或[恢复变量](../tasks/EM-21.md#中文)开始。 | [分层](layered.py) · [秩](transfer_cost.py) · [测试](test_layered.py) · [流量复查](verify_layered.py) · [系数复查](verify_cost_rank.py) |
| [小增量的二分图匹配](spread.md) · [English PDF](output/pdf/spread.pdf) | 复核[路径重接](../tasks/EM-13.md#中文)或[必须改动的边](../tasks/EM-14.md#中文)。返回非空截集时，仍需继续判定。 | [程序](spread.py) · [确定性选样本](reroute.py) · [测试](test_spread.py) · [核验](verify_spread.py) |
| [固定个数的禁值](small-support.md) | 禁止的向量个数固定时，坐标可以是整数，也可以是模数随输入增长的余数。检查[反向推导](../tasks/EM-12.md#中文)。 | [程序](small_support.py) · [测试](test_small_support.py) · [例子](verify_support.py) |
| [禁集](forbidden.md) → [Sidon 集](sidon.md) | 特殊禁集和小群归约。程序处理循环群。降阶后的实例由固定群算法接手。可显式设置 `fallback=False` 检查剩余实例。 | [判定与构造](forbidden.py) · [辅助算法](sidon.py) |
| [thin edge 引理](thin.md) → [模 5 分类](five.md) | 模 5 下避免三个指定值。证明用到固定规模的有限枚举。 | [分类复核](verify_five.py) · [测试](test_five.py) |

### 跑测试

在仓库根目录执行以下命令。建议使用 Python 3.10+。第一组只用标准库。验证脚本使用 `assert`，请保留 Python 的断言。

```sh
python3 -m unittest -v test_oracle
cd research
python3 -m unittest -v test_mod3 test_mod4 test_klein test_forbidden test_sidon test_five test_fixed_group test_small_support
python3 verify_affine.py
python3 -m unittest -v test_interpolate
python3 verify_interpolation.py
python3 verify_toric.py
python3 verify_lift.py
python3 verify_five.py
python3 verify_mod3.py
python3 verify_four.py
python3 verify_klein.py
python3 verify_groups.py
python3 verify_transfer.py
python3 verify_wall.py
python3 verify_support.py
python3 -m unittest -v test_pins
python3 verify_pins.py
python3 -m unittest -v test_solid
python3 verify_solid.py
python3 -m unittest -v test_bvn3
python3 verify_ports.py
python3 audit_ports.py
python3 verify_bvn3.py
```

第一次尝试多个模数时可用 [EM-11](../tasks/EM-11.md#中文) 中的样例。固定群程序会枚举群元素，建议从小群开始。

预期核对点如下。

- `verify_groups.py` 对照 10,883 个两行输入和 168 个较大样本。`verify_transfer.py` 核验 83,340 次行列式恒等式。`verify_wall.py` 检查 510 种边界和 2,560 种回绕调整。

- `verify_support.py` 对照两个独立选择上的 1,532 种禁集情形，并给出只保留两项关系会失败的实例。
- `verify_interpolation.py` 对照七行、八行、十一行输入及交换前两行后的每个系数。加 `--grid` 可检查两组构造共 150 个输入。
- `verify_affine.py` 找到 192 个解，正负号各 96 个。整数多项式的 56 个系数全部为零。
- `verify_toric.py` 检查 $3\le d\le12$ 的多组构造。一般的 $d$ 依赖笔记中的证明。
- `verify_ports.py` 与 `audit_ports.py` 用不同枚举方法核对同五个局部命题，均为内部复算。`verify_bvn3.py` 检查相对权值向量及更大的带符号例子。
- `verify_solid.py` 核对八点上有完美匹配的 4,649 张 BvN 图。装有 SymPy 时可运行 `python3 smith_solid.py`，在同一份图列表上用第二种方法复算。
- `verify_lift.py` 覆盖 $K_{4,4}$ 的 65,536 个子图和 $K_6$ 的 32,768 个子图，另有一个 12 点反例。
- `verify_five.py` 共检查 50,847 个扩张候选。分项结果见[分类表](five.md)。
- `verify_mod3.py` 中每侧 3 点时有一个例外。每侧 4、5 点时，程序按对称性归类检查，没有例外。
- `verify_four.py` 检查 15,625 个对角线标号固定为零的三行实例、36 种首末相遇顺序和 6 种分隔情形。实验覆盖不到理论上的大规模阈值。
- `verify_klein.py` 检查 729 组连接段集合、256 组支路偏移量、15,625 个三行输入和 195,632 种有效删点边界。

仍在 `research/` 目录时，一般图和小增量算法的测试额外需要 NetworkX。建议在虚拟环境内安装。

```sh
python3 -m pip install 'networkx>=3,<4'
python3 -m unittest -v test_cycle_step test_hexagon test_spread test_holes test_layered test_skew test_walks test_birkhoff
python3 verify_hexagon.py
python3 verify_spread.py
python3 verify_layered.py
python3 verify_cost_rank.py
python3 verify_skew.py
python3 verify_walks.py
python3 verify_birkhoff.py
python3 check_characters.py
python3 verify_holes.py
```

复现时请区分代码中的回退搜索和定理给出的复杂度。`cycle_step.exact` 在没有提供改变量承诺时允许指数级搜索。`forbidden` 中显式使用 `fallback=True` 也可能调用指数级算法。小图对照不能代替证明。

### 用 Lean 检查有限判据

[范围与证明](even-cycle.md#中文) · [源文件](EvenCycle.lean) · [脚本](verify_lean.py) · [纸笔复核](../tasks/EM-26.md#中文)

可用 Lean 4.37.0 检查 Birkhoff 图草稿中的偶数加权和。图论和特征标推导仍需审查。完整重放需要说明里列出的检查器。

```sh
python3 -B verify_lean.py
python3 -B verify_lean.py --full
```

### 重建英文 PDF

已生成的稿件见 [bvn3.pdf](output/pdf/bvn3.pdf)、[solid.pdf](output/pdf/solid.pdf)、[holes.pdf](output/pdf/holes.pdf)、[spread.pdf](output/pdf/spread.pdf)、[layered.pdf](output/pdf/layered.pdf)、[skew.pdf](output/pdf/skew.pdf)、[walks.pdf](output/pdf/walks.pdf)、[birkhoff.pdf](output/pdf/birkhoff.pdf)、[fixed-group.pdf](output/pdf/fixed-group.pdf)、[mod3.pdf](output/pdf/mod3.pdf)、[mod4.pdf](output/pdf/mod4.pdf)、[klein.pdf](output/pdf/klein.pdf) 和 [unbounded.pdf](output/pdf/unbounded.pdf)。如要重建，需安装 ReportLab 和 Tectonic，在 `research/` 内先生成矢量图，再编译 TeX。

```sh
python3 -m pip install reportlab
python3 draw_figures.py
python3 draw_detour.py
python3 draw_four.py
python3 draw_klein.py
python3 draw_group.py
python3 draw_spread.py
python3 draw_layered.py
python3 draw_skew.py
python3 draw_birkhoff.py
python3 draw_holes.py
python3 draw_bvn3.py
tectonic --outdir output/pdf bvn3.tex
python3 draw_solid.py
tectonic --outdir output/pdf solid.tex
tectonic --outdir output/pdf holes.tex
tectonic --outdir output/pdf spread.tex
tectonic --outdir output/pdf layered.tex
tectonic --outdir output/pdf skew.tex
tectonic --outdir output/pdf walks.tex
tectonic --outdir output/pdf birkhoff.tex
tectonic --outdir output/pdf fixed-group.tex
tectonic --outdir output/pdf mod3.tex
tectonic --outdir output/pdf mod4.tex
tectonic --outdir output/pdf klein.tex
tectonic --outdir output/pdf unbounded.tex
```

[Back to English](#english)
