# Exact cover sizes for arbitrary stage patterns

**Internal research draft.** The proof appears in Sections 6–8 of the [joint paper](output/pdf/negative-cycles.pdf). This page gives the formulas and the checks in a form suitable for reproduction. The two operations are different. Forcing a matched pair removes one vertex of a directed graph, whereas banning a competing position removes one arc.

[Code](stage_covers.py) · [Test driver](verify_stage_covers.py) · [Record](stage-cover-checks.json) · [Prior work](cycle-prior-art.md)

## Input

Use $k$ stages, each with three ordered layers $A_i,B_i,C_i$ of the same width $b$. Put all forward arcs between consecutive layers, including the last-to-first transition. At stage $i$ an arbitrary set of positions in $A_i\times B_i$ is marked. These arcs have cost $-1$. All arcs in the transition $B_i$ to $C_i$ cost $+1$ in $d$ stages of our choice, where $0\le d < k$. All other arcs cost zero. The code charges the first $d$ stages.

A complete lap is negative when it uses more than $d$ marked arcs. A simple cycle can take several laps. In a negative cycle at least one lap must use marks in $d+1$ or more stages, even if that lap starts and ends at different vertices of the same layer.

## Optima

Use the following inputs to a single calculation, separately for each operation.

| Operation | Capacity $c$ | Local cost $h_i$ |
| --- | ---: | --- |
| Remove vertices | $b$ | Maximum cardinality of a matching of marked positions in stage $i$ |
| Remove arcs | $b^2$ | Number of marked positions in stage $i$ |

Write $H_j$ for the sum of the $j$ smallest local costs for the specified operation and $p=k-d$. The minimum integral cover and the minimum fractional mass are

$$
\tau=\min(c,H_p),\qquad
\kappa=\min\left(c,\min_{p\le j\le k}\frac{H_j}{j-p+1}\right).
$$

The integral arc lower bound uses a common set of randomly chosen buffer vertices. Each deleted connector then blocks at most one middle pair in expectation. The fractional lower bound uses a distribution on one-lap negative cycles, choosing $d+1$ designated marked stages with suitable marginals. These are proof devices. Computing the four values simply requires matching, sorting and prefix sums.

For example, give each of four stages two marks sharing a row, take width two and charge two tolls. Both operations see the same graph. The vertex optima are $2,4/3$ and the arc optima are $4,8/3$.

~~~sh
printf '%s\n' '{"width":2,"toll":2,"boards":[[[0,0],[0,1]],[[0,0],[0,1]],[[0,0],[0,1]],[[0,0],[0,1]]]}' | python3 -B stage_covers.py
~~~

## Reproduction

The implementation has no third-party dependencies. To replay the optional LP checks, use Python 3.13.17 and HiGHS 1.12.0 through its Python package highspy. Commands are run with assertions enabled in the research directory.

~~~sh
python3 -B verify_stage_covers.py boards 9407 75
python3 -B verify_stage_covers.py focus 19351 10
python3 -B verify_stage_covers.py join 3
python3 -B verify_stage_covers.py adaptive 1536 1
python3 -B verify_stage_covers.py compare 764590 550
python3 -B verify_stage_covers.py failure 12387 805
~~~

All arguments and results are in the [record](stage-cover-checks.json). Repeat the board and focus calls with the next three consecutive seeds for their complete batches.

* The checks covered 300 seeded patterns and 40 additional patterns selected for nontrivial gaps, giving 680 vertex or arc comparisons. The lower-bound programs included 179,092 one-lap negative cycles across inputs. HiGHS proposed dual packings for all 576 positive optima. Each was converted to rational numbers and checked for nonnegativity, every capacity inequality and the predicted total. For 16 cases the rounded-up LP bound did not certify the integer answer. Subset enumeration supplied those bounds. Overall 75 comparisons had a strict gap.
* The upper checks used the whole graph. They verified the proposed deletions by a potential and checked fractional feasibility by dynamic programming on charged positions. The one-lap restriction was used only on the lower side.
* The joined construction at parameters two and three has respectively 764 and 8,739 vertices in the directed representation. The candidate covers of sizes 8 and 24 in the first graph and 27 and 108 in the second passed the potential check. The lower bounds on those instances are analytical.
* Two long directed cycles with one or two vertices per layer exercised the adaptive radius of [the median algorithm](median_cover.py). Another 550 small inputs included very negative costs. Both vertex implementations were compared to 847 enumerated negative cycles. The final command also reproduces the six-vertex example where pruning the arc cover returns four positions and the minimum is three.

The examples verify claims about negative cycles relative to a given matching. The general Exact Matching decision problem is outside these formulas.
