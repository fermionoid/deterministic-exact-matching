# Deleting competing edges to keep a given matching optimal

**Research draft for independent review, 17 December 2026.** Developed with Codex for @fermionoid in work on [Chao Xu's Exact Matching question](https://chaoxu.prof/pages/open-problems.html). We make no priority claim. The [literature comparison](cycle-prior-art.md) distinguishes the results below from the classical length-bounded cut bounds.

[Joint paper](output/pdf/negative-cycles.pdf) · [Lean proof scope](arc-formal.md) · [Source](negative-cycles.tex) · [Algorithm](arc_cover.py) · [Independent checks](verify_arc_cover.py) · [Recorded results](arc-cover-checks.json) · [Forcing reference edges](negative-cover.md)

## 1. Two different ways to preserve an assignment

Suppose a bipartite graph has a given perfect matching $M$. Index its rows and columns so the matched positions are diagonal. Replace every alternative $ij$ by a directed arc with cost equal to the red bit of $ij$ minus the bit of the diagonal in row $i$. Forbidding an alternative deletes an **arc**. Forcing a reference edge instead deletes a **vertex**. A matching is cheapest among the surviving choices precisely when no negative directed cycle survives. This follows by decomposing the difference into permutation cycles. Neither operation constructs a reference matching of a prescribed cost.

For $n$ vertices and $m$ indexed arcs, put a variable $x_e\ge0$ on each arc. Require $x(C)\ge1$ on every negative directed cycle, where negative means strictly negative **total cost**. Write $\kappa$ for the minimum sum of the variables and $\tau$ for the minimum number of arcs meeting every such cycle. A cycle is simple unless stated otherwise. Weights are integers bounded **above** by one. The unit red-blue setting is a special case. A cover has unit deletion costs.

**Theorem.** Let $\mu$ be the maximum number of arcs with any given ordered endpoint pair, or one if there are no arcs. For any feasible cover of mass $X$ and positive integer $r$, one can deterministically delete at most

$$
(4r+1)X+\frac{2\mu n^2}{r^2}
$$

arcs in polynomial time and destroy all negative cycles. Consequently

$$
\tau=O\big(\mu^{1/3}(n\kappa)^{2/3}\big).
$$

The second bound is constructive and both exponents on $n$ and $\kappa$ are attained jointly in simple digraphs. In particular the worst ratio $\tau/\kappa$ for simple graphs on at most $n$ vertices with $\kappa>0$ is $\Theta(n^{2/3})$. In terms of the number of arcs the worst ratio is $\Theta(\sqrt m)$, even allowing parallel arcs in the upper bound. Both lower bounds hold on strongly connected regular digraphs arising from simple red-blue boards. The analogous [vertex deletion ratio](negative-cover.md) is $\Theta(\sqrt n)$.

## 2. Cutting long distances

**Lemma.** Given a digraph of multiplicity at most $\mu$, at most $2\mu n^2/r^2$ arc deletions suffice to leave every strongly connected component of directed hop diameter at most $2r$.

Work inside one such component of size $p$. If some vertex is more than $2r$ hops from another, the radius-$r$ forward ball from the former and backward ball from the latter are disjoint. Take the smaller, with layers of sizes $a_0,\ldots,a_r$ and cumulative sizes $s_i=\sum_{j=0}^i a_j$, $s_{-1}=0$. For $0\le i < r$,

$$
\sqrt{\frac{a_i a_{i+1}}{s_i}}\le\sqrt{s_{i+1}}-\sqrt{s_{i-1}} .
$$

The square of the right side minus the square of the left is $(\sqrt{s_{i-1}s_{i+1}}-s_i)^2/s_i$. Summing telescopes to at most $2\sqrt{s_r}\le\sqrt{2p}$. Thus $a_i a_{i+1}\le2ps_i/r^2$ for some $i$.

In a forward search delete the outgoing boundary of the first $i+1$ layers. In a backward search delete the incoming boundary. Only consecutive layers can be joined in this direction. At most $2\mu p s_i/r^2$ arcs are deleted. The two sides are separated for strong connectivity. The sum of squares of component orders decreases by at least $2s_i(p-s_i)\ge p s_i$. Recurse. The sum of charges proves the lemma and graph searches implement each step. This is a recursive version of a distance-versus-cut calculation. All distances here ignore the signed costs.

## 3. Why every residual cycle is affordable

Delete arcs with $x_e>1/(4r+1)$ and perform the distance cuts of §2. Put $D=2r$ and $y_e=(2D+1)x_e$. A remaining arc has penalty at most one. Any negative closed walk pays at least $2D+1$, because it contains a negative simple cycle and all penalties are nonnegative.

Suppose the adjusted weights $w_e+y_e$ have a negative cycle. Its original weight is negative too. Rotate the arc list to begin just after the last maximum of cumulative adjusted costs, counting the empty prefix. Before the wrap every nonempty prefix has negative adjusted cost by the last maximum rule. After wrapping this still holds because we add the negative total of one lap.

Choose the first prefix $P$ with $y(P)\ge D$. It exists by the coverage inequality. Its last step adds at most one and the preceding sum is strictly below $D$, so

$$
D\le y(P) < D+1,\qquad w(P)<-y(P)\le-D.
$$

Close it by a path of at most $D$ hops inside its strong component. The return has cost at most $D$ and penalty at most $D$. This gives a negative closed walk of penalty strictly below $2D+1$, a contradiction. One adjusted system therefore works simultaneously on all remaining cycles.

[The previous version](https://github.com/fermionoid/deterministic-exact-matching/blob/ea0272764a3c1b64b8418df0372b3b4593e12e1d/research/arc-cover.md#3-why-every-residual-cycle-is-affordable) used a moving half-unit interval and coefficient $4r+2$. The rotation argument improves the coefficient to $4r+1$ and has an [integer formalization](CycleCore.lean).

## 4. Paying for the remaining violations

Take shortest-path potentials $p$ for the adjusted costs by adjoining a zero-cost source. Then $p_v-p_u\le w_e+(4r+1)x_e$ on every remaining arc $e=uv$. Take one common offset $h$ in $[0,1)$ and assign $\ell_v=\lfloor p_v+h\rfloor$. Delete internal arcs with $\ell_v-\ell_u>w_e$.

Under uniform $h$, the rounded difference is one of the two nearest integers bracketing $p_v-p_u$ and has that difference as expectation. Since $w_e$ is an integer, the violation probability is at most $(4r+1)x_e$. The same offset works for the sum by averaging. Try all breakpoints $(-p_v)\bmod 1$ and zero. Components already separated have no cycles between them. The code restores all intercomponent inequalities by computing one final potential on the surviving graph. An integer potential satisfying the original inequalities on the retained arcs is a directly checkable certificate.

Each heavy arc costs at most $(4r+1)x_e$. Rounding uses only the remaining mass, at most $4r+1$ times that mass. Adding the layer cost proves the first bound. The [Lean proof](CycleArc.lean) checks the fixed-radius bound up to this point for integer numerators. Truncate any fractional coordinates above one. For $X>0$ put $r=\lceil(\mu n^2/X)^{1/3}\rceil$ to obtain the second bound. The code minimizes the integer bound over $1\le r\le n$ for simple graphs. For high multiplicity one may cap the search at $n$ as well, since the graph already has diameter below $2n$ and no layer cuts are then necessary.

**Producing a fractional cover.** Use the [doubling argument](negative-cover.md#5-getting-the-cover-without-an-lp-solver) on the $m$ arcs. Nonnegative masses are charged on traversing arcs. Find a negative closed walk with minimum mass in at most $n$ steps, breaking ties by length. It must be simple. Very negative costs can be capped at $-n$ for this computation, since a simple cycle with such an arc remains negative. The dynamic program has polynomially many states even with binary-encoded negative costs. The routine returns $X\le(2/\ln2)\kappa$. This gives a constructive bound. If there is no negative cycle, return the empty set.

**Bound in terms of arcs.** In the directed line graph give each transition the cost of its tail arc. A negative simple cycle in the line graph projects to a negative closed walk containing a negative simple cycle in the original. Conversely every original negative cycle lifts. Fractional and integral arc covers therefore become vertex covers of precisely the same optima. The [vertex theorem](negative-cover.md) applies with order $m$. Capping at $-m$ if needed preserves the negative cycles of the line graph. The median proof and the integral assignment dual there use only the upper cost bound one. The dynamic program needs the corresponding enlarged range of signed sums.

## 5. A family with exact optima

Choose integers $s\ge2,t\ge1,b^2\ge st$ with $b\ge1$. Use $2s$ stages of three layers each, denoted $A_i,B_i,C_i$ in cyclic order. Every layer has $b$ vertices. Between consecutive layers put every forward arc, including the last-to-first transition. Mark **any** $t$ of the $b^2$ arcs from $A_i$ to $B_i$ in each stage. Marked arcs cost $-1$, the arcs from $B_i$ to $C_i$ in every other stage cost $+1$, and all others cost zero.

The graph has $n=6sb$ vertices and $m=6sb^2$ arcs, all indegrees and outdegrees equal to $b$. Each vertex with a negative outgoing arc has only zero or negative outgoing costs. Give exactly these vertices a red diagonal. On every alternative take its tail diagonal bit plus its arc cost. This gives a simple red-blue board realizing all arc costs.

A lap is negative exactly when it uses more than $s$ marked arcs. Every negative cycle of several laps also has more than $s$ marked arcs in total. We claim

$$
\boxed{\displaystyle \tau=st,\qquad \kappa=\frac{2st}{s+1}.}
$$

**Integral optimum.** Delete all marked arcs in $s$ stages for the upper bound. For the reverse inequality fix any $f < st$ deletions. Choose one vertex of each buffer $C_i$ uniformly and independently. A pair $(a,b')\in A_i\times B_i$ is blocked if the three-arc path from the preceding chosen buffer through that pair to the following chosen buffer is damaged. Each deleted middle arc blocks one pair. A deleted connector is used with probability $1/b$ by its buffer endpoint and then blocks at most $b$ pairs. The expected number of blocked pairs over all stages is at most $f$. Some buffer choices therefore leave fewer than $st$ blocked pairs. Every stage has a surviving pair because $b^2\ge st$. Fewer than $s$ stages can have all their $t$ marked pairs blocked. Choose a surviving marked pair whenever possible. The resulting one-lap cycle is negative.

**Fractional optimum.** Assign mass $1/(s+1)$ to every marked arc. For the reverse inequality choose $s+1$ stages uniformly. At each chosen stage take a uniform marked pair, at the others a uniform unmarked pair. Choose the buffers independently and uniformly. Each sample is a negative lap. Each marked arc has probability $p=(s+1)/(2st)$ of use. Each unmarked middle arc has probability $(s-1)/(2s(b^2-t))\le p$. Any connector has probability at most $p$ by averaging over the uniform buffer. Taking expectations of any feasible fractional cover gives the claimed lower bound. This dual certificate works for arbitrary locations of the marks.

With $b=\lceil\sqrt{st}\rceil$, the integral optimum is of order $(n\kappa)^{2/3}$ and also of order $\sqrt{m\kappa}$. Fixing $t=1$ gives the sharp worst-case exponents. Allowing $t$ to grow tests the dependence on $\kappa$ itself. At $t=1$ all negative cycles are one-lap cycles and any two share a marked arc. The idea of using dense transitions and rare shortcuts is close to [Baier et al., Theorem 3.1](https://page.math.tu-berlin.de/~skutella/TALG2010-final.pdf#page=7). The buffered cyclic form gives the exact two-parameter values above.

The [Lean lower families](arc-formal.md#lower-bound-families) cover one mark per stage with two choices of width. They use a deterministic family of disjoint laps and do not need the full fractional formula.

## 6. Internal checks

[All commands and outputs](arc-cover-checks.json) use CPython 3.13.17. Run the drivers from the research directory with assertions enabled.

~~~sh
python3 -B verify_arc_cover.py tiny 0 1024
python3 -B verify_arc_cover.py random 650372 695
python3 -B verify_arc_cover.py example 2 2 2
python3 -B verify_arc_cover.py example 3 1 2
python3 -B verify_arc_cover.py cut 1024 3
python3 -B verify_arc_cover.py rotate 731 12001
python3 -B verify_arc_cover.py sweep 2813 6500
~~~

Across all 4,096 simple loopless three-vertex digraphs with arcs absent or of cost $-1,0,1$ and 1,500 further seeded inputs, every returned set met every negative cycle. The additional inputs include loops, parallel arcs and costs as low as $-10^{25}$. The raw set was optimal in 3,679 cases. After optional redundancy removal it was optimal in 5,595 of 5,596. These counts do not imply an exact algorithm. The pruning order can affect the result.

The integral comparison for the layered examples enumerated covers of the one-lap family. This suffices for a lower bound, since the explicit upper bound holds for every lap count. The dual comparison enumerated the corresponding probability space. The three $(s,t,b)$ triples $(2,1,2),(2,2,2),(3,1,2)$ gave integral optima $2,4,3$ and fractional optima $4/3,8/3,3/2$. The new first-crossing check tested 8,944 eligible rotated words, including 312 crossing the original seam. The earlier sweep tests checked 985,537 discrete intervals on 9,801 eligible inputs, including 195,193 intervals spanning the wrap. An early implementation unnecessarily removed edges between components after the distance cuts. The final version omits those charges. A 1,024-vertex directed cycle then required one deletion.
