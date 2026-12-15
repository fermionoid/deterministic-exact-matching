# Decomposing Exact Matching by additive relations among cycle gains

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

## A criterion using two extremal matchings

Let $A,B$ be any perfect matchings with the fewest and the most red edges, respectively. Write $w(M)$ for the red count. Suppose a given set $S$ of positive integers contains every nonzero absolute gain from flipping one alternating cycle. If **there is no relation $a+b=c$ in $S$, even allowing $a=b$**, then

$$\{w(M):M\text{ is a perfect matching}\}
=w(A)+\left\{\sum_{i\in J}d_i:J\subseteq\{1,\ldots,t\}\right\},$$

where $d_1,\ldots,d_t$ are precisely the nonzero gains of the cycles in $A\triangle B$, directed from $A$ to $B$.

Two matching optimizations and ordinary subset-sum dynamic programming therefore suffice, including witness recovery. One immediate case is when **all nonzero gains are odd**. Both the number and the size of the allowed magnitudes may grow with the graph, which need not be bipartite. The promise concerns all flippable cycles. Checking only the two chosen extrema is insufficient.

## General statement

Join the terms of every relation $a+b=c$ in $S$ and let $S_1,\ldots,S_m$ be the resulting connected components. For nonempty $S$ define

$$g_i=\gcd(S_i),\qquad D=\max_{1\le i\le m}\frac{\max S_i}{g_i}.$$

For fixed $D$ and a supplied covering set $S$, the problem on general graphs admits a deterministic polynomial-time algorithm. Both $m$ and the $g_i$ can be unbounded. An empty $S$ means the weight is constant. If there are at most two actual nonzero magnitudes, no set need be supplied. Two values are either disconnected or of the form $a,2a$, giving $D\le2$. Try the candidate sets from $1,\ldots,|V|/2$, cap the search depth for each and validate all positive witnesses.

The proof is independent of the [fixed-dimensional vector result](vector-projection.md). It integrates vector gains along paths without requiring representation by linear edge weights.

## 1. One coordinate per component

To a flip of nonzero gain $d$ with $|d|\in S_i$ assign $d\,e_i$, where $e_i$ is the $i$-th unit vector. Give a zero gain the zero vector. Sum from $A$ along edges of the perfect matching polytope to obtain $F(M)$.

For path independence it suffices to check two-dimensional faces. Boundaries of such faces generate cycles of the polytope graph, as explained in [Section 2 of the finite-gain note](finite-types.md). A two-dimensional 0/1 face has at most four vertices.

* In a triangle, equal weights give opposite nonzero gains or three zeros. For three strictly ordered weights, the two adjacent differences and the total difference obey $a+b=c$. All three changes therefore use the same coordinate and sum to zero around the boundary.
* Opposite vertices of a quadrilateral are nonadjacent, so their symmetric difference contains at least two cycles. Restricting to the union of the matchings gives the cube face of independent flips. It is the smallest face containing both vertices, since their midpoint is also the average of all cube vertices. The cube lies in the original two-dimensional face. Hence it uses exactly two cycles and the quadrilateral is an affine image of a square. Opposite sides flip the same cycle in opposite directions and cancel.

Thus $F$ is well defined, $w(M)=w(A)+\sum_i F_i(M)$, and we can compute $F(M)$ directly from the cycle gains in $A\triangle M$.

## 2. The image is a Cartesian product

Given matchings $X,Y$ and a set of coordinate indices $I$, flip just the cycles in $X\triangle Y$ with nonzero gains assigned to $I$. The new matching has the coordinates of $Y$ on $I$ and those of $X$ elsewhere. Repeating the operation combines any individually attainable coordinates.

Each $F_i$ has minimum zero and maximum $b_i=F_i(B)$. This also follows from the signs of all gains out of an extremum. The product property survives requiring a set of edges, since the symmetric difference avoids those edges. Hence a minimum-weight completion simultaneously minimizes every coordinate, and tied minima have identical coordinates. The corresponding maximum statement follows by reversal.

If $S_i=\{a\}$, its cycles from $A$ to $B$ all contribute $a$. Exactly $0,a,\ldots,b_i$ occur in that coordinate. When there are no additive relations every component is a singleton, proving the opening criterion.

## 3. Searching one component

Fix $i$, and put $L_i=\operatorname{lcm}(S_i)$ and $H_i=\sum_{d\in S_i}(L_i-d)$. By [the first bounded-change proof](bounded-change.md), a coordinate more than $H_i$ above its minimum can decrease by $L_i$. More than $H_i$ below its maximum it can increase by $L_i$. Compare to a global extremum each time and flip cycles only in this coordinate. It suffices to find all attainable values within $H_i$ of either end. Specifically, for a target $x$ more than $H_i$ below the maximum, feasibility is equivalent to having an attainable lower-end value $y\le x$ with $y\equiv x\pmod{L_i}$.

Although $H_i$ can be large, $H_i/g_i$ is bounded in terms of $D$ alone. So is the search depth.

If $x\le H_i$ is attainable, Section 2 gives a matching $X$ with that coordinate $x$ and all others zero. While $X$ is not optimal, use the [edge-forcing lemma](https://arxiv.org/pdf/2506.22619#page=8) to require one or two further edges of $X$ and strictly raise the minimum. At every step $X$ remains feasible and the optimum minimizes every coordinate. Its other coordinates remain zero and the current one is at most $x$. Every strict increase is at least $g_i$, so at most $H_i/g_i$ steps are needed. Prune branches where any other coordinate has increased. For a search from the top, keep all other coordinates at their maxima.

We now have a witness for each attainable value of each coordinate. Finish with one-dimensional subset-sum dynamic programming over components. Among prefixes of the same total keep any one, since later coordinates can be replaced independently. Each coordinate lies in $0,\ldots,|V|/2$, and we may first remove magnitudes larger than $n/2$ from $S$, where $n=|V|$. The time is $n^{O(1+\max_i H_i/g_i)}$.

## 4. Use and limitations

In [cycle_step.py](cycle_step.py), `exact(n, E, r, gains=S)` uses a covering set supplied by the caller or justified by a proof. Without the parameter it uses an unconditional exact search with exponential worst-case time.

An incorrect promise can produce false negatives when direct interpolation fails. In $K_4$, color edges so that the three perfect matchings have counts $0,1,2$. The two extrema differ by one cycle of gain 2, yet count 1 occurs. The actual $S$ must contain both 1 and 2, and $1+1=2$ joins them.

For $S=\{1,\ldots,n/2\}$ all values lie in a single component with $D=n/2$. The proof then gives no uniform polynomial bound.
