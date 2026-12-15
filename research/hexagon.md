# Three alternating-cycle gains fill an integer hexagon

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[Algorithm](hexagon.py) · [Small-graph enumeration](verify_hexagon.py) · [Tests](test_hexagon.py)

## Result

Let $w$ give integer weights to the edges of an undirected graph. All matchings below are perfect. Fix positive integers $a<b$ with $b\ne 2a$. Assume that the absolute value of every nonzero gain from flipping a single alternating cycle belongs to

$$\{a,b,a+b\}.$$

Choose any minimum-weight matching $A$ and maximum-weight matching $B$. We can compute integer coordinates $X(M),Y(M)$ for every matching $M$ such that

$$w(M)=w(A)+aX(M)+bY(M).$$

Set $U=X(B)$, $V=Y(B)$ and $D=X-Y$. Let $L,H$ be the minimum and maximum of $D$. **The attainable pairs are exactly the integer points of the following possibly degenerate hexagon.**

$$0\le x\le U,\qquad 0\le y\le V,\qquad L\le x-y\le H.$$

Given $A,B$ and any two matchings attaining $L,H$, one can construct a matching for each point in polynomial time. For a single target weight, at most two queries about the sloping sides suffice. Section 4 bounds the search for those witnesses. Computing them in uniform polynomial time remains open.

This isolates a remaining case for three gain magnitudes. Join the three terms of each positive relation $s+t=u$. If the three values are disconnected, use [additive blocks](additive-blocks.md). If connected only by doubling, they reduce to $1,2,4$ after dividing by a common factor. A relation involving three distinct values gives $a,b,a+b$. For $b=2a$ this reduces to $1,2,3$, covered by [bounded changes](bounded-change.md). In a red and blue graph we can try candidates from $1,\ldots,|V(G)|/2$ without knowing the actual gains. A negative result for a wrong guess proves nothing by itself. Check every positive witness in the original graph.

## 1. Computing coordinates

Set $\phi(0)=0$, $\phi(a)=(1,0)$, $\phi(b)=(0,1)$ and $\phi(a+b)=(1,1)$, and extend by oddness. Label each oriented edge of the matching polytope by $\phi$ of the weight change. Sum these vectors along a path from $A$ to $M$ to get $(X,Y)$.

The [two-dimensional face argument](additive-blocks.md) reduces path independence to triangles and squares from disjoint flips. Opposite sides of a square cancel. So does a triangle with two equal weights. Otherwise the three positive differences must be $a,b,a+b$, since $b=2a$ is excluded. Their vectors obey the same addition rule.

In practice just sum $\phi$ of the individual cycle gains in $A\triangle M$. More generally, any subset of the cycles in $M\triangle N$ can be flipped independently, and the coordinate change is the sum of its vectors. This avoids assuming a linear representation by edge weights, an assumption that [can fail](unbounded.md).

Each flip out of $A$ is coordinatewise nonnegative, and each out of $B$ is coordinatewise nonpositive. Thus $A,B$ attain both coordinate extrema simultaneously. The definitions of $L,H$ give the remaining inequalities. This reasoning also applies after requiring a set of edges, using extrema in the restricted family.

## 2. No holes in the hexagon

Put $s=U-V$. For an integer $d\in[L,H]$, construct the two endpoints of the line $x-y=d$ in the rectangle.

| Endpoint | Condition | Symmetric difference to use | Cycles to flip |
| --- | --- | --- | --- |
| $(d,0)$ | $d\ge0$ | From $A$ to any matching with $D\ge d$ | $d$ of gain $a$ |
| $(0,-d)$ | $d<0$ | From $A$ to any matching with $D\le d$ | $-d$ of gain $b$ |
| $(U,U-d)$ | $d\ge s$ | From $B$ to any matching with $D\ge d$ | $d-s$ of gain $-b$ |
| $(V+d,V)$ | $d<s$ | From $B$ to any matching with $D\le d$ | $s-d$ of gain $-a$ |

In the first row, only cycles of gain $a$ can increase $D$ from $A$, each by one. There must be at least $d$ of them. The other rows follow in the same way. When zero cycles are needed, retain the starting matching.

The endpoint difference is $(t,t)$. In the symmetric difference from the lower endpoint to the upper, keep the $j$ cycles of vector $(1,1)$ separately and pair as many $(1,0)$ and $(0,1)$ cycles as possible. Each positive axis type appears at least $t-j$ times, since negative contributions only increase the positive amount required. This gives at least $t$ disjoint groups with vector $(1,1)$, enough to reach every integer point on the segment.

**A witness past the desired line suffices.** For $d$ between $0$ and $s$, just use $A,B$ for the comparisons. If $d>\max(0,s)$, one additional matching with $D\ge d$ suffices even if $H$ is unknown. The other side is symmetric.

For example, join two vertices by parallel edges of weights $0,1,4$ and take $a=1,b=3$. Then $U=V=1$, $L=0,H=1$. The sloping constraint cuts off $(0,1)$, so weight 3 is impossible. Changing the weight-1 edge to 3 preserves $A,B,U,V$ but gives $L=-1,H=0$. The rectangle alone cannot distinguish these instances.

## 3. Two queries per target

For a target $r$, list the integer points of the rectangle with $ax+by=r-w(A)$. Write $g=\gcd(a,b)$. Consecutive solutions differ by $(b/g,-a/g)$, so their $d=x-y$ values increase in steps of

$$m=(a+b)/g.$$

There are $O(|V(G)|+1)$ candidates because $U,V$ count contributions from disjoint cycles, even when the input weights are in binary.

If a candidate has $d$ in $I=[\min(0,s),\max(0,s)]$, Section 2 constructs a matching. Otherwise keep only the closest candidate on each side of $I$. The right query is $H\ge d$ and the left query is $L\le d$. If the nearer point fails, so do all farther points on that side.

The distance $h$ of a retained point from $I$ satisfies $h\le\min(U,V)$ and $h<m$. Indeed, on the right, $h\ge m$ would imply $d\ge m$ and $d-s\ge m$, hence $x\ge m$ and $V-y\ge m$. The point $(x-b/g,y+a/g)$ would still be in the rectangle and closer to $I$. Exchange the coordinates for the left side.

## 4. Exact search by distance

For the right query, take $h$ pure axis steps from the right endpoint of $I$. If it is zero, start at $A$ and use $h$ cycles of gain $a$. If it is $s>0$, start at $B$ and use $h$ cycles of gain $-b$. Existence of the resulting point is equivalent to $H\ge d$ by the first or third row of the table. The left query is symmetric.

Consider searching from $A$ for $(h,0)$. If a target matching $T$ exists and the current minimum is too low, the [edge-forcing lemma near an extremum](https://arxiv.org/pdf/2506.22619#page=8) lets us require one or two more edges of $T$ and strictly raise the minimum completion weight. At every step the optimum minimizes both coordinates. Since $T$ remains feasible, $Y$ stays zero and $X$ strictly increases without exceeding $h$. The depth is at most $h$. In the actual search, a branch already exhibiting more than $h$ pure steps also suffices, by taking just $h$ of them.

There are at most two searches, and time is polynomial in the input size with exponent $O(1+\max h)$. Use $h=0$ if no search is needed. This is polynomial when either $\min(U,V)$ or the required distance is bounded. With red and blue edges we also have $(a+b)\min(U,V)\le |V(G)|/2$, so $h\le\sqrt{|V(G)|/2}$. This bound still grows with the input.

## 5. A narrower open question

Write $\delta(C)$ for the gain of flipping $C$. Given a matching $M$ with $Y=0$, can we decide in polynomial time whether a **single** $M$-alternating cycle has $\delta(C)=a$? We also need the version with $a,b$ exchanged.

Such a test would let us advance from $(0,0)$ along $a$-cycles until we reach $(H,0)$. Indeed, a matching with larger $D$ would give a cycle increasing $D$ in the symmetric difference. Its gain could be $a$ or $-b$, and $Y=0$ rules out $-b$. Likewise on the other axis. Decision suffices to recover a cycle by trying to remove nonmatching edges one by one while preserving a positive answer.

Equivalently, $H$ is the maximum number of vertex-disjoint $a$-cycles relative to **any** minimum matching $A$, and $-L$ is the corresponding number of $b$-cycles. The augmentation above may rearrange previously chosen cycles. It gives no reason for a greedy maximal family to be maximum.

## 6. Reproduction

Run from this directory with Python 3.10 or newer and NetworkX.

~~~sh
python3 -B -m unittest -v test_hexagon
python3 -B verify_hexagon.py
~~~

Enumeration covered all 15,625 simple four-vertex instances with each pair absent or labeled $0,1,3,4$. All 10,120 with a matching and the stated promise passed. Another 265 promised instances on six to ten vertices were checked for decisions and witnesses. For five choices of $(a,b)$, the query reduction was checked 577,907 times over $0\le U,V\le9$, admissible sloping bounds and targets. The unit tests include the family with an unbounded degree obstruction, parallel edges, negative weights and large integers. The proof does not rely on these finite checks.
