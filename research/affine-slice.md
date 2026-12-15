# An 11 × 11 counterexample to affine-slice nonvanishing

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

This example disproves the affine-slice nonvanishing assertion in [Du, *Bipartite Exact Matching in P*, v3, Theorem 1.2](https://arxiv.org/pdf/2604.01571v3#page=3). The author [withdrew the paper](https://arxiv.org/abs/2604.01571v4) on 7 December 2026, citing an error in the argument or proof. We give a checkable construction without speculating about the specific reason for withdrawal or claiming priority.

As in v3, number each side from zero. Set $M_{ij}=x^{[ij\text{ is red}]}(\lambda+i)^j$ on edges and zero on missing pairs. The bipartite brace below has **192 perfect matchings with exactly two red edges**, yet

$$[x^2]\det M(x,\lambda)\equiv 0.$$

## The graph and its matchings

Partition both rows and columns into $A=\{0,1,2\}$, $B=\{3,4,5\}$ and $C=\{6,7,8,9,10\}$. B means blue, R means red and a dot denotes a missing pair.

```text
     01234567890
 0   BBBRRR.....
 1   .RBRRR.....
 2   BBBRRR.....
 3   ...BBBRRRRR
 4   ....RBRRRRR
 5   ...BBBRRRRR
 6   RRR...BBBBR
 7   RRR...BBBBR
 8   RRR......RB
 9   RRR...BBBBR
10   RRR...BBBBR
```

The three complete cross-block joins $A\to B\to C\to A$ are red. A perfect matching uses equal numbers of edges in all three directions because each block has the same number of rows as columns. Any use of a cross-block edge therefore gives at least three red edges.

A diagonal block has size $s+1$, with $s=2,2,4$ in order. Its middle row $q$ is adjacent only to the last two columns in the block. The other $s$ rows have all internal neighbors. Call the last-column choice of the middle row state 0 and the penultimate choice state 1. Each has $s!$ completions. State 0 contributes no red edges. State 1 contributes $1,1,2$ respectively.

Only $(1,1,0)$ and $(0,0,1)$ reach the target, giving $2\cdot 2!\cdot 2!\cdot 4!=192$ possibilities. One witness, listing columns in row order, is $(0,1,2,3,4,5,6,7,10,8,9)$. Its red edges are $(1,1),(4,4)$.

## Why the graph is a brace

Use the strengthened Hall condition $|N(S)|\ge |S|+2$ for $1\le |S|\le n-2$. Each diagonal block has a perfect matching, so $a$ selected rows of a block have at least $a$ internal neighbors. If $S$ occupies one or two blocks, some occupied block has an unoccupied successor. All of that successor's columns are extra neighbors, adding at least three. If all three blocks are occupied, all 11 columns are neighbors. The column argument runs in reverse.

## Why the polynomial vanishes

Consider a block starting at column $b$. Write $z_i=\lambda+i$ and let $U$ consist of its nonmiddle rows. Factor $z_i^b$ out of each row and expand along the middle row. Let $D_0$ be the signed state-0 contribution and $D_1$ the state-1 contribution after stripping the red-edge marker. The column exponents of the minor change from $0,\ldots,s-1$ to $0,\ldots,s-2,s$. The latter determinant equals the former times $\sum_{i\in U}z_i$. This follows by evaluating $\prod_{i\in U}(T-z_i)$ at each $z_i$.

The cofactors have opposite signs, the middle-row exponent decreases by one and $U$ is symmetric about $q$. Thus in the rational function field

$$D_1/D_0=-\frac{\sum_{i\in U} z_i}{z_q}=-s.$$

Here $D_0$ is a nonzero monomial factor times a Vandermonde determinant. Clearing denominators gives a polynomial identity. Writing $D$ for the product of the three state-0 contributions gives

$$\det M\equiv D(1-2x)^2(1-4x^2)\pmod {x^3}.$$

The quadratic coefficient is $D(4-4)=0$. No number of additional evaluations of $\lambda$ can recover it. Replacing all row labels by $a+di$ preserves the identity. A general reordering or a different weighting can break the cancellation.

## Reproduction

Run `python3 verify_affine.py` in this directory with the Python standard library. The script reads the 11 strings directly, tests the strengthened Hall condition, enumerates matchings and adds the signed integer polynomials. It also computes signed sums at several points by subset dynamic programming. Exact vanishing of every coefficient is the primary check. Swapping two row labels restores detection as a control.

The example rules out this particular fixed weighting. It leaves [Chao Xu’s general question](https://chaoxu.prof/pages/open-problems.html) open. For $r=2$ one can simply enumerate pairs of red edges and test for a blue completion.
