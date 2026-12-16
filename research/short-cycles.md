# A deterministic subexponential search for bipartite Exact Matching

> **Research draft · Awaiting independent review**
>
> The question comes from [Chao Xu's Open Problems, Problem 1](https://chaoxu.prof/pages/open-problems.html). The requested bound is polynomial on all undirected graphs. Our bound here is subexponential on bipartite graphs. No claim of priority is made.

[Algorithm](short_cycles.py) · [Tests of the proof steps](verify_short_cycles.py) · [Assignment routine](span_flow.py)

A [later argument](residue-window.md) reduces the exponent on the number of rows to two thirds. The implementation takes the smaller of the two caps.

## 1. Claim

**Theorem.** On a red and blue bipartite graph with $n$ vertices on each side, one can deterministically list all attainable red counts and give a perfect matching for each, in time

$$
2^{O(n^{3/4}\log^2(2n))}\operatorname{poly}(|V|+|E|).
$$

The procedure uses only enumeration and ordinary minimum-cost bipartite matching. In particular it needs no circuit lower bound. For comparison, [Goel's preprint](https://arxiv.org/abs/2612.04427) gives a different, asymptotically faster bound for general graphs using permanent lower bounds. This note does not establish polynomial time.

The key assertion is a short description of **one solution per count**. Fix an order on the rows and an order of the edges at each row. To recover a solution, it suffices to specify

- a set of $O(n^{3/4}\log(2n))$ edges to force,
- a prefix length and one of two signs.

Force the specified edges. Among the remaining extensions take the lexicographically first assignment on the prefix, considering only choices which allow some completion. Then minimize or maximize the red count on the remaining rows. This last optimization may have ties. Every tie gives the requested count for the right description.

We prove existence of such a description using an unknown witness. The algorithm enumerates descriptions directly. It never needs to find short cycles of an unknown matching.

## 2. Basic conventions

After dropping duplicate edges of the same color on the same pair, at most $2n^2$ edges remain. Parallel edges of opposite colors are allowed. Fix an attainable count $t$ and let $M$ be the lexicographically least perfect matching with $t$ reds. Compare two matchings at their first differing row. Identify each column by the row to which $M$ assigns it.

Use a directed graph on the rows. An edge $e$ outside $M$ from row $i$ to the column of $j$ gives an arc $i\to j$ with gain

$$g(e)=w(e)-w(M_i),$$

where $w$ is the red indicator. A directed simple cycle, possibly a loop, changes $M$ to another matching by using its indicated edges. The number of rows on the cycle is its length, and its gain is the sum of its arc gains. Conversely every other matching differs from $M$ by disjoint cycles of this kind. Pinning $M_i$ deletes row $i$ and its assigned column, so the directed graph on the free rows is induced. All these statements apply also to any residual graph obtained by such pins.

A cycle **improves the order** if at its least row the arc represents a preferred edge. Such a cycle has nonzero gain. More generally, a nonempty disjoint collection of cycles of total gain zero cannot improve the order at its first changed row. Both statements follow by comparison with $M$ at the prescribed count.

## 3. Separating the two objectives

Fix positive integer thresholds $p,q$. We will force at most

$$
(2q-1)p+(p-1)q \tag{1}
$$

edges of $M$ to obtain a prefix and sign $\sigma\in\{1,-1\}$ with the next two properties.

1. No remaining cycle of length at most $p$ that touches the prefix improves the order.
2. Among cycles using only remaining suffix rows, all of length at most $q$ have nonnegative **signed gain** $\sigma g$.

Here and below a prefix includes its last row. Either part may be empty.

**Integer observation.** Given $q$ positive integers at most $p$ and $p$ negative integers of magnitude at most $q$, some nonempty subcollection sums to zero. Start at zero. From a nonpositive sum take an unused positive term, otherwise take an unused negative term. The partial sums stay in $[1-q,p]$. Until a repetition, there are at most $q$ distinct nonpositive starting positions and $p$ positive ones. The required sign cannot run out before a repetition. The terms between equal partial sums work.

**Greedy choice.** Repeatedly take an order-improving cycle of length at most $p$ on the remaining rows, choosing one whose least row is as early as possible. Pin every row on it. Stop upon taking $q$ cycles of the same gain sign, or when no choice remains. There have been at most $2q-1$ cycles.

If no sign reached $q$, take the whole order as prefix. Otherwise let the prefix end at the least row of the last cycle chosen, and let $\sigma$ be the repeated sign. The selected least rows increase strictly. An improving short cycle still touching the prefix would have been available at the last selection with an earlier least row. Equality at that row is excluded since it is pinned. This proves Property 1.

**Suffix.** There cannot be $p$ disjoint cycles on the remaining suffix of length at most $q$ and negative signed gain. If there were, combine their signed gains with those of the $q$ selected cycles of sign $\sigma$. The observation gives a nonempty disjoint subcollection of gain zero involving at least one selected cycle. Its first changed row belongs to a selected cycle, since the other cycles lie strictly in the suffix. This improves the order, a contradiction. Pin all rows of a maximal disjoint collection of the negative signed cycles in the suffix. There are at most $p-1$ of them. This proves Property 2 and (1). Later pins cannot destroy either property.

## 4. Small diameter throughout a deletion sequence

Let $a\ge1$ be an integer, $L=\lceil\log_2(2n)\rceil$, $h=aL$ and $D=2h$. We describe a process on a directed graph, interleaved with **any** sequence of vertex deletions. Just before a requested deletion, and at the end, make every strongly connected component have directed diameter at most $D$. This can be done using at most

$$\frac{nL}{a} \tag{2}$$

additional vertex deletions over the **entire** process. Previously deleted vertices stay deleted. Distances use the remaining vertices inside each component.

If a component $S$ has $u,v$ at directed distance greater than $2h$, the forward ball of radius $h$ from $u$ and backward ball of radius $h$ to $v$ are disjoint. Use one of size at most $|S|/2$. Write $B_i$ for the balls with that center and direction at radii $0,\ldots,h$. For some $1\le i\le h$,

$$ |B_i\setminus B_{i-1}|\le |B_{i-1}|/a.$$

Otherwise $|B_h|>(1+1/a)^{aL}\ge2^L\ge2n$. Delete that layer. In the forward case no arc can now leave $B_{i-1}$ toward the rest of $S$. In the backward case none can enter. The strongly connected components of the inner vertices now have size at most $|S|/2$. No route outside $S$ can bring two resulting components back together.

Charge each inner vertex at most $1/a$ for the deleted layer. Each charge halves its current component size and no later deletion can increase it. Each vertex is charged at most $L$ times, proving (2).

## 5. Recovering the prefix

Use the process of Section 4 with the unpinned prefix rows as the requested deletions, in row order. Only the **additional** deletions in (2) are pins. A requested deletion amounts to settling that row and passing on to the next one. Skip a request if the row has already been pinned. Suppose $D+1\le p$.

At a row $i$ that is still free just before its requested deletion, assume there is a feasible preferred edge $i\to j$. It belongs to a cycle from some perfect completion. Thus the two rows are in the same strongly connected component. Take a shortest path back from $j$ to $i$, using the empty path for a loop. The edge and that path give a cycle of length at most $D+1\le p$. All earlier rows are gone. Its first changed row is $i$, contradicting Property 1.

Consequently $M_i$ is the first feasible choice at this stage. This remains true if pins from later in the process are imposed from the start. Extra pins belonging to $M$ leave $M$ feasible and cannot add a preferred feasible choice. By induction through the prefix, the decoder in Section 1 recovers all its rows. This argument uses the diameter bound at the time of the row's deletion. It does not assume that an arbitrary further deletion preserves small diameter.

## 6. Recovering the suffix count

At the end of the process the suffix graph also has diameter at most $D$ in every strongly connected component. Suppose $q>D$. Compare its matching inherited from $M$ with any other perfect matching on these free rows. In their difference a cycle of length at most $q$ has nonnegative signed gain by Property 2. For a longer cycle of length $b$ cut its arcs into $\lceil b/(q-D)\rceil$ consecutive segments of length at most $q-D$. Close each segment by a path of length at most $D$ inside the component.

The resulting directed closed walk may repeat vertices. It decomposes into simple directed cycles whose lengths sum to at most $q$. Each has nonnegative signed gain. Since every arc has signed gain at most one, the original segment has signed gain at least $-D$. The long cycle therefore has signed gain at least

$$
-D\left\lceil\frac{b}{q-D}\right\rceil \ge -\frac{2Db}{q-D}.
$$

The comparison cycles are vertex-disjoint. It follows that the signed cost of the suffix of $M$ exceeds the minimum by at most

$$
\frac{2Dn}{q-D}. \tag{3}
$$

One further pin suffices to raise a strictly smaller minimum by at least one. In a minimum-cost assignment dual, the sum of a row and column price is at most the corresponding signed edge cost. A nonoptimal assignment uses some edge with strict inequality, since its total exceeds the sum of the prices. Such an edge belongs to no optimal assignment. Force it from the suffix of $M$ and repeat on the remaining graph. The integer minimum, counting also the newly forced costs, increases strictly, while $M$ is still feasible. Thus at most (3) extra pins make its suffix cost optimal. This last step needs no more diameter or cycle bound. It is the bipartite forcing argument used for near-extreme weights, as in [El Maalouly, Haslebacher, Taubner and Wulf, Theorem 10](https://arxiv.org/pdf/2506.22619#page=8).

## 7. Algorithm and running time

Take

$$
a=\lceil n^{1/4}\rceil,\quad
D=2aL,\quad p=D+1,\quad q=D+a^2.
$$

For $n=0$ return the empty matching. Otherwise (1), (2) and (3) together use at most

$$
K=\min\left(n,\ (2q-1)p+(p-1)q+\left\lfloor\frac{5nL}{a}\right\rfloor\right)
=O(n^{3/4}\log(2n))
$$

pins. Indeed $nL/a+2Dn/(q-D)=5nL/a$.

Enumerate every partial matching of at most $K$ edges, each of $n+1$ prefix lengths and both signs. With the partial matching forced, use the decoder of Section 1 if any extension exists. Equivalently number the input edges from zero, put $B=|E|+1$, and for a prefix of length $s$ minimize the following single linear objective with zero-based row indices:

$$
\sigma w(N)+(n+1)\sum_{i=0}^{s-1}\operatorname{id}(N_i) B^{s-1-i}.
$$

These coefficients have polynomial bit length. The first differing prefix edge determines the order before signed cost breaks ties. Record the actual count and one matching at that count. Every recorded count is genuine. For each attainable count, Sections 2–6 give a trial recovering that count. The trials number at most $2(n+1)\sum_{i=0}^K\binom{2n^2}i$, proving the stated running time with ordinary polynomial-time assignment.

**Practical limit.** The formula can give $K=n$ even on large inputs. The theorem is asymptotic. The explicit enumeration is intended for verification. In the implementation an optional smaller cap can return `unknown`. It cannot certify that every count has been considered.

**Where bipartiteness enters.** Section 3 only needs disjoint alternating cycles. Sections 5 and 6 use the fact that an ordinary directed cycle after contraction always represents a genuine matching exchange. For general graphs a directed path in the usual doubled representation can traverse both orientations of one matched edge. The closing argument does not directly apply.
## 8. Internal checks

From this directory run the following with Python 3.10 or newer. The algorithm uses the standard library. The proof-step checks also use NetworkX 3.x.

~~~sh
python3 -B short_cycles.py ../cases/square.json
python3 -B verify_short_cycles.py
python3 -B verify_short_cycles.py --full
~~~

The reference routine visits assignments in lexicographic order. The test constructs the sets of pins using those known witnesses, then calls the decoder without the reference matching. On the two exhaustive groups it separately compares the full search with enumeration, including instances with no perfect matching.

| Group | Inputs | Attainable counts, summed over inputs |
| --- | ---: | ---: |
| Two rows, each pair absent, blue, red or both | 256 | 399 |
| Three rows, each pair absent, blue or red | 19,683 | 25,514 |
| Seeded graphs with six through eight rows | 2,600 | 10,276 |
| Seeded unions of rings on sixteen rows | 280 | 3,421 |
| **Total** | **22,819** | **39,610** |

On the last two groups the check also uses smaller thresholds to exercise the cuts. Across both sets of parameters there were 53,307 successful decodings. Every suffix gap in this table happened to be zero. A separate fifteen-row example, outside the table, exercises a strictly positive gap. With $p=q=3,D=2$ it uses three order-improving cycles of gain three, one suffix cycle of gain minus one and one final pin to remove a remaining one-unit gap. Run `example()` in the check file for that case. Finite tests do not establish the asymptotic estimate.
