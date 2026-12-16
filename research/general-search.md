# A proposed deterministic subexponential algorithm for Exact Matching on general graphs

> **Research draft · Awaiting independent review**
>
> This work addresses [Chao Xu's Problem 1, Deterministic Exact Matching](https://chaoxu.prof/pages/open-problems.html). The requested polynomial running time remains open. This proof has not received independent review. We make no priority claim.

[Illustrated paper](output/pdf/general-search.pdf) · [TeX](general-search.tex) · [Long augmenting paths](augment-separator.md) · [Lean search proof and limits](recovery.md) · [Bipartite argument](short-cycles.md) · [Algorithm](general_search.py) · [Checks](verify_general.py)

## 1. Result and strategy

**Theorem.** Given an $n$-vertex loopless undirected graph with red and blue edges, one can deterministically list all attainable red counts of perfect matchings, with a witness for each, in time

$$2^{O(n^{3/4}\log^{5/2}(2n))}\operatorname{poly}(n+|E|).$$

The argument uses ordinary matching algorithms. The key step has two proofs, one by exchanging alternating paths and another by Pfaffian minors. Neither uses an arithmetic circuit lower bound. [Goel's preprint](https://arxiv.org/abs/2612.04427) gets a faster asymptotic bound using permanent lower bounds. The aim here is a direct combinatorial argument for a weaker time bound.

The [bipartite proof](short-cycles.md) uses a directed graph after contracting a reference matching. In general graphs closing a directed walk can use a matched pair twice in opposite directions. We instead use matchings with two exposed vertices. If a short augmenting path exists, it repairs a short segment of an alternating cycle. If all augmenting paths are long, [the separator lemma](augment-separator.md) supplies a partition. A few edges of the unknown solution suffice to turn the partition into independent problems. Some may remain large, but they reduce to weighted bipartite graphs.

For $n=0$ the empty matching suffices. Reject if no perfect matching exists. Drop duplicate edges of identical color on each pair. Fix a total order of the vertices and at each vertex a strict order of its incident edges. Set

$$
L=\lceil\log_2(2n)\rceil,\quad
a=\max(4(L+1),\lceil(n/(L+1)^2)^{1/4}\rceil),\quad
R=512a(L+1)^2,
$$

$$
p=R+1,\qquad q=R+512a^2(L+1).
$$

Use these global parameters also on smaller residual graphs.

## 2. Components that can be solved separately

In any graph with a perfect matching call an edge allowed if it belongs to some perfect matching. Test this by deleting its endpoints. Discard other edges. Perfect matchings, and therefore their attainable sums, combine independently across the connected components left over. In the argument below, fixing or **pinning** an edge of a perfect matching removes both its vertices, recording its cost.

Call a component **solvable here** if it has at most $a$ vertices, or has a set $Z$ and a partition of the remaining vertices into $|Z|$ odd sets of size at most $a$, with all edges leaving each such set going to $Z$. Each odd set then takes exactly one edge to $Z$, and $Z$ takes no internal edge. For a possible edge $uv$ from $u\in Z$ to a vertex $v$ in an odd set $C$, list the matching weights inside $C-v$. Add $w(uv)$ to each to obtain assignment options between $u$ and the slot $C$. Retain the witnesses. All weights are at most $a$. A subset recurrence on at most $a$ vertices computes the lists in $2^{O(a)}\operatorname{poly}(n)$ time. The reduction preserves all totals and reconstructs a matching for each.

**Finding the partition.** In a connected allowed component $J$, try deleting each vertex $x$. Then $J-x$ has maximum matchings leaving one vertex exposed. Compute $D$, the vertices which can be exposed, by testing $J-x-v$ for a perfect matching. By the [Gallai–Edmonds theorem](https://math.mit.edu/~goemans/18438F09/lec3.pdf#page=2) the components of $D$ are odd, and the vertices in $A=N_{J-x}(D)\setminus D$ are matched to different such components in every maximum matching. The remaining vertices are matched among themselves. There are $|A|+1$ components of $D$.

Every perfect matching of $J$ restricts to a maximum matching of $J-x$, and every neighbor of $x$ belongs to $D$ since all edges are allowed. Consequently the remaining vertices outside $D\cup A$ have no edges to the rest of $J$. By connectedness there are none. Thus $Z=A\cup\{x\}$ works if the components of $D$ are small enough. If some partition as above exists, try $x$ from its distinguished set. No second vertex of that set can be exposed after deleting $x$, by counting the odd sets. Each component of $D$ must then lie inside one original odd set. This proves recognition.

The same argument works on allowed components of a region with this partition, even if only some vertices of the parts remain in a particular component. Indeed a test deleting $x,v$ in one component can be extended to the rest of the region by any perfect matchings there. A component missing the distinguished set lies in a single small part. Further deletion of edges of a fixed perfect matching also preserves the description after taking allowed components. Deleting an internal pair leaves the corresponding odd part odd. If its unique external matching edge is pinned, remove its slot and that member of $Z$. Any remaining vertices of this part must match internally, since the other odd parts still use all remaining slots. They give separate small components.

**Returning to binary weights.** In a slot for $C$ the largest possible charge is $W_C=(|C|+1)/2$. Replace it by columns numbered $0,\ldots,W_C$. For each $j=1,\ldots,W_C$ add a private row with a red edge to column $j-1$ and a blue edge to column $j$. Give an original row a blue edge to position $c$ whenever that option of cost $c$ exists. In a perfect assignment exactly one column of this slot is taken by an original row. If it takes $c$, the first $c$ private rows are forced left and all others right. They contribute exactly $c$ red edges. The number of vertices on each side of the new bipartite instance is $|Z|+\sum_C W_C\le 2|J|$. Apply [the bipartite search](short-cycles.md) in $2^{O(n^{3/4}\log^2(2n))}\operatorname{poly}(n)$ time. The same bound covers the small subset recurrences and the convolution of count lists.

## 3. What a long augmentation buys

Let $J$ be a current component of order $m$ with a designated perfect matching $M$. Suppose that either $H=J$ or $H=J-\{x,y\}$ has a perfect matching and has some two-exposed-vertex matching with no augmentation of length at most $R$. The two-exposed matching can be unrelated to $M$.

Apply the [adaptive separator](augment-separator.md#8-charging-each-size-scale-across-all-restarts) to $H$. In the deletion case put the two deleted vertices back into $X$. The result on $J$ is a partition into $X,F,C_i$ with all edges leaving $C_i$ going to $X$. Write $b$ for the number of odd parts and set

$$v=\min\{m,\ m-|F|,\ 2(m-\max_i |C_i|)\}.$$

There are integers $0\le g\le L$ and $0<u\le v$ with $2^g u\le m$. Put $\alpha=\lfloor a/(g+1)\rfloor$. Then $\alpha\ge4$, $\alpha\le3u$ and

$$0\le\delta=|X|-b\le6u/\alpha.$$

Indeed adding the two vertices increases the deficit by at most two and does not decrease the bounds on $u$.

**Pinning the exceptions.** Every odd part has an odd positive number of edges to $X$ in $M$. Call a part good if it is odd with a single such edge. There are at most $\delta$ odd parts that are not good. Pin all edges of $M$ incident with $X$ except the single edges to good parts. This takes at most $2\delta$ pins. Pin also the single edge to each good part larger than $a$. There are at most $1+v/a$ large parts. To see this, count their total size outside $F$ or omit a largest part before counting.

Since $a\le2(g+1)\alpha\le6(g+1)u$, the number of pins in this step is at most

$$ 2\delta +1+v/a \ \le\ \frac{30(g+1)u+v}{a}. \tag{1}$$

Every surviving member of $X$ must match to a remaining small good odd part, one per part. This is a region solvable by Section 2. Each other part, after removal of pinned endpoints, must match internally, as must what remains of $F$. Every component still requiring work has at most $m-v/2$ vertices.

**Paying for the scale.** For any positive integer $z$ and nonnegative integer $k$ satisfying $v\le 2z$ and $m\le 2^k z$, we have

$$(g+1)u\le 3(k+1)z.$$

When $g\le k$ this follows from $u\le2z$. Otherwise $(g-k)u\le2^{g-k}u\le z$. Thus (1) costs at most $96(k+1)z/a$ pins.

**Total over the proof.** At a component of size $m\le 2^h$ allow $288hm/a$ pins for all separations below it, including this step. A separation only needs to be considered at $h\ge1$. If all components still requiring work have size at most $m/2$, take $z=m,k=0$. They each use at most $h-1$ further levels. The saved level pays for this step.

Otherwise let $m-z$ be the size of the unique larger component. We have $v\le 2z$, $z>0$. Put $l=\lceil\log_2 z\rceil\le h-1$. The large component keeps $h$ levels but has strictly decreased in size. All other vertices are retired or in components of order at most $z$. They need at most $l$ levels. Since $m\le 2^{h+1-l}z$, take $k=h+1-l$. The cost is at most

$$96(h+2-l)z/a\le288(h-l)z/a,$$

exactly within the saving. This is induction on component size, valid even when matched pairs are removed in between. It gives a total at most $288nL/a$. Every separation makes progress even with no pins.

## 4. A description for each attainable count

Fix an attainable count $t$. Let $M$ now be the lexicographically first perfect matching at $t$. Compare assignments by the first vertex with a different incident matching edge. We describe a process using $M$ merely to prove a short description exists. The length of an alternating cycle here counts its matched edges. Its gain is its red-count change from $M$.

**The initial split.** Take disjoint order-improving cycles of length at most $p$ greedily by earliest affected vertex. Pin every matched edge on each selected cycle. Stop when $q$ cycles of one sign have been taken, or there are none left. Exactly the integer argument of [Section 3 of the bipartite proof](short-cycles.md#3-separating-the-two-objectives) applies. It only uses vertex-disjoint flips. In the stopping-by-sign case take the prefix through the least vertex of the last cycle and take $\sigma$ equal to the repeated sign. Pin a maximal disjoint collection of cycles of negative signed gain and length at most $q$ wholly in the remaining suffix. It has fewer than $p$ members. In the exhaustion case take the entire order as prefix and $\sigma=1$.

We used at most $(2q-1)p+(p-1)q$ pins and have the following persistent properties on the remaining vertices.

1. No order-improving alternating cycle of length at most $p$ touches the prefix.
2. Every alternating cycle wholly in the suffix of length at most $q$ has nonnegative signed gain.

Deleting matched pairs preserves the properties. All remaining graphs in this existence proof carry the restriction of $M$.

**The prefix.** Use allowed components and retire the regions solvable in Section 2. Take the least remaining prefix vertex $u$. If its assigned edge is the first feasible choice, settle that edge and remove both endpoints. A settled edge need not be specified as a pin. Otherwise choose a preferred feasible edge $uv$. It cannot be parallel to $M_u$ since that gives a one-edge exchange in Property 1. In the current component $J$, the graph $H=J-\{u,v\}$ has a perfect matching. Removing the two matched edges at $u,v$ from $M$ leaves two vacancies in $H$.

An augmentation of length at most $R$ would give, with $uv$, an order-improving alternating cycle of length at most $R+1=p$. Its first changed vertex is $u$. Thus Section 3 applies. Perform that separation and reconsider the remaining prefix. Continue until no prefix vertices remain.

**The suffix.** If in any remaining component there is any two-exposed-vertex matching whose shortest augmentation has length greater than $R$, apply Section 3 with $H=J$. Repeat and retire solvable regions as before. At the end every two-exposed-vertex matching in each remaining component can be augmented within length $R$.

## 5. Comparing the suffix with an ordinary optimum

Use the cost $c=w$ for the positive sign and $c=1-w$ for the negative sign. Signed gains on perfect matchings are unchanged by this convention. Both costs are nonnegative even when the intermediate matching is incomplete.

Compare $M$ with any perfect matching on a surviving suffix component. Each alternating cycle of length at most $q$ has nonnegative gain by Property 2. On a longer cycle of length $b$, number the old edges $m_i=a_i b_i$ cyclically, with new edges $e_i=b_i a_{i+1}$. Write $g_i=c(e_i)-c(m_i)$ and $\ell=q-R$.

For **every** starting index $i$, remove $m_i,\ldots,m_{i+\ell}$ and insert $e_i,\ldots,e_{i+\ell-1}$. Since $\ell<b$, the result is a matching with two vacancies. Its change in cost is

$$ \sum_{j=i}^{i+\ell-1}g_j-c(m_{i+\ell}). $$

Augment this new matching within length $R$. The repair increases the cost by at most $R$ and may undo part of the segment. The result has at most $\ell+R\le q$ edges outside $M$, so its cost change from $M$ is nonnegative. Thus every window has gain at least $-R$. In the sum over all $b$ windows each index occurs exactly $\ell$ times. Consequently $\ell\sum_i g_i\ge-bR$. All the long cycles together use at most $n/2$ matched edges. The gap above the signed minimum is at most

$$
\frac{nR}{2(q-R)}=\frac{(L+1)n}{2a}.
$$

**Sharpness of the local estimate.** Take the complete graph on $2b$ vertices with a designated alternating Hamiltonian cycle. The old matching has exactly one red edge. All edges of the new matching are blue and all off-cycle edges are red. The blue graph is a path with a unique perfect matching, so changing at most $q=b-1$ old edges cannot improve the cost. Any two holes can be joined directly, giving $R=1$. For $b\ge3$ the gap is one and the estimate is $b/(b-2)$. Its leading constant cannot be decreased uniformly using only the two local hypotheses. This example concerns the local inequality with free $q,R$.

By [El Maalouly, Haslebacher, Taubner and Wulf, Theorem 9](https://arxiv.org/pdf/2506.22619#page=8), at most $(L+1)n/a$ further pins from $M$ make its signed weight optimal. The direct argument uses the optimal face of the perfect matching polytope. If $M$ is not optimal, it violates an equality tight throughout the optimal face. Either it uses a forbidden edge or it crosses an optimal tight odd cut at least three times. Force that edge, or two such crossing edges. The integer optimal value including all forced costs rises by at least one. Repeat. These final pins do not need to preserve any diameter or augmentation guarantee.

## 6. Decoding without the unknown matching

Enumerate all partial matchings of at most

$$
K=\min\left(\lfloor n/2\rfloor,\ (2q-1)p+(p-1)q+
\left\lfloor (289L+1)n/a\right\rfloor\right)
$$

edges, all prefix lengths and both signs. For each trial impose the chosen pins at once, recording their total and removing their endpoints. Discard trials with no perfect completion.

1. Compute allowed components. For any component solvable in Section 2, store its complete count list with witnesses and retire it.
2. If a prefix vertex remains, take the least one and choose its first incident edge permitting a perfect completion, regardless of red count. Record the edge and delete its endpoints. Return to Step 1.
3. On all remaining vertices take an ordinary minimum signed cost perfect matching. Combine its red count with the pinned and settled counts and the independent lists of Step 1 by ordinary sumset convolution. Retain a witness for each resulting count.

**Why imposing all pins at once works.** Consider the trial using the description from Sections 3–5. View the existence proof as a sequence of operations on families of perfect matchings. A pin or a settled edge conditions a family on an edge of $M$. Removing an allowed component factors a Cartesian product. To follow the desired count we can imagine choosing $M$ on every retired component. The actual lists need only contain its count.

All the pins of the proof are consistent with $M$. Moving any later pin earlier can only shrink the family in which an earlier first feasible choice was made. That choice is still available and still first. A component separation already valid at a given stage persists under further pins. The family was a product, and fixing edges in a product conditions each factor separately. As verified in Section 2, the regions put aside for separate solution still consist only of solvable components after further pins.

For precision, follow the proof in order with all its pins already imposed. An extra solvable component discovered early by the decoder can be set aside immediately. Conditioning on the restriction of $M$ there does not affect any choice outside it, and later operations inside it can be ignored. Conversely, whenever the proof puts aside a solvable region, any portion still present consists of solvable components by the preceding paragraph. Step 1 removes them before the next choice. Between consecutive settled edges the other proof operations only impose pins, split components and put regions aside. Thus the next prefix choice still needed by the decoder agrees with the proof. If an edge that the proof would settle is already in a retired component, omit that step. This gives induction through the prefix. Finally any extra component separated from the last optimized graph can be fixed to its part of $M$, since $M$ is optimal there in signed cost and costs add over components. The remaining optimization hence has the right total regardless of ties. Every count returned by any trial is witnessed.

### What Lean checks

[The formal proof](recovery.md) verifies the abstract decoder on simple graphs, including the number of pins, soundness and recovery for every target and every allowed choice of optimizer. Its [main theorem](Recovery/Theorem.lean) goes through the separator proof and a self-contained weighted rounding argument for the two-pins step. Listing the exact values of a piece is specified by its mathematical result. Recognition and implementation of that subroutine, parallel-edge handling and time bounds are separate.

## 7. Cost

The suffix gap and the total price of the separators are both $O(nL/a)$. We have $p=O(aL^2)$ and $q=O(a^2L)$ since $a\ge L$. For sufficiently large $n$, $a=\Theta(n^{1/4}/\sqrt L)$, so $pq=O(a^3 L^3)$. Hence

$$ K=O(a^3L^3+nL/a)=O(n^{3/4}L^{3/2}). $$

There are at most $n^2$ edges after duplicate removal. Guessing the pins costs $2^{O(n^{3/4}\log^{5/2}(2n))}$ time including the prefix and sign choices. Each trial makes polynomially many ordinary matching calls and at most $n$ calls to the separate method of Section 2. Its time is dominated by the same exponential bound. Multiplying the bounds preserves their order in the exponent.

The procedure needs neither the auxiliary two-exposed matchings nor the intermediate partitions as input. In particular, the proof's test for the existence of a two-exposed matching with large augmenting distance is not an algorithmic subroutine. The bound is asymptotic. For modest graph sizes the stated number of pins can be as large as a whole perfect matching. The [fixed-order obstruction](order-boundary.md) gives a lower bound on pins for the bipartite version of this decoder.

## 8. Checking the implementation

From this directory, with Python 3.10 or newer and NetworkX 3.x, run with assertions enabled.

~~~sh
python3 -B general_search.py ../cases/square.json
python3 -B verify_general.py
python3 -B verify_augment.py
python3 -B verify_general.py --full
python3 -B verify_augment.py --full
~~~

The input uses the [repository format](../oracle.py) with zero-based edge indices. `general_search.py` returns `yes` with a matching or `no`. An optional `--cap` below the bound restricts the **outer** enumeration and can return `unknown`. The internal calls on bipartite graphs can still be expensive. For expanded slots with at most 18 columns the implementation uses a direct subset table. When the theoretical pin budget already covers a whole matching, the implementation also limits the small-piece parameter to 18 to avoid large local tables. Every witness can then be guessed in full. These cutoffs have no effect on the asymptotic bound. It also stops when all integers between the ordinary minimum and maximum have witnesses, or the entire graph splits into separately solved components.

### Internal comparison with enumeration

| Test | Inputs | Distinct counts, summed over inputs |
| --- | ---: | ---: |
| Four vertices with each pair absent, red, blue or both | 4,096 | 8,103 |
| All colorings of the complete graph on six vertices | 32,768 | 114,626 |
| Seeded general graphs of order 8, 10 and 12 | 3,400 | 12,950 |
| Seeded order-18 graphs built from rings | 400 | 2,355 |

In the first two groups we compared the full algorithm's count sets and checked every witness against the original edge list. In the last two groups a separate enumerator found the lexicographically first matching of each count. Using small experimental thresholds, the checker constructed a trial and imposed all its pins in advance. All 15,305 such trials recovered the requested count. The checker tries small vertex sets directly to exercise the conversion of a partition into pins. This does not test the asymptotic hypothesis of the separator lemma. In 468 separations the checker verified that the remaining pieces could be retired or met the size bound for the chosen partition.

Two more checks are independent of the table. One tests the conversion to binary slots with two triangles, using both the small subset table and the bipartite search. The other leaves a complete graph on eight vertices as the suffix after an initial choice of cycles. A four-pair exchange is needed to reach the ordinary optimum. Opening one edge at a time and repairing the segments works in both sign conventions. The number of final pins is one in each case.

The cyclic-window example tests 177 starting positions, including wraparound, for $b=3,4,5,6,32,127$. On the first four sizes we also checked all 11,460 perfect matchings. A separate check reconciles the edge budget with the incidence budget in Lean at 1,757 sizes, including large inputs near rounding boundaries. That check uses the formula alone. It also verifies the double sum of stage allowances on 300 parameter pairs and the binary level decrease on 16,384 possible sizes of a large component.

See [the separator checks](augment-separator.md#6-finite-checks) for the separate path calculations. These are internal experiments. An independent proof review remains necessary.
