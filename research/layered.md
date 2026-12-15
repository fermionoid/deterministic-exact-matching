# Exact-weight matching with one extra row and column

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[Illustrated PDF](output/pdf/layered.pdf) · [TeX](layered.tex) · [Layered algorithm](layered.py) · [Rerouting](reroute.py) · [Rank test](transfer_cost.py) · [Tests](test_layered.py) · [Graph enumeration](verify_layered.py) · [Algebraic checks](verify_cost_rank.py)

This note gives a sufficient condition and an algebraic necessary condition. The computations are internal checks. A [follow-up with a smaller hitting set and another rank proof](walks.md) improves the upper bound on layered flow in a negative instance to $d(d+1)^3(d+2)/12$. See also the [near-quadratic lower bound](skew.md). We retain the rerouting proof here. The code uses the smaller of the two bounds.

## 1. When can we construct a witness?

A bipartite multigraph has $n$ mandatory rows and $n$ mandatory columns, plus optional rows $S$ and columns $T$. Edge weights are nonnegative integers. The mandatory part has a given zero-weight perfect matching $M$. Cover all mandatory vertices and exactly one vertex from each of $S,T$ at total weight $d$.

Contract each edge of $M$ and orient every other edge from row to column, allowing loops and parallel arcs. Optional rows are sources only, optional columns sinks only. A solution is an $S$-to-$T$ path and some cycles, all vertex-disjoint and of total cost $d$. Retain the matching edges of unused contracted vertices.

Build $d+1$ layers. The second coordinate in $(v,j)$ is the cost already paid. Each arc $uv$ of cost $a$ gives $(u,j)\to(v,j+a)$ whenever the latter layer is at most $d$. Let $\nu_d$ be the maximum number of vertex-disjoint paths from $S\times\{0\}$ to $T\times\{d\}$, counting endpoint capacities too. A layered path may project to a walk revisiting original vertices.

**Theorem 1.** Put

$$B_0=1,\qquad B_1=2,\qquad B_d=1+(2d+1)(400(d+1)^8-1)\quad(d\ge2).$$

If $\nu_d\ge B_d$, a solution exists and can be constructed in deterministic time polynomial in the input size and $d$. Otherwise one can return a layered vertex cut of size below $B_d$ hitting every source-to-sink walk of cost exactly $d$. Section 5 proves the sharper threshold for cost 1. These bounds have not been optimized for practical sizes.

**A small cut leaves the decision open.** With one optional pair joined by a direct zero-cost arc and an isolated contracted vertex bearing a cost-2 loop, $\nu_2=0$ but the arc and loop together solve the problem. Conversely, suppose a single internal vertex lies on the only source-to-sink route, both arcs cost zero and it has a cost-1 loop. Then $\nu_1=1$ but no solution exists. Thus $B_1=2$ is sharp.

**Usage.** Rows and columns are numbered separately from zero, mandatory vertices first. Zero-based input positions identify edges, including parallel copies. Here every cost-1 walk takes a positive loop. We can take the zero-cost route of one walk and the loop of the other.

~~~python
from layered import screen
E = [(0,0,0), (1,1,0), (2,0,0), (3,1,0),
     (0,2,0), (1,3,0), (0,0,1), (1,1,1)]
result = screen(2, 2, 2, E, 1)
print(result.status, result.flow)   # yes 2
print([E[i] for i in result.witness])
~~~

## 2. Separating repeated visits

At $d=0$ take a path directly when one exists. First prove the larger bound for all $d\ge1$. Write $p=d+1$ and $L=400p^8$. Project more than $(2d+1)(L-1)$ vertex-disjoint layered paths. The total number of occurrences of each original vertex across the walks is at most $p$.

Scan each walk from start to finish. Upon revisiting a vertex on the current simple path, remove the newly closed simple cycle. Keep the final simple path and all positive-cost cycles. Discard zero-cost cycles. Counting the start and end of a cycle only once, this does not increase the total occurrences of any vertex. Each walk gives a source-to-sink path and at most $d$ positive cycles.

List the pieces by type and cost. There are $d+1$ path classes of costs $0,\ldots,d$ and $d$ cycle classes of costs $1,\ldots,d$. A list is sparse if it has fewer than $L$ entries. There are at most $(2d+1)(L-1)$ entries on sparse lists, so at least one walk has no sparse piece. Record its types and costs with multiplicity.

For each recorded piece sample uniformly and independently from the corresponding full list. The same list may be sampled several times. For any one draw, a vertex appears with probability at most

$$p/L=1/(400p^7).$$

Cut every sampled piece at its positive arcs. A cycle with $a$ positive arcs gives $a$ zero-cost paths, and such a source-to-sink path gives $a+1$. Singleton paths are allowed. Bound the number of paths by the cost per piece, plus one for the source-to-sink piece. The bounds sum to $p$.

Apply [rerouting Lemma 2](spread.md). Its deterministic version selects samples from the explicit lists by pairwise separator tests and conditional expectation. Keep every selected positive arc and reconnect the endpoints of zero-cost paths, allowing a change in pairing. Selecting a positive arc twice would duplicate a start and an end and cannot pass the test. After rerouting, exactly one optional source and one optional sink are used. Every other used vertex has one incoming and one outgoing arc. The total cost stays $d$. Expand $M$ to finish.

The program first tries the positive arcs from a single walk on small instances. When rerouting is needed, it uses only observed decomposition types and the original lists. The bounded shortcut attempts preserve the polynomial bound. Every witness is checked for coverage and cost.

## 3. Additional fixed endpoints

Suppose there are also $q$ fixed sources $A$ and $q$ fixed sinks $B$, all endpoints distinct. Sources have no incoming arcs and sinks have no outgoing arcs. Assume simultaneous disjoint zero-cost paths from $A$ to $B$ exist, with pairing free. We want one extra pair of endpoints from $S,T$ and total cost $d$ over all paths and optional cycles.

Delete $A,B$ and measure the remaining layered flow $m$. If

$$m\ge B_d+q(d+1),$$

then all requirements can be met. The extra term counts endpoints, independently of the original zero-cost path lengths.

**Proof.** Give each internal vertex a row and column with a zero diagonal. Use $A$ as additional mandatory rows and $B$ as additional mandatory columns. The known zero paths give a zero-weight base matching. With $N$ internal vertices, form a layered bipartite graph duplicating every mandatory row and column at each level. Put optional rows only at level zero and optional columns only at level $d$. Edges ascend by their costs.

Without $A,B$, the $m$ paths give a matching of size $N(d+1)+m$. Restoring those endpoints cannot reduce maximum matching size. Start with the zero base matching in every layer and augment to maximum size. All vertices already covered stay covered. Comparison with the base gives at least $m-q(d+1)$ disjoint augmenting paths. Contracting the base edges in each layer yields the paths of Theorem 1. The original endpoint pairing may change.

On the instance of Section 1, the same proof identifies $\nu_d$ with the maximum layered bipartite matching size minus $n(d+1)$. Thus changing the zero-weight base matching preserves $\nu_d$.

## 4. A rank bound for general graphs

Now allow general undirected graphs. The mandatory vertices still have a zero-weight perfect matching. Select one optional vertex from each of two disjoint sets $S,T$. Give each edge an independent variable $x_e$ and put $x_e z^{w_e}$ and its negative into the skew-symmetric Tutte matrix. Order mandatory vertices first. Take the rectangular submatrix with mandatory vertices and $S$ as rows, mandatory vertices and $T$ as columns. For bipartite graphs we may instead use the weighted row-to-column matrix. Write

$$
M(z)=\begin{pmatrix}A&C\\D&E\end{pmatrix},\qquad
P(z)=E-DA^{-1}C .
$$

Here $A$ is the mandatory block and $A(0)$ is invertible over the rational function field. Put $P_d=[z^d]P$.

**Theorem 2.** In the absence of a weight-$d$ solution, $\operatorname{rank}P_d\le 2d^2$ for general graphs and $\operatorname{rank}P_d\le d^2$ for the bipartite matrix. The argument works in characteristic zero or any odd characteristic without enumerating layered paths.

For general graphs put $c(z)=\operatorname{Pf}(A(z))/\operatorname{Pf}(A(0))$. Use the determinant ratio in the bipartite case. For each optional pair the corresponding entry of $c(z)P(z)$ is the extended Pfaffian or determinant divided by the fixed denominator. In the skew case a determinant-one congruence, eliminating rows and columns together, splits the enlarged matrix into $A$ and a two-by-two skew block. This gives the identity.

Let $F$ be the field of rational functions in the zero-weight edge variables and $R=F[x_1,\ldots,x_m]$ with just the positive-cost edges numbered here. Grade each $x_i$ by its cost. Both $P_j$ and $c_j=[z^j]c(z)$ are homogeneous of weighted degree $j$. Without a solution,

$$ P_d=-\sum_{j=1}^d c_j P_{d-j},$$

so all entries lie in the ideal $I=(c_1,\ldots,c_d)$.

**Retaining variables.** We can keep at least $m-d$ original variables whose polynomial subring intersects $I$ in zero. If $m\le d$ keep none. Here is a counting proof in the other case.

Otherwise each set of $m-d$ variables supports a nonzero homogeneous relation in $I$. Take leading monomials in a common term order. Let $b$ be the largest individual exponent among them. A monomial divisible by none of these leaders has at most $m-d-1$ exponents at least $b$. There are $O(t^{m-d-1})$ such monomials of weighted degree at most $t$, with the constant allowed to depend on this instance.

Reduce homogeneous polynomials by the chosen relations. Each remainder is a combination of these monomials and the difference lies in $I$. Express the difference as a sum of $c_j$ times lower-degree homogeneous polynomials and recurse. Thus the entire space through weighted degree $t$ is spanned by remainder monomials times power products of the $c_j$. The latter have at most $O(t^d)$ possibilities. The resulting $O(t^{m-1})$ dimension contradicts the direct monomial count $\Omega(t^m)$.

**Restoring at most $d$ variables.** Work over $R/I$, where initially $P_d=0$. Replace discarded variables one at a time by fresh independent variables. Denoting the matrix after each change by a prime, we have

$$ P'-P=
\begin{pmatrix}-D'(A')^{-1}&I_S\end{pmatrix}
(M'-M)
\begin{pmatrix}-A^{-1}C\\ I_T\end{pmatrix}.$$

Changing an edge of cost $a>0$ gives at most two entries in the central difference, or one for the bipartite matrix. Each contains $z^a$. At coefficient $z^d$ the factors on its sides yield at most $d-a+1\le d$ outer products, with no contribution for $a>d$. After restoration the matrix is a sum of at most $2d^2$ or $d^2$ outer products. By Cauchy–Binet all larger minors vanish, even if the quotient ring has zero divisors. The final minors involve only retained and fresh variables, so by the lemma they also vanish over the original polynomial ring. This proves Theorem 2.

The [numerical check](transfer_cost.py) uses one value per edge over a fixed prime field. If the constant block is invertible, rank above the bound certifies feasibility. Low evaluated rank can arise from accidental cancellation and is inconclusive.

## 5. The sharp threshold for cost one

In the bipartite case $\operatorname{rank}P_1=\nu_1$. Taking constant terms of the outside factors in the difference formula of Section 4 gives

$$P_1=\sum_{e=uv,\ w_e=1}x_e\,l_u r_v.$$

Here $l_u$ is column $u$ of the left factor and $r_v$ row $v$ of the right one. For a set $F$ of cost-one edges the corresponding $l_u$ are independent exactly when distinct optional rows have disjoint zero-cost paths to those tails. To see this, take the same number of optional rows and append unit columns marking the tails to the right of the constant block. The enlarged determinant equals the determinant of the constant block times the corresponding minor of the columns, up to sign. Once the unit columns are fixed, different matchings have different monomials. Comparison with the base identifies these matchings with the required paths and optional zero cycles. A tail that is itself an optional row permits a zero-length prefix. Repeated tails fail both tests. The right factor and suffixes are symmetric.

By Cauchy–Binet, the coefficient in any minor of a monomial on a given set of positive edges is the product of the two corresponding minors. Thus the rank is the maximum size of an edge set routable independently on the two sides. The two batches of zero paths occupy different layers and can reuse original vertices across layers. This is precisely $\nu_1$. Theorem 2 gives $\nu_1\le1$ on a negative instance. For construction enumerate the unique positive edge and the optional endpoint pair, then test ordinary completion.

## 6. Why the endpoint capacities matter

Arbitrarily many dispersed segments between two red edges do not imply feasibility if the initial and final zero-cost portions can concentrate.

Take odd $N=2m+1\ge3$. Each row $i$ has edges to columns $i,i+2,i+1$ modulo $N$, the first two blue and the last red. Relative to the diagonal matching the clockwise steps are 0, 2 and 1. A permutation has total step length a multiple of $N$ in $[0,2N]$. At zero or $2N$ all edges are blue. Otherwise the total is $N$, forcing an odd red count. Conversely, for any odd $1\le r\le N$, go around once using $r$ unit steps and $(N-r)/2$ double steps. Interior partial sums strictly increase, giving a simple cycle. Retain the diagonal elsewhere. The spectrum is exactly

$$\{0\}\cup\{1,3,\ldots,N\}.$$

Yet $2i\to 2i+1\to 2i+2$, $0\le i<m$, give $m$ different two-red segments with distinct internal vertices. Each can return along the blue step-two cycle. Even requiring all segment vertices disjoint leaves unboundedly many by taking alternate segments. These closed walks give no two-red matching. Congestion on the blue return matters. On either side every nonempty set of at most $N-2$ vertices has at least two extra neighbors, since taking the union with a unit translate twice gains at least one vertex at each step until full.

## 7. Reproduction

Run in this directory with Python and NetworkX.

~~~bash
python3 -B -m unittest -v test_layered test_spread
python3 -B verify_layered.py
python3 -B verify_cost_rank.py
~~~

* With one mandatory and two optional vertices per side, fix the mandatory zero edge and give each of the other eight positions the choice of absent, blue or red. Among 19,683 target queries, 13,691 gave witnesses. In 1,080 more weighted queries with parallel edges, 589 gave witnesses and 98 were feasible but returned only a cut. These fractions are not estimates of general success rates.
* A separate bipartite matching computation checked the layered flow. All 1,000 instances with additional fixed terminals met the bound in Section 3. Direct enumeration of deletion sets checked 6,300 ordered path-pair decisions. An independent subset recurrence tested all odd rings from 3 through 201.
* On 160 bipartite and 160 general instances, direct signed matching expansion checked 20,010 coefficient identities. For these 160 bipartite instances the particular numerical first-order ranks equaled the layered flows. Section 5 concerns symbolic rank.

The screen applies under a sufficient condition. The original question promises neither a large layered flow nor one path carrying all red edges.
