# How much rank must a multiplier table have?

**Research draft for independent review.** Developed with Codex for @fermionoid on [Chao Xu's question](https://chaoxu.prof/pages/open-problems.html). A sharp rank threshold holds for one structured family. Already at rank two, finding an assignment on unrestricted inputs contains the original problem after a simple substitution.

[Weights and grids](rank_table.py) · [Tests](test_rank_table.py) · [Record](table-checks.json) · [Another rank-two construction](blind.md)

## 1. Which rank?

For a simple ordered graph on $N=2h$ vertices let $P(X)$ be the coefficient at red count $r$ of the Pfaffian with edge multipliers $X$. Each edge is oriented in increasing order unless stated otherwise. On a bipartite graph use the determinant in shore order. Write $H_j(X)=[z^j]P(1+zX)$.

We bound the rank of the **numerical multiplier table before the graph mask and red marker are applied**. We use a symmetric completion on all vertex pairs, with the diagonal free. On a board one may instead use a rectangular table from one shore to the other. This rank differs both from the rank of the evaluated graph matrix and from the [binary rank used to correct signs](signed.md).

**Partition characterization.** Over characteristic zero there is a successful symmetric table of rank at most $k$ exactly when one can partition the vertices into at most $k$ classes so that the product of their induced unit-weight Pfaffians, as polynomials in the same red variable, has a nonzero coefficient at $r$. Each class must have even size. On a board, replace the Pfaffians by determinants and require balanced classes.

For the forward implication extend scalars to the complex numbers. A symmetric table is a sum of $k$ symmetric outer products by diagonalization under congruence, absorbing nonzero scalars into the vectors. For a board use ordinary rank factorization. Expand by assigning one summand to each matching edge. Group by the resulting vertex classes. In each group the vertex scalars factor out, and moving classes together gives a common permutation sign. The remaining coefficient is that of the stated product. Some group must be nonzero. Conversely put one within classes and zero between classes. This table has rank at most the number of classes. Thus a zero-one table suffices for *existence*, even if the initial witness used arbitrary complex numbers.

At fixed $k$ there may be exponentially many partitions. Also, a product coefficient can vanish by cancellation between different red allocations. The characterization alone gives no polynomial search.

## 2. A construction with no layout information

Let $k\ge 2$. Suppose one $H_j$ is a nonzero scalar times a product of factors

$$
\det(U^\top X_{I,J}V)
$$

where $I,J$ are disjoint vertex lists, $X_{I,J}$ is a full rectangle of edge variables, and $U,V$ have full column rank $b$ with $1\le b\le k-1$. Different factors can have different sizes. Row and column scalings may be absorbed in $U,V$. Arbitrary entrywise sign patterns in a rectangle are outside this hypothesis.

**Theorem.** A deterministic polynomial list of polynomially bounded rank-at-most-$k$ tables hits $P$ under this promise. One positive integer table of polynomial bit length also suffices. Neither the rectangles nor the value of $j$ are needed. Take $k\le N+1$, which suffices for every possible factor size.

Use distinct positive polynomially bounded labels $a_v$ and the table

$$
W_{uv}=1+z\sum_{\ell=1}^{k-1}T^{\ell(a_u+a_v)}.
$$

It has rank at most $k$. Let $D_{v\ell}=T^{\ell a_v}$. It suffices to show every factor survives at $X=DD^\top$. By Cauchy–Binet, first choose a common subset $S$ of $b$ column indices of $D$ on the two sides. Then choose a row basis of $U$ and one of $V$. Their two nonzero minors multiply the corresponding two minors of $D$.

For fixed choices the unique top exponent in each minor of $D$ pairs the labels and column indices in increasing order. Removing an inversion strictly increases the score. The largest $b$ indices maximize both scores strictly over any other index set. For each row basis, greedily scan rows in decreasing label order and include a row whenever it increases rank. In every suffix of high labels the result contains the rank of that suffix, hence at least as many rows as any other basis. Its sorted labels dominate every competing basis coordinatewise. Since all indices are positive, equality of scores forces the same basis. Thus a unique highest term survives. The product of all factors survives too, so $[z^j]P(W)$ is nonzero.

**Size of the list.** Write $B=h(k-1)\max_{u\ne v}(a_u+a_v)$. The bidegree in $T,z$ is bounded by $(B,h)$. The sum of the absolute coefficients is at most $(N^2 k)^h$ by expanding each matching. Among $1+h\cdot\mathrm{bitlength}(N^2 k)$ distinct primes larger than $\max(B,h)+2$ at least one preserves a chosen nonzero coefficient. For each prime take $T=2,\ldots,B+2$ and $z=0,\ldots,h$. The ordinary root bound twice proves the claim. For a single integer table substitute $z=T^{B+1}$ and then $T=1+(N^2 k)^h$. The powers of different $z$-degrees are separated, and reduction modulo the integer base at the least nonzero coefficient precludes cancellation.

Consecutive labels give at most $2N-3$ different entries on unordered distinct pairs. For a board they need not respect either shore. The degree bound and interpolation argument are the same as for [the unrestricted-rank test](response.md#3-numerical-tables-and-certified-witnesses), but here the numerical rank is controlled.

## 3. An exact threshold

Take the [interacting cells](response.md#4-an-interacting-family-with-a-high-first-nonzero-degree) with $t\ge2$, even $s\ge2$, $b\ge1$, $q=s+b+1$ internal vertices per shore per cell, and a red complete bipartite graph between terminal shores. Use arbitrary vertex names and recover the shores. The least successful rank is **exactly $b+1$** at every target $0\le r\le2st$.

The upper bound follows from the product of compressed determinants of order $b$ at degree $bt$ in the linked computation. For the lower bound fix everything outside the internal blue rectangle of one cell, including the edges from its terminals to its interior. Whenever a completion is possible, equal numbers of internal rows and columns remain, at least $q-s=b+1$ of each. They can be paired arbitrarily without changing the count. Their entire signed sum is a determinant of that order times a fixed factor. Every rank-at-most-$b$ table therefore vanishes. This applies separately to every fixed outside choice, at all red counts. The bound imposes no restriction on other algorithms.

## 4. A ten-vertex failure of endpoint sums

Give the four rows of an eight-cycle labels $(9,6,5,8)$ and the four columns labels $(1,2,4,3)$. Join row $i$ to columns $i,i+1$ cyclically, and add the isolated edge on labels 7 and 10. All edges are blue. The two perfect matchings have opposite signs and both have endpoint-sum multiset $(8,9,10,11,17)$. Every assignment depending only on those sums misses the target, regardless of rank. This is consistent with the factorization promise in §2 being restrictive.

The alternative labels $a_i=(2N^2+1)i+i^2$ separate all unordered pairs, since their sum determines both the ordinary sum and the sum of squares without carry. They repair this example at rank two. Unique *pair* sums do not by themselves imply unique matching scores.

## 5. How the full problem returns at rank two

Replace each edge $uv$ with $u < v$ by a private three-edge path $u,a,b,v$. Put its red bit on the first edge only. Keep all old vertices first and append the private pairs in consecutive order. Parallel old edges can be handled as separate paths. Every perfect matching takes either the middle edge or both end edges, and this gives a bijection with old perfect matchings preserving red count.

For **any** old numerical multipliers $w_e$, set $x_v=1$ on the old vertices, $x_a=w_e-1$ and $x_b=0$ on the pair for edge $e$. The rank-at-most-two table $1+x_i x_j$ gives inactive weight one and active product $w_e$. In Pfaffian order the new signed answer is exactly $(-1)^h P(w)$. Inactive consecutive pairs create no crossings. The two end edges of one active path cross once. For two active paths the parity of their four inter-path crossings is the parity of the inversions between the corresponding old endpoint pairs, precisely the old crossing bit. This also follows by grouping pairs in path order in the exterior product. The sign is common up to the old matching sign.

In particular the transformed graph admits a successful rank-two table whenever the original target is feasible. Choosing $w$ to indicate one old solution proves existence and would already require finding that solution. A polynomial algorithm producing a hitting list on all such transformed graphs would decide arbitrary Exact Matching by evaluating the list. Conversely, a polynomial decision algorithm can recover one matching by edge deletion and hence provide the table. This equivalence uses linear growth in vertices plus edges. No general lower bound follows.

## 6. Checks

Run the following inside this directory with CPython 3.13.17 and assertions enabled. See the [input and output record](table-checks.json) for the remaining parameters.

~~~sh
python3 -B test_rank_table.py sum
python3 -B test_rank_table.py direct 216 700
python3 -B test_rank_table.py large 4 4 15
python3 -B test_rank_table.py large 3 6 23
python3 -B test_rank_table.py large 8 8 1
~~~

The direct path comparison checked 2,099 signed identities against enumeration on 700 small graphs with zero and negative weights and occasional parallel edges. Of these, 319 values were nonzero and 95 vanished despite feasibility. The latter are expected for arbitrary prescribed weights. The endpoint-sum example gave residue 486,890 with the alternative labels at rank two.

The nine cell tests used shuffled vertex names and edge orders. For each triple $(t,s,b)$ the seed was $282771+1000t+30s+b$. At $T=2,z=1$ modulo 1,000,003 both label schemes hit all 409 feasible target cases at rank cap $b+1$ and no others among the 678 counts tested per scheme. At cap $b$ consecutive labels gave zero throughout. These single-point checks are empirical. The proof uses the full grid or the large integer table.

| Vertices | Edges | Rank needed | Attainable counts | Hits at that cap |
| ---: | ---: | ---: | ---: | ---: |
| 192 | 2,496 | 16 | 0–32 | 33 |
| 216 | 4,104 | 24 | 0–36 | 37 |
| 288 | 6,176 | 2 | 0–128 | 129 |

These examples have a simple feasible spectrum by construction. They measure which signed evaluations detect it. None of the rank arguments assumes independent verification of the graph-level proofs.
