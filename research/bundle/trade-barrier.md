# Short improving exchanges cannot remove the rank obstruction in general

**Research draft for independent review.** This is a limitation of a proof technique for [Chao Xu's Exact Matching question](https://chaoxu.prof/pages/open-problems.html). It concerns sign corrections required to hold on all solutions that survive local improvements, including the [pair procedure](conflicts.md). It gives no running-time lower bound for Exact Matching or even for finding one nonzero Pfaffian test. The [construction and witness checker](trade_barrier.py) use only the Python standard library. Developed with Codex for @fermionoid.

## 1. Statement

A trade replaces one perfect matching by another with the same number of red edges. Measure its size by the **number of edges in the symmetric difference**, counting both removed and inserted edges. A trade can change multiple disjoint cycles at once.

For each positive integer $d$, put

$$
 L=2d+1,\qquad k=18d,\qquad n=2k(k+6),\qquad h=(k+6)/2.
$$

There is a simple cubic bipartite graph on $n$ vertices, still connected after any two vertex deletions, with no four-cycle, and a target $r=k(h+1)/2$ such that

* every physical edge is in some perfect matching of red count $r$,
* counts both below and above $r$ occur,
* a product of $6^k$ target matchings has **no nontrivial trade of size less than $4L$**, even to a matching outside that product.

In particular these solutions survive **every** test based on strictly improving trades of size less than $4L$, for every choice of secondary prices. On any family retaining them all, a quadratic polynomial over the binary field representing the Pfaffian sign bit has polar rank at least $2k$. Both the necessary exchange radius and this rank bound grow on the order of the square root of $n$. The target is a linear fraction of the graph order.

With a fixed set of exceptional edges and a budget of at most $j$ of them in each product member, one common exceptional-count layer still forces rank at least $2(k-j)$ for the ordinary part of the sign. This refers to the representation in [the earlier algorithm](signed.md), with the same set of exceptional edges for the family.

A [stronger cover bound](#6-covering-the-survivors-by-additive-tests) allows many branches with different sign formulas and arbitrary collections of exact additive measurements.

## 2. The graph

Start with $k$ cells on side A and $k$ on side B, all indexed from zero. Each cell is a copy of the complete bipartite graph with three rows and three columns in which every edge is replaced by its own path of length $L$. The six original vertices have internal degree three. The $k$ other vertices have internal degree two. Pair these other vertices consecutively along each path. There are $k/2$ such pairs per cell, indexed in lexicographic order of the old edge and then in path order. Within each pair the first vertex lies on the column shore, the second on the row shore.

Join every A cell $i$ to every B cell $j$ by one link. At A use pair $\lfloor j/2\rfloor$, at B use pair $\lfloor i/2\rfloor$. In these pairs use positions $(i+j)\bmod 2$ and $1-((i+j)\bmod 2)$, respectively. Thus every available vertex receives exactly one link, and every link respects the bipartition. The graph is simple and cubic.

Colour every link red. All A edges are blue. The first half of the B cells are entirely red internally. Call them uniform. In each remaining B cell, called flexible, colour only two edges red, the first segments from row zero towards columns zero and one. A flexible cell can contribute at most one internal red edge.

A cell matched entirely inside has exactly six matchings. A path either uses its first and last segments and matches the intermediate vertices in the unique possible way, or covers just its intermediate vertices. The first kind corresponds to one edge of a permutation of the three columns. Distinct internal perfect matchings therefore differ on at least four whole paths.

### Connectivity and width

A cycle inside a cell has length at least $4L$. A simple cycle using links projects to a closed trail in the complete bipartite graph on the cells. This uses at least four links, and their endpoints inside each visited cell are distinct. In particular there is no four-cycle.

A cell remains connected after one vertex deletion. Removing one old vertex leaves a connected old graph with path tails. Removing one intermediate vertex breaks a non-bridge into two tails. If two vertices are deleted in different cells, only two links can be lost, and the graph of cells stays connected. If both deletions occur in the same cell, all the other cells together stay connected. Each remaining component of the damaged cell contains an intermediate vertex. Indeed, an old vertex has three distinct intermediate neighbors, so at least one survives. Each such intermediate vertex still has a link to an intact cell. This proves the connectivity claim.

Contracting each cell gives a complete bipartite minor with $k$ vertices per shore. The treewidth is at least $k$. Thus neither small vertex cuts of order one or two nor bounded treewidth explain the construction.

## 3. The trade bound

Use no links. Fix one internal matching of each uniform cell and one taking a red edge in each flexible cell. Independently choose any of the six permutations in each A cell. These $6^k$ perfect matchings all have exactly $r$ red edges.

Fix such an $M$ and any perfect matching $N$ with the same red count. Suppose their symmetric difference has size less than $4L$. Every cell untouched by links of $N$ is then unchanged, by the whole-path observation above.

Let $q$ be the number of links of $N$. A B cell using links has an even number $2s$ of their endpoints, since its remaining vertices are matched internally. A uniform cell loses exactly $s$ red edges. A touched flexible cell loses at most one, hence at most $s$. A cells lose no red edges. **The total loss inside the cells is at most $q/2$**, because every link has exactly one B endpoint. But all $q$ new links are red. Equality of red counts forces $q=0$. Now every cell is unchanged, so $N=M$.

The bound is attained. In one A cell, a transposition of two columns changes exactly four paths and preserves the red count. If size is measured in removed matching edges alone, the sharp threshold is $2L$.

## 4. No target edge can be discarded

Dropping the marked choice in every flexible cell gives $r-k/2$. To see larger counts and to cover all links, group consecutive A indices into pairs, and do the same at B. Select the four links of the square between one A pair and one B pair. In each participating cell the two consumed vertices are a designated consecutive pair on a single old path.

Choose a permutation avoiding that old path. The pair was matched together in the unused path, so omitting their middle edge gives a completion. Even in a flexible cell the permutation can keep a red edge. There are two choices of marked column, and if the path to avoid starts at a different row, the other two rows can still be assigned to avoid it.

If $u$ of the two touched B cells are uniform, the new count is $r+4-u$. Selecting the first pair of uniform B cells gives $r+2$. To recover $r$, drop the marked choice in $4-u$ untouched flexible cells. There are at least $k/2-2\ge7$ of them. Every link belongs to such a square.

Every internal edge occurs in some local permutation. In A and in uniform B cells, all permutations extend directly to the target with no links. In a flexible cell, the same is true of each permutation with a red edge. To extend one with no red edge, use a square with two uniform B cells. The given flexible cell and one other flexible cell absorb its two extra red edges. This covers every internal edge.

## 5. The rank lower bound

Regard the product of permutations in A as binary edge incidence vectors. Within a cell, each path coordinate equals its old edge coordinate or its complement. The lift is affine and injective. Order the old vertices first, rows before columns, and put each path's intermediate vertices consecutively in path order. All internal segments between consecutive vertices have zero crossings. When a path is used, its two end segments cross once. Between two used paths, the parity of crossings of their end segments is the old crossing bit. Indeed the count modulo two is the number of endpoint comparisons won by the path whose new vertices come first. An interlacing is exactly an odd count. Thus the lifted sign differs from the permutation sign by a constant. Reordering the vertices changes a matching's sign bit only by the parity of that reordering and a linear contribution from the edges whose orientations reverse.

The six permutations in one A cell sum to zero over the binary field, including the affine constant coordinate. Exactly three have odd permutation sign. The sign cannot be affine on these six points. For any representing quadratic, the polar form on their difference space must therefore be nonzero. A nonzero alternating form has rank at least two. For different A cells every mixed second difference of the sign vanishes on the product. By bilinearity the difference spaces are pairwise orthogonal for the polar form. They have disjoint coordinate support, so the rank lower bounds add.

If at most $j$ exceptional edges can appear, at most $j$ A cells contain an exceptional edge ever used by the product. Otherwise choose one such edge per affected A cell and extend them simultaneously. Freeze those cells and all B choices. The exceptional set actually selected is now fixed. Its interactions with the remaining choices contribute at most a constant and a linear term. The unchanged cells still give the asserted $2(k-j)$ bound.

The conclusion applies to consequences valid for **every survivor** of the local tests. It does not apply to a proof of global optimality that excludes some survivors, or to a collection of different tests each handling a smaller family. On these particular graphs a positive answer is already easy by §3.

## 6. Covering the survivors by additive tests

The preceding lower bound uses one sign formula. One might try a polynomial number of branches, each of which fixes the total price, a fingerprint, some edge identities or many other statistics at once. A determinant bound still applies **if the branches must cover the product**.

Let $\mathcal P$ be the $6^k$ matchings in §3 with the B choices fixed. For a branch $b$, take any conjunction of equalities of integer edge sums, including arbitrary modular equalities. An edge sum is a constant plus $\sum_{e\in M}a_e$ for predetermined edge coefficients. This includes fixing an edge to zero or one. Let $F_b$ be **all** members of $\mathcal P$ satisfying these tests. Tests and orders may differ between branches. Suppose that on $F_b$ the sign bit is represented by a quadratic of polar rank $\rho_b$ on physical edge indicators.

**Cover bound.** If the sets $F_b$ cover $\mathcal P$, then

$$
\sum_b 2^{\rho_b/2} \ \ge\ (2/\sqrt{3})^k .
$$

For parity equalities alone the right side can be replaced by $(3/2)^k$. The number of equalities in a single branch need not be bounded. In particular a polynomial number of branches still requires rank linear in $k$ on at least one branch. Conversely, logarithmic ranks require exponentially many branches in $k$.

**Proof.** Sample $M$ uniformly from $\mathcal P$. For any unit complex edge phases $u_e$, the signed mean satisfies

$$
\left|\mathbb E\ (-1)^{Q(M)}\prod_{e\in M}u_e\right|
\le (\sqrt{3}/2)^k . \tag{1}
$$

By §5 reordering, the fixed choices and all affine sign shifts can be absorbed into phases and a unit constant. On each A cell divide out the phase product of all unused-path patterns. For the old edge $ij$ the ratio of the used and unused products is a unit entry $U_{ij}$. The six signed products average to $\det(U)/6$, up to a unit constant. The volume of three rows of length $\sqrt{3}$ is at most $3\sqrt{3}$, giving (1) by independence. For signs alone the determinant is an integer multiple of four, by subtracting the first row from the other two. Its magnitude is therefore at most four.

The indicator of an exact integer sum is an average of unit characters. Choose a modulus larger than every possible absolute deviation from its prescribed value and use the finite geometric sum. For a congruence take its own modulus. Multiplying the averages preserves total absolute coefficient weight at most one, irrespective of the number of tests. For parity tests all edge phases are signs.

A binary quadratic of polar rank $\rho_b$ has a sign expansion into linear sign characters of total absolute coefficient weight at most $2^{\rho_b/2}$. Indeed eliminate one alternating pivot pair at a time as in [the sign reduction](signed.md#2-reducing-the-crossing-sign-on-the-actual-layer). Each pair of linear forms gives four terms of absolute coefficient $1/2$. Linear and constant shifts have weight one.

Write $q_b$ for the representing quadratic. Agreement throughout the branch gives

$$
\Pr(M\in F_b)=
\mathbb E\left[\mathbf{1}_{F_b}(M)(-1)^{Q(M)+q_b(M)}\right]
\le 2^{\rho_b/2}(\sqrt{3}/2)^k.
$$

Sum over the cover. The same proof with sign phases gives the stronger parity bound.

**A few inequalities are allowed.** Over a cyclic group of order $N\ge2$ the indicator of an interval has Fourier coefficient absolute sum at most $2+\log N$, using natural logarithms. The constant coefficient is at most one. At frequency $j$ the geometric sum bound is $1/(N|\sin(\pi j/N)|)$, at most $1/(2\min(j,N-j))$. Summing over the two halves gives the claim. Choose $N$ large enough that the integer sum lies in a known interval of length less than $N$ and translate it before reducing. For each additional interval test multiply that branch's term on the left of the cover bound by $2+\log N$. Thus even a fixed number of inequalities on polynomial-bit integers per branch does not remove the exponential lower bound.

**Quantifiers matter.** This does not rule out locating a *single* nonempty fibre and ignoring the rest. Nor does it preclude nonlinear predicates, a proof needing only one surviving witness, or a nonvanishing argument requiring no pointwise sign representation. In particular a family of price tests need not cover all solutions. The calculation identifies the price paid for insisting on that stronger guarantee.

## 7. The sharp exponential rate for parity covers

Here is a matching upper bound up to a polynomial factor. Work on the product of $k$ copies of the six permutations alone, or on precisely its affine embedding $\mathcal P$. A **parity branch** is a conjunction of binary linear equalities with one affine sign correction valid on the entire resulting fibre. Overlaps are allowed. Let $T_k$ be the minimum number of such branches covering the product. Then

$$
(3/2)^k \le T_k \le \left\lceil (1+k\log 6)(3/2)^k \right\rceil .
$$

In particular the exponential rate is exactly $3/2$, also when each branch is allowed a quadratic of rank at most $o(k)$. This statement concerns covers and does not require computing an optimal one.

**Proof.** The lower bound is §6. For the upper bound, forbid one old edge in each cell. This is one parity equality per cell. On the four permutations avoiding edge $00$, permutation parity is exactly $x_{11}+x_{22}$ modulo two. Relabelling the rows and columns handles any forbidden edge, changing at most the constant. Summing over cells and using §5 gives one affine correction on the entire branch. Old edge bits can be read from the first segments of the corresponding paths.

Choose each forbidden edge independently and uniformly from the nine possibilities. Any fixed product member avoids them all with probability $(2/3)^k$. For $N$ independent branches the expected number of uncovered members is at most

$$
6^k \exp\left(-N(2/3)^k\right).
$$

At the displayed upper bound this is strictly below one, which proves existence. Equivalently one may greedily take a branch covering at least a $(2/3)^k$ fraction of the remaining points, by averaging. Neither argument gives a polynomial-time decision method. With a rank allowance $r_k=o(k)$, the lower bound changes by at most a factor $2^{-r_k/2}$ and the same upper bound still applies.

## 8. Reproduction

From this directory run the following commands with assertions enabled. These checks used CPython 3.13.17 on a CPU.

~~~sh
python3 -B trade_barrier.py 1
python3 -B trade_barrier.py 2
python3 -B trade_barrier.py 4
~~~

| $d$ | Vertices | Edges covered | Target | Two other verified counts | Target witnesses checked | Smallest internal difference |
| --- | ---: | ---: | ---: | --- | ---: | ---: |
| 1 | 864 | 1,296 | 117 | 108 and 119 | 105 | 12 |
| 2 | 3,024 | 4,536 | 396 | 378 and 398 | 366 | 20 |
| 4 | 11,232 | 16,848 | 1,440 | 1,404 and 1,442 | 1,374 | 36 |

Each test checks simplicity, the given bipartition, cubic degrees, absence of four-cycles and a cover by physical matchings at the requested target. It compares the six local permutations in one cell. The argument for distance to arbitrary global matches, connectivity and the rank bound is the paper proof above. No full matching search on these graphs was performed.
