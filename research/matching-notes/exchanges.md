# Common ridges, exchanges and a binary vector formulation

Consider two cyclic orders $A,B$ on $D=2m+1\ge3$ labels. Fix $1\le d\le m$. Call a $2d$-set a **facet** of an order if it has a perfect matching of cycle edges. Its runs of consecutive labels in that order must all be even, in which case the matching is unique. A facet of both orders is precisely the set of labels **omitted** in the [two-cycle problem](odd-cycles.md) with $k=D-2d$.

The first two results describe sets one label short of a solution. The third gives a separate reduction from Exact Matching by changing the way the two path forests are completed to cycles. The three results leave open deterministic polynomial-time decision at a prescribed layer.

## 1. Simultaneous spanning trees (§257)

For $|R|=2d-1$, write
$$
 C_A(R)=\{i\notin R : R\cup\{i\}\text{ is an }A\text{-facet}\},
$$
and define $C_B$ similarly. Call $R$ a **common ridge** when both sets are nonempty. In one order this requires exactly one odd run in $R$. Adding a single label to make all runs even must touch each odd run, and joining two odd runs by one label leaves an odd run. Conversely either outside neighbor of the unique odd run works, even when it joins that run to an even one. The two neighbors are distinct since at least two labels lie outside $R$. Thus each common ridge gives an edge on the labels for each of $A$ and $B$, the two completion pairs.

**Theorem.** One can find $D-1$ distinct common ridges whose completion pairs form a spanning tree on the labels in each order. The two trees use the same list of ridges. The algorithm runs in deterministic polynomial bit time. A single choice of weights works for all $d$, with separate lists for different $d$.

Even a prescribed label $p$ can be avoided when finding *one* ridge. Delete $p$ and superpose the unique path matchings in the two orders. This gives alternating even cycles, including doubled edges. Take whole cycles and then an odd number of consecutive vertices of the next cycle to reach $2d-1$. The two colors each leave one vertex unmatched in the segment, with its mate just outside. This proves nonemptiness in every layer.

A ridge is **successful** if $C_A(R)\cap C_B(R)\ne\varnothing$. Success somewhere is equivalent to a common facet by adding or deleting one label. Spanning alone cannot guarantee success. For $D=5,d=1$ the cyclic steps $1,2$ have no common adjacent pair.

### The gradient and its rank

Use $A,B$ also for skew adjacency matrices, with positive rational weights in the forward directions. For a full matrix $Y$ put
$$
 F(z,Y)=\sum_{j=0}^m z^j\!
 \sum_{|I|=|J|=2j}
 \operatorname{Pf}(A_I)\operatorname{Pf}(B_J)\det Y[I,J].
$$
Use increasing indices for submatrices. We have
$$
 F(z,Y)^2=\det(I-zAYBY^\top),\qquad F(0,Y)=1.
$$
Indeed summing over $J$ gives $\operatorname{Pf}((YBY^\top)_I)$ by expanding the $j$th exterior power of the two-form under $Y$. Expand the Pfaffian of
$$
 \begin{pmatrix}zA&I\\-I&-YBY^\top\end{pmatrix}
$$
and divide by its constant term. The identity links force the same internal index set on both sides. Simultaneous reordering puts it first with no sign change. The change in the sign of the remaining identity links is $(-1)^j$, canceled by the minus sign in the lower block. Squaring and taking the block determinant gives the identity.

Differentiate in **all entries** of $Y$ before setting $Y=X=\operatorname{diag}(x_i)$. Write $P(z)=F(z,X)=\sum c_j z^j$, $L=AXBX$, $x^R=\prod_{i\in R}x_i$, and $G_d=[z^d]\bigl(\nabla_Y F\bigr)|_{Y=X}$. Then
$$
 G_d=\sum_{|R|=2d-1} x^R a_R b_R^\top,\qquad
 G_d X=-\sum_{\ell=1}^d c_{d-\ell} L^\ell . \tag{1}
$$
Here $a_R(i)=\operatorname{Pf}(A_{(i,R)})$ with $i$ first and repetitions giving zero, and similarly for $b_R$. The first formula follows by cofactor expansion, with the two moves to first position accounting for the signs. For the second, the two occurrences of $Y$ in the determinant give equal contributions since $(I-zL)^{-1}A$ is skew. The gradient at $X$ is $-zP(I-zL)^{-1}AXB$. This formula also works with zero coordinates.

Uniqueness of the path matchings gives $\operatorname{supp}(a_R)=C_A(R)$. With labels starting at zero put $\alpha_i=(-1)^i\operatorname{Pf}(A_{\widehat i})$. These entries are nonzero, and $A\alpha=0$ by Pfaffian expansion with a repeated index. Expansion along the first row puts $a_R$ in $\operatorname{im} A$. Hence $\operatorname{diag}(\alpha)a_R$, when nonzero, is a multiple of the signed incidence column of $C_A(R)$. The analogous vector for $B$ uses $\beta$. Thus $\operatorname{rank}G_d\le D-1$. Distinct ridges have distinct monomials, so the symbolic diagonal detects exactly the possible common completions.

Over $K=\mathbb Q(x_0,\ldots,x_{D-1})$, $P$ is irreducible of degree $m$. Its leading coefficient
$$
 c_m=\sum_i\gamma_i\prod_{j\ne i} x_j,\qquad \gamma_i=\alpha_i\beta_i\ne0
$$
is irreducible. Inverting the variables in the Laurent ring gives a linear form times a unit, and no variable divides $c_m$ in the polynomial ring. Since $P$ is multiaffine in $x$, a factorization would partition the variables between factors. The leading coefficient forces one factor to contain all variables. A factor in $z$ alone would divide $P(z)|_{x=0}=1$. Apply Gauss's lemma.

Whenever $P$ is irreducible of degree $m$ and all coordinates are nonzero, $L$ has a simple zero eigenvalue and every other eigenvalue $\lambda$ has $1/\lambda$ of degree $m$. The polynomial in $L$ in (1) cannot vanish at $\lambda$, since that would give
$$
 \sum_{j=0}^{d-1}c_j\lambda^{-j}=0
$$
with constant term one and degree below $m$. Consequently every $G_d$ has rank $D-1$, without needing diagonalizability.

### Choosing integer weights

The symbolic argument alone leaves a specialization problem. The following procedure only needs univariate computations and rank tests.

1. Start with $x_i=1$ and retain just the two matchings avoiding $p$. In their $j$th alternating cycle of length $2h_j$ give one colored edge weight $2^{jh_j}$ and all other retained edges weight one. Temporarily set unused edges to zero. Only unions of whole cycles contribute, so $P=\prod_j(1\pm 2^{jh_j}z^{h_j})$. The signs factor by simultaneous reordering. Roots inside a factor are simple and different factors have different root moduli. Restore all unused edges at a common positive integer weight $u$. Try successive values until $P$ has degree $m$ and is squarefree. The product of the leading coefficient and the resultant with $P'$ has degree $O(D^2)$ in $u$ and is nonzero at zero.
2. Fix $i$, writing $g_i=\partial_{x_i}P$ and $g_{ih}=\partial_{x_i}\partial_{x_h}P$. While $\gcd(P,g_i)$ has positive degree, seek $h\ne i$ and $u\in\{1,\ldots,4m+4\}$ such that increasing $x_h$ by $u$ decreases that degree while keeping $P$ squarefree of degree $m$. To see why this works, take a common root $\rho$. Homogeneity gives $\sum_h x_h g_h(\rho)=2\rho P'(\rho)\ne0$, so some $h\ne i$ has $g_h(\rho)\ne0$. The updated pair is $P+u g_h,g_i+u g_{ih}$. Every common root lies among the roots of $g_i g_h-Pg_{ih}$, whose $z^{2m}$ coefficient is $\gamma_i\gamma_h\prod_{j\ne i,h}x_j^2\ne0$. Each of at most $2m$ candidates either persists for all $u$ or rules out at most one $u$. The root $\rho$ disappears for positive $u$. The leading coefficient times the resultant for squarefreeness rules out at most $2m$ further values by linearity of the coefficients in $u$. This proves progress without finding any roots.
3. After at most $m$ decreases, replacing $x_i$ by $x_i+y$ gives $P+y g_i$. This is primitive and linear in $y$ over $\mathbb Q[z]$, hence irreducible over $\mathbb Q(y)$ as a polynomial in $z$. Here $g_i\ne0$ follows from coprimality. The preceding rank argument applies. Choose conceptually one nonzero $(D-1)$-minor per layer. Their product has degree at most $m(D-1)$ in $y$ by multiaffinity of (1). Try $0,\ldots,m(D-1)$ and check all ranks directly. Irreducibility at the final integer is unnecessary.

The initial weights have $O(D^2)$ bits. Compute $P$ by the unit-constant square root of the determinant through degree $m$, the gradients by the resolvent formula, and the coordinate derivatives by finite differences. Powers through order $O(D)$ and minors have polynomial bit length by expanding products and bounding the number of terms. Integer subresultants or Sylvester matrix ranks suffice for the gcd degrees. The same minor bounds control exact elimination. All loops above have polynomial bounds.

### Extracting the trees

Fix $d$ and set $W=\operatorname{diag}(\alpha)G_d\operatorname{diag}(\beta)$. Start with an empty list of ridges. Apply the graphic matroid intersection algorithm to the two edge lists indexed by the current ridges. A common forest of size $D-1$ finishes the construction. Otherwise the [matroid intersection min-max theorem](https://math.mit.edu/~goemans/18433S15/matroid-intersect-notes.pdf#page=4) gives a partition of the list whose first part has left incidence span $U$ and whose second part has right incidence span $V$, with $\dim U+\dim V<D-1$.

Component indicators form bases of the two orthogonal complements. Some pair $u,v$ of these indicators has $u^\top Wv\ne0$ at the specialization. Otherwise $W$ would map $V^\perp$ into $U$, contradicting its rank. The scalar $f(x)=u^\top Wv$ is homogeneous multiaffine of degree $r=2d-1$. On the current support $S$ of $x$,
$$
 \sum_{i\in S} f(x|_{x_i=0})=(|S|-r)f(x)
$$
by counting each surviving monomial. As long as $|S|>r$, some coordinate can be zeroed preserving a nonzero value. What remains is one ridge whose left and right edges cross the respective component cuts. No record in either part of the partition can have that pair of edges. Add the ridge and repeat from the original specialization. This takes at most $\binom D2^2$ additions. It suffices to retain one representative per edge pair for this forest problem.

### Cancellation (§§258–259)

The specialization can lose the diagonal signal even on a positive instance. For cyclic steps $1,5$ on $13$ labels and all weights one, there are 26 common facets at $d=5$. The [signed calculation](archive/ultra_review_120.md) gives $P=1-13z^2+26z^4-13z^6$. The reciprocal is Eisenstein at $13$, hence all ranks are maximal. Translation makes the diagonal entries of $G_5$ equal and their sum is $10c_5=0$ by homogeneity. The [higher-order construction](archive/ridge_cancellation.md) and [review](archive/ultra_review_121.md) extend the warning to bounded-order derivatives in diagonal and cycle-edge weights at particular specializations. This leaves room for tests using several evaluations.

## 2. Connectivity by one-label exchanges (§264)

**Theorem.** Make a graph on all common ridges at a fixed $d$, joining distinct ridges if their union is a facet of either order. This graph is connected. From any unsuccessful ridge, if success is possible, a path to success exists even with the following restriction. Add a completion on one side and delete an odd-numbered position, counting from one, in the original odd run on the other side.

### A column uniqueness lemma

Set all cycle-edge weights to one and keep $x_i$ algebraically independent. Both skew matrices have kernel spanned by $\mathbf1$. Suppose a matrix $H$ over $K$ satisfies
$$
 H\mathbf1=0,\quad\mathbf1^\top H=0,\quad
 HXA\ \text{and}\ BXH\ \text{skew-symmetric},
 \qquad H e_i\ \text{independent of }x_i\ \text{for every }i.
$$
Then $H$ is a **rational constant** linear combination of $G_1,\ldots,G_m$.

Indeed (1) shows the $G_j$ satisfy the conditions. The skew relations use that $L^q A$ and $BX L^q X^{-1}$ are skew, and the outer products give the column condition. Temporarily omit the column condition and put $M=HX$. The skew relations imply
$$
 MA=AM^\top,\qquad ML=LM .
$$
The simple zero eigenspace of $L$ is spanned by $X^{-1}\mathbf1$ and killed by $M$. Both matrices map into its complementary invariant space $U=\operatorname{im}A=\mathbf1^\perp$. In an orthonormal basis adapted to $U$ (extending scalars if necessary), $A|_U$ is invertible. The identities $MA=AM^\top$ and $LA=AL^\top$ make the two restrictions self-adjoint for the alternating form with matrix $(A|_U)^{-1}$.

Over a splitting field the $m$ distinct nonzero eigenvalues of $L$ each have a two-dimensional generalized eigenspace, by separability of $P$ and the determinant identity. Different spaces are orthogonal. A power of $L-\lambda I$ killing one space can be moved across the form and is invertible on the other. Thus each space is nondegenerate. The commuting $M$ preserves each space, and a self-adjoint operator for a nondegenerate alternating form in dimension two is scalar by direct multiplication. This applies also to $L$. Hence the solution space before the column condition has dimension at most $m$ over $K$. The powers $L,\ldots,L^m$ are independent on $U$ by the distinct nonzero eigenvalues, so (1) gives a basis $G_1,\ldots,G_m$.

For each $i$ we have $Le_i\ne0$. The minimal polynomial of $L|_U$ is the monic reciprocal of $P$, irreducible of degree $m$. Hence it is also the minimal annihilator of $Le_i$, so $Le_i,\ldots,L^m e_i$ are independent. Equation (1) transfers independence to $G_1e_i,\ldots,G_me_i$. Write $H=\sum_j f_j G_j$. In column $i$ this full-column-rank system has coefficients and right side independent of $x_i$. Solving an invertible minor shows that each $f_j$ omits $x_i$. Doing this for every $i$ leaves $f_j\in\mathbb Q$.

### Applying the lemma to one component

For a connected component $\mathcal C$, take
$$
 H=\sum_{R\in\mathcal C} x^R a_R b_R^\top .
$$
The kernels and column condition hold term by term. In $BXH$ each contributing monomial $x^S$ comes from $R=S\setminus\{i\}$ with $a_R(i)\ne0$, so $S$ is an $A$-facet. All common ridges in $S$ are pairwise adjacent. Thus the coefficient is zero or the entire coefficient in $BXG_d$, in either case skew. The same argument for $HXA$ uses $B$-facets. The lemma and homogeneity give $H=qG_d$ for a constant $q$. Comparing one ridge monomial yields $q=1$, so the component contains every ridge.

For the restricted move add $i\in C_A(R)$ at an unsuccessful ridge. On side $B$, $i$ is away from the old odd run. This creates exactly two odd runs, the old one and the one containing $i$. Deleting an odd-numbered position in either run gives precisely the possible ridges inside this $A$-facet. The restricted moves connect deletions in opposite runs, forming a complete bipartite graph as long as we continue from unsuccessful states. A move within one part can be replaced by two via the other part, stopping early on success. Interchange the orders for the other type of facet. Applying this to a path up to first success proves the claim and also gives restricted connectivity on negative instances.

**Search limitation.** Connectivity bounds neither the number of states explored nor the time to find a successful one. Equal completion pairs can have different successor sets. The [15-label witness](archive/ultra_review_126.md) shows how keeping one representative can lose success. The FIFO example below also fails from a single starting ridge. The forest extraction in §1 uses only the two edges attached to a record, whereas a walk depends on the entire ridge.

## 3. A conjugate of a product of 3-cycles (§319)

**Theorem.** For odd $D$ let $T e_i=e_{i+1\bmod D}$ and let $P$ now denote the matrix of a permutation $p$ consisting solely of 3-cycles. Set $N=I+T$, $M=N^{-1}PN$. The problem
$$
 x\in\{0,1\}^D,\qquad \mathbf1^\top x=d,\qquad Mx\in\{0,1\}^D,
 \qquad 0<d<D/2
$$
is equivalent to general Exact Matching under deterministic polynomial-time reductions. The forward construction is bijective on solutions and may require the natural cycle $A$, $pA$ and $p^2A$ to be pairwise edge-disjoint.

### Degrees and the reverse reduction

For binary $x,y$, $PNx=Ny$ says that selecting edges $p(i)p(i+1)$ by $x_i$ and edges $i(i+1)$ by $y_i$ gives equal degrees at every label. Each side uses $d$ edges. Both degrees can be two. Keep the selected edges of $pA$ and the unselected edges of $A$, distinguishing parallel copies by origin. This is a 2-factor using $d$ edges from $pA$, and conversely.

To reduce back, give each physical edge two endpoint vertices joined by an edge, red just for edges from $pA$. At each label add two private vertices, each adjacent by blue edges to all four local endpoint vertices. Every perfect matching leaves two local positions for edges to other labels and thus specifies a 2-factor. Each factor has $2^D$ lifts by independently matching the two remaining positions to the private vertices. This direction preserves the decision answer.

The [degree-two counterexamples](archive/ultra_review_209.md) explain why simply imposing degree equality on an arbitrary pair of orders can give false positives for common facets. We instead change the encoding so the requested layer forces degrees at most one.

### Wiring three layers

Use the two forests $U,V$ on $h$ labels from [the block construction in §2](odd-cycles.md#2-encoding-a-graph-by-two-path-forests), identifying the two ends of each spoke. Here $h$ is odd, $U,V$ have no common edge and $V$ is a matching. For a source with $2n>0$ vertices, maximum degree $\Delta$ and red target $r$, take
$$
 q=\max(n+1,2\Delta+2),\quad h=2n(2q+1)+1,\quad
 t=(2q+2)n+2r,\quad d=t/2.
$$
Delete loops and retain parallel edge identities. Trivial cases such as the empty source, odd order, isolated vertices or invalid targets can be replaced by one blue edge with target zero or one according to the answer. Restore the empty matching in the trivial positive case.

Make three copies of the old labels in layers $a=0,1,2$, with layer subscripts modulo three. Put the forests $U,\varnothing,V$ respectively in the three layers of $A$, counting isolated vertices as paths. Let $b$ be the total number of paths and put
$$
 L=16(t+2),\quad H=bL,\quad h_a=3a.
$$
Add $E_{a,i},O_{a,i}$ with $i$ modulo $H$ in each layer. Let $p$ advance the layer of every old and new label, keeping its name within the layer. The old edges in $pA$ are therefore $V,U,\varnothing$.

In each layer form a cycle by reading $O_{a,i+h_a},E_{a,i}$ in increasing cyclic order of $i$. Give each path a globally distinct site $i$ from $0,L,\ldots,(b-1)L$. Replace the corresponding $O,E$ edge by that path between the same endpoints. Designate one site per layer. Redirect the edge from the last old vertex of each designated path to the designated $E$ of the next layer. This concatenates the three opened cycles into a single cycle $A$. Number its labels in order. We have $D=3h+6H$ odd and $d<D/2$.

**Short alternating walks.** Every nonempty cyclically alternating closed walk of length at most $t$ in $A,pA$ stays on the old labels of layer zero. Repetitions of vertices and edges are allowed.

* With all sites restored to their original new edges, a walk entirely on new labels stays in one layer. Orient it to start at $E$ along $A$. A pair of steps along $A,pA$ changes the index by $h_a-h_{a-1}+\epsilon$, where $\epsilon\in\{-1,0,1\}$. In each fixed layer these increments have constant sign and magnitude from two to seven. Lifting the changes to integers gives a nonzero multiple of $H$ on return. The length is at least $2H/7>t+1$.
* In a fixed physical layer the two colors use sites from different source layers, with distinct base indices. Each new vertex has at most one link to an old vertex. Even after redirection the two new ends of each removed edge stay in the same layer and their links have the same color. Ends of distinct sites are at circular index distance at least $L-6$.
* In a mixed walk consider a segment between old vertices whose interior is nonempty and entirely new. Between different sites each new step moves at most seven, giving more than $t$ steps. At the same site the two links have the same color, so the number of intervening new steps is odd. They switch between $E,O$, hence the two new ends are distinct. Closing by the removed edge gives a shorter all-new alternating closed walk, already excluded.

On old labels alone the two colors coexist only in layer zero. The same construction gives disjoint edges for $A,pA$ by the disjointness of $U,V$, the distinct attachment sites and the distinct new-edge offsets. Applying $p$ twice yields pairwise disjointness of all three cycles.

**Recovering the matching.** Equal selected degrees allow pairing the two colors' half-edges at each label, partitioning the selected edges into alternating closed trails. The total length is $2d=t$, so only $U,V$ in layer zero occur. As $V$ is a matching, both selected degrees are at most one. These edges give an ordinary matching on each side of exactly the same set of $t$ omitted labels. All other labels can use spokes.

Recall why this determines a source solution. In each block, internal edges cover one even and one odd index. The selected external $U$ edges use even indices, as does the single possible external $V$ edge at the block tail. Comparing even minus odd counts forces either no external edges or one of each. In the latter case the unique internal path runs from the selected port $2q-2a$ to the tail. Since the two endpoint parameters of source edge $e$ sum to $q+c_e$ for red bit $c_e$, the total omission count for the resulting matching $J$ is
$$
 (2q+2)|J|+2\sum_{e\in J} c_e.
$$
If $|J|<n$ this is at most $(2q+4)(n-1)<(2q+2)n$. Thus the target forces a perfect matching with exactly $r$ red edges. Conversely such a matching fixes all ports, paired tails and internal paths, giving one $x$. The unique $y=Mx$ recovers the same pair of edge sets. The bound $b\le3h$ gives $D=O(h(t+2))$, polynomial here since $t$ is polynomially bounded. The short-walk guarantee is limited to the cutoff.

### Algebraic checks and the small-field variant (§320)

Conjugation gives $M^3=I$ and $\det M=1$. Its row and column sums are one. The alternating sum $N^{-1}=\frac12\sum_{j=0}^{D-1}(-T)^j$ shows that $M,M^{-1}$ have entries in $\{0,1,-1\}$, since each column of $PN$ or $P^{-1}N$ has two ones. The recurrence $y_{i-1}+y_i=(PNx)_i$ evaluates $Mx$ in linear arithmetic work.

For a square minor with rows $R$ and columns $C$, replace columns $R$ of $N$ by columns $C$ of $PN$. Dividing its determinant by $\det N=2$ gives the minor up to sign by expansion after multiplying by $N^{-1}$. This is an unsigned incidence matrix. Nonsingularity requires equal numbers of edges and vertices in each component. Peeling leaves reduces each to a cycle, contributing zero for even length and absolute value two for odd length. With $c$ components a nonzero minor therefore has absolute value $2^{c-1}$.

For binary $x$ and $y=Mx$, the equality
$$
 x^\top(M^\top M-I)x=\sum_j y_j(y_j-1)\ge0
$$
follows from integrality and the column sums. Equality holds exactly for binary $y$. This inequality is on binary inputs. For $s=\mathbf1-2x$, one may equivalently require every coordinate of $Ms$ to be nonzero modulo three. In that case choose the unique sign vector $v$ congruent to $Ms$ modulo three. Both $Nv$ and $PNs$ lie coordinatewise in $\{-2,0,2\}$, whose residues are distinct. Thus $Nv=PNs$ over the integers and $v=Ms$. The [small-field note](archive/cube_fields.md) and [review](archive/ultra_review_211.md) explain why imposing the inverse condition too can lose solutions. Finding the prescribed-weight vector remains open.

## 4. Reproduction and source notes

From this note's directory run the following with CPython 3.11 and the standard library. Keep assertions enabled. The archived [matrix implementation](archive/third_turn.py) imports [the original forest module](archive/odd_permutation.py). Its interface differs from the [standalone two-cycle implementation](odd_cycles.py). It builds the forward reduction and translates witnesses both ways. The general 2-factor gadget above is a proof of the reverse reduction.

```sh
cd archive
python3.11 -B check_paired_ridges.py
python3.11 -B check_ridge_walk.py
python3.11 -B check_third_turn.py
```

The following are finite checks, rerun with CPython 3.11.15.

* [Paired trees](archive/check_paired_ridges.py) checked 410 orders, 1,273 layers and 8,158 paired tree edges. This covers second orders up to rotation and reversal through seven labels and seeded samples at 9, 11, 13 and 15. See the [proof](archive/paired_ridges.md), [implementation](archive/paired_ridges.py) and [review](archive/ultra_review_120.md).
* [Exchange walks](archive/check_ridge_walk.py) covered second orders up to rotation and reversal and every layer through nine labels, then 80 seeded orders per layer at 11 and 13. At nine labels the check covered 80,640 layers and 2,903,040 ridges. See the [proof](archive/ridge_connect.md), [search](archive/ridge_walk.py) and [review](archive/ultra_review_126.md).
* [Three layers](archive/check_third_turn.py) checked 30,360 minors at orders three and five, 26,008 binary inputs across orders 3, 5, 7, 9 and 15, 60 padded forest pairs and seven witness round trips. Some algebra checks use arbitrary permutations. See the [proof](archive/third_turn.md) and [review](archive/ultra_review_210.md).

For the single-source FIFO counterexample run this inside `archive/`.

```sh
python3.11 -B - <<'PY'
from odd_permutation import close_forests
from ridge_walk import walk
F = [(0, 1), (2, 3), (4, 5)]
A, B = close_forests(7, F, F, 6)
print(len(A), walk(A, B, 3, merge=True))
print(walk(A, B, 3))
PY
```

The two lines returned were

```text
519 (None, None, 3245)
((0, 1, 2, 3, 4, 5), 50, 12054)
```

The two identical forests permit common adjacencies here. Their only common six-label matching uses all three edges, and the completion preserves every solution through six omissions. The merged walk exhausts 3,245 keys. Tracking entire ridges finds that unique facet after 50 exchanges.
