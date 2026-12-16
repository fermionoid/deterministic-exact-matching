# A separator from a long shortest augmenting path

> **Research draft · Awaiting independent review**
>
> This lemma is part of our approach to [Chao Xu's Problem 1](https://chaoxu.prof/pages/open-problems.html). Its use in [the general-graph argument](general-search.md) gives a proposed subexponential bound. The polynomial-time problem remains open.

[Paper](output/pdf/general-search.pdf) · [Adaptive version used by the search](#8-charging-each-size-scale-across-all-restarts) · [Lean proof](Separator/Adaptive.lean) · [Uniform version](Separator/Theorem.lean) · [Proof checker](verify_separator.py) · [Enumeration checks](verify_augment.py)

Sections 1–7 give the uniform estimate. Section 8 shortens the required augmentation length from order $aL^3$ to order $aL^2$ by letting the price of a split depend on its size.

## 1. Statement

Let $H$ have even order $m\le n$, a perfect matching, and a specified matching $N$ leaving exactly two vertices $r,s$ exposed. Use the number of edges outside $N$ as length for augmenting paths. Thus an augmenting path of length $b$ in this convention has $2b-1$ edges. All paths are simple. Use the same convention for an even alternating path starting at a root with a nonmatching edge and ending with a matching edge. The empty path at a root is allowed. Parallel edges are harmless.

Take an integer $a\ge4$. Put

$$
L=\lceil\log_2(2n)\rceil,\quad
T=256aL^2,\qquad R=4(L+1)(T+1).
$$

**Lemma.** Suppose every $N$-augmenting path has length greater than $R$. There is a partition of $V(H)$ into $X$, a remainder $F$, and nonempty parts $C_i$, such that every edge leaving a $C_i$ goes to $X$. Let $b$ count the odd parts $C_i$, and set

$$
\mu=\min\{m/2,\ m-|F|,\ m-\max_i |C_i|\}
$$

with maximum zero for an empty list. Then

$$
\mu\ge a/6,\qquad 0\le |X|-b\le 12\mu/a-2. \tag{1}
$$

The parts need not be connected in the original graph. The normalization by $\mu$ matters. If almost the entire graph lies in one part, the cost allowance is measured against the vertices outside that part.

We prove the lemma by temporarily adding edges for the analysis. All properties of the partition in the statement persist on removing the added edges.

## 2. Short exposure paths and adding a clique

Write $\lambda$ for the current shortest augmenting length. It is finite since the current graph has a perfect matching. Let $d(x)$ be the least length of an even alternating path from either exposed root to $x$. Such a path avoids the other root. Write $S_t=\{x:d(x)\le t\}$.

**Claim.** If $\lambda>2t+1$ and $C$ is connected in the graph induced by $S_t$, we may add all missing edges inside $C$, keeping $N$ fixed. The new shortest augmenting length is at least $\lambda-2t$.

### A proof by exchanging paths

For any even set $U$ let $c(U)$ be the minimum number of edges outside $N$ in a perfect matching of $H-U$, with infinity for infeasibility. Abbreviate $c(\{x,y\})$ by $c_{xy}$. We have $c(\varnothing)=\lambda$ and

$$ d(x)=\min_{\rho\in\{r,s\}\setminus\{x\}} c_{\rho x}. $$

Indeed compare an optimal matching with $N$ by symmetric difference. The first case calls for one augmentation and the second for an even alternating path from the other root. Extra cycles may be discarded. At a root the second formula uses $c_{rs}=0$.

For distinct $x,y\in S_t$ define

$$ b(x,y)=c_{xy}-d(x)-d(y). $$

We claim that for any three distinct vertices of $S_t$,

$$
 b(x,z)\ \ge\ \min\{b(x,y),b(y,z),\lambda-2t\}. \tag{*}
$$

Suppose $c_{xz}$ is finite and take a root $\rho$ with $c_{y\rho}=d(y)$. If $\rho=x$, then $b(x,y)=0$ and $b(x,z)\ge0$, and similarly when $\rho=z$. Otherwise superpose minimum matchings on $H-\{x,z\}$ and $H-\{y,\rho\}$. Their symmetric difference has two alternating paths with these four endpoints. Exchanging the two matchings along one path preserves total cost and gives one of three possibilities for the two deletion sets.

| Deletions after exchange | Lower bound on $c_{xz}+d(y)$ |
| --- | --- |
| $\{x,y\},\{z,\rho\}$ | $c_{xy}+d(z)$ |
| $\{z,y\},\{x,\rho\}$ | $c_{zy}+d(x)$ |
| $\varnothing,\{x,y,z,\rho\}$ | $\lambda+\min(d(x),d(y),d(z))$ |

For the third row, compare the matching with four deletions to $N$. If the other root is among $x,y,z$, the minimum is zero. Otherwise the other root starts a path that must end at one of those three vertices. This is an even alternating path because the root is exposed by $N$ and the far endpoint is exposed by the matching with four deletions. It costs at least the indicated minimum. Subtracting $d(x)+d(y)+d(z)$ from the table proves (*) since the two largest distances sum to at most $2t$.

For an existing edge $xy$, reinstating it shows $c_{xy}\ge\lambda-1$, so $b(x,y)\ge\lambda-1-2t$. Apply (*) repeatedly on a simple path inside $C$. This lower bound propagates without loss, and $c_{xy}\ge b(x,y)$ gives the same bound for every proposed new edge. The shortcut argument below finishes the proof.

### A second proof by Pfaffian minors

Adjoin leaves $\alpha,\beta$ adjacent just to $r,s$, respectively. Give the resulting perfect matching $\widehat N=N\cup\{\alpha r,\beta s\}$ weight zero on each of its edges, and all other edges weight one. Make a skew-symmetric Tutte matrix $A$ by putting $x_e z^{w_e}$ in one orientation and its negative in the reverse, summing over parallel edges. Use independent edge variables and the field of rational functions in them over the rationals. Write $\nu$ for the least power of $z$ in a Laurent series, with $\nu(0)=+\infty$.

For a principal submatrix the Pfaffian valuation is the minimum matching weight on its vertices. Distinct matchings have distinct monomials. In particular $\nu(\operatorname{pf} A)=0$, so $K=A^{-1}$ exists and its entries have nonnegative valuations. For any even index set $I$ of size two or four,

$$
\operatorname{pf}(K[I])=\pm\frac{\operatorname{pf}(A[V\setminus I])}{\operatorname{pf}(A)}.
\tag{2}
$$

Here $V$ includes the leaves. To see this, the ordinary complementary minor identity for the determinant of an inverse gives the equality of the squares, since determinants of even skew matrices are squares of Pfaffians. The sign will not matter.

Comparing matchings by symmetric difference with $\widehat N$ gives

$$
\nu(K_{\alpha\beta})=\lambda,\qquad
\min\{\nu(K_{\alpha x}),\nu(K_{\beta x})\}=d(x).
$$

Indeed deleting both leaves calls for a perfect matching on the original graph. Its difference with $N$ contains an augmenting path and optional alternating cycles of nonnegative weight. Deleting $\alpha,x$ instead forces $\beta s$ when feasible and leaves the even alternating path from $r$ to $x$. Deleting $\beta,x$ interchanges the roles.

For $x$ in $S_t$ form the column $v_x=(K_{\alpha x},K_{\beta x})^\top$. For each existing edge $xy$ inside this set,

$$
\nu(\det(v_x,v_y))\ge \lambda-1.
$$

In fact the four-index Pfaffian in (2) is $K_{\alpha\beta}K_{xy}-\det(v_x,v_y)$ in the displayed index order. Deleting both leaves and $x,y$ has minimum weight at least $\lambda-1$, since adding $xy$ costs at most one. The first product has valuation at least $\lambda$.

Normalize the columns to $u_x=z^{-d(x)}v_x$. Both entries are power series and at least one is a unit. Adjacent normalized columns have determinant divisible by $z^{\lambda-1-2t}$. The condition passes along any path **without further loss**. For three columns $u,v,w$ use

$$
v\det(u,w)=u\det(v,w)+w\det(u,v).
$$

One coordinate of the middle column is a unit. It follows that all pairs of columns in $C$ have the same divisibility, and so do the unnormalized columns. By (2) again, for any $x,y$ in $C$ the minimum cost on the old graph with $x,y$ deleted is at least $\lambda-1-2t$.

### Completing the argument in both proofs

In the graph with the clique added, a shortest augmenting path uses at most one new edge. Otherwise join the outer endpoint just before its first new edge directly to the inner endpoint just after its last new edge. The endpoints are distinct and this edge is outside $N$, since the first endpoint is a root or is matched to the preceding vertex. This gives a shorter augmenting path. If one new edge $xy$ is used, flipping the path gives a perfect matching with that edge. Removing it costs one unit of the matching weight and leaves a matching on the old graph with $x,y$ deleted. This proves the claim.

## 3. Counting the layers outside a previous clique

Initially take $K_0=\varnothing$. At a later stage $K_0$ is a clique from the previous application of Section 2. It need not be closed under mates. Put $W=m-|K_0|$. Throughout the construction we will have $\lambda>2T+1$, so $W>0$ since in a complete graph the roots can be matched directly. This inequality also implies $T+1\le n$.

For $0\le t\le T-5$ put

$$
s_t=|S_t|,\quad m_t=\min(s_t,W),\qquad Y_t=S_{t+5}\setminus S_t.
$$

We keep nearly all these indices. First exclude those with $s_{t+5}>2s_t$. In each residue class modulo five, at most $L$ such doublings occur. For the second exclusion, at most $2W$ vertices are outside $K_0$ or have a mate outside it. Apart from one possible exception, all vertices matched inside the clique that are reached arrive in two consecutive distance levels.

Indeed, take a shortest even alternating path to any vertex of $K_0$ and write $j$ for its length. No pair internal to the clique can have occurred earlier on this path, since such a pair gives an earlier even position there. If the last pair is internal, the final vertex is reached at $j$ but its mate can be exceptional. Every other internal pair is reachable in both orientations by level $j+1$, taking a clique edge followed by that matching edge. This also works when the first vertex is already in the clique. If the clique is never reached there are no such arrivals.

Exclude at most ten indices for which $(t,t+5]$ contains one of these two levels. Write $I$ for all surviving indices. In particular $|I|\ge T-4-5L-10\ge T/2$. We have

$$
\sum_{t\in I}\frac{|Y_t|}{m_t}\le 10\ln n+25. \tag{3}
$$

For indices with denominator $s_t$, use $(s_{t+5}-s_t)/s_t\le2\ln(s_{t+5}/s_t)$ and telescope separately in each residue class. For denominator $W$ at most $2W+3$ vertices can still arrive in these windows, allowing the two roots and the possible exception. Each vertex belongs to at most five windows, giving $5(2W+3)/W\le25$.

## 4. A matching close to maximum inside the reached set

For each $t\in I$ set aside the endpoints $B_t$ of every $N$-edge touching $Y_t$, so $|B_t|\le2|Y_t|$. No root is set aside. For this index let

- $D=S_t\setminus B_t$,
- $A$ consist of the vertices outside $D$ matched to $D$,
- $F$ consist of all vertices outside $B_t\cup D\cup A$.

No edge joins $D$ to $F$. Indeed for a vertex reached by an even path of length at most $t$, a neighbor off the path which is matched can be followed by its matching edge to reach its mate at distance at most $t+1$. A neighbor already on the path either occurs at an even position or is matched to such a vertex. Both roots are already reached. These observations and the removal of the layer give the assertion.

Every vertex of $A$ has distance greater than $t+5$. The matching restricted to $D$ leaves $|A|+2$ vertices exposed there, the two roots and the inside partners of $A$.

**Claim.** For every augmenting path $Q$ of length $b'$ for the restricted matching in $D$, every vertex $v$ of $Q$ satisfies

$$d(v)+b'>t+5.$$

If the path has a root as an endpoint, it either augments globally or can be extended by one matching edge to reach $A$. Thus $b'>t+5$ in that case. Otherwise extend $Q$ at both ends by the matching edges to $A$, obtaining a chain beginning and ending with matching edges. Take a shortest even path from a root to $v$. At its first encounter with a matched pair on the chain traverse that pair to its even endpoint, as the path already does. Follow the chain in the direction starting with a nonmatching edge, or stop if already at an end. This reaches a vertex of $A$ at distance at most $d(v)+b'$. The prefix before the first encountered pair avoids the chain, so the concatenation is simple. This proves the claim.

Let $k_t$ be the shortfall of $N[D]$ from maximum matching size on $D$. Comparing with a maximum matching gives $k_t$ vertex-disjoint augmenting paths. Shorten each within its own vertices until no further shortening is possible there. Each path has length $b'\ge6$. Of its $b'-1$ matching edges at most two are entirely within $K_0$. If there are three or more, join the even endpoint immediately after the first internal pair to the odd endpoint just before the last internal pair by a clique edge. This skips at least one matched pair and strictly shortens the path.

Thus at least $b'-3\ge b'/2$ vertices of this path are outside the clique. Each contributes at least $1/b'$ to the sum below, by the claim. The disjointness gives

$$
k_t\le 2\sum_{v\in S_t\setminus K_0}\frac{1}{1+t-d(v)}.
$$

Writing $H_j=\sum_{i=1}^j 1/i$, we obtain

$$
\sum_{t\in I}\frac{k_t}{m_t}
\le 2H_{T+1}\sum_{v\in S_{T-5}\setminus K_0}\frac1{m_{d(v)}}
\le 2H_n^2\le 8L^2. \tag{4}
$$

Indeed $m_t$ is nondecreasing. In order of nondecreasing $d(v)$ outside the clique, the $i$-th such vertex has $s_{d(v)}\ge i$ and $W\ge i$. The harmonic estimate avoids having to choose a layer of width growing with $a$.

By (3) and (4) some surviving index satisfies

$$
\frac{|B_t|+2k_t}{m_t}\le
\frac{20\ln n+50+16L^2}{|I|}\le\frac{6}{a}.
$$

Fix this index and write $B=B_t$, $k=k_t$, $u_0=m_t$. Use $D,A,F$ for its associated sets.

## 5. The partition or a larger clique

By the [Tutte–Berge formula](https://math.mit.edu/~goemans/18438F09/lec3.pdf#page=1) choose $U\subseteq D$ such that the number $b$ of odd components of the current graph on $D\setminus U$ satisfies

$$
b-|U|=|A|+2-2k.
$$

Use all components on $D\setminus U$, including the even ones, as the parts $C_i$. Set $X=A\cup U\cup B$. There are no edges from these parts to $F$ or to each other. The current graph has a perfect matching. Each odd part requires at least one vertex of $X$, so

$$
0\le |X|-b=|B|+2k-2\le 6u_0/a-2. \tag{5}
$$

If every $C_i$ has size at most $m-W/2$, finish. We have $m-|F|\ge |S_t|$ because the set-aside endpoints are included in $X$. Hence $\mu\ge u_0/2$. Equation (5) proves (1).

Otherwise make the unique larger $C_i$ a clique using Section 2. It is connected within $S_t$. Its complement has size less than $W/2$. Keep the added edges and restart Section 3 with that clique as $K_0$. There can be at most $L$ such additions. They lower the shortest augmenting length by at most $2LT$ in total, leaving it above $2T+1$ as required. Thus the process finishes. When all artificial edges are removed, the partition still satisfies the lemma.

## 6. Finite checks

Run `python3 -B verify_augment.py --full` with NetworkX 3.x installed. The check does not use a numerical Tutte matrix. It computes shortest alternating paths by direct enumeration and compares them with minimum weights computed by pairing vertices on subsets. It considers all 8,192 simple graphs on six vertices containing two specified matching edges, of which 7,342 have a perfect matching. The remaining 14,400 inputs start from a fixed augmenting path and add edges and sometimes extra matched pairs.

On the 21,742 eligible inputs, the two length calculations agreed. For each tested nontrivial completion the program checked every absent pair in the reached component and recomputed the shortest length with **all** missing edges added. Of 1,612 completions, 1,303 made the augmentation shorter. Every new length respected Section 2. Different radii can give the same added edges. The layer checks also test the internal matching shortfall and the partition identity before and after sampled completions.

One small example starts with the path $0,1,\ldots,13$, edges $06$, $02$ and $25$, and matching $12,34,56,78,(9,10),(11,12)$. Completing the component $\{0,1,2,5\}$ in $S_1$ adds a shortcut $05$ and lowers the shortest length from six to five. See Figure 1 in the [paper](output/pdf/general-search.pdf).

These computations test intermediate statements. Their graph sizes are well below what would be needed to instantiate the large threshold in the full lemma.

## 7. Exactly what Lean checks

[`CliqueCompletion.clique`](CliqueCompletion.lean) proves the matching-cost form of the claim in Section 2 for all finite simple undirected graphs. It needs only Lean's `Init`. In a multigraph one may merge parallel edges, keeping the edge of $N$ when present, since all other copies cost one.

- A graph contains a list of vertices without duplicates, a proof that every vertex is on that list and a symmetric edge relation. A matching is an involution that sends each vertex to a neighbor or fixes it. A fixed vertex is an exposed vertex.
- The reference `b` is a legal matching with exactly two exposed roots `r,s`. Each matched vertex whose partner differs from its reference partner contributes one unit. Thus the formal cost is **twice** the number of nonreference matched edges.
- The premise `lower` states that every old perfect matching has cost at least $2L$. The premise `connect` requires walks inside $C$ between every pair of its vertices. The premise `reach` requires a matching costing at most $2t$ that leaves exactly $x$ and a distinct root exposed, for each $x$ in $C$. The case of a root uses the reference matching.
- The conclusion is $2L\le\operatorname{cost}(P)+4t$ for every perfect matching $P$ in the graph after all missing edges of $C$ are added.

The formal proof constructs the alternating exchange in `trace` and `move`, obtains the four-deletion bound in `four` and propagates the inequality in `trans`. At the end it removes all added edges of a new perfect matching. The resulting matching has holes only in $C$. By `compress`, exchanging with the reference on at most two alternating paths gives either a perfect matching or one exposing two vertices in $C$, with no greater cost. If any edge was removed, at least two incidence units were saved. This replaces the shortcut step in the written proof.

### The full separator estimate

[`Separator.longSeparator`](Separator/Theorem.lean) proves the matching-cost form of Section 1, including the construction of odd parts. No graph theory library or external matching theorem is assumed.

The inputs are a finite graph on $m$ vertices, integers $a\ge4$ and $L\ge1$ with $m\le2^L$, a matching $N$ exposing precisely $r,s$, the existence of a perfect matching, and

$$
  |P\setminus N|>4(L+1)(256aL^2+1)\quad\text{for every perfect matching }P.
$$

The expression in Lean has a factor of two on both sides because it counts vertices. The usual symmetric-difference argument identifies the minimum of $|P\setminus N|$ with the shortest augmenting length. The algorithm can use this minimum directly. In the prefix a completion with the preferred edge restored differs on at most one more edge. In the suffix a perfect matching using at most $R$ edges outside the open matching adds at most $R$ edges and drops at most $R-1$.

The hypothesis can hold. On the path with $2^{32}$ vertices take $N$ to consist of the even-indexed edges, numbering edges from one. The unique perfect matching consists of all odd-indexed edges. It costs $2^{31}$ nonreference edges, above $151{,}658{,}632$ for $a=4,L=33$. This is a count by the path formula, without constructing that graph in memory.

The conclusion gives an integer $u$ and sets $X,R_0,Z$. The $C_i$ are the components induced by $R_0$, called `R` in the code. They are odd and factor-critical, so deleting any one vertex in a component leaves a perfect matching there. Each component has a unique representative in $Z$. An edge leaving a component goes to $X$. Put $F=V(H)\setminus(X\cup R_0)$ and $b=|Z|$. The verified inequalities are

$$
 a\le3u,\quad u\le m,\quad u\le m-|F|,\quad
 u\le2(m-|C_i|)\text{ for each }i,
$$

$$
 b\le |X|,\qquad a(|X|+2)\le ab+6u.
$$

Thus $u\le2\mu$ and Section 1 follows, with the extra factor-critical property.

| Part of the proof | Lean modules |
| --- | --- |
| Exchange paths and the cost after completing a clique | [CliqueCompletion](CliqueCompletion.lean) |
| Finite sums, a dyadic substitute for reciprocal weights and layer averaging | [Counts](Separator/Counts.lean) · [Weights](Separator/Weights.lean) · [Averaging](Separator/Averaging.lean) |
| Cheap exposures and the cost of reaching a neighbor | [Exposure](Separator/Exposure.lean) · [Pieces](Separator/Pieces.lean) |
| Minimal augmentable sets, first contact and the matching shortfall | [Segment](Separator/Segment.lean) · [Contact](Separator/Contact.lean) · [Deficiency](Separator/Deficiency.lean) |
| Forming a layer and repeating with the larger clique | [Layer](Separator/Layer.lean) · [Main](Separator/Main.lean) |
| Removing vertices until every remaining vertex is exposable in a maximum matching, then proving one hole per component | [Barrier](Separator/Barrier.lean) · [Odd](Separator/Odd.lean) · [Theorem](Separator/Theorem.lean) |

The formal proof takes the partition into odd components **after** removing all artificial edges. For averaging, it replaces the harmonic sums by

$$
w_L(j)=\sum_{k=0}^L 2^{L-k}\mathbf 1_{j\le 2^k}.
$$

It uses $2j w_L(j)\ge2^L$ for $1\le j\le 2^L$ and a bound of $(L+1)2^L$ on the sum over distinct positive ranks. Section 4's ordered paths are replaced by minimal vertex sets on which two newly available holes can be covered. These differences give a second derivation of the same separator bound.

### Replaying the proof

Use Lean 4.37.0 on the path. The second command builds all modules in a fresh temporary directory. The third also requires the four proof replay tools.

~~~sh
python3 -B verify_clique.py
python3 -B verify_separator.py
python3 -B verify_separator.py --full
~~~

The [driver](verify_separator.py) compiles from source with warnings treated as errors and audits the axiom reports. The proof export was accepted by `leanchecker`, `leanchecker-paranoid`, Lean4Lean and Nanoda. Only `propext`, `Classical.choice` and `Quot.sound` occur in the axiom reports.

**Scope.** This theorem uses matching costs directly. A [further formal proof](recovery.md) applies it to the choice of pins and the correctness of the abstract search on simple graphs. The concrete solver for the resulting pieces and the running time remain outside the formal claims. The checks are internal to this project.

## 8. Charging each size scale across all restarts

**Adaptive separator.** Keep the assumptions on $H,N$ and $m$. Write $L=\lceil\log_2(2n)\rceil$ and now assume $a\ge4(L+1)$. Suppose the shortest augmentation has length greater than

$$R_* = 512a(L+1)^2.$$

There is a partition as in Section 1, and there are integers $0\le g\le L$, $u>0$ with $2^g u\le m$. Write $\alpha=\lfloor a/(g+1)\rfloor$. The partition satisfies

$$
u\le 2\mu,\qquad \alpha\le3u,\qquad
0\le |X|-b\le6u/\alpha-2. \tag{6}
$$

Smaller splits can have a greater price per separated vertex. [Section 3 of the search proof](general-search.md#3-what-a-long-augmentation-buys) shows how to pay this price by the decrease in the logarithm of component size.

### The total radius

Start with no clique. At stage $j$, starting with $j=0$, the complement of the previous clique has size $0<W\le m/2^j$. Use

$$
Q_g=\left\lfloor\frac{80a(L+1)}{g+1}\right\rfloor,\qquad
A_j=\sum_{g=j}^L Q_g,\qquad T_j=2A_j+20.
$$

The point of this allocation is the following sum.

$$
\sum_{j=0}^L A_j=\sum_{g=0}^L(g+1)Q_g\le80a(L+1)^2.
$$

In particular $1+\sum_{j=0}^L 2(T_j+1)\le R_*$. Completing a clique at stage $j$ costs at most $2T_j$ in shortest length. Thus throughout that stage $\lambda>2T_j+1$, justifying Sections 2–4 with $T_j$ in place of $T$. The complement stays nonempty because the roots cannot be adjacent.

### How many radii can fail at one scale?

Use the same sets $S_t,Y_t,B_t$ and the deficit $k_t$ of Section 4. Exclude only the windows containing either of the two exceptional levels from Section 3. At least $A_j+1$ indices $0\le t\le T_j-5$ survive. For each, classify the *later* mass $u'=m_{t+5}$ by its unique scale

$$2^g u'\le m < 2^{g+1}u'.$$

Necessarily $j\le g\le L$. Fix this $g$ and put $b_0=\lfloor m/2^g\rfloor$, so $b_0/2<u'\le b_0$. Look at the last surviving index of this class, if any. By that window's end at most $b_0$ vertices outside the previous clique have been reached. Indeed, either $W\le b_0$ or the entire ball has size at most $b_0$. Similarly at most $5b_0$ distinct vertices occur in the windows of this class. When $W\le b_0$, use the at most $2W+3$ possible arrivals outside the two exceptional levels. Otherwise use the whole ball.

Each such arrival belongs to at most five windows. Each reached vertex outside the clique contributes at most $2H_{T_j+1}$ to the sum of the deficits by Section 4. We obtain

$$
\sum_{t\text{ in class }g} (2|Y_t|+2k_t)
\le (50+4H_{T_j+1}) b_0\le 80(L+1)b_0.
$$

Here $T_j+1\le n$ follows from the existence of a perfect completion and the lower bound on $\lambda$. A failed index has

$$
a(2|Y_t|+2k_t)>3(g+1)u'.
$$

Since $3u'>b_0$, there are at most $Q_g$ failures in this class. Across the whole stage there are at most $A_j$ failures. This proves that a successful index exists.

### Converting the index to the partition

For a successful index $\alpha(2|Y_t|+2k_t)\le3u'$. As $\alpha\ge4$, this gives $2|Y_t|\le u'$. Thus $u=m_t\ge u'-|Y_t|\ge u'/2$ and $2^g u\le m$. Now

$$
\alpha (|B_t|+2k_t)\le6u.
$$

Apply Section 5 with this inequality. If every part has size at most $m-u/2$, we have $2\mu\ge u$ and (6) follows. Otherwise complete a connected part of larger size to a clique. The next complement has fewer than $u/2\le W/2$ vertices. This gives the stage invariant and prevents a stage beyond $L$. All added edges can be removed at the end.

The [Lean proof](Separator/Adaptive.lean) uses [the total radius](Separator/Scales.lean), [the contribution of one class](Separator/Buckets.lean) and [selection of a successful index](Separator/Profile.lean). It uses the integer dyadic upper bounds on reciprocal sums from Section 7. It also enforces the balance condition for every connected subset before decomposing into odd parts. The checker in Section 7 builds both versions.
