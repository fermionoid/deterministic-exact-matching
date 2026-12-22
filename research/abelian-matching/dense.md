# Bounded integer weights near the Ore degree bound

**[@syoummer](https://github.com/syoummer) · Codex-assisted proposal for review**

Let $G$ be a finite undirected loopless multigraph on $n$ vertices. Keep the identities of parallel edges, but count distinct neighbors in the degrees. Write

$$
C=\max\bigl(\{0\}\cup\{n-d(x)-d(y):x\ne y,\ xy\notin E(G)\}\bigr).
$$

**Proposed theorem.** For each fixed positive integer $W$, given edge weights in $\{0,\ldots,W\}$, we can list the weights of all perfect matchings and return one witness per distinct weight in deterministic bit time

$$
2^{O_W(C+1)}\,L^{O_W(1)},
$$

where $L$ is the input bit length. In particular this is polynomial for $C=O(\log(2+n))$, including minimum degree $n/2-O(\log(2+n))$. The exponent of the polynomial may depend on $W$.

The key issue is how to handle $O_W(C+1)$ vertices with arbitrary neighborhoods. Guessing all their partners would put $C$ in the polynomial exponent. Instead we mark spare neighbors. The algorithm preserves a target matching in a restricted graph and uses the larger graph to repair intermediate matchings.

## 1. Scope and related work

This proposal extends the **weight range** in the general-graph degree-sum problem. For $W=1$, the [linear vertex kernel](../degree-gap.md) already gives the stated time bound by subset dynamic programming and supports faster searches. We do not obtain a kernel. The proof shares the short repairs, interpolation and structural split of [Exact Matching at the half-degree threshold](../robust.md), especially §§3 and 6–7. Compare also the [subset-sum intervals](../residue-window.md#2-an-elementary-interval-of-subset-sums). Here we enumerate all small local changes, branch away scarce magnitudes and keep copies of every remaining magnitude. Section 6 gives a bicritical variant of the existing reverse reductions. The comparison is with [revision 437bec5](https://github.com/fermionoid/deterministic-exact-matching/tree/437bec55d3589f12e4ea5d81da67498deda4eb65). Codex assisted with the proof and comparison against those drafts. No independent verification or priority claim is implied.

The path-shortening condition of [El Maalouly, Haslebacher and Wulf, STACS 2024, Definition 3 and Theorem 4](https://arxiv.org/pdf/2401.03924#page=9) need not hold at $C=0$. Join a clique of even order $m$ to a path on $m$ vertices by all possible cross edges. The minimum degree is at least $m$. Match each part internally. Along the induced alternating path write the consecutive matched pairs as $a_i b_i$. Its only edges between different pairs are $b_i a_{i+1}$. For any fixed $t\ge2$ and $m\ge 2t$, the first $t$ pairs have neither a forward edge $a_i b_j$ with $i<j$ nor the required pair of chords. This separates the sufficient conditions. Repairs below may use vertices off the path.

## 2. Interpolation with a bounded repair

Write $w(F)$ for the sum of edge weights in a matching $F$. A pin specifies one edge, deletes both ends and subtracts its weight from the target. All pins in a branch form a matching. We use ordinary minimum and maximum weight perfect matching, with a feasibility check. To list the spectrum it suffices to try integer targets from zero to $W\lfloor n/2\rfloor$ and retain the witnesses.

### Targets near an optimum

If a target is at most a constant $D_0$ above the minimum, try all choices of at most $2D_0$ pins and take an ordinary minimum subject to them. For the maximum use weights $W-w(e)$. See [El Maalouly, Haslebacher, Taubner and Wulf, Theorem 9](https://arxiv.org/pdf/2506.22619#page=8) and [the two-pins argument](../recovery.md#why-two-pins-per-unit-suffice).

For completeness, let $F$ attain the target strictly above the minimum. Average the minimum perfect matchings to get $z$. By Edmonds' perfect matching polytope description, either $F$ uses an edge with $z_e=0$ or it crosses an odd cut tight at $z$ at least three times. Otherwise all inequalities tight at $z$ would remain equalities along $z+\epsilon(z-\mathbf 1_F)$, which preserves the degree equations and, for small positive $\epsilon$, all slack inequalities. This would lower the optimum. Pin the zero-coordinate edge or any two of the indicated crossing edges of $F$. In the first case no old optimum uses that edge. In the second, every old optimum crosses that cut just once. The minimum including the pins rises by at least one. Repeat in the residual graph until the minimum reaches the target. Enumeration requires no cut oracle.

### A repair lemma for two graphs

Let $G_0$ be obtained from a graph $G$ by forbidding a set of edges called restricted edges. The algorithm must succeed for every target attained in $G_0$. Any witness it returns must be a perfect matching of $G$ of exactly that weight. In particular, it may succeed on additional targets.

Use either $(h,s)=(3,6)$ or $(10,24)$ and set

$$
B=sW,\qquad N=B^2+B,\qquad P=B^2N,\qquad
R=4BP+2P,\qquad D_0=(h+1)WP+N.
$$

Assume that after deleting the endpoints of any matching of $G$ covering at most $R$ vertices, every matching leaving exactly two vertices exposed and using at most $24P$ restricted edges can be completed **by changing edges**, adding at most $h$ edges in total. This means a perfect matching using at most $h$ edges absent from the partial matching. Such a repair can be found by enumerating the at most $h-1$ removed edges and at most $h$ additions.

**Lemma.** Under this promise the two-graph task takes $L^{O_W(1)}$ deterministic bit time. In particular, the first choice applies with $G_0=G$ if after the indicated deletions every two-hole matching has an augmenting path of at most five edges. In a balanced bipartite graph only balanced deletions arise.

**Connecting matchings.** To go from one perfect matching to another, process the cycles of their symmetric difference in turn. Open a cycle by removing one old edge. Insert the next new edge and remove the next old one, repeatedly, then close with the last new edge. Repair a separate copy of each open state, keeping the original state for the next step. Parallel edges may be exchanged directly. Consecutive open states differ by one exchange. Thus consecutive repaired matchings differ by at most $h+1+(h-1)=2h$ edges on either side of the difference, also at the endpoints. The sequence has linear length. Each unrepaired state uses only edges of the two given matchings.

**Inserting pins.** Starting from a perfect matching, insert any prescribed matching of at most $P$ edges one edge at a time, keeping earlier pins. For a missing edge, remove the two conflicting edges, pin the new edge and repair the two holes on the remaining vertices. An already present edge needs no change, and a parallel copy needs just one exchange. Restoring the pins, each step adds at most $h+1$ edges and changes the cost by at most $(h+1)W$. We check the two budgets below.

**Search.** At each recursive node take the ordinary extrema $\ell,u$ in the residual $G_0$. Discard infeasible nodes and targets outside this interval. For targets within $D_0$ of an end use the preceding pin search in $G_0$, then stop this branch. Otherwise $\ell+D_0<k<u-D_0$ for the residual target $k$.

In the residual **larger** graph $G$, enumerate all pairs of matchings covering exactly the same vertices, each with at most $s$ edges. Call such a pair a pattern. Let $T\subseteq\{1,\ldots,B\}$ consist of all positive absolute cost differences. We do not test extendibility. Each step of a connection is a pattern after common edges are removed. Connecting the two extrema, or either extremum to any other perfect matching of $G_0$, uses no restricted edges before each repair. Hence if $T$ is empty all these costs agree. Otherwise they are congruent to $\ell$ modulo $g=\gcd(T)$. Discard the branch if $k$ fails this test.

In a fixed order of magnitudes greedily choose $N$ patterns of each magnitude, all vertex-disjoint across all choices. If a magnitude runs out, the vertices $Q$ of the patterns already chosen meet every pattern of that magnitude. We have $|Q|\le 2sBN\le 2P$. Enumerate all matchings of $G_0$ covering $Q$ with each edge touching $Q$. Pin each choice in a separate branch and delete its endpoints in both graphs. Every target matching of $G_0$ survives some branch. The failed magnitude disappears, and deletion creates no new patterns. Thus depth is at most $B$, using at most $4BP$ deleted vertices. Recompute the patterns in each child.

**Using the patterns.** If all choices succeed, reserve the cheaper matching of each pattern. Their union $J$ has at most $sBN\le P$ edges. Switching selected patterns can add every value in

$$
[B^2,B^2+B]\cap g\mathbb Z.
$$

Indeed, fix $a\in T$. Repeated additions of elements of $T$ modulo $a$ reach the subgroup of multiples of $g$, since a finite additive submonoid of a group is a subgroup. A shortest walk to any such residue uses at most $a-1$ steps, of total weight at most $(a-1)B<B^2$. Add copies of $a$ to reach the desired value. At most $N$ terms in total are needed since each is positive. This gives an explicit selection.

Insert $J$ separately into both extrema of $G_0$. The resulting costs are strictly below $k-N$ and above $k$, respectively. Connect these matchings with the endpoints of $J$ removed and restore $J$ on every term. Every insertion and connection step, compared **with previously fixed edges restored**, changes at most $s$ edges on each side. All costs remain congruent to $k$ modulo $g$, and successive costs differ by at most $B$. The first cost $v$ at least $k-N$ satisfies $B^2\le k-v\le N$. The reserved patterns supply exactly $k-v$.

The extra deletions for $J$ use at most $2P$ vertices, within $R$. Starting from either extremum of $G_0$, inserting $J$ introduces at most $(h+1)P\le11P$ restricted edges in total. During the connection each open state before repair therefore uses at most $22P$ such edges. Repairs are independent, so these bounds suffice throughout. The near-end procedure needs no repair and makes no further recursive calls. All pattern sizes, pin counts and branching depths depend only on $W$. This proves the lemma.

## 3. Dense graphs with exceptional vertices

Use the constants of §2 for $(h,s)=(10,24)$ and put $r=R+48P+12$. Suppose $X$ is an independent set of $k$ exceptional vertices. All other vertices are ordinary. Consider two forms.

* **One block.** The ordinary vertices form a set $U$. Each misses at most $m/4$ other ordinary vertices. Set $t=0$.
* **Two shores.** The ordinary sets are $U,V$. Assign each exceptional vertex to a shore as well. All edges cross the shores except for a graph $J$ inside the ordinary set $V$. Each ordinary vertex misses at most $m/4$ ordinary vertices on the opposite shore. Including exceptional vertices, the $V$ shore exceeds the $U$ shore by $2t$. Either $t=0$ and $J$ has no edges, or
  $t\ge R$ and $\nu(J)\ge 2t+2k+2R+10$, where $\nu$ denotes maximum matching size. Each perfect matching uses exactly $t$ edges of $J$.

Each ordinary set has size at least $m\ge1000(r+k+t)$. Exceptional vertices may have arbitrary neighborhoods subject to the stated restrictions.

**Lemma.** The spectrum with witnesses can be computed in $2^{O_W(k+t+1)}L^{O_W(1)}$ deterministic bit time.

### Finding spare neighbors

For the completeness proof fix an arbitrary perfect matching $F$. Let $T$ consist of the partners of $X$ and the endpoints of the $t$ internal edges of $F$ in the two-shore case. Thus $|T|=k+2t$. Put

$$
Y=\{x\in X:|N(x)\setminus T|<r\}.
$$

Try every $Y\subseteq X$ with $|N(Y)|\le k+2t+rk$, which includes the displayed choice. For each such choice try every $Z\subseteq N(Y)$ of size $|Y|$. Use just the edges between $Y,Z$ and compute all costs of bijections by subset dynamic programming, processing $Y$ in a fixed order and recording the subset of $Z$ used, the cost and a witness. Discard empty tables. Delete $Y\cup Z$, solve the remainder and add the two cost tables by taking pairwise sums with witnesses. In the two-shore case equal numbers have been deleted from both shores. In particular one trial removes exactly the partners $Z$ of $Y$ in $F$.

For that trial each remaining exceptional vertex has $r$ ordinary neighbors outside $T$. Choose that many for each, allowing overlaps. Their union has size at most $rk$. We need one marking that makes all of them spare and all of $T\setminus Z$ nonspare. Try a family realizing every prescription on at most $b=rk+k+2t$ ordinary vertices. Discard a marking if some remaining exceptional vertex has fewer than $r$ spare neighbors.

Here is a deterministic family. Number the vertices from zero, take the smallest power of two $q>2^b(n+1)$ and a nonzero binary linear functional $\lambda$ on $\mathbb F_q$. For every $u,v\in\mathbb F_q$ use bits $\lambda(vu^i)$ at indices $i$. For any nonempty set of indices the average sign of their parity has absolute value at most $n/q$. Indeed the sum of the corresponding monomials is a nonzero polynomial of degree below $n$, and outside its roots averaging over $v$ gives zero. Expanding the product of the prescribed bit indicators gives success probability at least $2^{-b}-n/q>0$. One can find an irreducible binary polynomial of degree $\log_2 q$ by enumeration and trial division in $q^{O(1)}$ bit time. The full enumeration thus costs $2^{O(b)}L^{O(1)}$.

### Repairing in the larger graph

Write $G$ for the remaining graph. Call edges incident with exceptional vertices and edges of $J$ special. All others are ordinary edges. Restrict every special edge that touches a spare ordinary vertex, and remove just the restricted edges to obtain $G_0$. The chosen $F$ survives on the remainder in the correct trial.

Delete at most $R$ further vertices in pairs along disjoint edges of $G$. In the two-shore case the new imbalance is $2t'$ with $t'$ equal to $t$ less the number of internal pairs deleted. We have $0\le t'\le t$ by the alternatives on $J$. Start with any matching exposing two vertices and using at most $24P$ restricted edges.

For each exposed exceptional vertex match it to a spare neighbor currently covered by an ordinary edge and release that neighbor's mate. Of the $r$ spare neighbors, at most $R$ were deleted, at most two are exposed and at most $48P$ were initially on special edges. A preceding move can use one additional spare neighbor. Thus both moves are possible. Each preserves the shore of the hole when shores are present.

Two ordinary holes in one block, or one on each shore, can be joined directly or by a three-edge augmentation through a matched ordinary edge. Indeed, on ordinary matched endpoints the mate image of the neighbors of the first hole intersects the neighbors of the second. Each set misses at most $m/4$ of the eligible endpoints and there are more than $m/2$ of them. This bound holds throughout the following operations as well. From the initial $m$ ordinary vertices per set we lose at most $k$ for $Z$, $R$ further deletions, $k$ exceptional partners, $2t+2$ internal endpoints and four holes. For a single block use the same argument on all ordinary matched endpoints.

If both holes are on the $U$ shore, the current matching uses $t'+1$ internal edges. Remove one and repair two opposite-shore pairs successively. If both holes are on the $V$ shore, it uses $t'-1$ internal edges. Take an edge of an original maximum matching of $J$ whose two ends are currently covered by ordinary edges. Initial and further deletions block at most $k+R$ edges of that maximum matching, exceptional partners at most $k$ more, and current internal endpoints and holes at most $2(t'-1)+2\le2t$ more. Thus the required edge exists. Insert it, releasing two ordinary $U$ vertices, then repair two opposite-shore pairs. With $J$ empty and balanced shores only opposite holes are possible. Every three-edge augmentation uses a matched middle edge and so avoids the other holes.

This adds at most $2+1+4=7$ edges, within the allowance of ten. Apply §2 to each retained trial. Every reported cost has a real witness, and some trial preserves each $F$. Take the union of the tables. The numbers of choices for $Y,Z$, the sizes of their subset tables and the marking family are all bounded by $2^{O_W(k+t+1)}L^{O_W(1)}$. In particular no factor $n^k$ is needed.

## 4. What failure of a short augmentation implies

Return to the input graph. Keep the larger constants $R,r$ of §3 and put

$$
D=C+R+r+2,\qquad M=10D.
$$

Odd order gives the empty spectrum. The empty graph has the empty matching of cost zero. If $n\le10^{12}M$, use subset dynamic programming in time $2^nL^{O(1)}$ for fixed $W$. Initialize the empty subset at cost zero. For each nonempty even subset, pair the first vertex with each possible neighbor in the subset, trying all edge copies, and shift the smaller table by the edge cost. In the rest of the proof $n>10^{12}M$.

We include the structural argument to specify the deletion budget, following [the general degree-sum proof](../robust.md#71-general-graphs). Suppose deleting $j\le R$ vertices leaves a graph $H$ of order $m'=n-j$ with a matching exposing $a,b$ and no augmenting path of at most five edges. Nonadjacent degree sums in $H$ are at least $m'-C-j\ge m'-D$. In particular $a,b$ are nonadjacent. Denote a matched vertex's mate by a star and put

$$
X=\{v^*:v\in N_H(a)\},\qquad Y=\{v^*:v\in N_H(b)\}.
$$

Then $|X|+|Y|\ge m'-D$. No edge $xy$ joins $X$ to $Y$, even when they overlap. Such an edge gives the augmenting path $a,x^*,x,y,y^*,b$ if $x^*\ne y$, and $a,y,x,b$ otherwise.

Let $I=X\cap Y$ and $Z=V(H)\setminus(X\cup Y)$. If $|I|\ge2$, two of its members have all neighbors in $Z$, so $2|Z|\ge m'-D$. Thus $I$ is independent in $G$ and $|I|\ge(m'-3D)/2\ge n/2-M$.

If $|I|\le1$, then $|Z|\le D+1$. If $|X|\le1$, remove $a$ and its at most one neighbor. All remaining vertices had degree at least $m'-D-1$ in $H$ by comparison with $a$, so each misses at most $D$ other vertices in the remaining block. The case $|Y|\le1$ is symmetric. Otherwise $U=X\setminus I$ and $V=Y\setminus I$ are nonempty and have no edges between them. For $x\in U,y\in V$,

$$
d_{G[U]}(x)\ge m'-D-(|V|-1+|Z|)-|Z|\ge |U|-2D,
$$

and symmetrically for $V$. Removing $I,Z$ and the initial deletions suffices. Hence the second possible structure consists of at most two blocks with no edges between them after removing at most $10M$ vertices, with each remaining vertex missing at most $M$ other vertices of its block.

## 5. Finding and solving the structures

We try the following two searches. Any decomposition passing the indicated checks suffices. A vertex cover of size at most $p$ can be sought in $2^{O(p)}L^{O(1)}$ time by branching on the two endpoints of any uncovered edge.

### At most two blocks

For each vertex $u$ split the vertices into its closed neighborhood and its complement. Find a cover of the crossing edges of size at most $11M$, skipping this trial if none exists. Remove that cover. Also remove all vertices missing more than $12M$ other neighbors in their own remaining side, skipping the trial if this second removal needs more than $11M$ vertices.

If the second structure of §4 exists, choose $u$ in a surviving block. The original exceptional set and at most $M$ nonneighbors of $u$ in its block account for every misplaced vertex. These at most $11M$ vertices cover the crossing edges. Regardless of which small cover we found, each surviving vertex outside this original error set misses at most $M+11M$ vertices on its side. Thus this trial passes.

Move any side smaller than $10^6M$ entirely to the removed set $E$. For each vertex of $E$ choose whether its partner lies in $E$ or in one of the remaining blocks. Solve the induced graph on the vertices choosing $E$ by subset dynamic programming. For each block add its assigned vertices as independent exceptional vertices, allowing only their edges to that block. Apply the one-block lemma of §3. With two blocks $k\le22M$ per block and each has size at least $10^6M$. With one block $k\le(10^6+22)M$ and its size exceeds $n/2$. Taking $m$ equal to the ordinary block size meets both bounds in §3. Combine costs by sums, retaining witnesses, and take the union over assignments. Each actual perfect matching determines such an assignment.

### A large independent set

For an independent set $A$ of size at least $n/2-M$, every $x\in A$ has degree at least $|A|-C$, by comparison with another member of $A$. Hence it misses at most $n-2|A|+C\le3M$ vertices outside $A$. Try each $x$ and find a vertex cover in $G[V(G)\setminus N_G(x)]$ of size at most

$$
\min\{3M,\ n-d(x)-(n/2-M)\}.
$$

Skip negative budgets. If such an $A$ exists, some trial succeeds by deleting the vertices outside $A$ in this induced graph. The complement of any successful cover within the induced graph supplies a suitable independent set, again called $A$.

Put $H=V(G)\setminus A$. If $|A|>|H|$ no perfect matching exists. Otherwise every perfect matching uses $d=(|H|-|A|)/2\le M$ edges inside $H$. Let $E$ consist of vertices of $H$ missing more than $n/100$ members of $A$. Counting missing pairs gives $|E|\le300M$. Write $V=H\setminus E$ and $J=G[V]$. Both ordinary shores $A,V$ now miss at most $n/100$ ordinary neighbors across per vertex.

* If $\nu(J)\le1000M$, move the endpoints of a maximum matching of $J$ from $V$ to $E$. Then $|E|\le2300M$ and $V$ is independent. Assign each member of $E$ a partner location among $E,A,V$. Solve those choosing $E$ together by subset dynamic programming. Put every other exceptional vertex opposite its chosen partner shore, allowing only the indicated edges to ordinary vertices. Keep only balanced trials and use §3 with no internal edges.
* If $\nu(J)>1000M$, make the same assignments with the original $E$ and retain $J$. If the resulting $V$ shore exceeds the $A$ shore by $2t$, exactly $t$ edges of $J$ are needed. Skip negative or nonintegral $t$. In a feasible assignment $t$ is $d$ less the number of pairs within $E$ and the number of exceptional vertices choosing $V$, so skip $t>M$. If $t<R$, enumerate these $t$ disjoint internal edges, remove their endpoints, forbid the remaining internal edges and use the balanced case of §3. Otherwise $\nu(J)>1000M\ge2t+2k+2R+10$ since $k\le300M$. Apply §3 directly.

In both cases use $m=\lfloor n/3\rfloor$ in §3. Even after the extra deletions the ordinary shores have at least this size, and $n/100\le m/4$. The size bound $m\ge1000(r+k+t)$ follows from the initial cutoff. Summing the tables and taking unions covers all matchings by their actual partner locations.

If neither search succeeds, §4 guarantees the five-edge promise of §2 on the input, since the larger deletion budget dominates the one for $(3,6)$. Use that lemma with $G_0=G$. All covers, exceptional assignments, subset tables and markings contribute $2^{O_W(C+1)}$ times a polynomial. The only enumeration of internal edges depending on $t$ has $t<R$, a constant depending solely on $W$. Costs are at most $Wn/2$ and all operations retain witness pointers. This proves the proposed bound.

## 6. A bicritical padding variant for red and blue edges

The reverse implication at every fixed positive power deficit already appears in [the degree-sum draft, §10](../robust.md#10-how-far-can-the-degree-threshold-be-relaxed) and [the kernel draft, §9](../degree-gap.md#9-a-linear-reduction-in-the-reverse-direction). Here a single extra red edge inside one side of a complete join serves as the parity gate. The output also stays perfectly matchable after **any two vertex deletions**. In the general-graph gate construction of [§10.2](../robust.md#102-general-input), deleting two vertices of $T$ would leave too few partners for $S$, since only one member of $S$ can match outside $T$.

**Proposition.** For fixed $0<\epsilon<1$, unrestricted red-blue Exact Matching reduces in deterministic polynomial time to a single exact query on a simple graph of order $N$ with minimum degree and vertex connectivity at least $(N-N^\epsilon)/2$. Thus all distinct vertex pairs have degree sum at least $N-N^\epsilon$. The graph is bicritical, meaning that deleting any two distinct vertices leaves a perfect matching. In particular, every edge is allowed.

First test ordinary feasibility. Replace trivial instances with known answers by a single blue edge and target zero or one, as appropriate. Keep at most one copy per color per pair. Replace each red edge by a private three-edge path colored red, blue, red, leaving blue edges intact. The resulting simple graph $K$ has order $2m$ with $m\ge1$. Every perfect matching uses both outer edges of each such path or just its middle edge, so the red counts are exactly doubled. Give old vertices bit zero and new vertices bit one. Every edge of $K$ has color equal to the sum of its endpoint bits modulo two, and the total of all bits is even.

Take $a=(2m+2)^{\lceil 1/\epsilon\rceil}$. Form $H$ as the disjoint union of $K$, a single red edge $xy$ and $a-2$ isolated vertices. Join an independent set of $a$ vertices completely to $H$. For edges to $K$ use the bit of the endpoint in $K$ as the color. All other join edges are blue. Thus the external vertices have identical color rows.

Every perfect matching uses exactly $m$ edges inside $H$. The color contribution from all edges meeting $K$ is even by the bit rule. Hence a matching has even red count precisely when it omits $xy$. Then it matches $K$ internally, and conversely every perfect matching of $K$ extends this way. Query twice the original target and recover an original witness by undoing the substitutions.

We have $N=2m+2a$ and $2m\le N^\epsilon$. The minimum degree is $a$, and deleting fewer than $a$ vertices leaves both sides of the complete join nonempty and the graph connected. Finally $\nu(H)=m+1$. If two deleted vertices include $i$ vertices of $H$, the required number of internal edges becomes $m+1-i$. The matching number in $H$ drops by at most $i$, so choose that many disjoint edges and match all remaining vertices across the join. Applying this to the endpoints of an arbitrary edge proves that edge extends to a perfect matching.

For each fixed $\epsilon$ the output size is polynomial in the input size, with degree depending on $\epsilon$. This implication leaves open what can be achieved between logarithmic and fixed positive power deficits for bounded integer weights.
