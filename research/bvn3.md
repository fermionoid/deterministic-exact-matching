# Six vertices and perfect matching weights modulo three

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[Illustrated PDF](output/pdf/bvn3.pdf) · [TeX](bvn3.tex) · [Algorithm](bvn3.py) · [Local checks](verify_ports.py) · [Second implementation](audit_ports.py) · [Small graphs](verify_bvn3.py) · [Tests](test_bvn3.py)

The proof concerns Birkhoff–von Neumann graphs and includes finite computations.

## 1. Results and usage

Use finite undirected graphs with parallel edges allowed and no loops. Let $P(G)$ be the convex hull of the perfect matching incidence vectors. Call the graph **BvN** if

$$P(G)=\{x\ge0:\sum_{e\ni v}x_e=1\quad(\forall v)\},$$

This includes all bipartite graphs and some nonbipartite ones. Edge deletion preserves BvN. Fixing disjoint edges and deleting their endpoints also preserves it. Both operations take faces. A spanning cover by mutually disjoint odd cycles and single edges, with at least one odd cycle, contradicts BvN. Put $1/2$ on every cycle edge and 1 on each single edge. The resulting fractional solution has no perfect matching in its positive support. Call such a cover an **odd-cycle certificate**.

**Theorem 1.** Let $G$ be BvN with edge weights in $\mathbb F_3$. If it has a perfect matching but misses at least one matching sum, deleting at most **six vertices** leaves a graph with a perfect matching in which every perfect matching has the same weight.

**Theorem 2.** On BvN graphs a deterministic polynomial-time algorithm lists every attainable matching sum modulo three with a witness. More generally, for weights in an arbitrary abelian group and at most two forbidden values, it can decide avoidance and find a matching. The latter bound counts group operations and equality tests and permits arbitrary binary-encoded cyclic groups. The implementation supports cyclic groups.

~~~python
from bvn3 import mod3, avoiding
E = [(i, 3+j, int((j-i) % 3 == 1)) for i in range(3) for j in range(3)]
print(sorted(mod3(6, E)))                 # [0, 1]
print(avoiding(6, E, {0, 1}))             # None
print(sorted(avoiding(6, E, {1, 2})))     # one perfect matching of sum 0 mod 3
~~~

Vertices are numbered from zero. A witness is a set of input edge positions. The algorithm assumes BvN without testing it. If construction fails after a promise-based existence conclusion, it raises `Inconclusive`. The polynomial degree is high.

**Proof plan.** Read the two possible residues as ordinary integers 0 and 1. If that function is affine on $P(G)$, pinning a single edge can force the residue. Otherwise extract one of two subgraphs with six special matchings. Sections 3–7 show that after six specified vertices are removed, alternating cycles no longer change the total. Section 8 uses the [constant-weight deletion algorithm](holes.md) to turn this structure into a search procedure.

## 2. Extracting six matchings from non-affinity

Assume both residues occur. Translate and if necessary negate the labels to make the totals 0 and 1. Translation can be applied to all edges incident with one vertex. Let $f$ be the ordinary integer lift. If two pairs of matchings have equal sums of incidence vectors, the two sums of $f$ also agree. They are congruent modulo 3 and both in the integer interval $[0,2]$. In particular this gives the same-cycle condition of the [local relations theorem](solid.md).

If $f$ is real affine, $f=0$ defines a proper face. Average all its matchings. A usable edge coordinate must vanish there, or the average would be in the relative interior of the whole polytope. Fixing that edge forces $f=1$. Delete its two endpoints. Constant weight requires no deletion.

A **line** is an odd-length path replacing an edge. Line interiors are mutually disjoint. The old vertices are branch vertices. Select the odd-position edges of a used line and the even-position edges of an unused line. Both cores below come with a fixed perfect matching of the exterior.

* An ordinary core is an odd subdivision of $K_{3,3}$.
* For a triangular core, first replace row 0 of $K_{3,3}$ by a triangle $t_0t_1t_2$. Its old edge to column $j$ now starts at $t_j$. Replace all edges by lines. Write $D$ for the resulting subdivided triangle.

Each core has six permutation matchings. In the triangular core the other two rows take two columns, leaving exactly one line from $D$ to the remaining column. Call a core **signed** if the three even permutations have one total and the three odd permutations the other.

**Lemma 1.** If $f$ is non-affine, a signed core of one of these types exists.

We specify the dependence on [Sections 2–7 of the local relations proof](solid.md). Take a minimum counterexample by number of vertices plus edges, with no signed core and a non-affine $f$. Edge deletion cannot create a signed core, so $f$ is affine on every proper edge-deletion subgraph. Handle unusable edges, components and parallel edges as in Section 3 there. Without a nontrivial tight cut, the argument in Sections 4–7 excluding a minimum counterexample, except $K_{3,3}$, uses only affinity on proper edge-deletion subgraphs and the same-cycle condition. In $K_{3,3}$ the only independent affine relation equates the two triple sums. A violation by the integer lift is a nonzero multiple of three, forcing all zeros on one side and all ones on the other. It remains to lift a signed core through a tight cut.

Each contraction is BvN and matching covered, meaning connected with every edge usable. For each cut edge choose a completion on the opposite side. The restricted matching totals are still represented by edge weights modulo three. By the two-term property, affinity of both restrictions implies affinity of the full function. Thus one side has a signed core. Call its contracted vertex $z$. Every cut edge used by the six matchings occurs with both signs. Permutations selecting or avoiding a given position have both parities, also for the lines of the triangle. At each used cut edge, all completions on the other side have the same internal weight. A nonzero shift would send one of the two signs to the missing value.

If only one cut edge is used at $z$, complete it directly. For two, take the even path between the corresponding ports in the symmetric difference of two completions and fix the rest. The ports may coincide. This restores an odd line.

For three cut edges take, in the opposite contraction, a matching using each of them so their union is inclusion-minimal. Outside the component containing the other contracted vertex $z'$ we can fix a common matching. In the union with multiplicities each vertex has degree three. No triple edge lies in this component, since it would form a component on its own. Suppress maximal paths with internal support degree two. Multiplicities alternate $1,2,1,\ldots,1$, making lengths odd. A path cannot have coincident ends since both of its single end edges would belong to the same matching. The three matchings now partition the edges of a connected cubic multigraph $K$.

These are the only perfect matchings of $K$. An additional one could replace the original one using the same edge at $z'$. At least one single edge of the old matching would be lost, strictly reducing the union on expansion. Also $K$ is BvN. Odd subdivision gives an affine bijection for both fractional solutions and matchings, and the other components were fixed. The average of the three matchings is positive on every edge. Hence the dimension of $P(K)$ is at least $|E(K)|-|V(K)|=|V(K)|/2$ and at most two. So $K$ has two vertices with three parallel edges or is $K_4$. In the four-vertex bipartite case the degree equations have rank at most three, forcing dimension at least three. On four vertices a loopless nonbipartite cubic multigraph must be $K_4$ since opposite multiplicities agree.

Deleting $z'$ in the first case gives three even arms and one center. In the second it gives three even arms and an odd subdivision of a triangle. The second case can occur only once. Indeed, a connected matching-covered BvN graph has dimension $|E|-|V|+b$, where $b$ is 1 for bipartite graphs and 0 otherwise. The two contractions glue along their cut-edge coordinates. For $k$ cut edges the projection onto these coordinates is the full $(k-1)$-simplex. The two sides with a common cut-edge distribution can be paired conditionally on the cut edge. Thus the parent dimension is the sum of the two dimensions minus $k-1$. Substitution gives $b_1+b_2=1+b$. If a triangular core already exists, the opposite side must be bipartite and cannot yield another $K_4$. This completes the lifting and Lemma 1.

## 3. Lines, endpoints and forward paths

Index rows and columns by $0,1,2$. After negation and translation assign 0 to the even permutations and 1 to the odd ones. Write each row-column line $ij$ in the order

$$u_i,\ H_1,T_1,\ H_2,T_2,\ldots,H_k,T_k,\ v_j.$$

In the triangular core replace $u_0$ by $t_j$ according to the column. Call each pair $(H_p,T_p)$ a unit with head $H$ and tail $T$. Orient the line of $D$ opposite $t_j$ from $t_{j+1}$ to $t_{j+2}$ with indices modulo 3.

We may set the fixed exterior matching edges, all edges of $D$ and every row-column line except its last edge to zero. The last edge then has weight

$$L_{ij}=[j-i\equiv1\pmod 3].$$

To do so add a potential at each vertex, adding the sum of endpoint potentials to each edge. First zero the exterior matching and $D$. The odd cycle equations are solvable since 2 is invertible. Zero the lines up to their last edges. The final matrix differs from $L$ by a matrix of constant permutation sum. Exchanging two assigned positions shows every two-by-two alternating difference vanishes, so the difference is a row potential plus a column potential. Normalize the potential of row zero to zero, extend the others along the lines with alternating signs and place the column potentials at the ends. The final six sums are unchanged, so the total potential is zero. Differences of matching weights remain unchanged even after vertex deletions. Renormalize after arbitrary row and column permutations, interchanging 0 and 1 when necessary. An ordinary core also permits transposition with reversal of all lines and exchange of heads and tails.

Delete the six branch vertices of an ordinary core. For a triangular core first delete all eight and reduce this to six at the end of Section 7. In the remainder take the base matching $J$ consisting of the fixed exterior matching and edges within units. It suffices to show zero gain on every $J$-alternating cycle.

**Compression.** A cycle disjoint from the core can be flipped with either sign and thus has gain zero. Split any other alternating cycle at the units it meets. A segment between units starts and ends with nonmatching edges and internally uses exterior edges alternating with $J$. It has odd length. Replace it by a **connector** of weight equal to the sum at odd positions minus the sum at even positions. An existing single edge is allowed. If a cycle meets just one unit, two permutations of opposite signs avoiding its line both contain the internal unit edge. Flip the cycle in both to force zero gain. The same holds on a triangle line.

We may retain any subset of the connectors and all core lines. Segment interiors are disjoint and unused exterior vertices have a fixed matching. Suppress unmarked units as odd subdivisions. Matchings in the small computations then lift to matchings of the original weight. Odd-cycle certificates also lift. Pair the interiors of unused lines, expand isolated matching edges into sequences of matching edges, and expand odd-cycle edges into odd paths. A connector coinciding with a core edge may be a parallel copy.

**Forward paths.** A connection from a row-column tail to a row-column head is forward. Contract the units and follow forward connectors and original forward arcs along the lines. Three facts need only the missing-residue assumption.

1. A forward connector from $(a,i)$ to $(b,j)$ has weight $L_{aj}-L_{bj}$.
2. One cannot enter a unit by changing rows and then leave that unit or a later one by changing columns.
3. A forward path from $(a,i)$ to $(b,j)$ has weight $L_{aj}-L_{bj}$. Forward closed walks have weight zero.

For the first fact join the prefix from row $a$, the connector and the suffix to column $j$. The other two rows and columns have two pairings of opposite signs, so the total path weight must be $L_{aj}$. A backward jump within one line creates a cycle that can be removed using both signs avoiding that line.

For the second take a violating pair of changes with shortest gap. The intervening units lie on one line $ij$. Entry comes from row $k\ne i$ and exit goes to column $l\ne j$. After adjoining core prefixes and suffixes the first fact gives weight $L_{kj}+L_{il}-L_{ij}$. Repetition can involve only $ij$ or both $ij,kl$. Permutations avoiding these two positions in distinct rows and columns still have both signs, so repeats can be removed. Write $a$ for the value of the permutation containing $ij,kl$. The one using $kl$ without $ij$ has value $1-a$. Replace its $kl$ by the constructed path. The other two lines are disjoint from it. The new value is $(1-a)+(1-2a)=2$ modulo three, a contradiction. The third fact follows by telescoping using the first two. Compare [Section 3 of the bipartite proof](mod3.md), up to the use of expansion.

In the triangular case contract $D$ to row zero when only forward connectors are retained. We may also retain one connection from $D$ to a head. Every contracted matching lifts because deleting the chosen endpoint from the odd cycle $D$ leaves a zero-weight matching. Thus the forward-path rules apply to paths from $D$ with starting row zero.

## 4. Finite computations and compressing a line

This section explains the finite reductions. Their consequences are used below. Run [verify_ports.py](verify_ports.py) to reproduce the tables. For each graph it enumerates connector weights, recording for each matching the mask of connectors and the sum of the other edges. A weight exclusion means that every assignment produces 2. The other kind of exclusion exhibits an odd-cycle certificate verified vertex by vertex and edge by edge. The computation never assumes the alternating cycle under investigation has nonzero gain.

A line may have an extra entrance at one position and an extra exit at another. If there is a forward path within the line from the extra entrance to the extra exit, all four single traversals are possible. Choose either the ordinary or the extra entrance and either the ordinary or the extra exit. Only the extra-to-extra traversal needs the specified path. The other three use the line itself and unused units are paired internally. Within-line connectors have weight zero and the ordinary exit retains $L_{ij}$.

Temporarily contract this line to one unit, the head receiving the two entrances and the tail offering the two exits. We need only the four single traversals and no traversal. Any matching of the small graph lifts with the same weight. When two lines are compressed this way, their retained internal paths lie on separate lines and are disjoint.

**Condition for lifting certificates.** Count a stand-alone matching edge twice and an odd-cycle edge once. At each compressed unit require that at least one of its four external edges is unused. The total multiplicities of entrances and exits agree and are at most two per side. Under the restriction either zero or two external edges occur singly. Allocate the one or two traversals to two layers, realizing each by a local matching and pairing any unused layer internally. In the union every internal vertex has degree two. With two single ports there is a unique connecting segment of the required parity because internally only head-tail edges occur and the graph is bipartite. The other internal cycles are even and may be replaced by isolated matching edges. Odd cycles stay odd. This explains the requirement of an unused external edge at **every** compressed unit. Section 7 treats the four configurations where the restricted check does not suffice.

The two computations use distinct numberings and methods. [audit_ports.py](audit_ports.py) imports no other repository code. It enumerates subsets of connectors, completes matchings in the remaining core, and detects certificates by looking for odd cycles in vertex permutations supported by the adjacency relation. It does not identify row-column symmetries. Both implementations are internal checks.

| Check | Main code | Second implementation | Main code outcome |
| --- | ---: | ---: | --- |
| One same-end pair of each kind, ordinary core | 562 | 16,020 | 418 odd-cycle certificates, 144 retained |
| First column change | 156 | 2,808 | 124 weight exclusions, 32 odd-cycle certificates |
| One connector, triangular core | 312 | 324 | 129 odd-cycle certificates, 183 retained |
| Triangular core, entry from the other ordinary row | 12 | 72 | 12 odd-cycle certificates |
| Triangular core, last two entrances | 306 | 1,836 | 112 weight exclusions, 190 restricted certificates, 4 order checks |

For one connector the second implementation also counts twelve connections parallel to internal unit edges. We enumerate relative order for endpoints on the same line. Opposite endpoint types can occupy the same unit. A head or tail cannot be used twice.

## 5. Turns in an ordinary core

If all connections of an alternating cycle are forward, Section 3 suffices. Otherwise there are equally many tail-tail and head-head connections, a positive number of each. Call them tail pairs and head pairs, with weights $\alpha,\gamma$ respectively. The forward portions run from the heads of head pairs to the tails of tail pairs, possibly in zero steps. Every endpoint is used once.

**Pair computation.** Retain one arbitrary tail pair and one arbitrary head pair. Enumerate their four line indices and the order of endpoints on each line. The main routine `check_pair` labels rows and columns separately by order of first appearance. The first row of the table gives these conclusions.

* The tail pair is in a common row or the head pair is in a common column. If a tail pair uses different rows then all head pairs have common columns individually. After transposition assume **each tail pair lies in a single row**.
* For a tail pair in row $r$, at least one head of the head pair lies in row $r$. There is at least one overlap, meaning a head no later than a tail on the same line.
* If both heads are in row $r$, then $\alpha+\gamma=0$. Otherwise there is exactly one overlap. Denote its head and tail by $q',B$ on $(r,i)$. Call the remaining tail $A$ and let the other head $q$ be on $(s,t)$ with $s\ne r$. Then

$$\alpha+\gamma=L_{rt}-L_{st}.\tag{1}$$

**Column-change lemma.** In the last case a forward path from $q$ never changes column.

Suppose the first change has connector from $x$ to $y$, with $y$ on $(h,j)$ where $j\ne t$. By Section 3 there can be no earlier row change, so the segment from $q$ to $x$ lies on $(s,t)$. Retain it and the column-changing connector, then compress this line by Section 4 with entrance $q$ and exit $x$. The other three endpoints are off the line.

In the second table row, `check_column` sets $r=0,s=1,i=0$ and enumerates $t$, the column of $A$, the indices $h,j$, and whether $q',B$ share a unit or occur in strict order. If $A$ lies on $(r,i)$ it strictly precedes $q'$. Insert $y$ in every gap and at every permitted coincident position of its line. All 156 configurations are excluded, including 32 by certificates satisfying the restriction of Section 4. This proves the lemma.

**Tail pairs in one row.** Call it $r$. Fix a head pair and compare the tail pairs. All $\alpha$ agree. With both heads in this row, both forward paths have weight zero, canceling the corresponding connection total. For another head on $(s,t)$ the column-change lemma routes it to a tail on $(r,t)$ with weight $L_{st}-L_{rt}$. The other path has weight zero. Equation (1) again gives cancellation.

**Tail pairs in two rows.** Each head pair must have one head in each row, so there cannot be a third row of tail pairs. Write the rows as $r,s$ and a head-pair type as $(i,t)$ for heads on $(r,i),(s,t)$. Each head can use the column-change lemma relative to a tail pair in the other row. Hence **all forward paths preserve columns**.

Set $\delta(j)=L_{rj}-L_{sj}$, a permutation of the three residues. Tail pairs within a row have the same weight, denoted $\alpha_r,\alpha_s$. By (1), for every head pair,

$$\alpha_r+\gamma=\delta(t),\qquad
\alpha_s+\gamma=-\delta(i),\qquad
\delta(i)+\delta(t)=\alpha_r-\alpha_s=:K.\tag{2}$$

Each tail pair must overlap every head pair. Thus each row-$r$ tail pair includes every occurring $i$ and likewise row $s$ includes every $t$. In (2) one coordinate determines the other, so at most two types occur. The three possible ordered pairs are $(k,k),(p,q),(q,p)$ for distinct $k,p,q$.

Suppose $(k,k)$ and $(p,q)$ both occur. Take one tail pair in each row. The row-$r$ tails use columns $k,p$, those in row $s$ use $k,q$. Write $h$ for the third row and construct these two odd cycles.

1. Take the $(k,k)$ head pair, its two prefixes back to $r,s$ and the four whole lines $r\to q\leftarrow h\to p\leftarrow s$ to close.
2. Take the $(p,q)$ head pair, follow the overlapping intervals to their two tails, traverse both tail pairs to the column-$k$ tails and join them by their suffixes to column $k$.

The cycles are disjoint. The overlap order lets the first cycle's prefixes and the second cycle's suffixes be adjacent without intersecting. Each prefix and suffix has odd length, as does the overlap from a head to a tail. Match remaining vertices within units for a contradiction. The case with $p,q$ exchanged is symmetric.

If two types remain, they are $(p,q),(q,p)$ and every tail pair uses columns $p,q$. With just one type $(i,t)$, column preservation makes total tail and head counts agree in each column. For $i=t$ they all lie in one column. For $i\ne t$ either each tail pair uses the two columns once each, or some row-$r$ pair uses column $i$ twice and a row-$s$ pair uses column $t$ twice. Section 6 handles the latter case.

Apart from that remaining case, the two $\delta$ values of each row-$s$ tail pair sum to $K$. A forward path has weight equal to the difference of $L$ between its start and end rows in that column. Subtract the row-$r$ baseline in each column so that the row-$s$ value is $-\delta$. If there are $b$ row-$s$ tail pairs, the total forward weight is $-\sum_{\text{head pairs}}\delta(t)+bK$. By (2) all pair weights sum to its negative, giving zero flip gain.

## 6. Doubled columns in tail pairs

All head pairs have one type $(i,t)$ with $i\ne t$. Choose the two column-$i$ tails $A,B$ of a pair in row $r$ and the two column-$t$ tails $A',B'$ of a pair in row $s$, in their line orders. Unique overlap implies that the two heads $q_r,q_s$ of each head pair satisfy

$$ A<q_r\le B,\qquad A'<q_s\le B'.$$

Order compares unit positions. Take the head pair whose forward path reaches $A$. This path starts at $q_r$ by column preservation. Let $h$ be the third row and $k$ the third column.

Keep the three column-$i$ lines and their internal forward connections as a digraph, with units as vertices, rows as sources and the column as sink. Take start set $q_r,s,h$ and end set $A,B,v_i$, allowing arbitrary pairing and zero-length paths.

**Three vertex-disjoint paths are impossible.** Otherwise add the tail pair $AB$, the head pair $q_rq_s$, the suffix from $q_s$ to $v_t$ and the full line from $r$ to $v_k$. Match the remaining units internally to get a perfect matching. Replace the entries by

$$L'_{ab}=L_{ab}-L_{ai}-L_{rb}+L_{ri}.$$

This is a row and column potential change, extending the row potentials alternately along each line. Row $r$ and column $i$ become zero. Every permutation sum decreases by $1+1=2$ modulo three, making zero the missing residue. Equation (1) still holds, since the total potential added at the two tails and two heads is the corresponding difference of row potentials. The three paths have zero weight. The pair weights sum to $-L'_{st}$, the suffix has weight $L'_{st}$ and the full line has weight zero. This gives the forbidden total zero.

By vertex Menger allowing endpoint deletion, at most two vertices block every start-to-end path. The direct lines from $s,h$ to $v_i$ meet only at $v_i$ and are both disjoint from the direct path from $q_r$ to $B$. Thus the cut is exactly $v_i$ and some unit $x$ in $[q_r,B]$.

Take a simple forward path $q_r\leadsto A$. It must visit $x$. Beyond $x$ it cannot reach a line of the other two rows, since going directly along that row to the meeting and then on to $A$ would bypass $x$. Nor can it return to $[q_r,x)$, by the same reasoning. Let $y$ be the last unit of $[q_r,B]$ on this path. Construct two odd cycles.

* From $T_y$ take the remaining forward path to $T_A$ and the straight line to $T_B$. Join by the tail pair $AB$. The two arms are internally disjoint and even, with one allowed to have length zero.
* From row $s$ take the prefix to $T_{A'}$, the pair $A'B'$, the suffix from $T_{B'}$ to $v_t$ and close via $v_t\leftarrow h\to v_i\leftarrow s$. The prefix is even, the suffix odd and the other three full lines odd.

The cycles are disjoint. Match $H_{q_r},H_{q_s}$ by the head pair. Match forward from $T_{q_r}$ through $H_y$ and from $T_{q_s}$ through $H_{B'}$, taking the respective interval empty when the unit indices agree. Use the full line from $r$ to $v_k$ and match the rest within units. This odd-cycle certificate contradicts BvN and finishes the ordinary core.

## 7. The triangular core

Keep the terms head and tail on the nine row-column lines and treat internal vertices of $D$ as a third type. First delete all eight branch vertices. The third row of the table in Section 4 enumerates, for any one connector, the two lines among twelve, the head and tail positions and their order on a common line. It gives three rules.

1. No head pair is possible on the nine row-column lines. A tail pair with both ends in row zero has weight zero. Every other tail pair has one end in row 1 and one in row 2. Call it a mixed tail pair.
2. A connector wholly in $D$ has weight zero. A connector from $D$ to a tail can only end in row zero and has weight zero. A connector from $D$ to a head on $(i,j)$ has weight $L_{0j}-L_{ij}$.
3. All other head-tail connectors obey the forward rules of Section 3.

A connector parallel to the internal edge of a single unit already has weight zero by the direct argument. With no head pairs, tracing backwards along the forward path from either end of a tail pair must reach an entrance from $D$ to a head. In the absence of mixed tail pairs every forward path from $D$ ends in row zero and has weight zero. All forward closed walks and internal connections also have weight zero. It remains to exclude mixed tail pairs.

Let the ends of one lie on $(1,i),(2,j)$. On the path ending at the $(1,i)$ tail take the **last connector entering that line from outside**. Its remaining path to the tail is wholly within the line. Entry from a different column of the same row would change columns after a prior row change from row zero, forbidden by Section 3. For entry from row 2 put $i=0$, enumerate $j$ and the column of origin in row 2, and consider both orders of distinct tails on the same line. Compress the target line as in Section 4. All twelve cases of the fourth table row have restricted odd-cycle certificates. Interchange rows for the other end.

Both last entrances therefore originate in $D$ or at tails of row zero. Retain the mixed tail pair and the two entrances and compress both target lines. Normalize $i=0$. Each origin has nine possible line and endpoint types, six on triangle lines and three in row zero. On a shared line consider relative order and permitted coincidences. The routine `terminal_configurations` gives 306 cases. Weight tests or restricted certificates eliminate all but the four below. Here $D_a$ is the line opposite $t_a$, the first origin goes to row 1 and subscripts indicate positions. Connector weights are listed for the mixed tail pair, first entrance and second entrance, in that order.

| $j$ | Common line of origins | Origins | Only possible weights | Additional weight from the rest when all three connectors are used |
| --- | --- | --- | --- | ---: |
| 1 | $D_2$ | $H_0,T_0$ or $H_0,T_1$ | $(0,0,1)$ | 1 |
| 2 | $D_1$ | $T_0,H_{-1}$ or $T_0,H_0$ | $(2,0,0)$ | 0 |

Consider the actual order within each target line. If either extra entrance comes after the mixed tail, we may use two disjoint traversals simultaneously, the prefix from the ordinary entrance to that tail and the suffix from the extra entrance to the ordinary exit. The other target line still permits only one traversal. The last column of the table comes from this double traversal. Adding the connector weights gives 2 in both rows. The main program places the tail in unit 0 and the head in unit 1 with a zero-weight backward connector from 1 to 0 to preserve the original single traversal. The second implementation instead intersects the previously allowed assignments with those for double-traversal order. This intersection is also empty.

If both entrances are no later than their tails, the compressed model expands by odd subdivisions using just the original forward edges. The internal edge of each compressed unit becomes the odd path from entrance head to exit tail. No port restriction is needed now. All four cases have ordinary odd-cycle certificates. This excludes mixed tail pairs.

**From eight deletions to six.** Delete only rows 1 and 2, all three columns and $t_0$. Keep $t_1,t_2$. To include extra connections at these two vertices in the computation, split each into a three-vertex path $c-H-T$. Attach both triangle edges to $c$ and all other edges to $T$, giving the two new edges zero weight. Fractional solutions also correspond uniquely. If the old edges at $c$ sum to $a$, the new edges take values $1-a,a$. This preserves BvN. After the specified six deletions the matching correspondence is still bijective and weight-preserving. Now $c$ is a triangle branch vertex and $H,T$ form a new first unit of a row-zero line.

Take the unique matching on $D-t_0$, a path of even order. Elsewhere retain the fixed exterior matching and the internal unit edges of the row-column lines. In a flip, treat all vertices of $D-t_0$ as endpoints of type $D$. Its internal base edges all have weight zero. Enumerate connectors using the **original triangle-line units**. The checks of Section 4 test matchings and certificates of the full core before deletion, without prescribing the pairing inside $D$ during a flip. Both ends of an old unit may each be used once, as already covered in the table. At each new $c$ the only possible connection beyond the zero triangle edges is the original first edge to the first head of row zero. This is a zero-weight forward entrance from $D$ and cannot be the last entrance to row 1 or 2. All exclusions still apply. The remainder has constant weight, proving Theorem 1.

## 8. Algorithms and general groups

**Modulo three.** First test for a perfect matching. Enumerate even deletion sets $A$ of at most six vertices. Once $H=G-A$ is matchable with constant weight, enumerate the edges meeting $A$ in an original matching. They occupy at most six vertices of $H$. Use the [constant-weight deletion theorem](holes.md) for all possible values and witnesses. If there is no such $A$, Theorem 1 forces all three values. Each test and enumeration has polynomial cost. Decision suffices for construction. Try edges at a chosen vertex, delete the endpoints, shift the target and continue on a successful branch. Fixing edges preserves BvN.

**At most two forbidden values.** With an empty forbidden set use ordinary matching. With one forbidden value, check if all matching weights equal it. For two forbidden values $a,a+d$, if $d$ has order two, test constancy in the quotient by $\langle d\rangle$ against the specified coset.

Here is a group-valued constancy test for BvN graphs. Check each edge for usability by ordinary matching and remove unused edges. In each connected component choose a spanning tree and propagate vertex potentials to zero all tree weights. Use the tree bipartition signs $\sigma_v=\pm1$. Constancy holds exactly when every opposite-sign edge has residual weight zero and every same-sign edge $uv$ has residual weight $\sigma_u c$ for a common $c$ per component. Sufficiency follows because the number of positive same-sign edges minus the number of negative ones in a matching is $\sum_v\sigma_v/2$.

For necessity use the [integer direction lemma](solid.md). With all edges usable, every integral zero-degree vector is an integer combination of matching differences. An opposite-sign chord and its tree path give one such vector. On any two same-sign chords assign $\sigma_u,-\sigma_{u'}$ and fill out zero degrees from the leaves to the root of the tree. The root balances by the signed sum of degrees. The resulting equalities use no division by two in the group.

For $d$ of order three, first test whether all matching sums lie in the specified quotient coset. If not, an escaping matching exists. Otherwise zero the tree edges as above in the original group. Use the signed residual of the first same-sign chord as a representative for $c$ when such a chord exists. Subtract $\sigma_u c$ on same-sign edges. Every residual now lies in $\{0,d,-d\}$, say $z_e d$. This shifts all matching totals by one constant recoverable from any matching. Apply the modulo-three algorithm to the $z_e$. For modulus $m=3h$ the implementation takes $h$ as generator of the order-three subgroup, equivalently dividing residual multiples by $h$ and reducing modulo 3. An inconsistency during normalization certifies existence and permits self-reduction.

In the remaining case suppose no matching escapes. Define $f(M)\in\{0,1\}$ by $w(M)=a+d f(M)$. Two- and three-term equalities lift to ordinary integer equalities because the order of $d$ exceeds three or is infinite. The [local relations theorem](solid.md) gives affinity of $f$. For a nonempty graph with a perfect matching some usable edge forces a constant total among matchings containing it. This also holds for a constant function. Handle the empty graph separately.

Test constancy after fixing each edge. An edge forcing an allowed value gives a witness. Delete unusable edges and those forcing forbidden values and continue. If a nonempty matching family remains with no such edge, the no-solution hypothesis fails. Use the self-reduction above. Each round deletes an edge, so there are polynomially many calls. Check coverage and actual weight before returning a witness.

## 9. Reproduction and limits

~~~bash
python3 -B verify_ports.py
python3 -B audit_ports.py
python3 -B verify_bvn3.py
python3 -B -m unittest -v test_bvn3
~~~

The first two files need only the Python standard library. The other checks require NetworkX. The small-graph computation enumerates all isomorphism types of matchable simple BvN graphs through eight vertices. Take the matrix with matching incidence vectors as rows, subtract a reference row and enumerate the column space modulo three. Each vector is one **relative matching-sum pattern**, identifying all edge labelings producing the same vector. For two values count only the orientation with reference 0 and other value 1. Both final columns count just such two-valued vectors.

| Vertices | Graphs | Relative vectors | Two values | No one-edge certificate | No two-edge certificate |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | 1 | 0 | 0 | 0 |
| 4 | 6 | 18 | 5 | 0 | 0 |
| 6 | 76 | 1,156 | 220 | 4 | 0 |
| 8 | 4,649 | 1,065,501 | 39,493 | 418 | 0 |

The last column is an additional check and does not prove the [two-edge conjecture](two-pins.md) at arbitrary orders. The six vertices in Theorem 1 need not be the ends of three matched edges. Without BvN the odd-cycle certificates of the local calculations cease to be contradictions. Modulo three cannot distinguish red counts differing by three.
