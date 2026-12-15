# Deciding and constructing bipartite perfect matchings modulo three

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[PDF with extensions](output/pdf/mod3.pdf) · [Implementation](mod3.py) · [Algorithm tests](test_mod3.py) · [Small-graph structure checks](verify_mod3.py)

This draft addresses the modulo-three case of [Problem 6 in the Cargèse 2024 open problems](https://www.cargese.org/2024/open-problems.pdf#page=2). Section 8 extends the argument to avoiding two values for arbitrary moduli.

## 1. Results

**Theorem A.** Let $G=(U,V,E)$ be a bipartite multigraph with $n$ vertices per side and edge labels in $\mathbb Z/3\mathbb Z$. A deterministic polynomial-time algorithm finds all attainable residues of perfect matching sums and constructs a matching for any requested attainable residue. After merging parallel edges with equal labels, the decision procedure below uses $O(n^4)$ elementary operations.

Label red edges 1 and blue edges 0 for red counts modulo three. A missing residue excludes the corresponding exact target, but the converse fails. An alternately colored eight-cycle has counts 0 and 4. Residue 1 occurs while exact count 1 does not.

**Theorem B. Structural statement.** A brace is a connected matching-covered bipartite graph with $n$ vertices per side and $|N(X)|\ge |X|+2$ for every row set $1\le |X|\le n-2$. Matching covered means that each edge extends to a perfect matching. If $n\ge4$ and at least one residue is missing, there exist a vertex $z$ and vertex potentials $\pi$ modulo three such that every edge avoiding $z$ satisfies

$$w(uv)=\pi_u+\pi_v\pmod 3.$$

Thus the residue of a perfect matching is determined by its edge at $z$. This applies to the stated pieces after decomposition. For the exception $K_{3,3}$, index rows and columns by $0,1,2$ and put $w_{ij}=[j-i\equiv1\pmod3]$. The three even permutations have residue 0 and the three odd ones residue 1. No single star determines the residue.

We prove both results and give an integer programming consequence. We make no priority claim.

## 2. Failure of affinity forces a special subdivision of $K_{3,3}$

If a residue is missing, add a constant to all edges of one row to leave only 0 and 1 as possible sums. Read each residue as an ordinary integer $f(M)\in\{0,1\}$. By an affine representation we mean $f(M)=c+\sum_{e\in M}a_e$ over the reals, a stronger identity than a modular one.

A **signed subdivision** replaces each edge of $K_{3,3}$ by an odd path, with mutually disjoint interiors, and comes with a fixed perfect matching on the remaining vertices. Take odd-position edges on paths corresponding to selected edges, even positions otherwise. This produces six full matchings from the permutations. Require the three even permutations to have one common $f$ value and the three odd ones the other.

**Lemma 1.** In a bipartite graph, if $f$ has no affine representation, then a signed subdivision exists.

**Basic fact.** Two pairs of matchings with equal total incidence vectors have equal sums of $f$, since their sums agree modulo three and both lie in $[0,2]$ as integers. In particular when two parts can be chosen independently, their changes from fixed reference choices add as ordinary integers.

**Induction.** Induct on vertices plus edges. Delete unusable edges. In a disconnected graph the basic fact writes $f$ as the sum of component restrictions minus a constant. One restriction must be non-affine, so fix the rest. With parallel edges retain a representative. Switching copies gives an increment in $\{-1,0,1\}$ uniquely determined by its difference modulo three, so absorb it into the edge coefficient.

The remaining graph is simple, connected and matching covered. For every nonempty proper row set $X$ we have strict Hall, $|N(X)|\ge |X|+1$. Equality in ordinary Hall would make every edge from outside rows to $N(X)$ unusable, contradicting connectivity. Conversely for $n\ge2$ strict Hall guarantees connectivity and usability, by deleting the ends of a prescribed edge and applying Hall.

### 2.1 Tight-cut contraction and lifting a subdivision

Suppose $1\le |X|\le n-2$ with $|N(X)|=|X|+1$. Put $T=N(X)$. Each matching uses exactly one edge from $U\setminus X$ to $T$. Contract $X\cup T$ and its complement in turn, retaining cut-edge identities. A matching corresponds to two matching choices $M_1,M_2$ using the same cut edge $e$.

For each $e$ choose completions $L_i(e)$ on both sides. The restricted function on one contraction comes from adding the opposite completion's internal label sum to $e$. The basic fact gives

$$f(M_1,M_2)=f(M_1,L_2(e))+f(L_1(e),M_2)-f(L_1(e),L_2(e)).$$

The last term depends only on $e$. If both restrictions were affine, so would be the original function. Thus one side contains a signed subdivision by induction. We show it lifts to the original graph.

The contracted vertex meets one, two or three edges in the union of the six matchings. Each of these edges occurs in matchings of both signs. Either it is always used, or it corresponds to selecting or avoiding one permutation position, both possible with either parity. Hence for each used cut edge, all feasible internal completions on the opposite side have one common label sum modulo three. Otherwise some nonzero translation would move one of $\{0,1\}$ to 2.

Expand the contracted vertex. The expanded region has one extra vertex of one bipartition class, with at most three relevant ports $t_i$ in that majority class. A selected external edge must leave just its own port uncovered internally. For one port use any completion. For two ports use the even alternating path joining them in the symmetric difference of the two internal matchings, keeping the rest fixed. Coincident ports allow length zero.

For three ports take an internal matching $J$ missing $t_1$. Build a digraph on the majority class. If a minority vertex $b$ has mate $v$ in $J$, each edge $ub$ gives arc $u\to v$. Comparing $J$ with matchings missing either other port shows both are reachable from $t_1$. Take the minimal subtree connecting the three ports in an out-tree rooted at $t_1$. Subdivide each tree edge once with the child's mate in $J$. Different children have different mates. From the median of the three ports the resulting tree has three internally disjoint even arms, allowing the median to be a port. Reroot at the chosen missed port and match each subdividing minority vertex to the endpoint farther from the root. Keep $J$ off the tree. This restores three odd paths and preserves all six signs.

### 2.2 Induction without a nontrivial tight cut

The remaining graph is a brace. Every disjoint pair of edges extends to a perfect matching by deleting their four endpoints and applying expansion. For $n\ge3$ the minimum degree on both sides is at least three. Column expansion follows from row expansion by complements.

For $n\le2$ every function is affine. For $n=3$ the only simple brace is $K_{3,3}$. Its perfect matching polytope has dimension four. Equality of the sums of the even and odd permutation vectors is the only independent affine relation. If $f$ violates it, the two integer sums differ by a nonzero multiple of three and must be 0 and 3. This is a signed subdivision.

Let $n\ge4$ and suppose there is no signed subdivision. No deletion subgraph has one either, so induction gives an affine representation on each proper deletion subgraph. We now glue these representations.

Write $P_e$ for the face avoiding edge $e$. After any deletion preserving strict Hall, the dimension is the number of remaining edges minus $2n-1$. Indeed, the average matching is strictly positive on all remaining edges. In the standard bipartite matching polytope description the degree equations give the affine hull, with rank $2n-1$ in a connected bipartite graph.

Deleting one edge always preserves strict Hall. Fix $e$, extend the affine representation on $P_e$ and subtract it from $f$ to get $g$ zero on $P_e$. Call $p$ suitable if deleting it as well preserves strict Hall. Then $P_e\cap P_p$ has codimension one in $P_p$. On $P_p$, the function $g$ is affine and zero on the intersection, giving $g(x)=c_p x_e$. It remains to prove that $g$ takes the same value on all matchings using $e$.

If a vertex has degree at least four, put it on the row side and choose incident edges $e,p$. Then $p$ is suitable. The singleton retains at least two neighbors. For a row set of size 2 to $n-2$ containing that vertex, omit it and use the original expansion. Sets of $n-1$ rows still see all columns. Every matching containing $e$ avoids $p$, proving the assertion.

Otherwise the graph is cubic. Take $e=uv$ with $u$ a row vertex and choose a row $a$ nonadjacent to $v$. At least two edges incident with $a$ are suitable. Suppose $p_1,p_2$ are unsuitable, with row sets $X_i$ having neighborhoods $T_i$ of size $|X_i|$ after deleting $e,p_i$. Such sets exist since a row set loses at most two neighbors and $n-1$ rows still see all columns. This forces $u,a\in X_i$ and $v\notin T_i$.

With only $e$ deleted, the neighborhood of $X_1\cup X_2$ lies in $T_1\cup T_2$. Indeed each $p_i$ survives the other deletion and $a\in X_1\cap X_2$. The union is proper since otherwise $v$ would be visible. Strict Hall and inclusion-exclusion give

$$|T_1\cap T_2|\le |X_1\cap X_2|-1.$$

If the row intersection contains vertices besides $u,a$, remove these two and use expansion for a contradiction. Otherwise both neighbors of $u$ besides $v$ lie in $T_1\cap T_2$, also a contradiction.

Take suitable $p,q$ at $a$ and write $t$ for its third edge. Some matching uses $e,t$ together, so $c_p=c_q$. Every matching using $e$ avoids at least one of $p,q$. Thus $g=c_p x_e$ on all matchings, proving Lemma 1.

## 3. Large braces exclude signed subdivisions

**Lemma 2.** A brace with $n\ge4$ and all matching sums in $\{0,1\}$ contains no signed subdivision of Lemma 1.

**Directed model.** Suppose one exists, with row terminals $u_i$ and column terminals $v_j$. Take the fixed exterior matching and even-position edges of every subdivided path as a base $J$. All vertices except the six terminals are covered. Contract the edges of $J$ and orient other edges from row to column. The $u_i$ are sources, the $v_j$ sinks and other vertices internal. At an arc leaving an internal vertex subtract the weight of its tail's $J$ edge from the label. Three internally disjoint paths pairing the sources and sinks, together with disjoint directed cycles avoiding them, represent a matching whose weight is $w(J)$ plus the total labels of the paths and cycles.

The nine paths become internally disjoint directed paths $P_{ij}$ of weights $L_{ij}$. Their union is the core. Each internal core vertex inherits its path's row and column indices. Calculations below are modulo three.

**Erasing cycles.** A directed cycle has weight zero if it meets the core only inside one path, or only inside two paths whose rows and columns are both distinct. Indeed, permutations avoiding those one or two positions still have both parities and can take the cycle in addition. The same applies to cycles entirely outside the core.

**Connectors.** Take a directed path from core vertex $A$ to core vertex $B$ with no internal core visit. Suppose $A$ is on a row-$k$ path or is $u_k$, and $B$ is on a column-$l$ path or is $v_l$. Follow the core prefix to $A$, this connector, then the suffix from $B$. The total must equal $L_{kl}$. A repeated vertex can arise only by doubling back on one core path. Erase the cycle as above. Both pairings of the two other row and column terminals are available since the prefix is in row $k$ and the suffix in column $l$. A different total would move one of the two resulting sums to 2. This argument includes a single arc of an original core path.

**Key restriction.** Along any directed source-to-sink walk label successive internal core visits by $(i,j)$, writing just the source row at the beginning and the sink column at the end. The walk cannot enter an internal core vertex by a row change and then leave that or a later internal core vertex by a column change.

Otherwise take such a pair with minimum gap. All intervening internal core visits lie on the same $P_{ij}$, or there would be a closer pair. The preceding point $A$ has row $k\ne i$ and the following point $B$ has column $l\ne j$. Concatenate the prefix from $u_k$ to $A$, the portion of the walk from $A$ to $B$ and the suffix from $B$ to $v_l$. The connector formula telescopes to

$$L_{kj}+L_{il}-L_{ij}.$$

Indeed, if the first and last intervening contacts with $P_{ij}$ have prefix weights $s,t$, the three contributions are $L_{kj}-(L_{ij}-s)$, $t-s$ and $L_{il}-t$. Even when the intermediate contacts occur backwards, the connector formula still gives the prefix difference at each step.

Repetitions in the middle involve only $P_{ij}$ and exterior vertices. If the initial and final core paths overlap, both must be $P_{kl}$. Since $i\ne k,j\ne l$, erase all these cycles at no cost. The resulting simple path can replace $P_{kl}$ in the permutation using $(k,l)$ but avoiding $(i,j)$. Its other two paths use neither row $k$ nor column $l$ and are distinct from $P_{ij}$, hence are disjoint from the replacement.

Let $a$ be the label of the permutation using both $(k,l),(i,j)$. Exchanging those positions gives $1-a$. The permutation in which we made the replacement also had label $1-a$. Its new label is

$$(1-a)+(L_{kj}+L_{il}-L_{ij}-L_{kl})=(1-a)+(1-2a)=2\pmod3,$$

a contradiction proving the restriction.

**Expansion.** Each internal vertex $z$ is reachable from at least two sources and reaches at least two sinks. Let $S$ be the internal vertices that reach $z$, including $z$. Their corresponding columns can be adjacent only to the rows of $S$ and sources reaching them. As $1\le|S|\le n-3$, expansion forces at least two sources. Reverse the argument for sinks.

If $z$ is internal to $P_{ij}$, a walk through $z$ can start at a source different from $u_i$ and finish at a sink different from $v_j$. It must change rows by the time it reaches $z$ and change columns at or after $z$, violating the restriction.

If there are no internal core vertices, $n\ge4$ still gives an exterior internal vertex $z$. Choose paths to $z$ from two distinct sources and from $z$ to two distinct sinks. All four concatenations permit cycle erasure and the connector formula. Thus the two diagonal sums on the corresponding $2\times2$ submatrix agree. Exchanging these positions would preserve the permutation label, contrary to the sign condition. This proves Lemma 2.

## 4. From affinity to a single star

By the two lemmas $f$ is affine on a large brace. For a constant label sum, subtract that constant in one row to make it zero. Otherwise take a matching $M$ with $f(M)=0$. Contract its edges, orient from rows to columns and subtract each row's matching coefficient from its edge coefficients in the real affine representation. This gives arc lengths.

The digraph is strongly connected. Every edge is usable and hence every arc is on a directed cycle, while the original graph is connected. Each simple directed cycle has length equal to the value of $f$ after flipping it, either 0 or 1. There is no negative cycle and all closed walks have integer lengths. Take shortest-path distances $d$ from a root and change each arc $i\to j$ to its old length plus $d(i)-d(j)$. The new lengths are nonnegative integers. For integrality append one common return path to two root-to-$j$ walks. Subtract the resulting integer closed-walk lengths.

Each matching has $f$ equal to the sum of its new arc lengths. Every edge is usable, so these lengths can only be 0 or 1. The weight-one edges must be pairwise intersecting since disjoint edges extend together to a matching. In a bipartite graph such edges belong to one star.

Subtract the 0/1 edge labels from the modular weights. The resulting matching sums are constant. In the contraction subtract the reference label of each row as well. Every directed cycle now has sum zero modulo three. By strong connectivity, integrating from a root expresses arc labels as potential differences. Restoring the subtracted row labels gives sums of row and column potentials in the original graph. This represents every original weight outside the star, proving Theorem B.

## 5. Handling all tight cuts

Find a perfect matching or return the empty spectrum. Contract it and orient the other edges from row to column. Arcs between distinct strongly connected components occur in no perfect matching. Treat the components independently and combine their residue sets by addition modulo three.

In one connected matching-covered part mark a row $r$. The subroutine returns, for each adjacent column $v$, the table entry

$$S_v=\{w(M\setminus\{rv\}):rv\in M\}.$$

The marked edge's own label is omitted. The subroutine can instead report that at least one entry contains all three residues. At the top, add the available labels of each marked edge to its entry and take the union. The special report immediately gives all residues.

**Braces.** Enumerate directly for at most three vertices per side. Otherwise try each vertex $z$ and solve $w(uv)=\pi_u+\pi_v$ by graph traversal after deleting $r,z$. If all attempts fail, some $S_v$ contains all residues. Otherwise each $S_v$ could be translated separately into $\{0,1\}$. Relabel each marked edge by that translation. Theorem B then guarantees potentials for some $z$, a contradiction.

When potentials are found the table can be computed exactly. Fix $rv$. If $z$ is an endpoint, the remaining sum is just the potential sum on uncovered vertices. Otherwise enumerate each edge incident to $z$ and disjoint from $rv$, add its label and then add the potential sum on still uncovered vertices. Every choice extends, giving precisely the table. Treat different labels on parallel copies separately.

**Splitting.** If deleting a vertex in the contracted digraph destroys strong connectivity, take a nonempty proper closed set $X$ of the remainder, with no outgoing arc. Strict Hall gives $|T|=|X|+1$ for the original neighborhood $T=N(X)$. Conversely any nontrivial tight cut can be found this way, deleting the one vertex for the column in $T$ not matched to $X$.

Each shore has ports in its majority class. First process the shore without $r$, adding an artificial marked vertex adjacent to the possible internal ports of cut edges. Interchange rows and columns if needed. The returned table gives the possible internal sums for each port. Contract this shore to one vertex and on the retained side add every choice of the appropriate port entry to each cut-edge label. Merge parallel copies with identical labels. Recurse once more on the retained side, still marking $r$.

If $rv$ itself crosses the cut, the second call ignores its full label, so add back the internal contribution of the appropriate first-side port separately when recovering the original $S_v$. If either call reports a full three-residue entry, a compatible fixed completion of the other side propagates all three values. Even for a crossing marked edge one can fix its actual port. This uses extendibility of each cut edge. Both contractions remain connected and matching covered.

**Time.** On splitting, child side sizes satisfy $n_1+n_2=n+1$, both at least two. Thus there are $O(n)$ nodes. Finding a matching, trying each vertex deletion with a strong-connectivity test, or trying each $z$ for the potential test takes $O(n^3)$ operations per node. The whole decision algorithm takes $O(n^4)$. To find a witness, try edges of a chosen row, delete the two endpoints and subtract the chosen label from the target. Keep a feasible choice and continue. This proves Theorem A.

## 6. Consequences and limits

The modulo-three result also gives integer circulation feasibility with a specified residue on a directed network. Split each arc into unit-capacity copies, giving each copy a row and a column. A zero diagonal represents an unused copy. If arc $i$ ends where arc $j$ begins, add the edge $i\to j$ labeled by arc $i$. Selected copies then decompose into directed closed walks. Conversely, pair incoming and outgoing units at each vertex to construct a matching from a circulation. For binary capacities it suffices to truncate each capacity to two. Decompose a feasible circulation into unit cycles and take a smallest subcollection giving the same residue. With three or more cycles two prefix sums coincide, so a nonempty zero-sum segment can be removed.

There is a further consequence via an existing decomposition theorem. For a totally unimodular matrix $T$, deterministic strongly polynomial feasibility and solution recovery follow for

$$Tx\le b,\quad x\in\mathbb Z^n,\quad \gamma^\top x\equiv r\pmod3$$

We use Nägele, Santiago and Zenklusen's [distinction between base blocks and the remaining cases](https://arxiv.org/pdf/2109.03148#page=10) and [Theorems 22–23 and the recursive proof of Theorem 2](https://arxiv.org/pdf/2109.03148#page=14). The decomposition is deterministic. The authors identify the network-matrix base case as the source of randomness on [page 4](https://arxiv.org/pdf/2109.03148#page=4). Modulo three, at most three individual target residues need testing. On a network matrix set the objective to zero and use [Lemma 36 and Claim 37](https://arxiv.org/pdf/2109.03148#page=26) to reduce to circulations of capacity at most two. Replace the randomized step by the procedure above. This does not cover optimization with arbitrary costs. The code implements the matching algorithm only.

## 7. Checks

Run these commands in this directory with the Python standard library.

~~~bash
python3 -B -m unittest -v test_mod3.py
python3 -B verify_mod3.py
~~~

The first set of tests compares against a separate subset dynamic program for spectra, witnesses and marked tables, including parallel edges, negative labels, infeasible inputs, subdivisions and tight cuts. The second program checks the structural theorem. A simple brace on four or five vertices per side has bipartite complement of maximum degree at most two. Unions of paths and even cycles therefore cover the isomorphism types. Fix a matching and a spanning tree containing it. Vertex potentials zero the tree labels and normalize the reference sum to zero. Interchange the two permitted values if needed. On nontree edge positions take a basis of the matching incidence vectors modulo three. Enumerating just the 0/1 sums of these basis matchings covers all assignments missing 2. Check affinity by rational elimination, then check the potential equations after deleting a star.

| Side size | Side-preserving isomorphism types | Labeled simple braces | Normalized labelings covered | Only 0 and 1 or a single value | Non-affine exceptions |
| --- | ---: | ---: | ---: | ---: | ---: |
| 3 | 1 | 1 | 81 | 11 | 1 |
| 4 | 5 | 209 | 357,939 | 4,761 | 0 |
| 5 | 75 | 278,586 | 22,903,374,996 | 12,216,861 | 0 |

Coverage counts use isomorphism class sizes and degrees of freedom after normalization. The linear basis filters out inadmissible assignments without individually running billions of decisions.

## 8. Avoiding two values in an arbitrary abelian group

Let edge weights belong to an abelian group $\Gamma$. We seek a matching of sum **outside** a given $B$ with $|B|\le2$. Deterministic polynomial time suffices using group addition, negation and equality, including arbitrary binary-encoded moduli. Avoiding two values directly specifies one residue only for modulus three.

Suppose $B=\{a,a+d\}$ with $2d\ne0$. Under the assumption that no matching escapes, define $f(M)\in\{0,1\}$ by $w(M)=a+d f(M)$. Since $0,d,2d$ are distinct, the two-term equality of Section 2 still lifts to an integer equality. Failure of affinity forces $3d=0$ by the triple relation in $K_{3,3}$, with the rest of that proof unchanged. The replacement in Section 3 gives the label $a+(2-3h)d=a+2d$ for $h\in\{0,1\}$, still a contradiction. At the end of Section 4 subtract $d$ times the reduced 0/1 lengths.

In Section 5 replace translation into $\{0,1\}$ by translation into $\{0,d\}$. If some table entry cannot be so translated, no fixed completion can put all its values in $B$. This certifies existence of an escaping matching. Otherwise each entry has at most two elements. When $2d=0$, the set $B$ is a coset of $\{0,d\}$. Test whether every matching sum in the quotient equals that coset. A singleton forbidden set is treated by the same constancy test. See Theorems 2 and 3 in the PDF.

For any **fixed** finite abelian group, [Nägele, Nöbel, Santiago and Zenklusen, Theorem 16](https://doi.org/10.1007/s10107-024-02148-2) deterministically reduces the same problem under totally unimodular constraints to base blocks with at most two forbidden values. Transposed network matrices and the fixed core use their Theorem 7 and Corollary 36 respectively. For network matrices use Lemma 32 and its cited circulation construction, translating the entire forbidden set together. Splitting it into individual target queries would not justify applying the two-value avoidance procedure. The translation comes from one ordinary relaxation solution, with capacities and labels independent of the target. Their Lemma 8 then yields deterministic strongly polynomial feasibility for strictly 3-modular integer programming, meaning full column rank and absolute value three for every nonzero full-order minor.
