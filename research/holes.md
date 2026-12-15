# Perfect matching weights after vertex deletions in general graphs

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[Illustrated PDF](output/pdf/holes.pdf) · [Implementation](holes.py) · [Unit tests](test_holes.py) · [Independent enumeration](verify_holes.py)

## 1. Result

Allow individually indexed parallel edges in undirected graphs and exclude loops. Call a graph **constant-weight** if it has a perfect matching and every perfect matching has the same total weight, in the integers or a specified finite abelian group. Deleting vertices means taking the induced graph on the remainder.

**Theorem 1.** Given a constant-weight graph $H$ and a set $S$ of at most $q$ vertices to delete, we can deterministically compute all perfect matching weights in $H-S$ and give one witness per value. With graph input size $N$ and integer edge weights of magnitude at most $W$, time is $N^{O(q+1)}(W+1)^{O(1)}$. For a finite group, replace $W+1$ by the group order and assume efficient group operations. Constancy itself is testable in polynomial time.

**Corollary 2.** For a red and blue graph $G$ with a perfect matching put

$$
t(G)=\min\{|A|:G-A\text{ is matchable with constant red count}\}.
$$

All attainable counts and witnesses can be found in $N^{O(t(G)+1)}$ time without being given $A$. This is an XP bound, with polynomial degree depending on the parameter.

**Proof.** First use ordinary matching to detect infeasibility. Enumerate even vertex sets in increasing size until finding the first such $A$. Enumerate possible sets of edges incident with $A$ in a target matching, requiring disjointness and coverage of $A$. Their endpoints in $H=G-A$ form $S$, with $|S|\le |A|$. Complete by Theorem 1. The same argument works modulo an integer with the parameter defined for that modulus.

In particular, if $k$ edges of some reference matching $M$ meet every $M$-alternating cycle of nonzero gain, then $t(G)\le 2k$. Delete their endpoints and use the symmetric difference decomposition.

**Example 1.** Number rows and columns $1,\ldots,n$. Put blue edges on the diagonal, red edges strictly above it and one blue edge from row $n$ to column 1. Deleting the endpoints of that edge need not give constant weight. Deleting row 1 and column 1 leaves an upper triangular graph with a unique matching, so $t\le2$. The original graph realizes each count $1,\ldots,n-1$ by following a strictly increasing sequence from 1 to $n$ on red edges and returning on the blue edge. It also has an all-blue matching. Both the number of attainable values and the gain of one flip can grow without bound.

**Example 2.** Add chords $04,02$ of weights 4 and 7 to a zero-weight cycle $0,1,\ldots,7,0$. The graph has constant weight and neither chord is usable in a perfect matching. After deleting 1 and 5, exactly 4 and 7 are attainable. Discarding unusable edges at the outset would lose every solution.

## 2. Preserving constant weight under decomposition

Call a vertex **removable with any partner** if deleting it together with any other vertex leaves a perfect matching. A graph in which every vertex has this property is bicritical. Handle the empty graph and two-vertex graphs directly.

### 2.1 Choosing a barrier

In a matchable graph that is not bicritical, one can find a set $X$ of size $r\ge2$ such that deleting $X$ leaves exactly $r$ components $C_i$, all odd and factor-critical, meaning deletion of any one vertex leaves a perfect matching. Such an $X$ is a Tutte barrier. It cannot contain a vertex removable with any partner, since deleting two vertices from $X$ would leave just $r-2$ to serve the $r$ odd components.

Choose $u$ such that $H-u-v$ has no perfect matching for some $v$, and apply the [Gallai–Edmonds decomposition theorem](https://courses.grainger.illinois.edu/cs586/sp2022/main.pdf#page=109) to $H-u$. A maximum matching misses one vertex. Let $D$ be the vertices that can be missed, and $A=N(D)\setminus D$ in $H-u$. The components of $D$ are factor-critical and number $|A|+1$. The remaining components have perfect matchings. Start with $\{u\}\cup A$, then recurse in each remaining even component, taking just one vertex on reaching a bicritical even component. Since $v\notin D$, the final $r$ is at least two. Ordinary matching tests identify all vertices that can be missed.

### 2.2 Usable entrances in the parent graph

Each original perfect matching pairs $X$ bijectively with the $C_i$. Conversely every such assignment can be completed at its selected entrances by factor-criticality. Fix a reference matching and index each column $C_i$ by the row $i\in X$ assigned to it. An entrance $e=xp$ with $x\in X,\ p\in C_i$ gives arc $x\to i$. It is **usable** if the two ends are in the same strongly connected component (SCC). This is equivalent to use in a complete assignment, since an assignment relative to the diagonal decomposes into directed cycles and every arc within an SCC lies on a cycle. Call other arcs crossing arcs.

If $H$ has constant weight, every internal matching of $C_i-p$ at a usable entrance $e=xp$ has the same weight $h_e$. Fix an assignment using it and completions at the other columns to see this. Put

$$
c_e=w(e)+h_e .
$$

Within each SCC the costs $c_e$ are sums of row and column potentials. Indeed, subtract the diagonal cost at each row. Every directed cycle now sums to zero, so the remaining arc weights are potential differences. In particular, between prescribed sets of rows and columns in one SCC all complete pairings have the same cost, if any exist.

### 2.3 Children and marked vertices

Build the child graph $H_i$ by retaining all internal edges of $C_i$ and adding a marker $z_i$. Each **usable** entrance $e=xp$ becomes $z_ip$, keeping the identifier $e$ and taking weight $-h_e$. Different entrances remain distinct edges. Crossing arcs stay at the parent and are handled later by accounting for their occupied endpoints. Each $H_i$ has constant matching weight zero.

The new $z_i$ is removable with any partner. Earlier markers in $C_i$ retain that property. Deleting such a marker and another vertex of $C_i$ leaves all component parities unchanged, so a parent matching still gives a complete assignment and the entrance to $C_i$ must be usable. Consequently later barriers $X$ contain only ordinary vertices. Markers never serve as rows.

The child orders sum to the parent order and every child is strictly smaller. One decomposition tree serves all queries.

**Testing the hypothesis.** Initially take any internal completion to define each $h_e$. Check recursively that every $H_i$ has constant weight zero and check the row and column potentials of every SCC. These conditions suffice because every parent matching has the cost of its complete assignment. Section 6 covers bicritical graphs.

## 3. Keeping track of occupied endpoints

An ordinary vertex has prescribed degree $d(v)\in\{0,1\}$. A marker may have any nonnegative integral demand. We may also require an edge set $F$. At every vertex of demand greater than one, all edges to be used there must be specified exactly in $F$. Use each edge at most once. Compute all weights of edge sets satisfying these conditions and associated witnesses. Define

$$
D=\sum_v |d(v)-1|,\qquad
U=|\{uv\in F:d(u)=d(v)=1\}|,\qquad P=D+U .
$$

At the root only the vertices of $S$ change to degree zero, so $P\le q$. For a feasible state $D$ is even. For $D=0$ test for an ordinary perfect matching containing $F$.

Consider an actual feasible edge set. Let $D_i$ count the deviation within $C_i$. Let $a_i,b_i$ count the chosen usable and crossing entrances to $C_i$ respectively and put $k_i=a_i+b_i$. Transfer the usable entrances to the child as required marker edges and prescribe degree $a_i$ at $z_i$. Instead of passing crossing entrances to the child, decrease the demand of each occupied endpoint by one per such entrance. Keep every required edge inside $C_i$. All edges at vertices of demand above one are still specified.

Add to the child's weight $c_e$ for every selected usable entrance and the original weight for every selected crossing entrance. This gives the contribution of the column in the parent. Parent and child witnesses combine by edge identifiers with their original costs restored.

### 3.1 Why degree deviation does not grow

Let $D'$ be the deviation passed to $H_i$. We show

$$
D'\le D_i+|a_i-1|+b_i\le D. \tag{1}
$$

The first inequality is the triangle inequality. If $k_i=0$, odd order of $C_i$ and even internal degree sum force $D_i$ odd. Hence $D-D_i\ge1$. If $k_i\ge1$, at least $k_i-1$ other columns have no entrance, and each consumes at least one unit of deviation. Thus $D-D_i\ge k_i-1$, enough when $a_i\ge1$.

If $k_i\ge1$ but $a_i=0$, two more units are needed. By $D_i\equiv k_i-1\pmod2$, it suffices to rule out $D-D_i=k_i-1$. Equality requires each row to choose an entrance, exactly $k_i-1$ other columns to be empty and all remaining columns to have a single entrance. Following selected arcs from row $i$ must lead back to $i$. Any other first repeated vertex would have two incoming arcs. The final arc returning to $i$ lies on a directed cycle and would be usable, a contradiction.

### 3.2 Why degree deviation alone does not count the states

An old demand dropping from at least two to one may turn a required edge into one with unit demand at both ends. Every such vertex saves at least two in the first inequality of (1), since at least one decrement decreases rather than increases the deviation. Each vertex creates at most one new edge counted in $U$. This slack suffices.

The only other possible increase is one new unit-demand requirement at the marker when $a_i=1$. Thus $P'>P$ requires all of the following.

1. $a_i=1$ and $D-D_i=k_i-1=b_i$.
2. All $U$ old required edges of unit ends remain inside $C_i$. Losing any one would offset the new edge. The edge at the new marker was not previously required.
3. No old high demand was decreased by a crossing entrance, since that too saves at least two.

The next section removes this sole potential excess.

## 4. Freeing an entrance in the equality case

**Lemma 3.** In the excess case above, it suffices to prescribe degree one at $z_i$. The child may select its incident edge freely. Every value it returns can be realized in the parent.

**Proof.** Each vertex has outdegree one in the selected arc graph. Apart from $i$, exactly $b_i$ vertices have indegree zero, each with $D_j=1$ in its column. Other columns outside $i$ have zero deviation and indegree one. The cycle starting at $i$ uses the unique usable incoming arc there. Every other arc into $i$ comes from another SCC.

Let $L$ be the SCC containing $i$ in the original assignment digraph. Starting at any indegree-zero vertex must lead to $i$, or the first cycle vertex encountered would have two incoming arcs. These paths cannot enter $L$ before $i$. Otherwise the remaining path and a return path in $L$ would make the final arc usable. The selected arcs therefore consist of cycles and these paths. Rows and columns of $L$ pair completely among themselves when counting just the one usable entrance to $i$. The other columns of $L$ have neither deviations nor required edges. High-demand requirements cannot originate there and the unit requirements are all inside $C_i$.

Let the child choose $z_ip$ corresponding to $e=xp$. Inside $L$ there is a complete assignment using $e$, since $x\to i$ lies on a cycle. Retain the crossing entrances to $i$, change to this complete assignment and refill the other columns in $L$. All old requirements remain satisfied. By Section 2 the total assignment cost in $L$ is constant. The contribution $c_e$ restores the entrance cost after the child's $-h_e$. Hence each returned value is realizable. Conversely the original choice remains available in the relaxed child query.

This keeps $P\le q$ through arbitrarily deep decompositions. Counting only the total degree deviation without controlling the number of required edges would not bound the state count.

## 5. Enumerating rows and columns

Use the child tables as follows. When combining two weight tables take all pairwise sums and keep one witness per total.

1. Enumerate selected edges inside $X$. Each consumes two row positions. At least that many columns must be empty, each using at least one unit of deviation, so there are at most $D/2$ such edges.
2. Handle separately columns with a deviation, an incident required edge or an entrance count other than one. The first two categories involve $O(P)$ columns, since high demands require at most $2D$ edges altogether. Among other columns any exception has at least three entrances by odd order and even internal degree sum. Total excess entrances cannot exceed the number of empty columns, so at most $D/2$ such exceptions occur. Enumerate them and all entrances for the separately handled columns. This guesses only $O(P)$ edges. Check row and edge requirements and query each child by Section 3. In the case of Section 4, complete all of $L$ and remove it from the remaining rows and columns. Discard guesses conflicting with this completion.
3. Each remaining column needs exactly one entrance and is clean inside. A usable entrance has cost $c_e$ and a stored completion. For a crossing entrance $e=xp$ take $w(e)$ plus the matching table of $H_i-\{z_i,p\}$. This query has $P'=2$ and we are in the case $D\ge2$. Removing crossings just because the original intact graph cannot use them would lose answers.
4. Process the remaining rows and columns in topological order of the original SCCs. Track future columns already claimed by preceding rows. At each prefix their number is the number of remaining rows minus remaining columns in that prefix, since no arc goes backwards. Initially rows and columns correspond one to one. Just $O(P)$ individual rows and columns were removed, and removing whole SCCs makes zero contribution to any prefix imbalance. Thus we track only $O(P)$ future columns. In the current SCC enumerate rows sent to later columns and their arcs. Test the remaining rows against the still unclaimed local columns by ordinary bipartite matching. Row and column potentials ensure any feasible pairing suffices. Combine accumulated weights and witnesses indexed by the reserved column set.

The choices enumerated are local. Sections 3–4 ensure every genuine solution leads to a successful branch and every combined value corresponds to a real edge set.

## 6. Bicritical graphs

First take the required edges. High demands are then fully met and other occupied endpoints need no further edge. We are left with an ordinary deletion query in a bicritical graph, with at most $O(P)$ vertices removed.

### 6.1 No two-vertex cut

A bicritical graph on at least four vertices is connected and has no cut vertex. Otherwise deleting one vertex in each of two components, or deleting a cut vertex and trying a second deletion in different components, gives a parity contradiction. Every edge is usable. With no two-vertex cut the graph is 3-connected. By the [Edmonds–Lovász–Pulleyblank characterization](https://www.numdam.org/item/ITA_2005__39_1_93_0.pdf#page=14) it is a brick and has no nontrivial tight odd cut.

In a constant-weight brick on more than ten vertices, two edge sets with identical degree vectors have equal weights. There are two steps.

* The vertex degree equations determine the affine hull of the perfect matching polytope. The average of all perfect matchings is positive at every edge and strict on every nontrivial odd-cut inequality. Apply Edmonds' perfect matching polytope theorem. In particular each integral zero-degree vector, with incident coordinates summing to zero at each vertex, lies in the real span of the perfect matching vectors.
* The graph is not a Petersen brick. By [Lovász's matching lattice theorem, as stated by Abdi and Silina in Theorem 1.1](https://arxiv.org/pdf/2508.15602#page=3), every such integer vector is an integer combination of perfect matching vectors. Taking the degree at a vertex shows the coefficients sum to zero. Constant weight gives total weight zero. This also works in groups of even order, where dividing a group element by two could be invalid.

Thus for a prescribed set of vertices to cover, finding one ordinary matching suffices. Enumerate directly on at most ten vertices, including the Petersen exception. For example, label the edges of one pentagon in the Petersen graph 1 and all others 0 modulo 2. All perfect matchings agree, but deleting two nonadjacent vertices of that pentagon permits both residues.

**Testing constancy.** In a large brick choose a spanning tree, use vertex potentials to zero its edge weights and assign vertex signs $\pm1$ by the tree bipartition. Every chord between opposite signs must have residual weight zero. For each same-sign chord multiply the residual weight by its endpoint sign. All these signed weights must agree. For necessity use the integral zero-degree result. Give an opposite-sign chord coefficient one, or give two same-sign chords their respective signs with the second negated. Fill in tree coefficients by eliminating leaves to reach zero degree. The root also balances since the signed sum of degrees is zero. For sufficiency the signed total degree of any zero-degree vector equals twice the signed sum of its same-sign chord coefficients. This calculation takes place in the integers, so that coefficient sum is zero.

### 6.2 A two-vertex cut

Among all two-vertex cuts $\{u,v\}$ and their resulting components, choose a smallest component $A$. Each component after deleting $u,v$ has a perfect matching and is even. Put $A$ together with $u,v$ on one side and all remaining vertices together with $u,v$ on the other. Put every original $uv$ edge on the latter side. Add a virtual edge $uv$ to each side.

Both augmented sides are bicritical. After deleting two vertices from one side, use the corresponding matching of the whole graph. If both ports are covered externally, use the virtual edge instead. The undeleted exterior has even internal order, so it cannot cover just one port. A virtual edge may also replace an original $uv$ edge. The first side has no two-vertex cut. Otherwise at most one resulting component contains the surviving ports, since the virtual edge connects them when both remain. Another component would give a smaller choice. For the cut $u,v$ itself, $A$ is connected. Thus each step peels off a piece handled by Section 6.1.

Before adding virtual edges, either side admits coverage of both ports or neither. The latter follows from bicriticality. For the former take an edge from a port into that side and extend it to a full matching, then use parity. Let $b_{11}$ and $b_{00}$ be the respective weights on the $A$ side. Each is unique since the other side's completion can be fixed. Give both virtual edges weight $b_{11}-b_{00}$. Each side then has constant weight. Conversely testing constancy on both augmented sides suffices to check the whole graph.

After actual vertex deletions, each virtual edge represents an earlier piece. Store its table for the four port occupancy states $00,01,10,11$. Let the outside enforce deletion of the ports themselves. With no internal deletion, only $00,11$ occur, differing in cost by the virtual weight. Treat it as an ordinary edge and add back the constant for $00$. With internal deletions enumerate the port patterns and add the corresponding tables. In a given piece the represented interiors are disjoint, so at most $O(P)$ are affected. Handle the remainder by Section 6.1. Even if forbidden virtual edges are removed, two solutions of equal degree can still be compared in the original brick. Continue to the last piece and trace the tables back to recover edge indices.

## 7. Complexity and weight sizes

At each decomposition node keep only states with $P\le q$. At most $q$ vertices have nonunit demands and there are at most $U+2D$ required edges. Both state count and local enumeration per state are $N^{O(q+1)}$. Memoize by node and state so the exponent does not accumulate with depth.

For integers, repeated negation of internal matching weights requires a size bound. Each marker represents a contracted block of original vertices. These blocks are disjoint. A current edge has its original weight plus actual internal completion weights exposing its endpoints in the two blocks, minus a fixed offset per block. Ordinary vertices have offset zero. Initially there are no markers. If the current common matching weight is $c$, contract the exterior of $C_i$ to the new marker. Take a parent matching using entrance $e$. The new weight $-h_e$ is exactly its entrance weight plus the exterior completion minus $c$. Thus the new block offset is the sum of the old exterior offsets plus $c$. Only the root may have nonzero $c$, and along each branch at most one block carries it. Individual edge weights are $O(NW)$ and state totals are $O(N^2 W)$. Successive virtual edge weights in Section 6 are differences of two actual edge sets on the represented pieces.

Keep one witness per total and deduplicate pairwise sums when merging. A finite-group table has at most the group order many entries. This proves Theorem 1. The integer bound is pseudopolynomial for binary weights. On increasing paths in an upper triangular graph, giving distinct powers of two to visited vertices allows two deletions to yield exponentially many distinct answers.

## 8. Reproduction

Use Python 3.10 or newer and NetworkX in this directory. The code implements integers and cyclic groups, returning zero-based input edge indices.

~~~sh
python3 -B -m unittest -v test_holes
python3 -B verify_holes.py
python3 -B verify_holes.py --extended
~~~

~~~python
from holes import ConstantGraph, spectrum

edges = [(i, (i + 1) % 8, 0) for i in range(8)] + [(0, 4, 4), (0, 2, 7)]
H = ConstantGraph(8, edges)
assert set(H.delete([1, 5])) == {4, 7}
A, table = spectrum(8, edges + [(1, 5, 0)], max_deleted=2)
assert set(table) == {0, 4, 7}
~~~

The constructor raises an error if $H$ lacks a perfect matching and `NotConstant` if weights vary. An infeasible query returns an empty table. The function `spectrum` searches as in Corollary 2 and returns `None` for undecided when its deletion limit finds no matchable constant-weight remainder. If the original graph has no perfect matching, it returns an empty vertex set and empty table.

| Coverage | Inputs | Constant-weight inputs | Deletion queries | Queries with multiple totals |
| --- | ---: | ---: | ---: | ---: |
| Four vertices, each pair absent or labeled $-2,0,1$ | 4,096 | 1,665 | 13,320 | 0 |
| Six vertices, all red and blue colorings of one representative per unlabeled simple graph | 141,795 | 8,708 | 278,656 | 11,728 |
| Six to twelve vertices, random graphs, designed barriers, parallel copies and changed weights, seed 738971 | 16,000 | 11,149 | 195,149 | 9,958 |

The six-vertex row counts colorings of representatives with possible isomorphic repetitions. The random test enumerates matching differences, samples constant-weight labels from a nullspace over a prime field, then changes one edge to test recognition. An independent vertex-subset recurrence computes the spectra and checks the returned edge indices. Finite checks cannot replace the general arguments of Sections 3 and 4.

**Open step.** For general graphs modulo three, when a residue is missing, can one always remove a constant number of vertices to leave a matchable graph with a single residue? If so, enumerate within that constant bound as in Corollary 2. Failure to find such a deletion set would then certify that all residues occur. For an exact red count the parameter can grow and a further argument is needed.
