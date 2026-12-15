# Exact Matching on two odd cycles joined by a perfect matching

**Proposal.** General Exact Matching admits a deterministic polynomial-time reduction to the following problem. The reduction gives a bijection on solutions at the requested target, with efficient maps in both directions.

* The input consists of a permutation $\pi$ of $0,\ldots,D-1$ for odd $D\ge 5$ and an odd integer $1\le k\le D$.
* Keep exactly $k$ labels. In both cyclic orders, the natural order and $\pi$, the forward distance between every two successive kept labels must be odd. Include the gap through the end of the list. For one kept label the distance back to itself is $D$.

The orders can be required to share no unordered pair of consecutive labels. The construction may give $k$ close to $D$, but $D-k$ is unbounded. The reduction leaves the deterministic polynomial-time decision problem open.

[Reference implementation](odd_cycles.py) · [Finite checks](check_odd_cycles.py)

## 1. The graph and the reverse reduction

Make two disjoint cycles $A,B$ in the given orders. For each label join its two occurrences by a red edge, called a spoke. All cycle edges are blue. The red edges form both a perfect matching and the cut between the two odd cycles.

In any perfect matching, the number of spokes used is odd by counting vertices on one side. Once their labels are fixed, each remaining run on either cycle is a path. A path has a perfect matching exactly when its order is even, and then the matching is unique. These run lengths are precisely the forward distances minus one. This gives the reverse reduction to Exact Matching and a bijection even when the two orders have common adjacent pairs.

For the forward reduction we first build two path forests joined by spokes. We count **omitted** spokes. We then complete the forests to cycles, forcing every new spoke to be used whenever the omission count is at most the requested cutoff.

## 2. Encoding a graph by two path forests

Let the source be an undirected graph on $2N$ vertices with $s$ edges, maximum degree $\Delta$, colors $c_e\in\{0,1\}$ and target $r$. A solution is a perfect matching of total color $r$. Parallel edges have distinct IDs. Ignore loops. For now assume $N\ge 1$, no isolated vertices and $0\le r\le N$. Section 4 covers the other inputs.

Set
$$
q=\max(N+1,2\Delta+2),\qquad t=(2q+2)N+2r.
$$

At the endpoints of every edge $e=uv$, choose integers $a_{u,e},a_{v,e}\in[0,q]$ with sum $q+c_e$. The numbers at each vertex must be distinct. Process the edges in input order. Try $1,\ldots,q$ at the first endpoint, which determines a number in $[0,q]$ at the other endpoint. At most $2(\Delta-1)$ choices are excluded by earlier edges.

For each source vertex make a separate block with $2q+1$ labels, indexed locally by $i=0,\ldots,2q$. Label $i$ has two vertices $L_i,R_i$ joined by a spoke. For even $i$, put $L_i$ on side $A$ and $R_i$ on side $B$. For odd $i$, reverse these assignments. Add three kinds of blue edges.

1. In each block add $R_iL_{i+1}$ for $0\le i<2q$.
2. For each source edge $e=uv$ join $L_{2q-2a_{u,e}}$ in block $u$ to $L_{2q-2a_{v,e}}$ in block $v$. These edges lie on side $A$.
3. Partition the source vertices into pairs, independently of the graph. For each pair join the two final $R_{2q}$ vertices on side $B$.

On each side the edges within blocks form a matching, as do the edges between blocks. Each internal blue edge has at most one endpoint that can meet an external edge on that side. Thus every component is a path on at most four vertices, counting an isolated vertex as a path. An internal adjacency occurs on only one side. A common external adjacency would require both endpoint numbers of a source edge to be zero, contradicting their positive sum. Add one more label with only its spoke, making the number of labels
$$
h=2N(2q+1)+1.
$$

**Counting omissions.** The internal edges of a block, including the spokes, form the path
$$
L_0,R_0,L_1,R_1,\ldots,L_{2q},R_{2q}.
$$
They each cover one $L$ and one $R$. Thus a perfect matching uses equally many external $L$ and $R$ endpoints in this block. Among the $R$ vertices only the last can be matched externally. Either the entire block uses its spokes, or one source edge and the edge to its paired block are used.

In the second case let $j=2q-2a$ be the index of the external $L$. Deleting $L_j,R_{2q}$ leaves two even paths, allowing empty paths. The unique completion uses the spokes before $j$ and the $2a$ internal blue edges from $R_j$ onwards. Exactly $2a+1$ labels, the suffix $j,\ldots,2q$, omit their spokes.

Consequently the chosen source edges form a matching $F$ covering a union of whole vertex pairs. Each such $F$ determines the pair edges and every internal completion uniquely. Summing the two suffix lengths for each selected source edge gives the omission count
$$
(2q+2)|F|+2\sum_{e\in F}c_e.
$$
If $|F|\le N-1$, this is at most $(2q+4)(N-1)<(2q+2)N$ by the choice of $q$. Exactly $t$ omissions therefore force a perfect matching of color sum $r$. Every such source matching covers all pairs and has exactly one completion.

## 3. Completing the forests without changing small omission counts

**Lemma.** Let $A_0,B_0$ be any two path forests on the same $h\ge1$ labels. For a nonnegative integer $t$, one can extend each to a single cycle on the same enlarged label set of size $D=O(h(t+2))$, with $D\equiv h\pmod 2$. The common adjacencies are unchanged. For every omission count from zero through $t$, adding the new spokes gives a bijection from the original perfect matchings at that count to the completed ones.

**Proof.** Identify each pair of spoke endpoints with its label for the purpose of reasoning about the blue edges. On the omitted labels the chosen blue edges form one perfect matching of each side. Together these are vertex-disjoint cycles alternating between the sides, with a common edge used twice counted as a 2-cycle. Conversely such a collection determines the two matchings, using spokes elsewhere. The total number of vertices in the collection is the omission count.

Let $p$ be the sum of the two numbers of paths, including singletons. Take
$$
b=4(t+2),\qquad m=pb,\qquad D=h+2m.
$$
Introduce labels $E_i,O_i$ indexed modulo $m$. Start with the following two cycles on the new labels alone.
$$
\begin{aligned}
A &: \quad E_iO_i,\quad E_iO_{i+1},\\
B &: \quad O_iE_{i+1},\quad O_iE_{i+2}.
\end{aligned}
$$
Indeed, reading the pairs $(O_i,E_i)$ in increasing cyclic order gives $A$, and reading $(E_{i+1},O_i)$ gives $B$. These cycles share no edge since $m\ge16$.

Assign all $p$ paths distinct indices $j$ from $0,b,\ldots,(p-1)b$. For a path of $A_0$, replace $O_jE_j$ in $A$ by a traversal of that path between those endpoints. For a path of $B_0$, use $E_{j+1}O_j$ in $B$. Each resulting cycle contains every label once. Distinct insertion sites have disjoint new endpoints even across sides. Hence every old adjacency is preserved on its original side and there are no new common adjacencies.

We show that any alternating cycle through a new label has length greater than $t$.

* **Only new labels.** Orient the cycle to start from an $E$ along an $A$ edge. Every two steps go from $E_i$ to $E_{i+s}$ for $s\in\{1,2,3\}$. The increments sum to a positive multiple of $m$, so the length is at least $2m/3>t$.
* **Both old and new labels.** Take a maximal run of new labels. Its two end labels are distinct because a new label has at most one edge to an old label. If the ends belong to different insertion sites, their circular index distance modulo $m$ is at least $b-1$. Each internal edge moves at most two indices, so the run uses at least $(b-1)/2>t$ internal edges.
* **Both ends at one site.** The two edges from the run to old labels have the same side. Closing the new run by the removed edge at the site gives a shorter alternating cycle in the initial pair of cycles on new labels. The first bound applies to that cycle.

Every new spoke is therefore present through the cutoff. Deleting those spokes recovers precisely a matching on the original forests, and the extension by all new spokes is unique. This proves the lemma.

The cutoff matters. With one original label, two empty forests and $t=0$, the construction gives $D=33$. In the implementation's numbering before relabeling, the eight omitted labels $1,0,19,22,25,28,31,32$ form an alternating cycle in that order. This extra solution has no counterpart on the one-label core.

## 4. The reduction, witnesses and bit complexity

Apply the lemma to Section 2 and take $k=D-t$. Here $h$ is odd, $t$ is even and $D>t$, so $k$ is positive and odd. Relabel by position on the first cycle starting at zero. The second cycle in those coordinates is $\pi$.

To lift a source matching, omit exactly the suffixes found in Section 2 and keep all other labels. To project, undo the relabeling, pair the omitted runs on both sides, and read off the source edges from the chosen edges of type 2. The cutoff lemma and the uniqueness of the path completions show that the maps are inverse on the requested solutions. They preserve separate choices of parallel edges.

The empty graph at target zero has just the empty matching. All other empty-graph targets, odd orders, isolated vertices and out-of-range targets give no solution. Use the one-label core with no forest edges for these cases. Set the cutoff and required omission count to zero for the unique positive case and to two for the negative cases. The lemma gives exactly the required count of solutions in either case.

For an explicit source edge list, after preprocessing $N\le s$. Thus $q=O(N+s)$ and $h,t=O(N(N+s))$. Since $p\le2h$, the output has $D=O(N^2(N+s)^2)$ labels. Port assignment takes at most $sq$ trials. Listing the paths, traversing the cycles and translating witnesses all use polynomially many operations on integers of polynomial bit length. In particular, isolated vertices can be detected by counting distinct endpoints before allocating arrays indexed by all vertices. The standalone lemma's size bound uses the **numeric** cutoff, so it gives no polynomial input-bit bound for an unrestricted cutoff encoded in binary.

## 5. Additional properties of the output graph

For odd $D\ge5$, the graph is simple, cubic, connected and nonbipartite. A 4-cycle must use exactly two spokes, which requires a common adjacency in the orders. The reduction excludes such adjacencies.

Each single spoke has a unique completion. These $D$ minimum-red solutions project to the coordinate unit vectors on the spokes, so their convex hull is a simplex of dimension $D-1$. The all-spoke matching adds a dimension. The $2D$ vertex degree equations on $3D$ edges are linearly independent over the reals. Indeed a dependence would assign opposite coefficients at every adjacent pair of vertices, hence zero on an odd cycle and then everywhere. The perfect matching polytope therefore has dimension $D$, and the minimum-red face is a facet.

In the $D$ minimum-red solutions each spoke occurs once and each cycle edge occurs $(D-1)/2$ times, by rotation on each side separately. In particular every edge occurs in some minimum solution and is absent from another.

A tight cut is crossed exactly once by every perfect matching. The all-spoke matching forces any tight cut to separate the endpoints of just one spoke. If it also cuts $c$ cycle edges, the average number of crossings over the minimum solutions is
$$
\frac{1}{D}+\frac{c(D-1)}{2D}=1.
$$
Thus $c=2$. A cycle crosses any cut an even number of times, so one cycle lies wholly on one shore. On the other cycle only the endpoint of the separated spoke can be on the opposite shore. Every tight cut is trivial.

## 6. Reproduction

Run from the repository root with Python 3.11 and the standard library.

~~~sh
python3.11 -B research/matching-notes/check_odd_cycles.py
~~~

Observed with Python 3.11.15, seed 194754022.

~~~text
closures=59 completed=57 core_matchings=3078 graphs=686 max_size=129529 new_starts=17520 odd_pairs=372 roundtrips=44 solutions=1100 targets=2080
All checks passed.
~~~

* The checker enumerates perfect matchings of each source and its expanded core independently. It compares the omitted sets with multiplicities at every target from zero to half the order. The inputs include all simple red-blue graphs without isolated vertices on two and four labeled vertices, plus 12 seeded samples at each of orders 2, 4, 6 and 8 allowing parallel edges.
* It constructs the full permutation for 57 selected targets, directly checks both cyclic gap tests, and recovers all 44 witnesses for these targets. The largest permutation in this sample has 129,529 labels.
* For the 49 ordered pairs of three-label path forests at cutoff four and ten sampled pairs on nine labels with cutoffs in $[6,24]$, it checks for alternating closed walks from every new label through the cutoff. The eight-label example beyond the cutoff is checked separately.
* For orders five and seven, fixing the first cycle and identifying rotations and reversals of the second gives 372 pairs. Direct enumeration checks the spoke-set correspondence and minimum-solution edge frequencies. Additional tests cover invalid witnesses, loops, parallel edges with opposite endpoint orders, empty inputs and large binary integers.

These checks cover finite instances. The argument for arbitrary inputs is in Sections 1–5. The explicit construction can be large even on tiny examples. For instance, from this directory the following example with two parallel edges gives a permutation on 3,915 labels.

~~~python
from odd_cycles import reduce_graph

instance = reduce_graph(2, [(0, 1, 1), (0, 1, 0)], 1)
pi, k = instance.permutation()
kept = instance.lift((0,))
assert (len(pi), k) == (3915, 3899)
assert instance.project(kept) == (0,)
~~~
