# Bipartite Exact Matching with few distinct cycle gains

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

## Result

Given a bipartite graph $G$, integer edge weights $w$ and an integer target $r$, call perfect matchings adjacent if their symmetric difference is one alternating cycle. Let

$$S(G,w)=\{|w(N)-w(M)|:M,N\text{ adjacent},\ w(N)\ne w(M)\}.$$

**Theorem.** For fixed $s$, under the promise $|S(G,w)|\le s$, one can deterministically decide in polynomial time whether a perfect matching of weight $r$ exists and find one if it does. The result covers red and blue edges and arbitrary binary-encoded integer weights. No list of the gains is needed in advance, and the magnitudes need not be bounded.

For instance, the only two magnitudes might be coprime and growing. For $a=t,b=t+1$, take a collection of disjoint cycles of lengths $2t,2t+2$ with alternating red and blue edges. The number of attainable totals can be arbitrarily large. The theorem applies to arbitrary bipartite graphs.

We convert the magnitudes into bounded integer vectors, prove that these can be represented by linear edge weights, and use the [vector matching theorem](vector-projection.md). No priority claim is made. The polynomial degree can depend on $s$.

## 0. Finding candidates without a supplied list

Find a reference perfect matching $M_0$ or reject if none exists. Use the samples in [the integer generation formula (1)](small-support.md). Contract the reference edges and keep arcs within strongly connected components. Each such arc gives two closed walks of length at most $2n$, where $n$ is the size of each side. Decompose the walks into simple cycles and flip each cycle separately from $M_0$. Collect their nonzero absolute gains in $T$. Then $T\subseteq S(G,w)$ and $|T|\le s$.

The difference in weight between a matching and $M_0$ is an integer combination of these sampled magnitudes with sum of absolute coefficients at most $4n^2$. Each of at most $n$ arcs contributes the difference of two walks, each decomposed into at most $2n$ cycles. Thus between any two matchings the corresponding bound is $8n^2$. This uses just the path cancellation in (1), independently of the fixed-group theorem.

Enumerate integer coefficients in $[-8n^2,8n^2]^T$ and list the positive values obtained. Try every subset of at most $s$ listed values. Both enumerations take polynomial time for fixed $s$, with polynomial bit lengths. One subset is exactly $S(G,w)$. If $T$ is empty the weight is constant.

Run the supplied-list algorithm below on each candidate. Accept only a directly verified witness. A wrong list may violate the promise. Skip it upon contradiction and stop each attempt at the polynomial bound in the proof. Alternatively interleave the attempts until they return or reach a common bound. The true candidate ensures completeness. This algorithm assumes $|S(G,w)|\le s$ without needing to recognize the promise.

## 1. Preserving short additive relations

Suppose the supplied $S=\{a_1,\ldots,a_s\}$ contains every nonzero gain magnitude. Handle graphs with no matching or constant weight first. Make a matrix $A$ of all integer rows $z$ with

$$\|z\|_1\le4,\qquad z\cdot(a_1,\ldots,a_s)=0.$$

Choose as columns of $B$ an integer basis over $\mathbb Q$ of the rational kernel of $A$, clearing denominators as needed. Both the number of rows and the magnitudes of the entries are bounded in terms of $s$, since only finitely many matrices $A$ are possible. Define $\phi(a_j)$ as row $j$ of $B$, extend by oddness and set $\phi(0)=0$.

The map preserves every signed zero-sum relation of at most four terms. There is a rational vector $\lambda$ with

$$\lambda\cdot\phi(t)=t\quad (t\in S\cup(-S)\cup\{0\}),$$

because $(a_1,\ldots,a_s)^\top$ belongs to the kernel of $A$.

## 2. Integrating gains on perfect matchings

Label each oriented adjacency $M\to N$ by $\phi(w(N)-w(M))$. The sum along a path depends only on its endpoints.

The vertices of the perfect matching polytope are the 0/1 incidence vectors of perfect matchings. Two are adjacent exactly when their symmetric difference is one cycle. Multiple cycles allow independent exchanges producing a different pair with the same midpoint. With only one cycle, setting the coordinates outside the union to zero leaves exactly the two vertices. A two-dimensional face has at most four vertices, since some two coordinate projections together are injective on its affine hull and each coordinate takes only two values at the vertices. The short-relation condition therefore makes every two-dimensional boundary sum zero.

Here is a direct reason these face boundaries generate the cycles of the polytope graph. Order the vertices by a generic linear objective and eliminate a highest vertex $u$ from a closed walk. In the vertex figure at $u$, the vertices corresponding to downward edges induce a connected subgraph. A strict half-space selects them and each has a decreasing path to a common minimum. One can cut the vertex figure with a sufficiently close hyperplane, then perturb the order to remove ties. Thus the two downward edges through $u$ are joined by a sequence of two-dimensional faces. Both edges incident to $u$ in each of these faces descend, so every other vertex of that face lies below $u$. Replace the passage through $u$ by the boundary walks avoiding it, canceling backtracks. Repeated elimination proves the assertion.

Integrate from $M_0$ to get $f(M_0)=0$ and

$$\lambda\cdot f(M)=w(M)-w(M_0).$$

Compute $f(M)$ by flipping the cycles of $M_0\triangle M$ one at a time.

## 3. An affine representation on bipartite graphs

**Lemma.** Suppose a function $f$ satisfies

$$f(N)-f(M)=\phi(w(N)-w(M))$$

on adjacent matchings and $\phi$ satisfies Section 1. Then $f$ is affine in the perfect matching incidence vectors of a bipartite graph. We prove this one coordinate at a time by induction on the number of edges, allowing parallel edges. With a positive matching size, an additive constant can be distributed evenly among the matched edges.

### 3.1 Reductions

Delete edges used by no perfect matching. For a disconnected graph, fix the other components and apply induction to each component. The gain of each local step is independent of the other components, so the local functions add up to $f$ up to a constant. For parallel edges retain a representative. Switching to another copy has a fixed increment from that two-edge cycle, which can be assigned directly to the copy.

We may now assume the graph is connected, simple and bipartite, with every edge in a perfect matching. Let the two sides be $U,V$, of size $n$ each. Every nonempty proper $X\subset U$ satisfies $|N(X)|\ge |X|+1$. Equality in ordinary Hall would make every edge from $U\setminus X$ to $N(X)$ unusable, contradicting connectivity. Conversely, for $n\ge2$ the strict Hall condition implies connectivity and extendibility of every edge, by deleting its endpoints and applying Hall's theorem.

### 3.2 A nontrivial tight cut

If some $1\le |X|\le n-2$ satisfies $|N(X)|=|X|+1$, put $T=N(X)$. Every perfect matching uses exactly one edge between $U\setminus X$ and $T$. Contract $X\cup T$ and its complement in turn to obtain two smaller bipartite graphs. Retain the identities of cut edges. A perfect matching corresponds to a pair of matchings $M_1,M_2$ choosing the same cut edge $e$.

On side $i$, choose a representative $L_i(e)$ among matchings required to use $e$. Minimize the same generic tie-breaking linear objective for every $e$. For distinct $e,e'$, the symmetric difference of $L_i(e),L_i(e')$ has just the cycle through the contracted vertex. Any other cycle would allow an improvement for one of these two constrained optima.

Pairing a matching on either side with the appropriate representative on the other side thus preserves adjacency. If the cut edge stays the same, the other side is unchanged. Otherwise the two cycles splice at the cut edges to form a single cycle. The original weight remains linear in the smaller graph. Add the weight of the other representative, excluding its cut edge, to the chosen cut edge. Induction applies to both restricted functions. We also have

$$f(M_1,M_2)=f(M_1,L_2(e))+f(L_1(e),M_2)-f(L_1(e),L_2(e)).$$

For fixed $e$, the changes on one side do not depend on the other side. The last term depends only on $e$ and can be absorbed into its edge weight. This proves the lemma in this case.

### 3.3 The remaining bipartite brace

We now have $|N(X)|\ge |X|+2$ for $1\le |X|\le n-2$. In particular any two disjoint edges extend together to a perfect matching, by deleting their four endpoints and applying Hall's theorem. For $n\ge3$ both sides have minimum degree at least three. The corresponding expansion on the column side follows by taking complements.

For $n\le2$ the statement is immediate. For $n=3$ the graph is $K_{3,3}$. The six matchings are pairwise adjacent. The three even permutations and the three odd ones have equal sums of incidence vectors. This is the only independent affine relation since the polytope dimension is $9-6+1=4$. Pair even permutations with odd ones in any order. Their three weight differences sum to zero, so the three corresponding $f$-differences do too. Hence $f$ is affine.

Let $n\ge4$. Write $P$ for the polytope and $P_e$ for its face avoiding edge $e$. In every spanning edge-deletion subgraph retaining strict Hall the dimension is

$$\text{number of remaining edges}-2n+1.$$

Indeed every edge is usable, so the average of all perfect matchings is coordinatewise positive. The degree equations have rank $2n-1$ and determine the affine hull, using the bipartite polytope description by those equations and nonnegativity.

Deleting any one edge preserves strict Hall. Sets of at most $n-2$ rows originally had two units of slack, and sets of $n-1$ rows still see all columns by the column degree bound. Thus $P_e$ is a facet. Fix $e$. Extend the affine representation of $f$ on $P_e$ from induction to the whole space and subtract it, leaving $g$ zero on $P_e$.

Call another edge $p$ suitable if deleting $e,p$ preserves strict Hall. Then $P_e\cap P_p$ has codimension one in $P_p$. On $P_p$, the function $g$ is affine by induction and vanishes on the intersection, hence

$$g(x)=c_p x_e.$$

It remains to prove that $g$ has the same value at all matchings using $e$.

**A vertex of degree at least four.** Put this vertex on the row side and choose two incident edges $e,p$. Then $p$ is suitable. The singleton row retains two neighbors. For larger row sets of size at most $n-2$ containing this row, remove it and use two units of expansion on the remainder to get at least $|X|+1$ neighbors. Sets of $n-1$ rows still see every column. Every matching using $e$ avoids $p$, as required.

**Every degree is three.** Take $e=uv$ with $u\in U,v\in V$. Choose a row $a$ nonadjacent to $v$. At least two edges incident to $a$ are suitable.

Suppose instead that $p_1,p_2$ are distinct unsuitable edges at $a$. In the graph deleting $e,p_i$, some row set $X_i$ has neighborhood $T_i$ of size $|X_i|$. Indeed, the two deleted edges are disjoint, so any $n-1$ rows still see all columns. A smaller set can fail strict Hall only by losing exactly two neighbors. This forces $u,a\in X_i$ and $v\notin T_i$.

In the graph deleting only $e$, every neighbor of $X_1\cup X_2$ is in $T_1\cup T_2$. Each $p_i$ survives the other deletion, and $a$ is in both sets. Their union is proper, since otherwise $v$ would be seen. Strict Hall and inclusion-exclusion give

$$|T_1\cap T_2|\le |X_1\cap X_2|-1.$$

If the intersection of the row sets contains a vertex besides $u,a$, remove these two and apply two units of expansion in the original graph. This gives at least $|X_1\cap X_2|$ common neighbors, a contradiction. If the intersection is exactly $\{u,a\}$, the two neighbors of $u$ other than $v$ are both in $T_1\cap T_2$, again a contradiction.

Take two suitable edges $p,q$ at $a$ and write $t$ for the third. The disjoint edges $e,t$ extend together. This matching avoids both $p,q$, so $c_p=c_q$. Every matching using $e$ avoids at least one of $p,q$. Hence $g=c_p x_e$ on all matchings, completing the proof.

## 4. Computing the edge weights

The lemma guarantees solvability of a linear system. The algorithm does not need the tight-cut decomposition. Compute a linear basis of perfect matching incidence vectors by bipartite matching optimization. Given a partial basis, take a basis of its orthogonal complement. Minimize and maximize in each such direction. A nonzero value yields a new independent vector. If all extrema vanish, the current basis spans every matching vector. Its size is at most the number of edges.

Compute $f$ on these basis matchings by Section 2. Solve rational linear systems for the edge weights in each coordinate. Section 3 guarantees correctness on every matching. The incidence vectors are binary, so polynomial bit length suffices.

Let $D$ bound the coordinate magnitudes of $\phi$. Each coordinate of $f(M)$ lies in $[-nD,nD]$, because at most $n$ cycles need flipping. Enumerate all integer vectors $b$ in that box with $\lambda\cdot b=r-w(M_0)$ and invoke the [vector matching algorithm](vector-projection.md). The dimension and $D$ depend only on $s$.

For red and blue edges with only the bound $s$ supplied, one can directly enumerate subsets of $\{1,\ldots,n\}$ of size at most $s$. Keep each attempt within the specified search depth, finite direction set and vector box. Abandon a trial on an undefined gain, inconsistent equations or failed interpolation. Verify the matching and original weight of every reported solution. Thus wrong lists cannot create a false positive, and one correct list ensures completeness.

## 5. Limit of the parameter

In a complete bipartite graph with a blue diagonal and all other edges red, flipping a length-$2j$ cycle from the diagonal matching realizes gain $j$ for each $j=2,\ldots,n$. The number of gains can therefore grow. A [subsequent proof](solid.md) extends the affine representation of Section 3 to Birkhoff–von Neumann graphs using only three-term additive relations and proves the integer relation statement for arbitrary abelian groups. General graphs present a further obstruction.

## 6. Finite checks

Run `python3 verify_lift.py`. Let $m_i$ be the incidence vector of matching $M_i$. If two sums of at most two directed adjacency differences $m_j-m_i$ each agree, the corresponding sums of $f_j-f_i$ must agree. Collect these constraints in $C$. The matrix $A$ with rows $(1,m_i)$ satisfies $CA=0$. Elimination over prime fields gives lower bounds on both rational ranks. If they sum to the number of matchings, then $\ker C=\operatorname{im}A$ over the rationals. This checks all edge-weight choices at once for each tested graph.

The check passed for all 65,536 spanning subgraphs of $K_{4,4}$ and all 32,768 spanning subgraphs of $K_6$, with 7,444 and 3,264 distinct matching families respectively. The latter is finite evidence only.

## 7. Why four-term relations do not suffice in general graphs

A **12-vertex red and blue counterexample** rules out the direct extension of Section 3.

Replace vertex 0 of the outer pentagon of the Petersen graph by a triangle, attaching the three old neighbors to distinct triangle vertices. The following list uses zero-based edge indices. Color $1,3,4,5,14,15$ red and all other edges blue.

```text
0  (1,2)     1  (2,3)     2  (3,4)     3  (0,1)     4  (4,10)    5  (11,5)
6  (0,10)    7  (0,11)    8  (10,11)   9  (1,6)    10  (2,7)    11  (3,8)
12 (4,9)    13  (5,7)    14  (6,8)    15  (7,9)    16  (8,5)    17  (9,6)
```

Here are the eight perfect matchings $M_0,\ldots,M_7$ in edge indices.

```text
 1  3  4  5 14 15
 1  3  8 12 13 14
 2  3  8 10 16 17
 3  4  5 10 11 17
 0  2  5  6 14 15
 5  6  9 10 11 12
 0  4  7 11 13 17
 1  4  7  9 15 16
```

Their weights are $(6,3,1,3,3,1,1,3)$ and every pair is adjacent. Set $\phi(2)=0$, $\phi(3)=\phi(5)=1$ and extend by oddness. This preserves all signed relations of at most four terms but misses $3+3=2+2+2$. Every increment of $f(M_i)=[i=0]$ is $\phi$ of the original weight difference.

Yet direct coordinatewise addition gives

$$m_1+2m_3+m_4+m_7=2m_0+m_2+m_5+m_6.$$

An affine $f$ would have equal sums on both sides. The actual sums are 0 and 2. The script `verify_lift.py` checks these assertions too.

This refutes the sufficiency of four-term relations. The example itself satisfies the bounded-change theorem. A [later construction of unbounded degree](unbounded.md) extends the obstruction to every fixed relation length. Even with only three nonzero absolute gains, an affine encoding by fixed-dimensional integer vectors with bounded single-step changes may fail to exist.
