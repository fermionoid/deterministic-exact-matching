# Bipartite matching sums in deterministic FPT time by group order

> **Codex-assisted proposal for review** by @syoummer. Codex assisted with the argument, internal checks and exposition. This proposal builds on earlier drafts and has not been independently certified.
>
> Repository baseline [437bec5](https://github.com/fermionoid/deterministic-exact-matching/tree/437bec55d3589f12e4ea5d81da67498deda4eb65). The [fixed-group proof](../fixed-group.md) was available when preparing this note. This is a proposed extension, with no claim of priority.

## 1. Claim and proof plan

**Proposed theorem.** Given an explicit bipartite multigraph with one label per edge in a finite abelian group $G$ of order $q$, output all attainable perfect matching sums and one original perfect matching for each. With a group addition table and total bit length $L$, the proposed deterministic bit bound is

$$
f(q)(L+2)^c
$$

for a computable function $f$ and an absolute constant $c$. A cyclic modulus and binary edge weights also suffice by constructing the table and reducing the weights. The parameter is the numerical group order. Using a modulus larger than the graph to distinguish exact red counts gives no polynomial bound for [Exact Matching](https://chaoxu.prof/pages/open-problems.html).

The [earlier algorithm](../fixed-group.md) permits the exponent to depend on $G$. [Bodine and Kerger, Corollary 9.6](https://hexagonmath.org/pdf/2612.04119v2#page=41) also handle minimum cost for fixed groups. Their [branch enumeration](https://hexagonmath.org/pdf/2612.04119v2#page=81) allows the number of guessed objects to depend on the group order. Here we seek feasibility and witnesses with a uniform exponent.

The obstacle is that a matching may use very few edges across a cut while there are arbitrarily many choices for these edges. We obtain several orders with small matching crossings, combine them into one layout, then reduce the **actual number of edges** across each cut. We sweep from right to left. The original prefix allows a bound on reachability failures. The reduced suffix allows deterministic symbolic rank queries. A representative set joins the two arguments.

We use [Bodine and Kerger, Theorem 1.3](https://hexagonmath.org/pdf/2612.04119v2#page=5) as an external theorem. Write $\Sigma(D)$ for the sums of vertex-disjoint simple directed cycle collections in a labelled directed multigraph, including the empty collection. Loops and parallel arcs are allowed. For $q\ge 2$ there is a computable integer bound $\kappa(q)$ such that

$$
\Sigma(D)\ne G\ \Longrightarrow\
\exists X,\ K<G\quad |X|\le\kappa(q),\qquad \Sigma(D-X)=K.
$$

The equality matters. When a particular $h$ is missing, it ensures $h\notin K$. The algorithm needs the bound and never guesses $X$.

## 2. A computable cut bound

**Rounding lemma.** In a digraph with specified ordered pairs, let nonnegative rational vertex lengths $\ell_v$ sum to at most an integer $B$. Suppose every path for its own pair has length at least one, including both endpoints. We can hit all such paths, with endpoints deletable, using at most

$$
t(B)=2B^2\left(1+\binom{2B+1}{3}\right)
$$

vertices in deterministic polynomial time. For $B=0$ there are no paths.

**Proof.** Set $r=2B+1$ and $\epsilon=1/(1+\binom r3)$. While some pair remains connected in the required direction, choose a shortest simple path $P_i$ for that pair. Write $z_i(v)$ for the distance from its start including both endpoints. Prefix lengths on $P_i$ equal these distances, since a shorter prefix followed by the suffix could be simplified without increasing length.

Delete every reachable vertex whose interval $(z_i(v)-\ell_v,z_i(v)]$ meets a shifted grid $\theta+\epsilon\mathbb Z$. An offset uniform in one period deletes at most $B/\epsilon$ vertices in expectation. Try midpoints between successive endpoint residues modulo $\epsilon$, including the wraparound gap, and take a minimizing offset. This uses polynomially many rational operations of polynomial bit length. The path intervals tile an interval of length at least one, so each round deletes a vertex.

Call the spaces between successive grid points layers. On $P_i$ the surviving vertices of any one layer have total length at most $\epsilon$, since their intervals have disjoint interiors there. For an arc $u\to v$ from a reachable vertex, $z_i(v)-\ell_v\le z_i(u)$. Hence a later path cannot go up a layer between two points on $P_i$ because that whole segment was reachable in round $i$ and survived its deletions. It must visit any two points of distinct layers in reverse order to $P_i$.

For $i<j<k$, two common vertices of the three paths cannot be in distinct layers in both rounds $i,j$. Otherwise $P_j,P_k$ both reverse their order on $P_i$, yet $P_k$ must reverse their order on $P_j$. If two common vertices differ in layer in round $i$, they agree in round $j$, and every other common vertex differs from at least one of them in round $i$. Thus the triple intersection lies in one layer of round $i$ or $j$, and has length at most $\epsilon$.

If $r$ paths were chosen, their vertex multiplicities $m_v$ would give

$$
r\le\sum_v m_v\ell_v
\le 2B+\sum_{i<j<k}\ell(P_i\cap P_j\cap P_k)
\le 2B+\binom r3\epsilon<r
$$

by $m\le 2+\binom m3$. At most $2B$ rounds suffice. This proves the lemma.

**Application to a matching.** Number rows and columns by a reference perfect matching $M$. Subtract the matched edge label from every edge in its row. Contract the pairs and direct each remaining edge from its row position to its column position, retaining parallel alternatives to matched edges as loops. A matching differs from $M$ by a cycle collection in this digraph $D$, and the change of sum is its gain.

For a target $g$, put $h=g-w(M)\ne 0$. For each subgroup $K$ excluding $h$, lift the arcs $u\to v$ of gain $a$ to $(u,x)\to(v,x+a)$ over $G/K$. Require separation from $(v,0)$ to $(v,y)$ for every $v$ and every nonzero $y$ in the quotient. A surviving path projects to a nonzero closed walk modulo $K$, hence contains a nonzero cycle in its decomposition. Conversely, such a cycle gives a required path in the lift.

Minimize total nonnegative vertex length subject to the path inequalities of the lemma. This is an exact rational LP. One explicit formulation splits each vertex into an in-node and an out-node joined by a length variable and gives other arcs length zero. For each pair use separate potentials with start in-node at zero, end out-node at least one, and potential increase on every arc at most its length. Truncated distances, assigning one to unreachable nodes, show equivalence. The formulation has polynomial size in the lifted graph and pair list.

Let $\beta$ be the minimum of these optima over $K$, and put $B_0=q\kappa(q)$. If $h$ is missing, all copies of the structural deletion set for its subgroup are a feasible cut, so $\beta\le B_0$. Deleting one nonreference arc decreases $\beta$ by at most $q$. Indeed, in each quotient adding unit length to every copy of its tail repairs any solution after deletion. Whenever $\beta\le B_0+q$, round a minimizing lift with $B=B_0+q$ and project its cut to positions $T$. Then $|T|\le b_0=t(B)$ and all cycles of $D-T$ have gain in $K$.

## 3. Several orders from different matchings

Induct on $q$, starting with ordinary bipartite matching at $q=1$. Return the empty spectrum if no perfect matching exists. Treat each target $g$ separately, starting afresh with the input graph. Enumerate all minimal nonzero subgroups $P$ of $G$, each of prime order. Maintain a subgraph preserving existence of this target and a list of protected matchings called anchors.

For each $P$, recursively obtain a witness $M$ for $g+P$ in $G/P$ on the **current** graph. Absence rules out the target. If $w(M)=g$, return it. Otherwise $h=g-w(M)$ generates $P$. Protect $M$ and use Section 2 with this reference.

* If $\beta>B_0+q$, delete edges outside the union of all anchors, one at a time, recomputing $\beta$ with the same reference. Stop at the first $\beta\le B_0+q$. At that step $\beta>B_0$ still holds, so the target survives. If the union alone still exceeds the threshold, use the special branch below.
* With $\beta\le B_0+q$, obtain $K,T$ as above. Give the rows of $T$ separate initial layers and their columns separate final layers. Between these put the strongly connected components of $D-T$ in topological order, each component giving a common layer for its rows and columns. Every edge goes weakly forward. Only $|T|$ anchor edges go strictly forward. Record this order with $K,M$.

Within any one layer the original labels equal row plus column potentials modulo $K$. Indeed, in a component choose root-to-vertex path gains $\pi_i$ modulo $K$. Appending a common return path shows that an arc has gain $\pi_j-\pi_i$. Restore the subtracted row label. The other layers have no internal edges. Later deletions preserve all these properties.

In any order, every perfect matching has exactly the same number of edges across each prefix cut, namely the prefix row surplus. Thus this number is at most $b_0$. At a single layer at most $b_0$ rows match outside and at most $b_0$ columns match outside, by the following and preceding cuts respectively.

**Special branch.** If the union alone exceeds the threshold, there must be an earlier order, since the current reference alone has $\beta=0$. Use the first earlier order and its proper subgroup $K_1$. With at most $a$ anchors, where $a$ is the number of minimal nonzero subgroups, each cut has at most $ab_0$ actual edges. Sweep through layers keeping the selected crossing subset and sum charged so far, charging edges at their rows. For each pair of adjacent cut subsets require agreement on edges skipping the layer, and distinct used endpoints inside it. Delete those endpoints locally. Unequal remaining side sizes give no transition. Lift the known layer potentials arbitrarily from $G/K_1$ and subtract them, so every remaining internal edge has label in $K_1$. Recurse over $K_1$ for the spectrum of that layer on the remaining vertices. Add back exactly their potential sum. Store witnesses and predecessors. This constructs the required matching since $\beta>B_0$ guarantees existence. Section 9 accounts for the calls.

**After all orders.** Their subgroups intersect trivially. Otherwise the intersection contains some minimal $P$, impossible for its own subgroup $K$ excluding $h$. On the edges whose endpoints share a layer in every order, every undirected even cycle lies in one layer of each order. Its alternating sum belongs to every $K$, hence vanishes, including for parallel two-cycles. Assign row and column potentials in $G$ by propagation along a spanning forest of these edges. The cycle condition verifies every remaining equation. Subtract these potentials on **all** edges and record their total for restoration. Edges internal to every order now have label zero.

## 4. A layout by square blocks

A block is square and has a perfect matching. A depth-zero block has all labels zero. At positive depth set aside at most $b$ external rows and equally many external columns, leaving ordered square child blocks of smaller depth with perfect matchings. Edges between children go weakly forward. The external vertices need not be matched to each other.

To obtain this description start with the whole graph and use the orders successively. At level $j+1$ keep as internal pairs just the edges of its anchor with both ends in the current block and in the same layer of this order. Set all other vertices aside individually. Group the pairs by layer, so each child inherits a matching. After $j$ steps each block is contained in an intersection of $j$ original layers. If at most $s_j$ vertices per side of that intersection were lost, at most $jb_0$ partners per side can lie outside the intersection by the cut bounds, at most $s_j$ others were lost, and at most $b_0$ pairs cross layers of the new order. Thus take

$$
s_0=0,\qquad s_{j+1}=2s_j+(j+1)b_0,\qquad b=s_a.
$$

The child loses at most the previous losses plus the newly set-aside vertices. Depth is at most $a$. All leaf labels vanish by Section 3.

List external rows first, recursively list children in order, then list external columns. A leaf occupies a single position. Each edge goes weakly forward. At any cut between positions only the chain of unfinished ancestors contributes a row surplus $0\le d\le ab$. The prefix consists of complete maximal blocks and at most $ab$ additional vertices of each type.

## 5. Representatives under reachability failures

**Lemma.** In a directed graph with a source, each table item has a location and a matroid element. Suppose the table has total matroid rank at most $r$. Given a rank oracle and a failure budget $z$, one can retain at most

$$
H(z,r)=2^{2p+2},\qquad p=(z+2)r+z+1
$$

items so that for every deletion of at most $z$ vertices or arcs the reachable retained elements span all reachable elements. The number of operations and rank queries is $H(z,r)$ times a fixed polynomial in the input size.

**Proof.** We adapt the important-separator argument of Baswana, Choudhary and Roditty for [single-source fault tolerance](https://doi.org/10.1137/16M1087643). Split vertices so failures are arc deletions, using an extra permanent source if needed. Give every item a private sink leaf joined by one arc from its location, putting its label on the leaf. For source-containing sets $U$ define

$$
c(U)=|\delta^+(U)|+(z+2)\operatorname{rank}\{b_i:\text{leaf }i\in U\}.
$$

This integer function is submodular. Call a set important if no strict superset costs as little. An item is necessary if under some allowed failures it is reachable and outside the closure of the other reachable labels. Additionally delete its private arc and let $R$ be the reachable set. Evaluated in the original graph, $c(R)\le p$. Take an inclusion-maximal superset $U$ of $R$ costing at most $c(R)$. It is important. Its rank cannot rise since the boundary of $R$ has at most $z+1$ arcs. Thus the item stays outside, with its private arc on the boundary and the tail reachable inside $U$.

Enumerate candidates for such arcs under constraints $A\subseteq U$ and budget $p'$, initially just the source and $p$. Compute the minimum $\mu$ of $c$ and its largest minimizer $U_0$ under the constraints by polynomial-time submodular minimization, testing each vertex for possible inclusion. Minimizers are union-closed. Stop if $\mu>p'$. All relevant important sets contain $U_0$ by intersecting with $U_0$ and using submodularity on the union. If $U_0$ has empty boundary there can be no sought boundary arc with internally reachable tail.

Otherwise choose a boundary arc $e=uv$ of $U_0$, recording its item if private. Branch as follows.

1. Delete $e$ and decrease $p'$ by one. Important sets with $e$ on their boundary stay important since restoring it raises their cost by one and any superset's cost by at most one. Other internal reachability witnesses survive. The minimum drops by at most one.
2. Force $v$ into $A$. This covers the remaining important sets, and the minimum increases by at least one by maximality of $U_0$.

The measure $2p'-\mu$ falls in both branches, bounding the tree by $H(z,r)$. Every necessary item is recorded. If the table exceeds the bound, delete **one** unrecorded item and repeat from scratch. Each deletion preserves all required closures, proving the lemma.

## 6. The original prefix as a reachability problem

Consider a cut of positive surplus $d$ with its **original induced prefix**. It has $m+d$ rows and $m$ columns. The following graph, with a parameter-bounded number of possible vertex failures, will describe which last crossing row is feasible for any fixed other $d-1$ crossing rows and prescribed prefix sum. Neither the other rows nor the failures will be enumerated.

### Cofactors and exceptions

Use an independent indeterminate $x_e$ for every edge, including parallel copies. Over the group algebra of the rational function field over $\mathbb Q$, let the entry of $A$ at a row and column be the sum of $x_e[w_e]$ over their edges, with $[g][h]=[g+h]$. This ring is commutative. Fix $d-1$ distinct rows $P$ to omit. In the remaining $(m+1)\times m$ matrix let $U_i$ be the determinant deleting row $i$, with alternating sign in the **remaining** row order. Put $U_i=0$ on $P$. Expanding a determinant with a repeated column gives $UA=0$. If $u_{i,g}$ is the coefficient of $[-g]$ in $U_i$, then

$$
\sum_{e:i\to j} x_e u_{i,g+w_e}=0 \qquad(j\text{ a column},\ g\in G). \tag{1}
$$

The coefficient is nonzero exactly when $i\notin P$ and a matching omitting $P\cup\{i\}$ attains sum $-g$. Indeed each matching has its own monomial.

Let $H_{i,g}$ indicate $u_{i,g}\ne0$ and let $J_{j,g}$ be the maximum of $H_{i,g+w_e}$ over incoming edges, with empty maximum zero. Choose **any** matching $M$ covering the prefix columns, independently of $P$. Such a matching exists by restriction of a full matching. If $i\to j$ belongs to $M$ with label $m_j$, call $(j,g)$ exceptional when $J_{j,g}=1$ but $H_{i,g+m_j}=0$. The number of exceptions is

$$
\sum_{j,g}J_{j,g}-\sum_{i,g}H_{i,g}
+\sum_{i\text{ uncovered by }M,\ g}H_{i,g}. \tag{2}
$$

This follows by permuting shifts on each matched edge. It lets us bound the first difference using separate local matchings that need not agree with $M$.

### Bounding the first difference

For a complete square block, include all variables $x$ of edges **headed in the block**, including external inputs. Suppose a field $F_0$ in the ambient rational function field contains the external tail signals at all shifts. Our variables are algebraically independent over $\mathbb Q$, but information already in $F_0$ may impose relations. Measure the loss by

$$
\lambda=|x|-\operatorname{trdeg}_{F_0}F_0(x).
$$

Write $\Delta$ for the first difference in (2) restricted to the block's columns and rows, retaining all incoming terms in $J$. By a local perfect matching, $\Delta$ counts local exceptions and is nonnegative. We prove that at depth at most $k$,

$$
\Delta\le C_k\lambda,\qquad C_0=q,\qquad C_k=bq+(1+bq)C_{k-1}. \tag{3}
$$

First, the internal equations uniquely determine the signals from the external data and the batch variables. Their coefficient determinant over all shifts is nonzero, as leaving only a local perfect matching gives a scaled permutation. This nonvanishing is over the original independent variables and remains true after adjoining information to the field.

**Zero loss at any depth.** When $\lambda=0$, solve (1) using the local matching as diagonal. At each matched row and shift, isolate its signal by dividing by the matched variable. Each other incoming edge now contributes its tail signal at the appropriate translated shift, multiplied by minus the edge variable divided by the matched variable. Treat matched variables as coefficients and expand in all other variables over $F_0$. This formal power series exists since the internal off-diagonal operator has zero constant term, including any parallel alternatives.

Every term follows one external edge and then a walk of nonmatching internal edges through the matched pairs. For a fixed endpoint shift and a fixed monomial, the external edge and multiset of internal edges are fixed. The starting shift is determined by the sum of their translations, since $G$ is abelian. The denominator uses the matched variable at each head with its visit multiplicity. The sign is determined by the number of steps. Thus all contributions to a monomial are identical, and a nonzero contribution survives in characteristic zero. If a nonmatching input signal is nonzero, append that edge to any nonzero walk term of its tail, or use the external edge itself. This proves that the corresponding matched signal is nonzero. With no external input the unique solution is zero. In either case $\Delta=0$.

**Depth zero with loss.** Fix one shift. All internal labels are zero. Let $I$ be the nonzero rows at this shift and expose first the variables headed at their locally matched columns. On these columns the system for the signals in $I$ has an invertible square coefficient matrix, again by the local matching. Other row signals at this shift are zero. All signals used in the remaining equations are now known, including external inputs. Each exceptional remaining column imposes a nontrivial linear relation on its own unexposed variables. These sets of variables are disjoint, so solving for one variable per exceptional column loses at least that many transcendence degrees. Thus at most $\lambda$ exceptions occur at this shift. Sum the bound over $q$ shifts, without claiming independence between shifts.

**Induction.** For $\lambda\ge1$, adjoin all signals on the external rows of the decomposition, at most $bq$ scalars. Process child blocks in order, adjoining the variables headed at each child. External tail signals are known at that point by forward order and the unique solution observation. The sum of child losses is at most $\lambda+bq$ by the tower law for transcendence degree. Indeed adjoining the signals costs at most $bq$, and the remaining batch headed at the external columns has nonnegative loss. Each child's $J$ includes exactly the same inputs as in its parent. Summing the child differences and charging at most $bq$ for external columns gives

$$
\Delta\le bq+C_{k-1}(\lambda+bq)\le C_k\lambda.
$$

The zero-loss case proved above prevents charging a separate overhead for each child.

Apply this accounting to the maximal complete prefix blocks. First adjoin the signals of all extra prefix rows, at most $abq$ scalars. The batches of complete blocks in order have total loss at most $abq$ since all original edge variables are independent. Extra columns contribute at most $abq$, and the last term of (2) at most $dq\le abq$. Thus there are at most $D=(2+C_a)abq$ exceptions.

### A single graph for all tests

Make a vertex $(i,h)$ per row and shift. Join a permanent source to all shifts of uncovered rows. For the matched edge $i\to j$ and any other edge $e:z\to j$, add

$$
(z,g+w_e)\longrightarrow(i,g+m_j)\qquad(g\in G).
$$

Delete the zero-signal copies of uncovered rows and the zero matched copies corresponding to exceptional pairs. This deletes at most $Z=D+abq$ vertices. Every reachable copy is nonzero by construction. If a set of nonzero copies were unreachable, take all of them. They are matched, and the corresponding equations (1) involve only their own unknowns after dropping zero terms, since a reachable nonzero predecessor would reach the head. The square subsystem is nonsingular by setting all nonmatching variables to zero in its determinant. This contradicts nonzero signals.

Consequently, for every $P$ and sum $c$, the feasible last rows are exactly the reachable locations $(i,-c)$ for **some** allowed failures. Only this implication is used. The graph itself is computed from the prefix and $M$, without computing the signals.

## 7. The reduced suffix and its rank oracle

The current suffix has $d>0$ more columns than rows. All matrices here use its current edges and fresh independent variables. Write $B$ for its group-algebra matrix over $K[G]$, where $K$ is the rational function field over $\mathbb Q$ in those variables. Take an ordinary matching covering the rows, possible by restricting a current full matching. Denote its ordered column set by $C$ and the other columns by $J_0=(f_1,\ldots,f_d)$. Write $B_C=B[:,C]$ and $\delta=\det B_C$, with empty determinant one. Multiplication by $\delta$ on the $q$-dimensional vector space $K[G]$ is invertible. Keeping just the matching in the determinant of this multiplication map gives a nonzero scaled permutation determinant. Thus $\delta$ is a unit even though $K[G]$ may have zero divisors.

Define the matrix $P$ with one row per suffix column by

$$
P[J_0,:]=\delta I_d,\qquad
P[C,:]=-\operatorname{adj}(B_C)B[:,J_0].
$$

We have $BP=0$. Flatten each row into an ordinary vector $p_j\in K^{dq}$ by taking group coordinates. Fix $d-1$ distinct omitted columns and a required suffix sum $h$. Take the signed cofactor vector $v$ as in Section 6 applied to the transpose, zero on the prescribed omissions. Then

$$
Bv=0,\qquad v=P\delta^{-1}v_{J_0}.
$$

Indeed the free entries agree and $B_C$ is invertible. Taking the coefficient of $[h]$ gives **one common $K$-linear functional** on the $p_j$. Its nonzero values describe exactly the possible last omitted columns. It may depend on the omissions and on $h$. The vectors do not.

### Deterministic rank computation

Suppose the suffix has an order of individual vertices with rows before the columns they touch and at most $w$ actual edges crossing any cut. We will supply this order before invoking the oracle. On any list of vectors, maintain a basis greedily. To test a candidate against the current basis, use just these vectors and enumerate coordinate subsets of size $p$ among the $dq$ coordinates, where $p$ is the augmented list size. Stop at rank $dq$. This avoids searching through subsets of a long candidate list.

Every entry of $P$ is zero or a signed maximal minor of $B$, by the column replacement formula. A $p$-row ordinary determinant $R$ after flattening expands into at most $p!$ terms, each a signed product of $p$ group coefficients of such minors. Test if it vanishes by evaluating the nonnegative integer

$$
\sum_\alpha \big([x^\alpha]R\big)^2.
$$

For each ordered pair of terms use $2p$ matching records, $p$ from each term. Each record must cover every row and exactly its specified column set, with its prescribed group sum. Require each actual edge to occur equally often in the two halves. This pairs precisely equal monomials, including when several records use a common edge. Count with the product of the determinant signs and the signs of the two terms. Summing gives the displayed integer.

Here are the details of this count.

* Use the vertex order for all row and column orders. Include in each term its Cramer signs and the signs of the permutations that sort any replaced column lists.
* In each record store the set of selected edges waiting for their column endpoints and the group sum so far. At a row choose one outgoing edge per record to an allowed column, rejecting repeated columns in any record. Check equality of multiplicities between the two halves **for each edge of this row**, distinguishing all parallel copies. This is the last time that edge can be selected.
* For each chosen edge, multiply by $(-1)^t$, where $t$ is the number of previously waiting edges in that record whose columns come later than the new one. Previously processed columns precede the new one, so this counts exactly the new inversions. At a column require one waiting edge ending there if prescribed and zero otherwise, then remove those edges. Finish with empty waiting sets and the specified sums.

Add signed counts when states merge. There are at most $(2^w q)^{2dq}$ states and at most $\max(1,w)^{2dq}$ choices per row, since all outgoing edges cross the cut just after that row. If there are $n$ suffix rows and $m$ edges, the absolute value of every intermediate count is bounded by $(p!)^2(1+m)^{2p(n+1)}$. Its bit length is polynomial in input length times a function of $d,q$. This gives an exact rank oracle in parameter time for $w,d,q$.

### Reducing a whole cut

For each crossing edge label and each prefix sum $c$, apply Section 5 with budget $Z$ to the edges of this label, locating each $i\to j$ at $(i,-c)$ in Section 6 and giving it the suffix vector $p_j$. Take the union of the retained lists. This keeps at most

$$
F=q^2 H(Z,abq)
$$

edges. The bound is independent of $w$. If $d=0$, no crossing edge can be used and all are deleted.

To prove preservation, fix any full witness containing an unretained crossing edge. Lock the other $d-1$ crossing edges and the two internal sums separately. In the list for the edge's label and actual prefix sum, the edge is reachable under the failures realizing prefix feasibility. Its vector is nonzero under the functional for suffix feasibility. By Section 5 some retained reachable vector is also nonzero under that functional. The corresponding edge uses neither a locked row nor a locked column. Rematch both sides and keep the locked crossings. This decreases the number of unretained crossings by one and preserves the sum. Iteration proves simultaneous preservation of the spectrum.

## 8. Bringing one more position into the suffix

Sweep the layout of Section 4 from right to left, writing $X,U,Y$ for the unprocessed prefix, new position and processed suffix. The cut just before $Y$ and every position cut in $Y$ already have at most $F$ crossing edges. Initially $Y$ is empty. The subgraph on $X$ is original, since all prior deletions crossed cuts to its right and only processed leaves were replaced.

For a single external vertex $U$ we may immediately use Section 7 at $X\mid U\cup Y$. For a leaf $U$, the number of distinct edges entering it from $X$ and its internal size can both be unbounded. We first reduce these two quantities.

### Reducing only the edges entering the leaf

Leave $X\to Y$ untouched. The leaf is an original square zero-labelled block with an internal perfect matching. Contract that matching and orient other internal edges from row to column. Give each of the $l\le F$ edges $U\to Y$ a distinct private sink reached from its row position. For each candidate $X\to U$ provide a distinct private source leading to its column position. The ground elements are the private sources and sinks. Sets linkable by vertex-disjoint paths to the sinks, allowing zero-length paths, form the ordinary gammoid of rank $l$. Its rank oracle is unit vertex-capacity flow. The private copies enforce capacity one at a shared original position. See also the repository's [gammoid note](../gammoid.md).

In a witness lock the selected exits $U\to Y$ and all but one crossing edge from $X$, the movable one entering $U$. Exactly as many entries into $U$ as exits are used. The leaf can be filled precisely if its selected entry positions link disjointly to its selected exit positions with arbitrary pairing. Indeed, the internal edges of a filling, after contraction and omission of matched diagonals, decompose into paths and cycles. A position used on both sides supports a zero-length internal path. Discard cycles and use diagonals everywhere off the paths. This also constructs a filling from any such linkage.

Let $A$ consist of the other selected private entry sources and **all unused private sinks**. It is independent of size $l-1$, by the witness. An entry is feasible precisely if it raises the rank of $A$. The unused sinks must take their own zero-length paths, forcing all remaining paths to the intended sinks. Even when applying the representative lemma to a restriction of the ground set, span there implies span in the full matroid, so the test against $A$ is valid.

Apply the same prefix and label grouping as in Section 7 to just $X\to U$, using this gammoid for the item labels. If a reachable item lies outside the closure of $A$, so does some retained reachable item. Exchange as before, keeping $Y$ and the chosen exits fixed. All leaf-internal labels are zero. At most

$$
F'=q^2 H(Z,F)
$$

incoming edges remain. If there are no exits, discard all incoming edges directly.

### Replacing the leaf

There are now $p\le F'+F$ private terminals. For each pair of subsets of the private sources and sinks, compute one minimum vertex cut between them by flow, allowing terminal deletion. Keep all terminals and all these cuts in a set $W$ of size at most $p(1+2^p)$. A smaller cubic bound is possible by [Koana and Kumabe, Theorem 1.2](https://arxiv.org/pdf/2609.29141#page=2). The elementary bound suffices here.

On $W$ add an arc between distinct vertices whenever a directed path between them has interior outside $W$, found by ordinary reachability. Every old disjoint linkage shortens to one in this graph. For the reverse bound on the maximum linkage size, the saved cut for the requested subsets still separates them. An avoiding path would expand to an avoiding walk because all internal shortcut vertices lie outside $W$. The two maxima agree by vertex-capacitated max-flow min-cut. No prescribed pairing has to survive.

Replace each retained vertex by a row and a column with a zero diagonal, and each arc by a zero-labelled edge. Attach each incoming edge at its private source column and each outgoing edge at its private sink row, keeping the original crossing labels and identities. The linkage argument shows equality of attainable leaf fillings for every selected boundary subset, even after later deletions. A leaf without terminals can simply be removed and its original matching saved.

Now order the vertices inside each reduced leaf by listing all rows and then all columns. The width inside a leaf is at most the sum of the two adjacent position cut widths plus the number of internal edges, bounded by the square of the number of retained vertices after coalescing duplicates. Only edges from within $U\cup Y$ enter the suffix rank calculation. Its position cuts have width at most $F$ by the previous sweep steps, and every expanded leaf has parameter-bounded size. Thus Section 7 applies to **all** edges crossing $X\mid U\cup Y$, with $w$ bounded by a function of $a,b,q$. It restores the bound $F$, independent of temporary $F'$ and $w$. Earlier position cuts in the processed suffix gain no edges. The original prefix for the next step is intact.

## 9. Witnesses and uniform running time

After the sweep the whole expanded graph has parameter-bounded width. Scan individual vertices in forward order with one matching record as in Section 7, keeping every attainable sum, using Boolean reachability and predecessor pointers. For each final sum trace back a matching. At each replaced leaf use its selected private terminals to compute an actual linkage by flow in the original leaf, then fill with diagonals off the paths. Restore the total of the subtracted row and column potentials. All surviving external edges have original identifiers. This constructs a witness without deleting edges to run a same-order decision oracle.

All bounds $a,b,Z,F,F'$ are computable from $q$. The number of positions is at most the original vertex count. Each replacement has parameter-bounded size, so the expanded graph size is at most a parameter multiple of the input graph size. Each step uses a parameter number of polynomial-time matching, flow, submodular minimization or rank procedures times a fixed polynomial in the graph size. Submodular values are integers bounded by the current arc count plus $(Z+2)$ times the rank bound. Section 7 controls bit lengths inside the oracle. Group tables, subgroup enumeration and computation of $\kappa(q)$ cost only a function of $q$ apart from reading and indexing the input labels.

For clarity, use $N=1+|V|+|E|$ after indexing and locally renumber recursive subgraphs. All nonrecursive work at one call costs $g(q)N^c$ bit operations for some absolute $c\ge1$, increasing $c$ once to cover polynomial bit lengths. The calls for quotient witnesses are on graphs of size at most $N$ and their number is bounded in terms of $q$, including all targets. The LP loop over deleted edges makes no recursive calls.

In the special branch of Section 3 there are at most $2^{2ab_0}$ adjacent subset pairs per layer. For each pair compute the smaller-group spectrum once, sharing it among all incoming sum states. If $N_i$ counts the original vertices and internal edges of each nonempty layer plus one, then $\sum_i N_i\le 2N$ and $\sum_i N_i^c\le (2N)^c$. All recursive groups are strictly smaller. Thus a bound $f(q')N^c$ for smaller orders yields the same exponent $c$ here, with the parameter factor enlarged by a computable function of $q$. Converting back to input length proves the proposed bound.

The result depends on the cited structural theorem. The main internal steps to review are the loss estimate (3), the use of a single reachable table for all omissions, and the order of the two reductions at each large leaf. The argument gives no practical estimate for $f(q)$ and makes no cost-optimality claim.
