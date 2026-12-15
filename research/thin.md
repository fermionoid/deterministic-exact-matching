# A thin-edge lemma preserving failure of affinity

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[Application modulo five](five.md) · [Deletion and gluing](mod3.md) · [Original graph-theoretic method](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v22i4p14)

We adapt a decomposition argument to functions on matchings. The choice of rank, the search for two adjacent candidate edges and the final four-vertex deletion follow ideas of de Carvalho, Lucchesi and Murty in [*Thin Edges in Braces*, Theorem 26](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i4p14/pdf#page=16). Their proof preserves a given matching minor. Here we must also preserve information about affine relations of a matching function. We give the projection argument, the compatibility for crossing tight cuts and the full rank comparison.

## 1. Statement and terminology

All graphs below are bipartite, with shores of the bipartition $U,V$ of size $n$ each. A connected graph in which every edge belongs to a perfect matching is matching covered. Call a real function $f$ on perfect matchings **compatible with two-term relations** if for the edge incidence vectors $\chi$,

$$\chi_P+\chi_Q=\chi_R+\chi_S\ \Longrightarrow\
f(P)+f(Q)=f(R)+f(S).$$

An affine function has the form $f(M)=c+\sum_{e\in M}a_e$. Each parallel copy has its own coordinate.

A shore of a cut is one side of its vertex partition. A cut is tight if every perfect matching contains exactly one cut edge. It is nontrivial if both shores have more than one vertex. In a matching-covered graph, each shore of a tight cut has one more vertex of one bipartition class, called its majority class. All cut edges leave the majority class at each shore. Conversely, if a shore has that imbalance and no edge leaves its minority class, the cut is tight. Contract a shore to one vertex of its majority class, retaining cut edges and their copy identities. The contraction is still matching covered.

A matching-covered bipartite graph without a nontrivial tight cut is a brace. Equivalently, strict Hall holds on nonempty proper subsets, with $|N(S)|\ge |S|+2$ whenever $1\le|S|\le n-2$ on either side. Under strict Hall an equality $|N(S)|=|S|+1$ in that range gives precisely the tight shore $S\cup N(S)$. Conversely take the minority class in a nontrivial tight shore. With at least three vertices per side, a brace has minimum degree at least three and still has a perfect matching after deleting any two rows and two columns.

**Lemma.** Let $G$ be a simple brace with at least four vertices per side. Suppose $f$ is compatible with two-term relations and is non-affine. There is an edge $e=uv$ such that after deleting $e$ and contracting zero, one or two disjoint tight shores of size three, the graph is a brace and the projection of $f$ to it remains non-affine. Each contracted shore consists of an endpoint of $e$ and its only two neighbors in $G-e$. Choosing any one representative of each parallel class also preserves non-affinity.

## 2. Projections and crossing tight cuts

Fix a tight shore $X$ in a graph $Q$. For each cut edge choose a completion inside $X$. Lift matchings of $Q/X$ to matchings of $Q$ by these choices and evaluate $f$ to obtain the projected function. A matching uses one cut edge. Two pairs of matchings with equal total edge multiplicities use each fixed completion equally often, so compatibility is preserved.

Changing the completion for one cut edge alters the function by an amount depending only on that edge. Indeed, pairing two exterior matchings with two completions in the two possible orders gives equal total edge multiplicities. Hence the projection is unique up to adding an affine function. For disjoint tight shores one may choose completions independently, and successive contraction agrees with simultaneous contraction.

Three further consequences will be used.

* If both projections of a tight cut are affine, so is the original function. Once the cut edge is fixed, the sides combine independently. Add the functions obtained by fixing a reference completion on each side in turn and subtract the value with both reference completions. The last value depends only on the cut edge.
* Switching parallel copies changes the function by a constant depending only on the pair of copies, by the same rectangle identity. Merging parallel edges thus preserves the answer to the affinity question.
* Suppose deleting an internal edge leaves a matching-covered graph and the edge is inside a shore to be contracted. For both projections use the same completions avoiding that edge. Affinity of the projection is unchanged. If the deleted edge survives contraction instead, the new projection is the restriction of the old one to the remaining matchings, again up to an affine function.

**Crossing exchange.** In a matching-covered graph $Q$, suppose $X,Y$ are tight shores with minority class $U$. Assume all four parts

$$A=X\cap Y,\quad B=X\setminus Y,\quad C=Y\setminus X,\quad D=\overline{X\cup Y}$$

are nonempty and $A$ contains a row. Then $A$ is tight with minority class $U$, $D$ is tight with minority class $V$, and $B,C$ are balanced. Indeed no row of $A$ or $X\cup Y$ has a neighbor outside the respective set. Strict Hall forces an excess of at least one column in each. If the union contained all rows it would contain every column as well, contradicting nonempty $D$. By inclusion-exclusion the two excesses sum to two, so both are exactly one.

The following graphs have isomorphic simple supports, and their projections are affine simultaneously,

$$Q/X/D,\qquad Q/A/\overline{Y}.$$

Treat a singleton contraction as the identity. Both graphs retain $C$ and have a column at one end and a row at the other. Rows in $C$ see columns only in $C$ or $A$, and columns in $C$ can be matched only from rows in $C$ or $D$. Likewise $B$ has external neighbors only in $A,D$. There are no edges between $B$ and $C$. Connectivity and usability give a matching passing through $B$ by an edge from $D$ and an edge to $A$, and another passing through $C$. In the latter matching $B$ is matched internally, so we can fix an internal perfect matching of $B$.

When the two ends are not matched to each other, use this same internal matching of $B$ in both graphs and the same completions in $A,D$ for edges incident to $C$. For a direct match of the ends, fix an edge from $D$ to $A$ if one exists. Otherwise fix one completion through $B$ as above. The first graph retains the edge entering $B$ from $D$, the second the edge from $B$ to $A$. These give fixed representatives of the end edge in the respective contractions. After discarding extra copies, both projections now come from the same original matchings. This proves the exchange, also with rows and columns reversed.

## 3. A maximum-rank projection

Deleting any edge $e=uv$ of $G$ leaves a matching-covered graph by the expansion inequalities. Write $u\in U,v\in V$. Every nontrivial tight cut of $G-e$ separates $u,v$ and has each endpoint in the minority class on its own shore. Otherwise restoring $e$ would preserve tightness in the brace $G$.

For at least one $e$ the restriction to $G-e$ is non-affine. This is the contrapositive of the [deletion and gluing argument in Section 2.2 of the base proof](mod3.md). The implication from affinity on all deletion faces to global affinity there holds for any real function.

For such a deletion, take a nontrivial tight cut and retain a non-affine projection, repeating until reaching a brace $H$. Every tight cut of a contraction lifts to the original graph because matching projection is surjective. Since the lifted cuts separate $u,v$, at any stage there are at most two contracted shores, one containing each endpoint. A discarded side can contain at most one previously contracted vertex. Thus

$$H=(G-e)/X/Z,$$

where either shore or both may be absent. Present shores are disjoint and nontrivial, containing $u,v$ respectively. If there is only one we can interchange the bipartition classes to make it $X$. The graph $H$ has at least three vertices per side, since every function on a simple graph with at most two rows is affine.

Over all deletions and all resulting non-affine brace projections maximize

$$\rho=|V(H)|+\mathbf 1_{\{\text{two nontrivial shores}\}}.$$

If the shores have at most three vertices each, the result follows. Otherwise break ties by making one shore $X$ as large as possible, interchanging rows and columns so that $u$ lies in its minority class. Then $|X|\ge5$.

Choose $s\in X\cap U$ distinct from $u$. It is not adjacent to $v$ in $G$. There are at least two choices of $p=st$ for which $Q=G-e-p$ is still matching covered. To see this, suppose two choices $p_i$ destroy strict Hall. Then there are row sets $W_i$ whose neighborhoods $T_i$ after deletion of $e,p_i$ have size $|W_i|$. Sets of $n-1$ rows lose no columns and smaller sets can lose at most two. Thus $u,s\in W_i$ and $v\notin T_i$. With only $e$ deleted the neighborhood of $W_1\cup W_2$ lies in $T_1\cup T_2$, and the union cannot be all rows. Strict Hall gives

$$|T_1\cap T_2|\le |W_1\cap W_2|-1.$$

If the row intersection contains vertices besides $u,s$, remove those two and use the original expansion to contradict the inequality. Otherwise at least two neighbors of $u$ other than $v$ lie in $T_1\cap T_2$, again a contradiction. At most one edge is unsuitable. Choose two suitable edges $p_1,p_2$, both internal to $X$.

## 4. Raising the rank

Fix either $p=st$. The graph $Q=G-e-p$ is matching covered. After deleting $p$ from $G-e$, the shore $X$ remains tight and its contraction still permits the non-affine projection to $H$. Consider the tight cuts of $G-p$.

**No crossing.** If no nontrivial tight cut of $G-p$ crosses $X$, each has a shore contained in $X$, since it must separate $s,t$ inside $X$. In the decomposition retain the side containing $\overline X$ to obtain a brace $F$ whose contracted shores lie in $X$. The shore $X$ is not tight in $G-p$, since adding back the internal edge $p$ would preserve tightness. Thus $X$ cannot have shrunk to one vertex in $F$. Parity gives $|V(F)|\ge|\overline X|+3$. Delete $e$ from $F$ and contract the rest of $X$ and any $Z$ to obtain the projection to $H$. All steps have matching witnesses in $Q$, so $F-e$ is matching covered and the projections are compatible. Therefore the projection on $F$ is non-affine and its rank strictly exceeds $\rho$, a contradiction.

**Crossing.** Choose an inclusion-minimal tight shore $Y$ of $G-p$ that contains $s$, separates $s,t$ and crosses $X$. In $Q$ use $A,B,C,D$ from Section 2. We have $s\in A$, $t\in B$, and both $X,Y$ have minority class $U$. The crossing exchange applies. In particular $|A|\ge3$ and $D$ remains tight in $G-e$ after restoring $p$.

Every nontrivial tight shore of $G-p$ properly contained in $Y$ and containing $s$ lies in $A$. Otherwise it crosses $X$, contrary to minimality. If these shores exist their union $S$ is another such tight shore, by the strict Hall and inclusion-exclusion argument above. Their union stays in $A$ and the intersection contains $s$. Omit the contraction of $S$ if none exist. Hence

$$F=(G-p)/\overline Y/S$$

is a brace, since a further nontrivial tight cut would lift to a shore strictly between $S$ and $Y$. Also $|V(F)|\ge |C|+2$, with equality only if $S=A$, when both contracted shores are nontrivial.

Delete the image of $e$ from $F$ if still present, then contract the remainder of $A$ to obtain $Q/\overline Y/A$. If $e$ was internal to a contracted shore, choose completions from $Q$ as in Section 2. The crossing exchange identifies the affinity question with that for $Q/X/D$, and thus for $(G-e)/X/D$. We show that this last graph still yields the non-affine projection to $H$.

* If $D$ is a singleton this is immediate. We have $|V(F)|\ge|C|+2=|\overline X|+1\ge |V(H)|$. Equality throughout means $H$ has one nontrivial contracted shore and $F$ has two, so the rank strictly increases. Unequal orders differ by at least two and also increase the rank.
* Otherwise $D$ is a nontrivial tight shore in $G-e$, containing $v$ in its minority class $V$. Then $Z$ must exist or $D$ would remain nontrivial and tight in $H$. Here $|C|\ge2$. We claim $D\subseteq Z$. If $Z\subsetneq D$, the remainder of $D$ still defines a nontrivial tight cut of $H$. If neither contains the other, their intersection contains $v$ and their union lies in $\overline X$. Both are tight. The union must be all of $\overline X$, since otherwise its remainder would give a nontrivial tight cut in $H$. For $D\cup Z=\overline X$, apply the row-column reversed crossing exchange to $Z,D$. The graphs $(G-e)/X/Z$ and $(G-e)/\overline D/(D\cap Z)$ have isomorphic simple supports and non-affine projections. Their intersecting shore contains the minority vertex $v$ and therefore at least three vertices. The new projection still has two nontrivial contracted shores and unchanged rank, but $\overline D$ strictly contains $X$. This contradicts the tie-breaking choice and proves the claim.

In the second case contract the remainder of $Z$ in $(G-e)/X/D$ to obtain $H$. Thus the projection to $F$ is non-affine, and

$$|V(F)|\ge |C|+2=|\overline X|-|D|+2\ge|\overline X|-|Z|+2=|V(H)|.$$

Equality throughout gives $D=Z,S=A$, with two nontrivial contracted shores in both projections and the same rank. Otherwise the rank rises.

**Ruling out simultaneous equality.** Maximality now forces equality for both $p_i=st_i$. The corresponding shores satisfy

$$Y_i\setminus X=\overline{X\cup Z}.$$

Choose two row neighbors of $v$ other than $u$ in $Z$. Both lie outside both $Y_i$. Choose one column in $\overline{X\cup Z}$ and one column neighbor of $s$ distinct from $t_1,t_2$. The first exists since $H$ has at least three vertices per side, and the second lies in $X$. Both columns belong to both $Y_i$. Delete the two rows and two columns. The brace $G$ still has a perfect matching. But each $Y_i$ originally had one extra column and now has one extra row. Its only possible edge from an internal row to an external column is $p_i$. The matching must use both edges incident to $s$, a contradiction.

The maximum-rank non-affine projection therefore needs no contracted shore of size five or more. In each three-vertex shore the sole minority vertex is an endpoint of the deleted edge, of degree exactly two in the simple graph $G-e$. This proves the lemma.
