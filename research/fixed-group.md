# Bipartite perfect matchings over fixed finite abelian groups

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[PDF](output/pdf/fixed-group.pdf) · [TeX](fixed-group.tex) · [Python implementation](fixed_group.py) · [Tests](test_fixed_group.py) · [Terminal lemma checks](verify_transfer.py) · [Wall checks](verify_wall.py) · [Matching checks](verify_groups.py)

## 1. Result and scope

**Theorem 1.** For any **fixed** finite abelian group $G$, given a bipartite multigraph and labels $w:E\to G$, a deterministic polynomial-time algorithm finds all attainable perfect matching sums and constructs one matching per sum.

With $G=\mathbb Z/m\mathbb Z$, red edges labeled 1 and blue edges labeled 0, this gives the case of **every fixed modulus** of [Christian Nöbel's Problem 6 at Cargèse 2024](https://www.cargese.org/2024/open-problems.pdf#page=2). Several fixed modular constraints can be handled by a direct product. This proof is independent of the separate drafts on modulo three, modulo four and the Klein four-group.

The polynomial degree may depend on the group. A modulus larger than the vertex count would distinguish exact counts, but then the modulus grows with the input. The bound here gives neither a uniform polynomial algorithm for the original question nor a practical worst-case estimate.

**Proof plan.** Contract a reference perfect matching. Other perfect matchings correspond to vertex-disjoint directed cycles. If some sum is missing, deleting a bounded number of vertices puts all remaining cycle sums in one proper subgroup. This permits recursion with smaller groups inside strongly connected components.

The main challenge is the deletion statement. First allow paths with free terminals and use minors and matrix rank to prove a small separator lemma. Then reserve part of a directed wall to close the paths. Closure can add a group element. Section 6 shows how to correct it exactly. The algorithm itself never computes symbolic matrices or searches for a wall.

## 2. Definitions and the structural theorem

Allow loops and parallel arcs in a digraph. Cycles are simple directed cycles. Add labels in traversal order and count multiplicities in walks. A **cycle collection** consists of mutually vertex-disjoint cycles, possibly none. Put

$$
A_G(D)=\{w(\mathcal C):\mathcal C\text{ is a cycle collection in }D\}.
$$

For nontrivial $G$ let

$$
\lambda_G(D)=\min\big\{|Z|:\langle w(C): C\text{ is a cycle in }D-Z\rangle\ne G\big\}.
$$

where angle brackets denote the generated subgroup.

**Theorem 2.** There is a constant $b_G$ depending only on $G$ such that

$$
A_G(D)\ne G\quad\Longrightarrow\quad\lambda_G(D)\le b_G.
$$

If all cycle values are in a subgroup $K$, every closed walk has value in $K$ by cycle decomposition. In a strongly connected component choose a root and for each $v$ a path from the root to $v$, of value $\pi_v$. For each internal arc $uv$ we have

$$
w'(uv)=w(uv)+\pi_u-\pi_v\in K.
$$

Indeed compare the path to $u$ followed by $uv$ with the path to $v$, appending the same return path to the root. Conversely the shifted labels generate a subgroup containing all cycle values, since the potentials telescope on a closed walk. Thus the internal arcs across all strongly connected components, after the shift, generate exactly the subgroup of all cycle values. This is a direct way to compute it.

## 3. Paths with free terminals and cycles

First work over a finite abelian group $Q$ with $q=|Q|\ge2$. Take disjoint terminal sets $S,T$ in a digraph with no incoming arcs at $S$ and no outgoing arcs at $T$. Let $I$ consist of the other vertices. Allow a collection of paths from $S$ to $T$ together with cycles, all mutually vertex-disjoint. The endpoints and their pairing may be chosen freely. Call this a **path and cycle collection**.

A complex character is a homomorphism $\chi:Q\to\mathbb C^\times$. The trivial character is identically 1. A finite abelian group has $q$ distinct characters, with the following orthogonality relation from cyclic decomposition and geometric summation.

$$
\frac1q\sum_{\chi}\chi(g-t)=\mathbf 1_{g=t}.
$$

**Lemma 3.** If some $t\in Q$ is unattainable by a collection with at most $q-1$ paths and any number of cycles, there is a nontrivial character $\chi$ and a set of at most $2(q-2)$ vertices whose deletion ensures every remaining $S$-to-$T$ **walk** $P$ satisfies $\chi(w(P))=1$. Terminals may be deleted.

### 3.1 Determinants and characters

Add a zero loop at each internal vertex without changing attainability. Give every arc $e$, including the new loops, an independent variable $z_e$. Work over the rational function field over $\mathbb C$. For character $\eta$ give the arc weight $z_e\eta(w(e))$, summing parallel entries. Denote the four blocks $I\to I,I\to T,S\to I,S\to T$ by $B_\eta,C_\eta,D_\eta,E_\eta$. Set

$$
d_\eta=\det(1-B_\eta),\qquad
P_\eta=E_\eta+D_\eta(1-B_\eta)^{-1}C_\eta.
$$

The matrix 1 is the identity. The constant term of $d_\eta$ is 1. Expanding $P_\eta$ as a formal power series enumerates all walks between terminals.

For $U\subseteq S,V\subseteq T$ with $|U|=|V|=k$, the block determinant identity gives

$$
d_\eta \det P_\eta[U,V]=
\det\begin{pmatrix}
1-B_\eta&-C_\eta[:,V]\\
D_\eta[U,:]&E_\eta[U,V]
\end{pmatrix}.
$$

In the permutation expansion an internal vertex choosing the identity term is unused. Every other internal vertex has one incoming and one outgoing arc. Each vertex of $U$ sends one arc and each vertex of $V$ receives one. Every term thus comes from a path and cycle collection. Its character factor is $\eta$ of the total, with sign independent of $\eta$.

By the missing value $t$ and orthogonality, for $0\le k\le q-1$,

$$
\sum_\eta \eta(-t)d_\eta\det P_\eta[U,V]=0. \tag{1}
$$

This includes the empty minor at $k=0$. Every coefficient $\eta(-t)d_\eta$ is nonzero.

### 3.2 A low-rank difference

Write $P_1$ for the trivial character matrix. There must be a nontrivial $\chi$ with

$$
r=\operatorname{rank}(P_\chi-P_1)\le q-2.
$$

Suppose each difference has rank at least $q-1$. Order the nontrivial characters as $\eta_1,\ldots,\eta_{q-1}$. Choose columns $v_j$ successively so that the vectors $(P_1-P_{\eta_j})v_j$ are independent. The previous span always has smaller dimension than the current difference's rank.

Choose $q-1$ rows where these vectors give a nonzero square minor. On those rows form the determinant $F(P)$ with columns

$$
Pv_j-P_{\eta_j}v_j,\qquad 1\le j\le q-1
$$

Expanding in columns and applying Cauchy–Binet expresses $F(P)$ as a linear combination of minors of $P$ of orders at most $q-1$, including a constant. Coefficients may depend on all the fixed $P_{\eta_j}$ but are common to every substituted $P$. Now $F(P_1)\ne0$, whereas each $F(P_{\eta_j})$ has a zero column. Applying this combination to (1) is a contradiction.

### 3.3 From rank to a separator

Let $R=P_\chi-P_1$. Take rows of $L$ forming a basis of the left nullspace and columns of $N$ forming a basis of the right nullspace. For each $z_e$, formal differentiation gives

$$
L\left(\frac{\partial R}{\partial z_e}\right)N=0.
$$

Differentiate $LRN=0$. The terms differentiating $L,N$ vanish by $LR=RN=0$. All spaces and derivatives are over the same rational function field.

For $u\in S\cup I$ let $a_u^\eta$ be the column generating walks from each source to $u$. For $v\in I\cup T$ let $b_v^\eta$ be the row generating walks from $v$ to the sinks. At sources and sinks the corresponding prefixes and suffixes are unit vectors. The derivative marks one occurrence of $e=uv$. Hence

$$
\chi(w(e)) (L a_u^\chi)(b_v^\chi N)=(L a_u^1)(b_v^1 N). \tag{2}
$$

Let $X$ consist of vertices with $L a_u^1=0$ and $Y$ of those with $b_v^1 N=0$. The corresponding columns for $X$ lie in the column space of $R$ and the rows for $Y$ in its row space. There are no $r+1$ vertex-disjoint paths from $S$ to $X$. Otherwise set the variables on just those paths to one and the rest to zero. The indicated sources and ends give a permutation submatrix of order $r+1$ in the prefix matrix. This evaluation is valid since the retained arcs are acyclic. A source in $X$ allows length zero. The same bound holds from $Y$ to $T$. By Menger's theorem at most $2r$ vertices in total suffice to cut both families.

Every surviving $S$-to-$T$ walk avoids $X,Y$. At an internal vertex $v$ of that walk apply (2) to the extra zero loop. Both sides are nonzero rank-one matrices, giving a nonzero scalar $c_v$ with

$$
L a_v^\chi=c_v L a_v^1,\qquad b_v^\chi N=c_v^{-1} b_v^1 N.
$$

Take $c=1$ at the used source and sink. Applying (2) along each arc of the walk gives $\chi(w(uv))=c_v/c_u$. The product telescopes to 1, proving Lemma 3.

## 4. Concentration of nonzero cycles if the deletion bound fails

We now prove Theorem 2. Fix $G$ with $m=|G|\ge2$. Induct lexicographically on group order and then $h=|A_G(D)|$. If $h=1$, every cycle has value zero. Suppose $A=A_G(D)$ has a nontrivial stabilizer $J$ under translation, so $A+J=A$. Since $A\ne G$, the quotient $G/J$ is nontrivial and the image of $A$ is still proper. A deletion set for the quotient also works upstairs, so induction suffices. Assume henceforth that the stabilizer is trivial.

Choose $B\ge1$ bounding the deletion constants in all smaller induction cases. For any induced subgraph $F$ with $\lambda_G(F)>B$, we must have $A_G(F)=A$. Otherwise it has fewer attainable values and induction is a contradiction. Thus **there can be no nonzero cycle disjoint from $F$**. Adding such a cycle of value $x$ to every collection of $F$ would give $A+x\subseteq A$ and hence equality by finiteness.

Let $b$ be an integer depending only on $m$ to be specified below. Suppose

$$
\lambda_G(D)>b+m^2 2^m B. \tag{3}
$$

**Concentration claim.** After any deletion $|Z|\le b$, some strongly connected component $F$ of $D-Z$ has $\lambda_G(F)>B$. Every cycle in any other component has value zero. The cycle values inside $F$ generate $G$.

Suppose no such component exists. Group components by the subgroup $K$ generated by their cycle values. If a group contains at least $m$ components, together they realize every element of $K$. Each component's attainable set contains zero and generates $K$. Starting from $\{0\}$, add the sets one by one. The sumset strictly grows until full, since failure to grow would mean invariance of a nonempty set under all translations by $K$.

All other groups contain fewer than $m2^m$ components in total. In each such component, stop if its attainable set already contains the entire currently generated subgroup. Otherwise, if the current group is $G$, use the assumption $\lambda_G\le B$. For a smaller group use induction. Each step deletes at most $B$ vertices and strictly decreases the generated subgroup. At a decrease use Section 2 in each strongly connected component to move internal arc labels into that subgroup. Ignore arcs between components, which lie on no cycle. Deletion creates no new cycles. After at most $m$ steps the process stops. The original component can realize every element of the final subgroup.

If the retained subgroups together generate $G$, take collections in their disjoint groups of components to realize all of $G$. Otherwise at most $b+m^2 2^m B$ deletions including $Z$ have moved all cycle values into a proper subgroup, contradicting (3). This proves existence of $F$. The translation argument forces all other components to contain only zero cycles. By (3), after deleting $Z$ the cycle values of $D-Z$ still generate $G$, so those of $F$ generate $G$.

Choose a smallest set $T_0$ meeting every nonzero cycle. Then $|T_0|\ge\lambda_G(D)>b$ and

$$
|T_0\setminus V(F)|\le |Z|.
$$

because $Z\cup(T_0\cap V(F))$ still meets every nonzero cycle. In particular any subset of at most $b$ vertices of $T_0$ is well-linked. Here this means that any two equal-sized subsets admit that many vertex-disjoint directed paths from one to the other, separately in either direction. If each has size $s$, deleting fewer than $s$ vertices leaves both meeting the same $F$. Apply Menger's theorem.

## 5. A directed wall and normalization of labels

Use the directed grid theorem of Kawarabayashi and Kreutzer in the form of [Kawarabayashi, Kreutzer, Kwon and Xie, Theorem 2.4](https://arxiv.org/pdf/2007.12257#page=6), abbreviated KKKX. A sufficiently large well-linked set $T_1$ of size $f_{\rm wall}(w_0)$ gives a cylindrical directed wall of order $w_0$. Any $w_0$ nails on the wall have $w_0$ vertex-disjoint paths to $T_1$ and a linkage of the same size in reverse. If a simple digraph is required, before Section 4 subdivide each arc into three using private internal vertices and keeping its total label. Cycle collections correspond bijectively. The deletion parameter is unchanged because deletion of an internal subdivision vertex can be covered by deleting the original tail.

The wall has $w_0$ vertex-disjoint directed cycles, called columns, running downwards from top to bottom and back to the top. Its $2w_0$ disjoint rows run to the right on odd indices and to the left on even indices. Each column meets the rows in the same cyclic order. A row and column share a directed segment of at least one arc with both directions agreeing. Its two ends are nails. Rows end at the first and last columns. Use just the union of these rows and columns. On entering and leaving a crossing, traverse the shared segment in its forward direction.

Choose the constants in the following order, with room to spare.

$$
R=4m(m+12),\quad J=6(6R^2)^2,\quad L=mJ,\quad r=100m(L+1).
$$

Put $h_c=2(m+2)+(m+1)m$, $h_r=2m+4$ and take

$$
w=100(r+1)(h_c+h_r+10),\quad w_0=w m^{2w}+10r,\quad
b\ge\max\{w_0,f_{\rm wall}(w_0)\}.
$$

Use this $b$ in Section 4. By (3) and well-linkedness choose $T_1$ from $T_0$ and obtain the wall.

**Retaining a common label pattern.** Keep the first $2w$ rows. By potentials zero every arc along them, possible since the rows are disjoint. For each original column record in order the label sum from the first nail of each retained row down to the first nail of the next, including the final return to row one. There are at most $m^{2w}$ records. Choose $w$ columns with identical records and trim the rows to their first and last chosen columns. This gives a wall $W$ of order $w$. Any unretained crossing still lying on a retained row or column is now internal to the corresponding segment.

Give each retained row a constant potential to cancel the first $2w-1$ segment sums successively. The remaining column interiors can be normalized vertex by vertex without affecting rows. Every arc of $W$ is now zero except one on the last wraparound of each column. These exceptional arcs all have the same label $g\in G$. Extend potentials to the rest of the graph. Cycle values are unchanged.

Let $K=\langle g\rangle$. If $K=G$, some number of full column cycles realizes any group element, a contradiction. Hence $Q=G/K$ is nontrivial and every wall arc projects to zero.

**Connection with the large component.** Delete fewer than $r$ vertices. All intact columns of the original wall lie in one strongly connected component, since an intact row remains in each direction. These whole columns contain at least $w_0$ original nails. Choose $w_0$ and use the two linkages to and from $T_1$. In each linkage at most $|Z|$ paths are interrupted by deletions and at most another $|Z|$ have their $T_1$ endpoints outside the component $F$ of Section 4. Thus there are connections to $F$ in both directions. At least one of the $w$ retained columns is intact, so $F$ contains a nail of $W$.

For each nontrivial character $\chi$ of $Q$ some cycle in $F$ has projected value with character different from 1, since before projection the cycle values generate $G$. Go from the nail to that cycle and back, traversing it zero or one time. At least one choice has character different from 1 on the whole walk. Call it a **$\chi$-nontrivial walk**. Thus fewer than $r$ vertices cannot cut all $\chi$-nontrivial walks with both ends at nails of $W$.

## 6. Reserving a region to close paths

We first describe the region and its use. Choose an interior band of $h_c$ consecutive columns and another of $h_r$ consecutive rows avoiding the wraparound. Write $W_*$ for the cross formed by the union of these **whole** columns and rows. The next section chooses its location.

Exterior paths start at exit points $S$ of $W_*$ and end at return points $T$ as follows.

| Position | $S$, leaving the reserved region | $T$, entering the reserved region |
| --- | --- | --- |
| Column outside the column band | Last nail of its shared segment with the last row of the row band | First nail of its shared segment with the first row of the row band |
| Row outside the row band | Last nail of the last shared segment when traversing the column band in the row direction | First nail of the first shared segment upon entering the column band |

The two types of position are disjoint and $S,T$ do not meet. Each exterior column has at most one endpoint of each kind, and likewise each exterior row.

**Lemma 4.** Choose any $k\le m$ points of $T$ and $k$ points of $S$. Within $W_*$ there are $k$ vertex-disjoint paths from the former to the latter, with pairing free. Allowing extra cycles mutually disjoint and disjoint from the paths, the total label can be prescribed arbitrarily in $K$.

**Left and right regions.** Reserve $m+2$ columns at each side of the column band. The remaining $(m+1)m$ columns form its middle. Include the left extension of the row band in the left region and similarly on the right. Let $f$ be the number of chosen left $T$ points minus the number of left $S$ points. For $f>0$ route $f$ paths to the right across the middle, and for $f<0$ route $-f$ to the left. Choose $|f|$ rows in the row band with the correct direction as channels. At least one more row in that direction is spare. Treat their ports at the middle as extra ends on the sending side and extra starts on the receiving side. Use the last or first nail in the adjacent side column, leaving the horizontal segment between the side regions for the next step. Each side now has equal numbers of starts and ends, at most $k$.

**Linking each side.** Suppose one side has $d>0$ starts and $d$ ends. After deleting any fewer than $d$ vertices we show some start reaches some end. Give each start an initial route.

* From an exterior column use its entire segment within the row band.
* From an exterior row use that row's segment across the $m+2$ columns of this side.
* From a middle port use its row across the $m+2$ side columns.

These $d$ routes are disjoint, so at least one is intact. If it is on an exterior column, take an intact row in the row band pointing toward the side columns and follow it into the region. If it already crosses the side region, use it directly. In either case an intact whole side column can be reached. Apply the reverse argument to the ends. Intact side columns reach each other via intact rows of the row band, one in each direction. Each direction has at least $m$ candidates, enough to avoid the deletions. Menger's theorem now gives the disjoint paths in the original undeleted region. The deletions were only for the argument.

**Correcting the label.** If $f=0$ the middle is unused, so add the appropriate number of entire column cycles. Otherwise start with straight channels across the middle. One adjustment uses $|f|+1$ columns. List the $|f|$ occupied rows and one spare in downward cyclic order ending with the spare. In successive columns along the direction of travel, let only one path change rows downwards at each column.

1. Move the last occupied row's path to the spare row.
2. In reverse order move each earlier path into the next row just vacated.
3. Move the path on the spare row down and around to the first occupied row.

No column segment so used has another occupied row in its interior, and its destination is already vacant. The paths remain vertex-disjoint. The occupied row set is restored, with only the pairing changed. Together the vertical shifts make exactly one full turn in cyclic row order and add precisely $g$, including when unselected rows intervene between the spare and first occupied rows. Repeat up to $\operatorname{ord}(g)-1\le m-1$ times along the direction of travel. The middle has enough columns to correct any discrepancy in $K$, proving Lemma 4.

## 7. One reserved region for all characters

The following trimming and attachment argument adapts [KKKX Proposition 5.3, especially Claim 1 and Figures 7–8](https://arxiv.org/pdf/2007.12257#page=14). We allow walks with bounded vertex load and use a common region for several characters.

**Obtaining walks in a lift.** Fix a nontrivial character $\chi$ of $Q$. On $V(D)\times Q$ give arc $uv$ the transitions $(u,a)\to(v,a+\overline w(uv))$, with the bar indicating projection to $Q$. Start from nails at level zero and end at nails in levels with $\chi(a)\ne1$. A cut of fewer than $r$ vertices in the lift would project to a forbidden deletion set from Section 5. By Menger there are $r$ vertex-disjoint lifted paths. They project to $r$ $\chi$-nontrivial walks with each original vertex occurring at most $|Q|\le m$ times in this batch.

**Limiting wall contacts.** Divide $W$ at its nails into basic segments between consecutive nails with no internal nail. Each vertex belongs to at most three segments. For each nontrivial $\chi$ select and trim $J$ walks successively, at most $L$ walks over all characters. Each time mark every basic segment containing either new endpoint, keeping all previous marks. Let $B_0$ be the union of vertices in the marked closed segments. After $j$ walks at most $6j$ segments are marked.

At most $12j$ nails are in $B_0$. The value of $r$ in Section 5 allows a walk from the current batch with both ends outside $B_0$. Cut it at all visits to $V(W)\setminus B_0$. Some resulting segment is $\chi$-nontrivial. Keep that segment with endpoints $p_i,q_i$, possibly identical. Its interior can meet the wall only inside $B_0$.

Mark all basic segments containing these endpoints, at most six additional segments. An old nail visited internally may also belong to an unmarked segment, but the old marks already cover the vertex. Thus the final marked segments cover every wall contact of every retained walk. Each selection uses a previously unselected lifted path of the current character. The bound $r$ allows even the additional exclusion of all at most $L$ previously chosen paths.

**Locating the reserved region.** At most $6L$ basic segments are marked. Exclude the row and column indices of the nail endpoints of each marked segment and their neighboring indices. This excludes at most $36L$ indices in either dimension. The choice of $w$ permits $h_c$ consecutive columns and $h_r$ consecutive rows with at least one index of clearance from the boundary and no row wraparound. Indeed removing at most $36L+2$ indices from a length-$w$ sequence leaves at most $36L+3$ runs and the longest suffices. Choose $W_*$ here. It misses all retained walks.

**Attaching paths.** If $p_i$ is not a nail, take $p_i^*$ to be the initial nail of its basic segment and later follow it to $p_i$. Otherwise use $p_i$ itself. Symmetrically take $q_i^*$ to be the final nail or $q_i$ itself. At most six starred starts occur at one crossing. It has two nails each incident with at most three basic segments. A segment used for a new endpoint must be unmarked and is immediately marked. The same holds for starred ends.

For the $J$ candidates of each character, first thin by starts, then by ends. From at least $6t^2$ candidates each step can keep $t$ whose corresponding starred nails satisfy one of two conditions.

* Their columns are pairwise distinct.
* They are in one column on pairwise distinct rows.

If fewer than $t$ columns occur and none has $t$ rows, there are at most $6(t-1)^2$ candidates. Thus both steps together leave $R$ walks per character.

Attach each retained walk from $S$ to $p_i^*$ and from $q_i^*$ to $T$ as follows.

* For distinct start columns, leave the row band on that column and travel down to $p_i^*$, wrapping around if necessary. For distinct end columns travel down from $q_i^*$ to the entrance to the row band.
* For a common start column choose the row of $p_i^*$ or its predecessor so the direction is from the column band toward that column. Travel along the row from the band exit and then at most one row gap down that column to $p_i^*$. For a common end column choose the row of $q_i^*$ or its successor pointing toward the column band. Follow the column and then that row to the band entrance. Row indices are cyclic. The one-index clearance keeps all these rows outside the row band.

After adding the short initial and final basic segments, these attachments meet $W_*$ only at their endpoints in $S,T$. All have label zero in $Q$. For each character at most five start attachments pass through any vertex. Distinct columns have disjoint vertical segments. With one column, a horizontal row is used only by its own row and an adjacent one, at most twice, and each short vertical segment is likewise used by at most two adjacent rows. Interiors of the initial basic segments are disjoint, with a nail possibly continuing the same route. The same bound holds at the other end. Thus at most $m+10$ retained walks of any one character use a vertex, including the attachments.

**Finishing Theorem 2.** Use the union of all attached walks as the exterior graph, with their actual $S,T$ endpoints as sources and sinks. They have no other visits to the reserved region, so sources have no entering arcs and sinks no leaving arcs. For each nontrivial $\chi$ we have $R$ $\chi$-nontrivial walks with at most $m+10$ of them through each vertex. Since

$$
R>2(|Q|-2)(m+10),
$$

the separator in Lemma 3 cannot exist. Every target in $Q$ is therefore attained by a path and cycle collection with at most $|Q|-1$ paths. In $W_*$ use Lemma 4 to reconnect the chosen sinks to the chosen sources and correct the discrepancy in the original group $G$. Pairings may change, but the closed result is a vertex-disjoint cycle collection. This gives $A_G(D)=G$, a contradiction.

Thus (3) fails and the induction is complete. The algorithm needs only existence of a finite bound from the directed wall theorem, without its numerical value.

## 8. An executable matching algorithm

Unequal part sizes are infeasible. Otherwise let each side have $n$ vertices. Find any perfect matching or stop if there is none. Reindex columns so the reference is $i\mapsto i$, of edge labels $a_i$. Each edge $(i,j)$ becomes arc $i\to j$ labeled by its original label minus $a_i$, keeping the zero reference loops. A matching is a permutation, equivalently a cycle collection completed by zero loops at unused vertices. Add $\sum_i a_i$ to the cycle-collection values for the matching totals.

### 8.1 A procedure that always returns a superset

For integer budget $k\ge0$, return a set $U_k$ containing every actually attainable value.

1. Return the empty set for no matching and just zero for a matchable graph over the trivial group.
2. Enumerate deletion sets $Z$ of size at most $k$ in the contraction. Compute the subgroup generated by the remaining cycle values by Section 2. Stop at the first proper subgroup $H$. If none is found, **return the entire group as a candidate set**.
3. Process the strongly connected components of $D-Z$ in topological order. Assign the rows of $Z$ first and then rows of each component. A state records the set of occupied columns whose row blocks are not yet processed and the accumulated label. Check the columns of $Z$ at the very end. After assigning the rows of $Z$, there are $|Z|$ reserved columns.
4. Entering component $C$, let $I$ be its occupied columns. Equal block sizes require exactly $|I|$ rows $J$ to go to later blocks or the columns of $Z$. Enumerate the rows, destinations and edges, rejecting repeated or previously occupied destinations. There are no arcs to earlier components. Remove $I$ from the reserved set and add the new destinations, preserving its size.
5. The internal rows and columns left are $C\setminus J$ and $C\setminus I$. Apply the potentials of Section 2 so every internal arc label lies in $H$. Recurse on this bipartite subgraph in $H$ with the same budget $k$. Correct each returned candidate sum by adding

$$
\sum_{v\in C\setminus I}\pi_v-\sum_{u\in C\setminus J}\pi_u
$$

and combine it with the labels of selected exterior edges. Retain all resulting states. At the end require the reserved set to be exactly $Z$ and add back the reference matching sum.

Every genuine matching follows a state path. When all recursive calls are exact, each surviving final state also assembles into a matching by the boundary conditions. Thus the superset property holds at every budget. Once $k$ is at least the maximum deletion bound from Theorem 2 over the group and all its nontrivial subgroups, failure to find a proper subgroup in Step 2 implies that every value really is attainable. Induction on group order now makes each call exact.

### 8.2 Avoiding the unknown constant

Start with $k=0$. For each target still in the candidate set, process rows in order. Try edges in a fixed order, delete the endpoints, subtract the edge label from the target and ask at the same budget whether the remaining target is still in the superset. Keep the first passing edge. Getting stuck means this attempt did not produce a witness. **It cannot justify a negative answer.** Increase $k$ and retry from the original graph.

Retain witnesses already verified and permanently rule out values absent from any earlier superset for the original graph. At each budget try to construct witnesses for all unresolved targets. Check original edges, coverage and total before returning any witness. Stop when every target has a witness or is excluded.

For fixed $k,G$, enumerating deletion sets, boundary states and transitions at one level each costs an $O(k+1)$-th power of the input size. Each recursive call strictly reduces the group order, giving depth at most $\lfloor\log_2|G|\rfloor$. Self-reduction adds only a polynomial factor. The uniform budget above applies to all residual graphs, so some constant depending only on $G$ suffices. This proves Theorem 1. Even independently of Theorem 2, the program terminates exactly by $k=n$. The structural theorem supplies the fixed-group polynomial time bound.

### 8.3 Example and finite checks

The [program](fixed_group.py) represents $G$ as a product of cyclic groups. Each edge supplies a zero-based row, a zero-based column and an integer tuple. For $\mathbb Z/3\mathbb Z\times\mathbb Z/2\mathbb Z$ try

~~~python
from fixed_group import Group

group = Group((3, 2))
edges = [(0, 0, (0, 0)), (1, 1, (1, 1)),
         (0, 1, (1, -1)), (1, 0, (1, 1))]
print(sorted(group.witnesses(2, edges)))
print(group.find_matching(2, edges, (2, 0)))
~~~

The first call prints the two values $(1,1),(2,0)$ and the second returns both off-diagonal edges. For one modulus use `Group((m,))` and singleton label tuples. The program explicitly enumerates the group and is intended for small groups.

Run in this directory with the Python 3.10 or newer standard library and assertions enabled.

~~~sh
python3 -B -m unittest -v test_fixed_group
python3 -B verify_groups.py
python3 -B verify_transfer.py
python3 -B verify_wall.py
~~~

* Direct enumeration checked 10,883 inputs with two vertices per side and 168 larger samples, including the supersets at each budget and the final matchings. Unit tests include a wrong greedy turn at a low budget followed by a successful retry.
* On 360 terminal networks, 83,340 signed determinant checks were performed over $\mathbb F_{241}$. The 42 networks with missing values were checked by direct vertex deletion as well. Finite-field evaluations are separate from the proof over the rational function field.
* Small directed walls were tested on 510 side-region terminal conditions and 2,560 wraparound adjustments. These checks cannot replace the general arguments in Sections 4–7.

## 9. Three points for independent review

1. **Terminal lemma.** Check that the coefficients of the linear combination of minors do not depend on the matrix being substituted. Derive separately whether the proportionality factors from the loops telescope along every surviving source-to-sink walk.
2. **Wall routing.** Attachments for different characters may share vertices. The selected path and cycle collection and the subsequent closing paths must be disjoint apart from the specified joints. Check the first and last nails, the reserved region and the adjustment in a common direction.
3. **Fixed group and uniform budget.** After deletions in the sparse component groups, check whether all elements of the final subgroups can be realized independently in the original components. Check that a wrong greedy branch of the superset procedure never certifies infeasibility.

This draft was prepared with AI assistance. Independent review and a priority check remain outstanding.
