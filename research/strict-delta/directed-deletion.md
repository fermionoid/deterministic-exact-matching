# Directed deletion for a fixed finite abelian group

**Companion proof and audit · 17 December 2026**

This is a reconstruction of [Theorem 2 at the specified revision][FG], not an independent priority claim. The graph proof in that draft is the source of the argument. The [transfer to TU systems](tu-feasibility.md) uses the statement here, not the draft's executable matching algorithm.

**One repair to the literal description.** In §6 of the source, a reserved region described as a union of whole rows and columns need not contain the vertical gaps between successive selected rows on an exterior column, nor the horizontal gaps between selected columns on an exterior row. For an explicit obstruction, subdivide every vertical gap. In the first band row use the outermost column at the outgoing end of that row, outside the column band. Its entry nail can follow the shared segment, but the row then ends and the next downward subdivision vertex is absent. No exit is reachable. This defeats the literal union even for one path. The side-linkage argument uses the missing paths. Below the region is explicitly a union of two **filled strips**, including the gaps. The avoidance and boundary arguments are checked with that choice. We use generous constants so no tight congestion estimate is needed.

## A. Statement and a free-terminal lemma

Let $G$ be a finite nontrivial abelian group, $m=|G|$. Every arc has a label and labels add along a walk, counted with multiplicity. A collection of vertex-disjoint directed simple cycles has the sum of its arc labels. The empty collection has label zero. Let $A(D)$ be the set of all totals and let $\lambda_G(D)$ be the minimum number of vertices one must delete to make the surviving cycle labels generate a proper subgroup of $G$.

**DD.** If $A(D)\ne G$, then $\lambda_G(D)$ is bounded by a constant depending only on $G$.

We first use a second group $Q$ of order $q\ge2$. Take disjoint terminal sets $S,T$ with no arcs into $S$ or out of $T$. All other vertices are internal. Suppose some $t\in Q$ is missing among the totals of vertex-disjoint systems of at most $q-1$ directed $S$–$T$ paths together with any number of directed cycles, all components disjoint. The endpoints and their matching are free. Then for some nontrivial character $\chi:Q\to\mathbb C^\times$, deleting at most $2(q-2)$ vertices eliminates every $S$–$T$ walk of label $g$ with $\chi(g)\ne1$. Terminal deletions are allowed.

### A.1 Character interpolation

Put a new zero-labelled loop at each internal vertex. It changes no attainable total. Use independent variables $z_e$ on all arcs, over the field of rational functions over $\mathbb C$. With a character $\eta$, put $z_e\eta(g_e)$ in the adjacency matrix, adding parallel entries. Write $B,C,D_0,E$ for its internal-to-internal, internal-to-sink, source-to-internal and source-to-sink blocks, respectively, with the character suppressed. Set
$$
d_\eta=\det(I-B),\qquad P_\eta=E+D_0(I-B)^{-1}C .
$$
The inverse exists since $d_\eta$ has constant term one. As series, the entries of $P_\eta$ enumerate walks. For $k$ sources $U$ and $k$ sinks $V$,
$$
d_\eta\det P_\eta[U,V]=
\det\begin{pmatrix}I-B&-C[:,V]\\ D_0[U,:]&E[U,V]\end{pmatrix}.
$$
Expanding the determinant and all entries, internal identity choices represent unused vertices. Each other internal vertex has one incoming and one outgoing arc. Thus the only terms are the indicated systems with $k$ paths, each with a sign independent of the character. By character orthogonality, for $0\le k\le q-1$,
$$
\sum_\eta \eta(-t)d_\eta\det P_\eta[U,V]=0. \tag{A1}
$$
This includes the empty minor with determinant one. No argument about signs preventing cancellation is required.

There is a nontrivial $\chi$ with $\operatorname{rank}(P_\chi-P_1)\le q-2$, where 1 means the trivial character. Otherwise index the nontrivial characters by $\eta_j$, $1\le j\le q-1$, and choose vectors $v_j$ so that $(P_1-P_{\eta_j})v_j$ are independent, greedily using the rank bound. Restrict to rows giving a nonsingular minor on these vectors. Form the determinant $F(X)$ on those rows with columns $(X-P_{\eta_j})v_j$. Multilinearity and Cauchy–Binet express this as a linear combination of minors of $X$ of orders at most $q-1$, including a constant. The coefficients live in the rational function field and are the **same** under every substitution $X=P_\eta$. Thus (A1) holds with the minor replaced by $F$. Only the term at $P_1$ is nonzero, a contradiction.

### A.2 A rank bound gives a walk separator

Let $R=P_\chi-P_1$, of rank $\rho$. Take a matrix $L$ whose rows form a left-nullspace basis and $N$ whose columns form a right-nullspace basis. Differentiating $LRN=0$ gives $L(\partial_e R)N=0$, since both outer derivative terms vanish. Let $a_u^\eta$ be the column of walk series from each source to $u$, and $b_v^\eta$ the row from $v$ to the sinks, using the corresponding unit vector at a source or sink. Marking one occurrence of arc $uv$ gives
$$
\chi(g_{uv})(La_u^\chi)(b_v^\chi N)=(La_u^1)(b_v^1N). \tag{A2}
$$
These series are rational functions, so the identity is in the same field even when $L,N$ have poles at zero.

For vertices where the prefixes are defined let $X=\{u:La_u^1=0\}$. Their columns lie in the column space of $R$. If $\rho+1$ vertex-disjoint paths connected the sources to $X$, the corresponding prefix minor would be nonzero at the specialization keeping just those paths at weight one and all other arcs at zero. The retained arcs are acyclic, and the minor is a permutation matrix, including any zero-length paths. This contradicts the column bound. The analogous suffix argument applies to $Y=\{v:b_v^1N=0\}$. Menger gives at most $2\rho$ vertices separating the sources from $X$ and $Y$ from the sinks. A surviving terminal walk avoids both sets. At each internal vertex on it the extra zero loop in (A2) equates two nonzero rank-one matrices. There is a scalar $c_v\ne0$ with $La_v^\chi=c_v La_v^1$ and $b_v^\chi N=c_v^{-1}b_v^1N$. Take $c=1$ on terminal ends. Along every arc of the walk (A2) says $\chi(g_{uv})=c_v/c_u$. The product is one. This proves the free-terminal lemma.

## B. A well-linked set from the absence of a small deletion

Subdivide loops and parallel arcs with private vertices if needed for a simple digraph, preserving each arc total. Cycle collections correspond. Deleting an internal subdivision vertex can instead be covered by deleting its original tail. Thus the parameter is unchanged.

Induct lexicographically on $m$ and $|A(D)|$ for proper spectra. A one-element spectrum is trivial. If $A(D)$ has nontrivial translation stabilizer, project to the quotient by that stabilizer. The quotient is nontrivial, its spectrum is proper, and the induction conclusion pulls back. Henceforth the stabilizer is trivial. Let $B\ge1$ dominate the bounds for all strictly smaller induction cases, including all smaller groups under consideration.

Every induced subgraph $F$ with $\lambda_G(F)>B$ has spectrum $A(D)$ by induction. Any nonzero cycle disjoint from $F$ would translate $A(D)$ into itself, impossible. For an integer $b$ to be chosen suppose
$$
\lambda_G(D)> b+m^2 2^m B. \tag{B1}
$$
After deleting any set $Z$ of at most $b$ vertices, some strongly connected component $F$ has $\lambda_G(F)>B$. To prove this, suppose the contrary. Group components by the subgroup generated by their cycle labels. If at least $m$ components are of the same type, together they realize the whole subgroup because each one's spectrum contains zero and generates that subgroup, so successive addition strictly increases the sumset until it is the whole subgroup.

There are fewer than $m2^m$ remaining components. In each start with its generated subgroup. Stop if that subgroup is realized. Otherwise, when the subgroup is $G$, apply the supposed bound $B$ for the component. At a smaller group use induction. This deletes at most $B$ vertices to reduce the generated subgroup strictly. To regard a graph as labelled within the smaller subgroup, on each strongly connected component take root-path potentials and subtract potential differences. Each new internal label is a difference of closed-walk sums, obtained by appending a common return path. Ignore intercomponent arcs, which cannot lie on cycles even after further deletion. Iterate on the remaining graph inside the original component. There are at most $m$ reductions. Each original component realizes the final subgroup so obtained. If the resulting subgroups generate $G$, disjoint choices realize the whole group. Otherwise at most $b+m^2 2^mB$ deletions suffice to reduce the generated subgroup, contrary to (B1).

The component $F$ therefore exists. All other components have only zero cycles by the translation argument. By (B1) the cycle labels in $F$ generate all of $G$. For a minimum vertex set $T_0$ hitting all nonzero cycles in $D$, we have $|T_0|>b$ and
$$
|T_0\setminus V(F)|\le |Z|.
$$
Indeed $Z\cup(T_0\cap V(F))$ is also a hitting set. Any subset of $T_0$ of size at most $b$ is well-linked. Indeed, for equally sized subsets of size $s$, deleting fewer than $s$ vertices leaves each meeting the same $F$. Apply Menger in each direction.

## C. Normalizing a wall

We use [Kawarabayashi–Kreutzer–Kwon–Xie, §2.1 and Theorem 2.4][KKKX], the well-linked version of [Kawarabayashi–Kreutzer, Theorem 7.1][KK]. Choose a wall order $w_0$ later and take $b$ at least the linked-wall threshold for $w_0$. A sufficiently large well-linked subset $T_1$ of $T_0$ gives a cylindrical wall of order $w_0$ in which any $w_0$ nails admit $w_0$ disjoint paths to $T_1$, and separately the reverse linkage. Columns are disjoint directed cycles. The $2w_0$ disjoint rows traverse all columns, alternately going right and left. Each crossing is a common directed segment with first and last nails. All columns visit the rows in the same cyclic downward order. We use just this wall subgraph.

Here is one hierarchy of constants. Take
$$
h=2m+2,\quad c=2(m+2)+m(m+1),\quad
R=4m(m+30),\quad J=6(6R^2)^2,\quad L=mJ,
$$
$$
r=100(m+1)(L+1),\quad
w=100(r+1)(c+h+10),\quad w_0=w m^{2w}+10r .
$$
Keep the first $2w$ rows. By vertex potentials make their labels zero. Record for each column the $2w$ label totals from the first nail of one retained row to the first nail of the next, cyclically. Keep $w$ columns with identical records and trim the rows to their extreme crossings. Shift each retained row by a constant potential so all non-wrap records are zero. On each retained column the portions between shared segments can then be normalized so that every arc is zero except one on the last wrap, with common label $g$. This is possible since the shared row segments already have label zero, and the last crossing and first crossing are disjoint. Extend the potentials off the wall. Denote the resulting smaller wall by $W$. Put $K=\langle g\rangle$. If $K=G$, whole disjoint columns already give all totals. Otherwise $Q=G/K$ is nontrivial and all wall arcs vanish in $Q$.

After deletion of fewer than $r$ vertices the intact columns of the original wall are in one strongly connected component, using intact rows of both directions. They have at least $w_0$ original nails. Use the two linkages for $w_0$ of them. In each direction fewer than $r$ paths are hit and fewer than $r$ terminal ends in $T_1$ lie outside $F$ from Section B. Hence the intact columns lie in $F$. At least one retained column is intact. For each nontrivial character $\chi$ of $Q$, a cycle in $F$ has $\chi$-value different from one. Go from a retained nail to the cycle and back, with or without one traversal. One of these walks is $\chi$-nontrivial. Thus fewer than $r$ vertices cannot destroy all $\chi$-nontrivial walks between retained nails, allowing coincident ends.

## D. A filled cross with a free closing operation

Choose $c$ consecutive interior columns and $h$ consecutive interior rows not crossing the wrap, at a location specified in Section E. The reserved subgraph $U$ contains

* all selected columns and rows,
* on each **other** column the entire downward segment from the first nail of its first selected row to the last nail of its last selected row,
* on each **other** row the entire horizontal segment from the first nail of its first selected column encountered to the last nail of its last selected column encountered.

For each of the latter two kinds of segment put its initial nail in $T$ and final nail in $S$. Exterior columns use selected rows and exterior rows use selected columns, so no two marked terminals coincide. At a start in $S$ one can leave along the exterior direction. At an end in $T$ one can arrive along it.

**Closing claim.** Any $k\le m$ selected terminals of $T$ can be joined to any $k$ selected terminals of $S$ inside $U$ by vertex-disjoint directed paths with free pairing. With extra disjoint cycles allowed, the combined label can be any element of $K$.

Keep $m+2$ side columns on the left and $m+2$ on the right. The middle has $m(m+1)$ columns. The left region contains the left side columns, the horizontal portions across them on every row and the left extension of the filled horizontal strip. Use the corresponding right region. The regions stop at the inner side crossings. If the left has an excess $f$ of starts over ends, use $|f|$ horizontal channels through the middle going right for positive $f$ and left for negative $f$. Choose them on selected rows with one further row of that direction spare. They give extra ends at the last nails in the sending side and extra starts at first nails in the receiving side. Each side now has equal numbers $d\le k$ of starts and ends.

For a side with $d>0$, delete fewer than $d$ vertices temporarily. From each start there is an initial route, either its exterior column through the horizontal strip or its row across the side columns. These initial routes are mutually disjoint. The exterior columns are outside the side columns, exterior rows lie outside the row band, and middle-channel starts use different band rows inside the side columns. At least one route is intact. From an intact exterior column one can take an intact selected row toward the side columns. An intact horizontal start route already passes across them. Thus some start reaches an intact whole side column. The reverse argument works for ends. Intact side columns reach one another via intact selected rows of both directions. There are at least $m+1$ rows in each direction and $m+2$ side columns. Thus no deletion of fewer than $d$ separates all starts from all ends. Menger gives the required linkage on that side without the temporary deletions.

For $f=0$ the unused middle supplies whole columns of label $g$. For $f\ne0$ start with the straight middle channels. In cyclic downward order list the occupied rows and one spare last. On successive middle columns in the travel direction, move the last occupied channel down to the spare, move the other channels in reverse order each down to the row just vacated, and finally move the channel on the spare down cyclically to the first row. At each move no occupied row intervenes on the traversed segment. Other channels stay on their own rows, and a vacated crossing is reused only at a different column. The occupied row set is restored with pairing allowed to change. The vertical intervals together make one turn and pass one exceptional wrap arc, adding $g$. Each turn takes $|f|+1$ columns. There is room for up to $m-1$ turns. All other contributions lie in $K$, so this gives any desired correction. The closing claim follows.

## E. Attaching exterior walks for all characters

For each nontrivial character $\chi$ of $Q$ take the lift with vertices $(v,a)$, $a\in Q$, and transitions $(u,a)\to(v,a+\overline{g_{uv}})$. Use retained nails at level zero as sources and nails at levels on which $\chi$ is nontrivial as sinks. A cut of fewer than $r$ lifted vertices would project to a forbidden deletion in Section C. By Menger take $r$ disjoint lifted paths per character. In projection each vertex occurs at most $|Q|\le m$ times in a batch, counted even with repetitions. The next steps use one common reserved region. The basic strategy is related to [KKKX, Proposition 5.3][KKKX].

Break $W$ at the nails into basic closed segments with no internal nail. A nail is on at most three segments. Process the characters, selecting $J$ walks from each, at most $L$ in all. After $j$ choices at most $6j$ segments are marked. Write $B_0$ for their vertex union. It contains at most $12j$ nails. In the current batch select a previously unselected walk with both ends outside $B_0$. At most $12jm$ are excluded by contact of an endpoint and at most $L$ by prior selection. Split it at all visits to $V(W)\setminus B_0$. Some piece is $\chi$-nontrivial. Keep just that piece and mark every basic segment containing either of its endpoints. Every wall contact of every kept piece is now covered by marked segments, including old internal contacts where a nail also belongs to an unmarked segment.

Exclude the row and column indices of both nail endpoints of each marked segment and the neighboring indices, with rows understood cyclically. At most $36L$ indices are excluded per dimension. Exclude the two boundary indices as well. The size $w$ guarantees unexcluded consecutive runs of the required lengths by the pigeonhole principle. Choose the reserved bands there. No marked basic segment touches the filled cross $U$. Indeed a shared crossing in the cross has a selected index, and any vertical or horizontal gap used inside a filled strip has selected indices at its ends. A marked segment cannot even share such a nail. In particular all kept pieces miss $U$.

For a kept piece beginning at a non-nail, use the preceding nail of its basic segment as the starred start and follow the segment to its actual start. For a non-nail end use the succeeding nail and the analogous suffix. An endpoint already at a nail is its own starred endpoint. At any crossing there are at most six starred starts and at most six starred ends, since using an endpoint marks the previously unmarked segment or segments there. From $6t^2$ candidates one can retain $t$ with distinct starred start columns, or $t$ in one start column on distinct rows. Otherwise there are at most $6(t-1)^2$. Thin first on starts, then on ends. The choice of $J$ leaves $R$ per character satisfying both conditions.

For distinct starred start columns attach from the band exit in $S$ on each such column, following it downward cyclically to the starred start. For a common start column choose the starred row or its predecessor pointing from the column band toward that column. Leave the band along that row, enter the column and descend at most one row gap to the starred nail. For distinct end columns descend to their band entrances in $T$. For one common end column take the starred row or its successor pointing toward the column band and use it to enter $T$. The one-index clearance keeps these turns outside the row band. The chosen columns and the starred nails are outside the opposite bands. Vertical attachments stop before re-entering the horizontal strip. Horizontal attachments stop before re-entering the vertical strip except at the intended terminal. The short initial and final basic segments are marked and avoid $U$. Thus the attached walks only touch $U$ at their prescribed ends. Attachments may meet each other outside $U$, and carry zero label in $Q$.

For one character and one end, distinct columns give disjoint vertical routes. With one common column a horizontal row is used by at most two routes, and a vertical one-gap portion touches a given crossing from at most the two adjacent row choices. Short basic segments have disjoint interiors and a nail lies on at most three. In particular a bound of 12 routes per vertex per end suffices. Counting the original projected pieces as well, at most $m+24$ of the $R$ attached walks of that character meet one vertex.

Use the union of attached walks as the exterior digraph, with their actual terminals in $S$ and $T$. There are no entering arcs at the sources or leaving arcs at the sinks. Since $R>2(|Q|-2)(m+24)$, no deletion of at most $2(|Q|-2)$ vertices kills all the walks of any one nontrivial character. Section A gives every projected total by a disjoint collection with at most $|Q|-1$ paths and additional cycles. Apply the closing claim to the used sinks and sources, prescribing the difference to the desired original label in $K$. Interiors of the two systems are disjoint and the terminals now have one incoming and one outgoing arc each. This gives every element of $G$, contradicting the hypothesis.

Consequently (B1) fails. All constants were chosen as functions only of the group and previous induction bounds, completing the proposed proof of DD.

## Dependency notes

[An executable gap test](verify_cross.py) compares the two definitions on a subdivided wall and tests the middle-column rotations. See [the verification scope](verification.md).

The wall theorem is an external graph-theoretic input. The remaining proof is supplied here so that a reviewer can inspect the interpolation, potential changes, trimming of walks and actual paths independently. No finite test substitutes for this proof. The **filled** definition in Section D is used also in Section E. Nothing in the argument needs an algorithm to find the wall or an evaluated numerical bound for the wall theorem.

[FG]: https://github.com/fermionoid/deterministic-exact-matching/blob/777ae2817e4f9a86ff0a06b2fe44d5fd02395312/research/fixed-group.md
[KKKX]: https://arxiv.org/pdf/2007.12257
[KK]: https://arxiv.org/pdf/1411.5681
