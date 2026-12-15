# Two parity constraints on bipartite perfect matchings

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[PDF](output/pdf/klein.pdf) · [TeX](klein.tex) · [Decision and construction](klein.py) · [Tests](test_klein.py) · [Finite checks](verify_klein.py) · [Cyclic order four](mod4.md) · [Three forbidden values](sidon.md)

This note treats two simultaneous equations modulo two on bipartite graphs. Sections 3, 6 and 7 are particularly important for independent review.

## 1. Problem and main results

Use the Klein four-group $V=\mathbb F_2^2$ and write $a=(1,0), b=(0,1), c=a+b$. Denote the two coordinate maps by $\chi_a,\chi_b$ and put $p=\chi_a+\chi_b$. The code represents $0,a,b,c$ by $0,1,2,3$ respectively. Addition is bitwise XOR.

**Theorem 1.** Given a bipartite multigraph with edge labels in $V$ and a target $r\in V$, a deterministic polynomial-time algorithm decides whether a perfect matching has sum $r$ and constructs one if it exists.

The key is a directed graph result. Cycles are simple directed cycles, allowing loops and parallel arcs. A cycle collection is a family of mutually vertex-disjoint cycles. Values of paths, walks and collections are sums of arc labels with multiplicity. Cycles of value $a,b$ are called $A,B$ cycles respectively. A fractional packing gives nonnegative weights to cycles so that the sum through each vertex is at most one. For $s=a,b$ let $F_s$ be the maximum total weight of a fractional packing using only cycles with $\chi_s=1$.

**Theorem 2.** There is an absolute constant $K$ such that if no cycle collection has value $c$, then $\min(F_a,F_b)<K$.

There are four steps.

1. With the target forbidden, every $A$ cycle meets every $B$ cycle. If one type has three mutually disjoint cycles then at most 24 vertices hit every cycle of the other type.
2. For the other case choose positive lengths. Many shortest $B$ cycles give many local subgraphs with two binary choices, each containing two shortest $A$ cycles and two shortest $B$ cycles.
3. Extract a family whose cycle times align while keeping low load at every vertex. The extraction may keep just one cycle per subgraph.
4. Once aligned, send two units of flow through one period. The label restrictions on feasible integral flows contradict the labels of the original two straight paths.

Section 10 gives an effective but enormous constant. Section 11 returns to matchings by the half-integral Erdős–Pósa theorem for directed odd cycles and dynamic programming on strongly connected components. Section 12 discusses integer programming consequences.

## 2. Paths and unavoidable vertices

Throughout the structural argument assume no collection has value $c$. Every cycle therefore has value in $\{0,a,b\}$ and every $A$ cycle meets every $B$ cycle. Each closed walk with $\chi_b=1$ contains a $B$ cycle, so it meets every $A$ cycle. The same holds with $a,b$ interchanged.

First consider just one bit, with oddness referring to this bit. A hitting set meets every cycle in the specified family.

**Path lemma.** Let $s,t$ be distinct vertices of a digraph with a path from $s$ to $t$. Suppose all simple $s$–$t$ paths have the same parity and each odd cycle meets every such path. Then each odd cycle contains a vertex unavoidable on all $s$–$t$ paths. If at most $\nu$ odd cycles are pairwise vertex-disjoint, at most $2\nu$ unavoidable vertices hit all odd cycles.

**Proof.** List the unavoidable vertices along one path as $q_0=s,\ldots,q_d=t$. Their order is unique. Otherwise joining a prefix to a suffix would bypass one of them, and erasing closed portions would give a path. Likewise a nonmandatory vertex on any such path belongs to one fixed open segment between consecutive unavoidable vertices. For $i<j$ every walk from $q_i$ to $q_j$ must visit all the intermediate unavoidable vertices by the same argument.

Suppose an odd cycle $C$ avoids all unavoidable vertices. All its contacts with all paths lie in the same open segment, since going along $C$ from an earlier to a later segment could bypass an unavoidable vertex. Take the union of all path segments between the corresponding $q_i,q_{i+1}$. Any simple end-to-end path in this union can be extended by fixed prefix and suffix paths, since the open segments are disjoint. There is no direct arc, or a path could avoid $C$. With no internal unavoidable vertex, directed Menger gives internally vertex-disjoint paths $P,Q$.

Record prefix labels on $P,Q$ starting with zero. Split $C$ at its contacts with the paths. Each segment has value equal to the difference of its endpoint prefixes.

* For endpoints on different paths or in forward order on one path, splice in the segment to make a new end-to-end path and complete it. Parity stays the same. The segment interior misses $P,Q$ and also the fixed prefix and suffix.
* For backward order on one path, the segment and the forward part of that path form a cycle avoiding the completed other path, hence of even value. This also covers coincident endpoints.

Summing around $C$ gives zero, a contradiction. In particular, an odd cycle avoiding $s,t$ forces an internal unavoidable vertex.

The indices of unavoidable vertices on each odd cycle form a nonempty interval. If the intervals of two cycles have at least one missing index between them, the cycles are disjoint. Otherwise their union would be strongly connected and could bypass that intermediate vertex. Repeatedly take the smallest right endpoint $r$ of a remaining interval. Choose $q_r$ and, when present, $q_{r+1}$. Discard the intervals hit. Every remaining interval now starts after $r+1$, so the witnessing cycles of different rounds are disjoint. There are at most $\nu$ rounds.

**Corollary 2.1.** Suppose the whole graph contains an $A$ cycle. If every cycle of a subgraph $H$ has $\chi_a=0$, at most $2\nu_B(H)$ vertices hit all its $B$ cycles, where $\nu_B(H)$ is the maximum number of disjoint $B$ cycles in $H$.

Work separately in each strongly connected component containing a $B$ cycle. Add vertex potential differences in the first bit to make $\chi_a$ zero on every internal arc. A fixed $A$ cycle of the whole graph must meet this component. Split it at visits to the component and choose a segment $x\to y$ with $\chi_a=1$ and no internal visit. If $x=y$, all $B$ cycles of the component meet $x$. Otherwise every simple $y$–$x$ path in the component closes with the segment to form an $A$ cycle. All such paths therefore have the same $\chi_b$ and meet every $B$ cycle in the component. Apply the path lemma and sum over components.

In particular, after deleting any fixed $B_0$ cycle there is no $A$ cycle. Thus a common set of at most $2\nu_B(D)$ vertices hits all $B$ cycles disjoint from $B_0$. Interchanging the types gives the symmetric conclusion.

## 3. Three disjoint cycles

**Lemma 3.** If three $A$ cycles are pairwise disjoint, then at most 24 vertices hit every $B$ cycle.

Call the three marked cycles $C_1,C_2,C_3$. Use vertex potentials to zero $\chi_b$ along them. A connector is a path between marked cycles with interior avoiding all three. Its bit is $\chi_b$. A connector back to the same marked cycle has bit zero, since closing it along that cycle still avoids the other two. If a pair of marked cycles admits connectors in both directions, all their bits in both directions agree. Otherwise completing with segments on the marked cycles yields a bit-one closed walk avoiding the third marked cycle.

Every $B$ cycle visits all three marked cycles. Record the visits in order, merging consecutive identical symbols to form a cyclic word. At each change record the connector bit. All recorded bits sum to one.

**Cyclic word claim.** There are three consecutive distinct symbols $i,j,k$ with step bits $u,v$, and a connector $R$ from $C_k$ to $C_i$ of bit $1+u+v$.

Use just the bit-labeled steps occurring in the word. Decompose the closed walk on symbols into simple cycles. Two-cycles have bit zero, so some triangle has bit one. Consider how many of its directed edges lack reverse steps in the word.

* With none missing, every bit is fixed and any two consecutive nonbacktracking steps work. They exist since all three symbols occur.
* With one missing, take an actual occurrence of the step lacking a reverse. Its immediate predecessor must come from the third symbol. The other two sides have fixed bits.
* With two missing, the two kinds of one-way steps always occur as consecutive pairs. The remaining bidirectional side has a fixed bit. Its traversal count has the parity of the number of one-way pairs by counting entrances and exits at an endpoint. Hence some actual consecutive one-way pair completes to an odd triangle with that fixed side.
* With all three missing, the word travels around in one direction only. Cut anywhere and group by threes. At least one group has bit one.

This proves the claim. The final connector $R$ need not immediately follow the first two steps.

**Fixing a type.** Fix $i,j,k,u,v$ and one qualifying $R$. Consider paths from $C_i$ to $C_k$ that internally avoid both, visit $C_j$, have bit $u$ up to their first visit to $C_j$ and bit $v$ after their last departure from it. Skip a type if no such path exists.

In the graph deleting $C_i,C_k$, let $U$ be the strongly connected component containing $C_j$. Every cycle there has $\chi_b=0$, so adjust potentials further to zero that bit on all arcs inside $U$. Use potential zero on $C_j$ and keep it zero outside $U$. Each candidate path enters $U$ only once. Split it into a prefix up through first entry, a portion inside $U$ and a suffix from the last exit. The prefix and suffix have bits $u,v$.

Choose any prefix and suffix, connect them by any walk in $U$ and close by a forward segment of $C_k$, then $R$ and a forward segment of $C_i$. Use empty marked segments when endpoints agree. This closed walk has $\chi_b=1$. Three properties are important.

1. The two exterior portions do not meet outside $U$. Such an intersection would itself lie in $U$.
2. The interior of $R$ cannot meet the entire path or walk formed from prefix, connection and suffix. Otherwise splitting at the repeat yields two closed walks each avoiding one of $C_i,C_k$, hence both with $\chi_b=0$. In particular the interior of $R$ misses all of $U$, since the connection can visit any designated vertex.
3. Thus a simple path inside $U$ closes to a simple $B$ cycle. It has $\chi_a=0$ and must meet every $A$ cycle wholly in $U$.

Add a source and sink to $U$. Give each prefix a source-to-entry arc whose $\chi_a$ includes the segment from the end of $R$ along $C_i$ to its start. Give each suffix an exit-to-sink arc whose $\chi_a$ includes the rest of $C_k$ and $R$. All simple source-to-sink paths now have $\chi_a=0$, and every cycle with $\chi_a=1$ meets every such path. In particular $C_j$ is an odd cycle avoiding the source and sink. The path lemma supplies one internal unavoidable vertex hitting all candidates of this type.

There are $6\cdot4=24$ types. By the cyclic word claim each $B$ cycle contains one of their candidate paths, proving the lemma.

## 4. Shortest cycles and phases

Assume from now on $F_a,F_b\ge K>24$. With no $c$ cycle, these packings use only $A$ and $B$ cycles respectively. Lemma 3 and its symmetric version imply $\nu_A,\nu_B\le2$. By Corollary 2.1, in every subgraph without $A$ cycles a set of at most four vertices hits all $B$ cycles and conversely.

Call a cycle odd when $p=1$. Put $n=|V(D)|$ and optimize over all odd cycles by the linear program

$$
\max\sum_C(1-|C|/(2n))z_C,\qquad
\sum_{C\ni v}z_C\le1,\quad z_C\ge0.
$$

Its optimum is at least $K/2$. Add $1/(2n)$ to each optimal dual price $y_v$ to give the length of every arc leaving $v$. Duality and complementary slackness give every odd cycle length at least one, with equality on cycles of positive weight. One type has at least $K/4$ total weight of length-one cycles. Name that type $B$ without loss of generality. Call length-one odd cycles unit cycles.

Decomposing closed walks into cycles shows that an odd closed walk has length at least one and a value-$c$ closed walk has length at least two. An odd walk closed at length one is a unit cycle. Splitting a value-$c$ closed walk of length exactly two at any genuine repeated vertex must give two unit cycles, one of each type. This uses strictly positive lengths and the absence of a $c$ cycle.

For a unit cycle $i$ choose an origin and set

$$h_i(x)=\text{length to }x-p(\text{label sum to }x)\quad\bmod 2\mathbb Z.$$

Here length and label sum are taken along the same prefix. This phase lies in $\mathbb R/2\mathbb Z$ and may be shifted by a common constant on a cycle. A full turn changes it by zero. A group of cycles can be **aligned** if such shifts make all phases agree at shared vertices.

We use two facts repeatedly.

* On two unit cycles of different types, switching segments at two intersections gives nonempty closed walks of total length two and total value $c$. A walk of value $c$ alone would use the whole length. Thus they are again unit cycles of opposite types. The phase difference at shared vertices is constant. For a single meeting this is automatic.
* For three unit cycles $i,j,k$, choose one pairwise contact for each pair and follow the three forward segments in order to form a closed walk. The complementary segments form another. At coincident corners take one segment empty and its complement the full cycle. The walks have total length three and total value some odd element $d$. If one has value $c$, the other has value $d+c$ and their lengths are exactly two and one. Then the sum of phase differences around the three corners is zero, since it is the first walk's length minus its $p$ bit modulo $2\mathbb Z$. Thus a nonzero sum of phase differences forces the values to be $0,d$.

Two unit cycles with constant phase difference have equal forward distances between contacts. For distinct contacts both distances are strictly between zero and one and their difference is an integer. In particular the cyclic orders of common vertices agree.

## 5. Two binary choices

Consider a subgraph consisting of a directed circuit with two places where one can independently choose either of two paths. At each choice the alternatives have common endpoints, disjoint interiors, equal length and values differing by $c$. The remaining connecting segments are fixed and may have length zero. Segments intersect only at the specified endpoints. All four traversals are unit cycles, two named $A_0,A_1$ and two named $B_0,B_1$. Call this a **two-choice subgraph**. Since both alternatives have the same length and $p$ bit, phases can be made consistent at every vertex of the subgraph. Every vertex belongs to at least one $A$ cycle and one $B$ cycle.

**Lemma 5.** A fractional packing of unit $B$ cycles of total weight $M$ gives, within their union, a fractional packing of two-choice subgraphs of total weight at least $(M-30)/3$. The result holds for unit $A$ cycles as well.

**Two cycles.** On two intersecting unit $B$ cycles compare $\chi_a$ prefixes at their contacts. If two contacts have different prefix differences, switch paths at these contacts. Both new walks have $\chi_a=1$ and total length two, so they are unit $A$ cycles. Consequently the two contact phase differences agree. Comparing contacts of one prefix difference with those of the other shows that all phase differences are constant.

Between consecutive shared vertices in the common cyclic order, the two paths have equal length and values differing by zero or $c$. The number of gaps differing by $c$ is positive and even, since the $\chi_a$ prefix difference changes precisely across those gaps. Keep both choices at two such gaps and use the first cycle elsewhere. This gives the desired subgraph. Interiors are disjoint because consecutive shared vertices have no further common vertex between them.

**Three cycles.** If the preceding construction never applies, the $\chi_a$ prefix difference of every intersecting pair is constant. Suppose three pairwise intersecting cycles have prefix differences summing to one around a triangle. Both triangular walks of Section 4 have $\chi_a=1$, so one has value $a$ and length one and the other value $c$ and length two. This holds for any choice of the three corners. Varying the third corner with the other two fixed shows that each pair has constant phase difference. The cycles cannot share a common vertex.

Choose a repeated vertex $z$ of the value-$c$ walk. It lies inside two segments, since at a corner it would be common to all three cycles. In traversal order call the consecutive segments $i,j$ and their corner $x$. Switch the cycles $i,j$ at $z,x$. The two resulting cycles are unit $B$ cycles because both phase and $\chi_a$ prefix differences are constant. One is exactly the portion from $z$ via $x$ back to $z$. Switch the other with the third original cycle at the two remaining corners. This produces the original unit $A$ cycle and the unit $A$ cycle left on removing that $B$ portion from the value-$c$ walk. Thus the last pair of $B$ cycles has nonconstant $\chi_a$ prefix difference and the two-cycle construction applies.

**Excluding the remaining case.** Suppose total weight still exceeds 30 and neither construction applies. Make the simple intersection graph of the remaining cycles. Each cycle together with all cycles disjoint from it has combined weight at most $1+4$, the latter bound by Corollary 2.1. Any at most five cycles therefore have a common neighbor. The graph has diameter at most two and the sum of $\chi_a$ prefix differences along each simple circuit of length at most five is zero. Use a common neighbor to split the circuit into triangles. A breadth-first tree of depth at most two has each fundamental circuit of length at most five. Hence one can translate the $\chi_a$ prefixes simultaneously to agree at all shared vertices. On the entire union $\chi_a$ is a vertex potential difference. Corollary 2.1 bounds the weight by four, a contradiction.

Each step uses at most three original cycles to build a two-choice subgraph. Give it the minimum remaining weight of those cycles and subtract that amount from each selected cycle. At least one cycle is exhausted at each step. Weight added at a vertex never exceeds weight removed there. At termination the remaining weight is at most 30, proving Lemma 5.

## 6. Phase differences of two such subgraphs

Fix internal phases in each two-choice subgraph. Two subgraphs have constant difference when their phase differences agree at all contacts. They are aligned when those differences all vanish.

**Lemma 6.** If $Y,Z$ are not aligned, a cycle can be chosen from one of them whose phase difference is nonzero at every contact with either cycle of the opposite type in the other subgraph.

With constant difference any cycle works. Suppose the difference varies.

**Meetings of like types.** If a $B$ cycle of $Z$ meets both $B$ cycles of $Y$, its phase difference is constant across all these meetings. Fix one arbitrary meeting with each. Choose a third corner between the two $B$ cycles of $Y$. Their $\chi_a$ prefix differences differ on the two common connecting segments between choices. Thus we can arrange a triangular sum of $\chi_a$ differences equal to one. The triangular walks then have values $a,c$. By Section 4 the phase differences sum to zero around the triangle. Since $Y$ is internally aligned, the phase differences at the two chosen points agree. Interchanging subgraphs or types gives the same result.

Make a bipartite intersection graph on the two $B$ cycles from each subgraph. Each has at least one neighbor since it meets an $A$ cycle of the other subgraph and each such contact belongs to some $B$ cycle there too. If this graph were connected, the preceding argument would make the difference constant everywhere. Thus it consists of a perfect matching. The same holds for the $A$ cycles. No common point can belong to both cycles of one type in either subgraph.

**Four corresponding branches.** The interior of each optional branch belongs to a unique pair $(A_i,B_j)$ and the four branches give the four different index pairs. The two perfect matchings define a bijection of branches. Each branch really meets its counterpart. Indeed, $A_i$ in one graph must meet the $B$ cycle of the other paired with its own $B_j$. Each corresponding branch pair has constant phase difference by using the opposite-type cycles there and the first fact of Section 4.

The two branches of a choice differ in both indices. The bijection therefore preserves which branches belong to one choice, possibly interchanging the two choices. Name corresponding first alternatives $Q_0,Q_1$ from $s$ to $t$ in each subgraph. Let $R_0,R_1$ be the two returns from $t$ to $s$, including their common connecting segments at both ends. Arrange $Q_i+R_i$ to have type $B$. By a potential adjustment at $t$ normalize the four path values in both subgraphs to

$$w_{Q_0}=0,\qquad w_{Q_1}=c,\qquad w_{R_0}=b,\qquad w_{R_1}=a.$$

These branch endpoints do not lie in the other subgraph, so the adjustments can be made simultaneously throughout the digraph. Adjust phases by the corresponding vertex potentials, preserving differences at the contacts.

In each corresponding branch pair $e$ take the first meeting point. It is first on both sides, since all phase differences agree and each branch spans strictly less than one unit of time. Write $\delta_e$ for the difference of the two label prefixes from the path start to the chosen point. The starts are $s$ for $Q$ and $t$ for $R$.

**Grouping by parity.** For a $Q$ path $e$ and an $R$ path $f$, take the two corresponding cycles in the two subgraphs and switch at the two chosen contacts. The resulting closed walks have total length two, each of value

$$w_e+w_f+\delta_e+\delta_f.$$

If $p(\delta_e)=p(\delta_f)$, both walks are odd and thus of length one. The phase differences of the two branch pairs agree. If the bits differ, the display must be zero because two value-$c$ walks would have total length at least four.

We must also exclude two $\delta$ values at the same choice differing by $c$. For $Q$, start at $s$ of $Y$, take $Q_0$ and change at the first meeting to $Z$. Return along $R_0$ of $Z$ to its $s$. Follow $Q_1$ and switch at the first meeting back to $Y$, closing along its $R_1$. This is a simple cycle. Each prefix before switching contains no other contact of its pair, the two returns do not correspond to each other and each subgraph's common connecting segments are used just once. Its value is the sum of the four $w$ values plus $\delta_{Q_0}+\delta_{Q_1}$, hence just the latter sum. It cannot be $c$. For $R$ start instead with the second choice. Moving the start from $t$ to the actual branching vertex removes a common prefix and adds the same quantity to both $\delta_R$ values, preserving their sum.

If all four $p(\delta_e)$ agree, comparing across the choices makes phase difference constant. Otherwise the bits within **each** choice must be distinct. If one choice had two equal bits and the other an opposite bit, subtracting the two instances of the displayed identity would make the first two $\delta$ values differ by $c$, already excluded.

Thus each bit occurs on exactly one $Q$ and one $R$ path, and their branch pairs have equal phase differences. Choose a group with nonzero difference. These two paths give a full cycle of $Y$ with all common points having nonzero phase difference. This proves the lemma.

## 7. Extracting cycles with consistent phases

**Lemma 7.** For $0<\eta<1/2$, suppose a probability distribution on two-choice subgraphs has sufficiently small load at every vertex, where load means the probability a sampled subgraph contains that vertex. One can extract a family of simultaneously aligned unit cycles of a single type with a distribution of maximum vertex load at most $\eta$.

Fix names $A_0,A_1,B_0,B_1$ in each subgraph. Write $R_k(t;q)$ for a Ramsey upper bound guaranteeing a homogeneous set of $t$ elements when $k$-subsets are colored with $q$ colors. Put

$$
\begin{gathered}
p_0=2^{\lceil 16/\eta\rceil},\quad m=p_0^4,\quad L=8m,\quad Q=R_2(p_0;5),\\
H=R_3(\max(9,L+1);2),\quad d_L=2^{-H-1},\quad \rho=1/(32Lp_0).
\end{gathered}
$$

For $s=L,L-1,\ldots,1$ successively set $\sigma_s=(d_s/2)(\rho/2)^Q$ and $d_{s-1}=(d_s/2)\sigma_s^Q$. Put $J_0=4Lp_0$. The following maximum load suffices.

$$
\beta=\min\left\{\frac{1}{100 H^2},\ \frac{\sigma_1}{32Lp_0},\
 \frac{\eta\sigma_1}{4\cdot 2^{4J_0}\,Q^{4\cdot 4^{J_0}}}\right\}.
$$

**Fixing a reference.** Sample $H$ subgraphs independently. Each atom has mass at most $\beta$. Fix a $B$ cycle of one graph. The probability that a designated $B$ cycle of another graph misses it is at most $4\beta$, since Corollary 2.1 supplies a hitting set of at most four vertices. By a union bound, with probability at least one half all samples are distinct and all four cross pairs of $B$ cycles meet for every two subgraphs. Every pair of subgraphs then has constant phase difference.

Color triples according to whether the sum of phase differences around a triangle vanishes. No nine subgraphs can have nonzero sum on every triangle. Otherwise take their $B_0$ cycles. For any three and any three chosen contacts, the $\chi_a$ prefix differences must sum to zero around the triangle. A sum of one would produce triangular walks of values $a,c$ and force zero phase sum. Fixing two contacts and varying the third makes the $\chi_a$ prefix difference constant for each pair. Since all cycles meet pairwise, aligning these differences with a reference gives a $\chi_a$ potential on their union. Corollary 2.1 supplies four vertices meeting all nine cycles. Yet no vertex lies on three cycles or their three subgraphs would have zero phase sum there.

Thus $L+1$ subgraphs can be aligned simultaneously. By the union bound the probability that $L+1$ independent samples are distinct and simultaneously alignable is at least $1/(2\binom H{L+1})\ge d_L$. Fix the first draw $o$ with conditional probability at least $d_L$. Keep subgraphs other than $o$ having constant difference with it and align each to $o$. Form a simple graph $J$ joining two subgraphs when they are aligned at every meeting. Keep the original mass $\mu$ without renormalization. Ordered $L$-cliques in $J$ have product mass at least $d_L$.

**Order restriction from a nonedge.** Let $Y,Z$ be distinct nonneighbors in $J$. By Lemma 6 give the pair a name $C_i$ with $C=A$ or $B$, such that the cycle $C_i$ in one subgraph, say $Y$, fails to align at every meeting with the two opposite-type cycles in $Z$. Denote the other type by $D$. Fix any common neighbor $T$ and a cycle $U$ of type $C$ in it. For $r=0,1$ compare the two sets on $U$,

$$
X_r(Y)=U\cap C_i(Y)\cap D_r(Y),\qquad
X_r(Z)=U\cap C_i(Z)\cap D_r(Z).
$$

**These sets are disjoint and nonalternating.** Take a contact $z$ of $C_i(Y)$ and $D_r(Z)$. Their phase difference is nonzero, while each has zero difference with $U$. Thus these two cycles cannot meet at a vertex of $U$. Choose respective contacts $x,y$ with $U$ and make a triangle with $z$. The phase sum is nonzero and the cycle types are $C,C,D$. Hence the two triangular walks can only have values zero and the value of $D$, both zero in the bit corresponding to $C$.

Fix two choices of $x$. Compare triangular walks that follow $U$ from $y$ to $x$. The effect of changing $x$ on the chosen bit differs by exactly one between the two open arcs where $y$ could lie. A full turn of $U$ contributes one to the bit and the other two segments' contribution to the change is independent of $y$. Thus all $y$ lie on one of the two open arcs. This proves the restriction. Using the opposite-type $D_r$ in $Z$ lets us compare the indicated subsets of the identically named $C_i$ cycles even if the internal numberings differ.

**Internally independent groups.** Suppose we have $L$ disjoint groups of $Q$ subgraphs each, complete between groups and independent inside groups. In each group apply Ramsey to the nonedge names to keep $p_0$ candidates with one common name. Choose $m$ groups with the same name $C_i$. Independently and uniformly sample one subgraph per group and keep its $C_i$ cycle. These cycles are aligned.

Fix a possible selected cycle $U$. In the linear order along $U$, read the $X_r$ sets of candidates of another group separately for each $r$. A nonempty position gives at most one candidate. Ignoring empty positions, each pair of names changes at most twice in their two-symbol subsequence, or they would alternate. Thus there are at most $2\binom{p_0}2$ changes overall. Fill empty positions by copying the preceding name, using the first name for initial blanks. If all are blank keep an empty symbol. Combining the two lists gives at most two candidates per position without losing any actual $C_i$ cycle through it, since its vertices also lie on some $D_r$.

Over all other groups at most $1+2mp_0^2$ distinct candidate vectors occur along $U$. If a vertex lies on more than $\eta m$ selected cycles, take any one as $U$. At least $\lfloor\eta m\rfloor$ other draws then agree with one of these vectors. The union bound gives failure probability at most

$$mp_0(1+2mp_0^2)\,2^m(2/p_0)^{\lfloor\eta m\rfloor}<1.$$

Indeed $\lfloor\eta m\rfloor\ge\eta m/2$ and $\log_2(p_0/2)\ge15/\eta$. Take the uniform distribution on $m$ cycles of a successful selection. This last argument needs just $m$ groups of $p_0$ candidates with common internal nonedge name and complete adjacency between groups.

**Finding the groups.** For $W\subseteq V(J)$ let $b(W)$ be the product mass of ordered nonedges inside $W$, excluding the diagonal.

If all $W$ with mass at least $\sigma_1$ satisfy $b(W)>\rho\mu(W)^2$, we can find the $L$ independent groups in turn. Given ordered $s$-clique mass at least $d_s$ in the current region, at least $d_s/2$ mass of ordered $(s-1)$-cliques have common neighborhoods of mass at least $d_s/2$. This follows by averaging the common-neighborhood mass. The empty clique has mass one.

In such a neighborhood successively choose vertices nonadjacent to all earlier choices. In the current set $W$, at least a $\rho/2$ fraction of the mass lies on points with at least $(\rho/2)\mu(W)$ mass of other nonneighbors. Choose such a point and restrict to its other nonneighbors. For $Q$ successive choices the available mass at every step is at least $\sigma_s\ge\sigma_1$. Thus the ordered independent $Q$-tuples have mass at least $\sigma_s^Q$. Summing over those tuples first, fix one such group whose common neighborhood has $(s-1)$-clique mass at least $(d_s/2)\sigma_s^Q=d_{s-1}$. Restrict to it and continue.

**A region with few nonedges.** Otherwise take $W$ with $\mu(W)\ge\sigma_1$ and $b(W)\le\rho\mu(W)^2$. Delete vertices with nonneighbor mass above $2\rho\mu(W)$ inside $W$. The remaining $S$ has mass at least $\sigma_1/2$ and each vertex has mass at most $4\rho\mu(S)$ in distinct nonneighbors there.

Choose $L$ groups of $p_0$ points in succession from the common neighbors in $S$ of all previous choices. The excluded mass is at most

$$Lp_0(4\rho\mu(S)+\beta)\le \mu(S)/2.$$

For each name $C_i$, each earlier selected subgraph gives two $C$ cycles with two sets per cycle for $r=0,1$. This yields at most $J_0$ set positions per name. First classify by emptiness of every set position for all four names. Keep a maximum-mass class. Its mass is at least $\sigma_1/(4\cdot 2^{4J_0})$.

Fix a linear order on each earlier cycle. For two disjoint nonempty nonalternating sets one of four relations holds. One lies entirely before the other, one lies inside an internal gap between consecutive points of the other, or a reverse relation holds. Each is a strict partial order. Nesting gives transitivity for the gap relation.

For a fixed name choose one such relation per nonempty set position and intersect the corresponding orders. With no nonempty positions use any linear order. In all there are at most $4\cdot4^{J_0}$ partial orders. The nonedge restriction above makes every nonedge comparable in some order. If none has a chain of length $Q$, record for each element its longest chain length ending there in each order. Equal records form a clique. One clique has mass at least

$$\sigma_1/(4\cdot 2^{4J_0}Q^{4\cdot4^{J_0}}).$$

Condition on this clique and keep just each subgraph's $B_0$ cycle. Its maximum load is at most $\eta$.

Otherwise take a chain of length $Q$ and record the name used for its order. For that name, on every earlier corresponding cycle the candidate sets at each fixed position are pairwise disjoint. Color pairs by adjacency or the four nonedge names. Ramsey gives $p_0$ homogeneous candidates as the new group.

If all $L$ groups are selected, classify clique groups by chain name and independent groups by nonedge name. These eight categories give $m$ groups in one category. For independent groups use the sampling argument above. For clique groups keep the common chain name's cycle from each of the $mp_0$ subgraphs. At any covered point, take a cycle in the first selected group visiting it. At most two selected cycles per later group pass through that point, at most one per $r$. The uniform load is at most $1/m+2/p_0\le\eta$. This proves Lemma 7.

## 8. Detours within one period

Take $r=R_2(12;4^{12})$, $s=R_2(12;4^r)$, $N=r+s$ and $\lambda=1/(100N^4)$. Use $\eta=\lambda/100$ in Lemma 7. For sufficiently large $K$, first use Lemma 5 to get a distribution of two-choice subgraphs to which Lemma 7 applies. The extracted cycles of one type give a fractional packing of weight $1/\eta$. Apply Lemma 5 again in their union to get a fractional packing of two-choice subgraphs of weight at least $(1/\eta-30)/3$. The new cycles inherit the aligned phases since every arc satisfies the same phase-increment equation. Take one $A$ cycle and one $B$ cycle per subgraph and normalize separately. This gives simultaneously aligned unit-cycle distributions, each with maximum load at most $\lambda$.

Shift all phases by a common constant so no vertex has fractional part $t(v)=0$. Time advances exactly one period around each cycle. Cut at time zero to make lines from 0 to 1. Each shared vertex has a unique time and permits switching lines. Keep separate copies of parallel arcs and coincident segments, with common vertex capacities. Split each arc crossing the cut into two parts, assigning the original label to the part arriving at time 1 and zero to the other.

For any $A$ line $i$ and $B$ line $j$ let $F_{ij},L_{ij}$ be their first and last meeting times. Make an acyclic network whose source connects only to the starts of $i,j$ and whose sink connects only from their ends. Give these four arcs unit capacity. Split each original vertex by a unit arc. All other arcs have capacity three. Other line endpoints have no external supply or demand.

**Lemma 8.** One can choose $i,j$ so that every source-to-sink cut containing a unit arc of a common vertex has capacity at least three.

**Proof.** Otherwise fix for each pair $i,j$ a cut of capacity at most two containing a common vertex arc. Apart from this vertex there is at most one more unit location, possibly a terminal arc. Fix cuts before sampling. This avoids needing a simultaneous estimate for bypassing arbitrary pairs of vertices.

Sample $r$ lines of type $A$ and $s$ of type $B$ independently. The following can hold simultaneously.

* Within each type there are no repeats.
* Within every row and every column of the array of pairs, the first meeting times are distinct, as are the last meeting times.
* Every other sampled line avoids the original vertices in the fixed cut for each sampled pair.

Repetition costs at most $\lambda$ per pair. A tie of first times in a row or column requires a third line to visit the indicated first contact of the first two, since different vertices of a line have different times. The last times behave the same way. A fixed cut fails avoidance by a third line with probability at most $2\lambda$. The total failure probability is at most $N^2\lambda+4N^3\lambda<1$.

Color column pairs by their first- and last-time comparisons in every row, at most $4^r$ colors, and take twelve homogeneous columns. Color row pairs by both comparisons in these twelve columns and take twelve homogeneous rows. Each time is monotone in each row and likewise in each column. Choose three rows with common directions for the two comparisons within rows, and three columns likewise for columns. Reverse row and column orders as needed to make first times increase in both directions. Last times are uniformly increasing or decreasing in each direction.

Take the middle $i,j$. Starting on either prescribed one, we can leave the pair before $F_{ij}$, use only other lines in between and return to one of the pair after $L_{ij}$. We may instead prescribe the ending line.

For prescribed start $i$, take an earlier column $l$. If last times decrease along rows, switch at $F_{il}$ to $l$ and return to $i$ at $L_{il}>L_{ij}$. If they increase along rows, take another row $k$ such that $L_{kj}>L_{ij}$. The uniform direction along columns gives

$$F_{il}\le L_{il}<L_{kl}<L_{kj}.$$

Thus switch along $i,l,k,j$ at $F_{il},L_{kl},L_{kj}$ in order. Transpose for prescribed start $j$. For a prescribed end reverse time and directions and reorder the first times. The middle row and column stay fixed.

The common vertex of the cut lies in $[F_{ij},L_{ij}]$. If its other location comes strictly before that interval, prescribe a starting line avoiding it. If strictly after, prescribe a suitable ending line. Inside the interval the detour uses only auxiliary lines. Treat terminal arcs as start or end locations. This gives a path avoiding the entire cut, proving the contradiction.

## 9. Parity of integral flows

Use the $i,j$ of Section 8. Sending one unit straight along each gives an integer vector $x_0$ satisfying conservation with value two. It violates capacity only at shared vertices and has label sum $c$.

A cut of capacity less than two missing every shared vertex cannot block both straight paths. By Lemma 8 all cuts have capacity at least two, with capacity at least three whenever a shared vertex arc occurs. Reducing all shared-vertex capacities simultaneously by a sufficiently small positive amount therefore leaves a feasible real flow $y$ of value two.

Each feasible integral flow of value two gives disjoint paths. Rejoining across the original cut gives a cycle collection. Each original vertex has just one time and unit capacity, so projection never repeats vertices. The sum has $p$ bit zero. To see this, choose an initial prefix on each line so its $p$ prefix at the first vertex $v$ is $t(v)-h(v)$ modulo two, an integer class. Continue by adding arc labels. The identity persists and switching lines does not change the prefix bit. Each full line contributes one. The sets of starting and ending lines coincide, so the total increment is zero.

The group sum of an integral flow is therefore 0 or $c$. The latter is forbidden. Regard $\chi_a$ as an integer arc cost taken modulo two. All feasible integral two-unit flows have even cost, while $x_0$ has odd cost.

Take a feasible integral two-unit flow $x$, available by flow integrality. Every directed cycle of its residual network has even signed cost. Otherwise one unit of augmentation along it would change the parity.

For sufficiently small $\theta>0$, the flow $z=(1-\theta)y+\theta x_0$ respects the original capacities and is strictly interior on every shared vertex arc. For each arc with $x_0-x$ nonzero, its endpoints lie in the same residual strongly connected component. If $x$ is strictly between the bounds on that arc, both residual directions exist. If $x$ is at a bound, $z$ leaves the bound. On shared arcs this follows from strict slack. Elsewhere $x_0$ itself is feasible on the arc and differs from $x$. Decomposing the real circulation $z-x$ along residual directions into directed cycles proves the assertion.

Thus $x_0-x$ is an **integer** linear combination of residual directed cycles. Orient each nonzero arc in one available residual direction and use its signed integer coefficient. Each arc with a negative coefficient belongs to some residual directed cycle. Add enough copies to make its coefficient nonnegative. Decompose the resulting nonnegative integral circulation into cycles and subtract the added cycles. Hence $x_0$ and $x$ have the same cost parity, a contradiction. This completes the structural argument for Theorem 2.

## 10. Thresholds

Put $T_0(x)=x,\ T_{j+1}(x)=2^{T_j(x)}$ and abbreviate $T_j(256)$ to $T_j$. It suffices to take $K=T_{256}$.

We need $K>24$ and $(K/4-30)/3\ge1/\beta$. Here are loose bounds for a uniform decision procedure. For $R_2(t;q),R_3(t;q)$ use the recursion

$$R_1(t;q)=qt,\qquad R_k(t;q)=(u+1)q^{u^k},\quad u=R_{k-1}(t;q)+1.$$

Choose $u$ vertices successively. At each step classify later vertices by the colors they form with all newly completed $(k-1)$-subsets and keep the largest class. The total loss factor is at most $q^{u^k}$ in addition to the selected points. On the first $u-1$ vertices each $(k-1)$-subset has a fixed successor color. Apply the lower-order statement.

For $t,q\le T_j$ these three bounds are below $T_{j+10}$. In particular $r\le T_{10},\ s\le T_{22},\ 1/\eta\le T_{24},\ p_0\le T_{26},\ L\le T_{28},\ Q,H\le T_{38}$. Write $D_s=\log_2(1/d_s)$ and $C=1+Q\log_2(2/\rho)$. Then

$$D_L=H+1,\qquad D_{s-1}=(Q+1)D_s+1+QC,\qquad \log_2(1/\sigma_1)=D_1+C.$$

So $D_1+C\le(Q+2)^L(H+C+2)<T_{45}$. Substituting $J_0=4Lp_0$ gives $1/\beta<T_{50}$. The algorithm never needs to write out $K$. When comparing with $n$, stop as soon as the next power would exceed $n$.

## 11. Matching algorithm

Find an ordinary perfect matching $M$. Reject if none exists and accept if it meets the target. Otherwise permute the three nonzero elements so the required difference is $c$. Every such permutation preserves the group operation. Contract $M$. Each edge from row $i$ to the column matched to row $j$ gives an arc $i\to j$ labeled by the original weight minus the weight of the matching edge of row $i$. Retain the zero loops of the matching. Each matching corresponds to disjoint cycles completed by zero loops on unused vertices. Its gain equals the cycle-collection value.

**Finding a usable bit.** For $n<K$, both fractional packing numbers are at most $n$. Otherwise run the following computation separately for both coordinates, as in [Section 8 of the modulo-four draft](mod4.md). In $n^2$ rounds take a shortest cycle whose selected bit equals one. Start vertex counts $f_v=0$ and increment at every use. Arcs leaving $v$ have length $2^{f_v}$. Use two layers for the current bit. For every $v$ compute a shortest path from $(v,0)$ to $(v,1)$ and take the global shortest. Its projection is simple, since otherwise it would contain a shorter cycle of the same bit. If no such cycle exists the packing number for this bit is zero.

For optimum packing number $F>0$ and total vertex length $W$, averaging over an optimal packing bounds the shortest length by $W/F$. Each round multiplies $W$ by at most $1+1/F$. Thus $\max f_v\le\log_2 n+n^2\log_2(1+1/F)\le 3n^2/F$. Assign each selection weight $1/\max f_v$. This gives a fractional packing of total weight $F'\ge F/3$. All bit lengths are polynomial.

If both values of $F'$ reach $K$, accept by Theorem 2. Otherwise at least one bit has $F<3K$. Enumerate deletion sets by increasing size and test both bits for each, stopping once all surviving cycles have value zero in one bit. There is an absolute bound on the deletion size. By [Kawarabayashi, Kreutzer, Kwon and Xie, Theorem 1.2](https://arxiv.org/pdf/2007.12257#page=2), for any $k$ a digraph has either $k$ odd cycles using each vertex at most twice or an odd-cycle hitting set of size at most $f(k)$. Subdivide bit-one arcs into paths of length three and bit-zero arcs into paths of length four, with private internal vertices. In the first case project back and give each cycle weight $1/2$. For $k=6K$ this contradicts the packing bound of the chosen bit. In the second case move hits on internal subdivision vertices to endpoints of the original arcs. We need not compute $f$.

**Dynamic programming on components.** Denote the deletion set by $T$ and the chosen bit by $\chi$. In each remaining strongly connected component propagate $\chi$ potentials along root paths. This succeeds precisely when all cycles have bit zero. Compare two paths to the same vertex by appending a common return path.

Split $T$ into initial rows and final columns. Order all remaining strongly connected components topologically. Interblock edges go from earlier rows to later columns. Select an edge from each initial row with distinct destinations. Record the set of occupied future columns and the accumulated group sum. When entering a block with $h$ columns occupied, exactly $h$ rows must send edges forward. Enumerate these rows and outgoing edges with distinct free destinations.

Use ordinary matching on the remaining rows and columns inside the block. When completion is possible, all completions have a common $\chi$ bit determined by the row and column potentials. For the other bit take one completion as reference, contract it and check whether some cycle has that bit one. Test this again with strongly connected component potentials. If so both values occur, otherwise only the reference value occurs. Include every possible internal sum in the transition. Exactly $|T|$ future columns stay occupied. At termination require precisely the final columns and total $c$.

Each matching gives a state path and the local completions along any successful path combine into a matching. After merging duplicates of the same endpoints and label, time is $n^{O(1+|T|)}$. Construct a witness from decision by trying edges one row at a time, deleting endpoints and adjusting the target. This proves Theorem 1.

## 12. Further consequences and limits of verification

**Three forbidden values.** Together with the [small-group reduction](sidon.md), [classification modulo five](five.md) and [cyclic modulo-four case](mod4.md), this treats the last group of order four. For any fixed finite abelian group, the combined drafts therefore give a deterministic polynomial algorithm to decide and construct a bipartite perfect matching whose total avoids at most three specified elements. This consequence uses several proposed results, including the finite computation for the modulo-five classification.

**Strictly 4-modular integer programming.** This special case uses only the two drafts on groups of order four. An integer matrix of full column rank is strictly 4-modular if each nonsingular full-order minor has absolute determinant four. By [Nägele, Nöbel, Santiago and Zenklusen, Lemma 8](https://doi.org/10.1007/s10107-024-02148-2), its integer feasibility problem reduces to group-constrained feasibility over a totally unimodular matrix, with group isomorphic to $\mathbb Z/4\mathbb Z$ or $V$. Their Theorem 16 reduces a nonempty target set to basic blocks. For transposed network matrices and constant-size cores use their Theorem 7 and Corollary 36. For network matrices try each allowed value with zero objective, using Lemma 32 to reduce to integral circulation with capacities at most three.

Make one arc copy per unit of capacity and assign each copy a row and a column. A zero diagonal means that copy is unused. If copy $i$ ends where copy $j$ starts, permit row $i$ to use column $j$ with the label of arc $i$. For a loop distinguish this choice from the unused zero edge. Nonempty transitions form exactly a circulation. Conversely pair used incoming and outgoing copies at each vertex. Thus the matching algorithms for the two groups of order four apply. All steps are deterministic with strongly polynomial operation counts for fixed groups. This gives a proposed strongly polynomial algorithm for **feasibility** of strictly 4-modular integer programs. It does not address optimization with a general objective.

For any fixed finite abelian group with at most three forbidden values, the same basic-block reduction applies with lower threshold $\max(1,|\Gamma|-3)$ for the size of a nonempty allowed set. For network matrices here one must translate the whole target set into the circulation instance together. Testing individual values would lose the bounded complement. See [page 8 of the modulo-three paper](output/pdf/mod3.pdf#page=8) and [Nägele, Santiago and Zenklusen, Observation 34, Lemma 36 and Claim 37](https://arxiv.org/abs/2109.03148) for the correspondence and preservation of the number of forbidden values. Then use the three-value avoidance algorithm.

**Checks.** Run the following.

```sh
python3 -B -m unittest -v test_klein
python3 -B verify_klein.py
```

The program checks 729 possible connector sets on three marked cycles and 256 prefix-difference assignments on four branches. It compares all 15,625 three-row graphs with a fixed zero diagonal to permutation enumeration, and tests 195,632 valid deletion boundaries over the two bits. These checks do not verify the structural bound at arbitrary sizes or exercise the enormous threshold branch. Especially useful independent checks would be simplicity of the switch in Lemma 6 and the partial-order and mass bounds in Lemma 7.
