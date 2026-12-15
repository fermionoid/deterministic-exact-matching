# Bipartite perfect matchings modulo four

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[PDF](output/pdf/mod4.pdf) · [TeX](mod4.tex) · [Implementation](mod4.py) · [Tests](test_mod4.py) · [Finite checks](verify_four.py) · [A different method modulo three](mod3.md) · [Klein four-group](klein.md)

## 1. Results and proof plan

**Theorem A.** In a bipartite multigraph with arbitrary integer edge labels, a deterministic polynomial-time algorithm decides whether some perfect matching has a given sum modulo four and constructs one when feasible.

This is a proposed proof for the modulo-four case of [Problem 6 at Cargèse 2024](https://www.cargese.org/2024/open-problems.pdf#page=2). Important steps for review are the switches in Section 4, extraction from fractional weights in Section 5 and the integral flow argument in Section 6. Section 9 discusses constants and computational limits.

Addition below is in $\mathbb Z/4\mathbb Z$ unless stated otherwise. In a digraph $D$, a cycle means a simple directed cycle. Loops and parallel arcs are allowed. Its value is the sum of its arc labels. Call a cycle odd if its value is 1 or 3. A **cycle collection** consists of pairwise vertex-disjoint cycles and has value equal to the sum of their values.

**Theorem B.** There is an absolute constant $K$ such that if $D$ has no cycle collection of value 2, the fractional packing number of its odd cycles is less than $K$. Consequently a bounded number of vertices hits all odd cycles.

The fractional packing number $F$ maximizes $\sum_C z_C$ over nonnegative weights on odd cycles with total weight at each vertex at most one.

For the second part use [Kawarabayashi, Kreutzer, Kwon and Xie, Theorem 1.2](https://arxiv.org/pdf/2007.12257#page=2). Given $k$, there are either $k$ directed odd cycles with every vertex used at most twice, or at most $f(k)$ vertices hitting all directed odd cycles. To use the length-parity version, replace odd-labeled arcs by directed paths of length three and even-labeled arcs by paths of length four, each with private interior. A hit in a path interior can be moved to an original endpoint. In the first case project back and give each cycle weight $1/2$, getting $F\ge k/2$. We need only the existence statement. The algorithm does not compute $f$.

If $F$ is large, linear programming gives many shortest odd cycles of one value, pairwise intersecting with low relative weight through each vertex. Every meeting of a pair of cycles obeys the same equation for relative position and parity of labels. The equations of a triple can be consistent or inconsistent.

* Section 4 excludes a large family with every triple inconsistent.
* Section 5 extracts an all-consistent subfamily while keeping low weight at each vertex. Ordinary Ramsey extraction alone might give cycles through a single common vertex.
* For a consistent family the vertices align on a common period. Section 6 uses integral flow to fit two paths into one period, avoiding repeated vertices and giving total value 2.

## 2. Shortest odd cycles and relative positions

Assume there is no collection of value 2. In particular there is no single cycle of value 2, and any two odd cycles of the same value intersect. For $n>0$ vertices change the fractional packing objective to

$$\max \sum_C (1-\epsilon |C|)z_C,\qquad \epsilon=1/(2n).$$

The optimum is at least $F/2$. Let $y_v$ be nonnegative optimal dual prices and give each arc leaving $v$ length $\ell_v=y_v+\epsilon>0$. Every odd cycle has length at least one by dual feasibility. Complementary slackness gives length exactly one for those of positive weight. When $F>0$, choose a value with total cycle weight at least $F/4$, negating all arc labels if necessary to make the value 1. Call the chosen family $\mathcal C$. Normalize its weights to a probability distribution. At every vertex the probability of being visited is at most $4/F$.

Every closed walk decomposes into simple cycles. An odd-valued closed walk has length at least one. A closed walk of value 2 has length at least two since it must contain at least two odd cycles in a decomposition. By strict positivity of lengths, a length-one odd closed walk is simple.

**Switching two cycles.** Take distinct common vertices $x,y$ of cycles $i,j$ in the family. Join the $x\to y$ segment of $i$ to the $y\to x$ segment of $j$ and likewise join the complementary segments. These two nonempty closed walks have total length two and total value 2. If one had value 2 it alone would have length at least two, impossible. Thus both are odd cycles of length one. Consequently

$$\ell_i(x,y)=\ell_j(x,y),\qquad
w_i(x,y)-w_j(x,y)\in\{0,2\}.$$

Subscripts specify forward segments along the cycles, with $w$ the sum of labels. In particular the common vertices have the same cyclic order.

Choose an origin on each cycle $i$ and define the position of $v$ in $\mathbb R/2\mathbb Z$ by

$$h_i(v)=\text{length from the start to }v\text{}-\text{sum of integer labels on this segment}\pmod {2\mathbb Z}.$$

Changing integer representatives of labels makes no difference. A full turn has length one and value 1, so winding does not affect this position. When two cycles meet,

$$d_{ij}=h_i(v)-h_j(v)\in\mathbb R/2\mathbb Z$$

is independent of the common vertex $v$. Call a triple $i,j,k$ **consistent** if $d_{ij}+d_{jk}+d_{ki}=0$. This is independent of origins. Three cycles meeting at a vertex are consistent. Consistency of all triples is equivalent to adding constants to individual positions so that positions agree at every common vertex. Align every cycle with one reference cycle.

## 3. Gap rules for an inconsistent triple

For an inconsistent $i,j,k$, choose $x\in i\cap j$, $q\in j\cap k$ and $p\in k\cap i$. These are distinct. Go from $p$ to $x$ along $i$, then to $q$ along $j$ and back to $p$ along $k$. The remaining three segments form another closed walk. Total length and total value are both three. If the values were 1 and 2, the lengths would be exactly one and two respectively. For the first walk, length minus the integer label sum modulo two is $d_{ij}+d_{jk}+d_{ki}$, giving consistency. The two values must therefore be **0 and 3**.

Call the open segment between successive common vertices of $i,j$ a gap. The same successive endpoints $x,y$ give a gap $I$ on $i$ and a corresponding gap $J$ on $j$. With only one common vertex the whole open remainder is the unique gap. Put $\delta=w_i(x,y)-w_j(x,y)$, using a full turn in the unique-gap case.

* If $\delta=2$, switching the transfer between $i,j$ in the triangular walk from $x$ to $y$ changes its value by $\delta-\mathbf1_{p\in I}+\mathbf1_{q\in J}$. Both old and new values belong to $\{0,3\}$, so their difference cannot be 2. Exactly one of $p\in I$ and $q\in J$ holds.
* If $\delta=0$, the two membership conditions are equivalent. Otherwise take the gap segment of $i$ and the complementary segment of $j$, or interchange them, to get a new cycle of length one and value 1 through both $p,q$. Its relative position with $k$ must agree at $p,q$ by the two-cycle argument of Section 2, which applies to any two length-one cycles of value 1. On its two segments the new cycle's positions differ by constants from the old positions, with the constants fixed at the switch. This gives precisely $d_{ij}+d_{jk}+d_{ki}=0$, a contradiction. With a unique gap the equivalence is immediate.

Fix $q$ and vary $p$ over all contacts of $i,k$. The gap membership of $p$ is determined, so all contacts lie in one gap. This also holds with the roles exchanged. We have the following precise description.

1. If all $\delta=0$, the contacts of $k$ with $i,j$ occur in the same indexed gap on the two cycles.
2. Otherwise exactly two gaps have $\delta=2$, since each of the two gap indicator vectors has one 1 and they differ precisely at these indices. The meetings of $k$ with $i$ and $j$ use different ones of these two gaps, possibly several times.

In particular contacts with $j$ and $k$ cannot alternate as $j,k,j,k$ along $i$.

## 4. A bound on all-inconsistent families

Let $R_k(t;c)$ denote a universal Ramsey upper bound guaranteeing a monochromatic $t$-set in a $c$-coloring of the $k$-subsets.

Consider a family with every triple inconsistent. Say **$ij$ separates $k,l$** if the contacts of $k,l$ with $i$ lie in different $ij$ gaps. Section 3 shows that observing along $j$ gives the same answer.

**A gap consequence.** On one cycle write $p$ for all contacts with $p$. If $p$ separates $a,q$, then $p,a$ lie in a common $q$ gap. Indeed, all of $q$ lies in a single $p$ gap, whose exterior contains all of $p,a$. Hence for any other $b$, $q$ separates $a,b$ exactly when it separates $p,b$.

It follows that separating pairs among four cycles have no common endpoint. Apply Ramsey first to make every pair of the same type, 1 or 2 in Section 3.

**Type 2.** On four cycles we can pair them so that neither pair separates the other two. The separating pairs are a matching, excluding at most one of the three possible pairings. For one chosen pair $ij$, both outside cycles meet $i$ in one special gap and $j$ in the other special gap. Take on $i$ the special gap segment not meeting them, and on $j$ its complementary segment. These form a length-one cycle of value $1+2=3$ avoiding the other two original cycles entirely. Repeat with the other pair. The two new cycles are disjoint and total 2, a contradiction.

**Type 1.** If $ij$ separates $k,l$ and $kl$ separates $i,j$, take on $i$ the gap segment containing $k$ and on $j$ the corresponding complement. This cycle has value 1 and uses just $ik,jl$ among the four cross-pair contact types. Similarly take on $k$ the gap segment containing $j$ and on $l$ the corresponding complement, using only $jk,il$. The two cycles are disjoint, again impossible. Thus any four cycles have at most one separating pair.

Number the cycles and apply Ramsey again so the position of the separating pair is fixed on every four-set. Write 12 for the first and second cycles separating the other two, and similarly for other positions. On five ordered cycles every fixed nonempty position is impossible.

* For 12, on cycle 1 the contacts with 3, 4 and 5 are in three different gaps of 2. Then 3 cannot separate 4 and 5, contrary to the quadruple 1345. Position 34 follows by reversal. For 14, again on cycle 1, the contacts with 2, 3 and 4 are in three different gaps of 5, so 4 cannot separate 2 and 3.
* For 23, on cycle 2 the contacts with 3 separate 1 and 4, and those with 4 separate 1 and 5. By the gap consequence, 4 separates 3 and 5. On the quadruple 2345 this is position 13.
* For 13, on cycle 4 the contacts with 1 separate 5 and 2, and 2 separates 5 and 3. Hence 2 separates 1 and 3. On 1234 this is position 24. Reverse numbering for position 24.

**No separating pair.** The contacts of each pair $ij$ form one block on each cycle with no contacts with other cycles inside. Only one indexed gap contains contacts with the other cycles. It corresponds on both sides, giving a common first vertex $e_{ij}$ of the block. Cut each cycle between blocks to order its blocks linearly in the forward direction. Let $P_i(v)$ denote the label sum from the cut to $v$.

Color $i<j$ by one of the four values $P_i(e_{ij})-P_j(e_{ij})$. Inside a homogeneous set, color ordered triples by the order of the other two blocks on each cycle, giving eight colors. Choose four cycles homogeneous for both rules and call them 1, 2, 3 and 4 in order.

Switch at the corresponding first vertices along

$$1\ \longrightarrow\ 3\ \longrightarrow\ 2\ \longrightarrow\ 4\ \longrightarrow\ 1$$

The resulting closed walk is simple. At each switch the incoming cycle stops at the first vertex of the block, preventing overlap with the departing cycle in that block. It remains to avoid double visits to blocks 12 and 34. On cycles 1 and 2 the order of blocks 3 and 4 agrees. The remaining block on their own side lies either before both or after both. This follows from triple homogeneity. For example on cycle 2 the comparison of 1 with 3 agrees with that of 1 with 4. One segment goes from 4 to 3 and the other from 3 to 4. Exactly one crosses its cut and only that segment uses block 12. The argument for 34 is the same.

The four prefix differences cancel with two of each sign. The two crossings of cuts each contribute 1, giving total 2, a contradiction.

Thus an all-inconsistent subfamily cannot have size

$$r_0=R_2\big(R_4(\max\{5,R_2(R_3(4;8);4)\};64);2\big).$$

## 5. Extracting a consistent family with low vertex loads

For a distribution on cycles the **load** of a vertex is the probability that a random cycle visits it. Take the maximum over all vertices for the maximum load.

**Extraction lemma.** Given $0<\alpha<1/2$, if the original maximum load is sufficiently small, there is an all-consistent subfamily with a probability distribution of maximum load at most $\alpha$. The distribution may change.

Here are explicit constants to make the bound effective. Set

$$p=2^{\lceil8/\alpha\rceil},\quad m=p^4,\quad
H=R_3(\max(r_0,m+1);2),\quad Q=R_2(p;2),\quad \rho=1/(32mp).$$

Starting with $d_m=2^{-H-1}$, define for $s=m,\ldots,1$,

$$\sigma_s=(d_s/2)(\rho/2)^p,\qquad d_{s-1}=(d_s/2)\sigma_s^p.$$

Assume the original distribution $\mu$ has maximum load at most

$$\beta=\min\left\{\frac1{4H^2},\ \frac{\sigma_1}{32mp},\
\frac{\alpha\sigma_1}{4Q^{4^{2mp}}}\right\}.$$

Sample $H$ cycles independently. Repetition has probability at most $\binom H2\beta$ since any one cycle has mass at most $\beta$. If distinct, some $m+1$ are all consistent. By the union bound, $m+1$ independent samples are distinct and all consistent with probability at least $1/(2\binom H{m+1})\ge d_m$. Fix one reference cycle $o$ so that the remaining $m$ samples still meet these conditions with probability at least $d_m$.

Make a graph $J$ on the other cycles, with $i,j$ adjacent precisely when $o,i,j$ are consistent. Keep the original masses, without renormalizing after removing $o$. Cliques of $J$ are all-consistent families. When $a$ is adjacent to both $i,j$, the triple $a,i,j$ is consistent exactly when $i,j$ are adjacent. Both facts follow by aligning positions with $o$. In particular, if $i,j$ are nonadjacent and both adjacent to $a$, their contact sets on $a$ are disjoint and nonalternating.

### 5.1 A sufficient structure

It suffices to find $m$ groups of $p$ cycles each, complete between groups in $J$ and independent within each group.

Choose one cycle from each group independently and uniformly. They form a clique. Fix a cycle $a$ and inspect another group along a linearization of $a$. At each vertex at most one member of that group occurs. After ignoring vertices with no contact, two symbols cannot form an alternating subsequence of length four. Thus the number of symbol changes is at most $2\binom p2$, with each pair contributing at most two. Fill gaps with the preceding symbol and initial gaps with the first symbol. This is possible since every member meets $a$.

Read the symbols of the other groups simultaneously as a vector. At most $1+mp^2$ vectors occur along $a$. If a vertex is visited by more than $\alpha m$ selected cycles, choose any one as $a$. For some such vector, at least $\lfloor\alpha m\rfloor$ other groups must have chosen the displayed symbol. Independence and a union bound give probability at most

$$mp(1+mp^2)\,2^m p^{-\lfloor\alpha m\rfloor}<1.$$

The final inequality follows from $\lfloor\alpha m\rfloor\ge\alpha m/2$, $\log_2 p\ge8/\alpha$ and $m=p^4$. Choose an outcome with no such vertex and give the selected cycles uniform mass.

### 5.2 A subset with few missing edges

For a cycle set $W$, let $b(W)$ be the $\mu\times\mu$ mass of ordered pairs of distinct nonadjacent vertices in $W$. Suppose some $W$ has $\mu(W)\ge\sigma_1$ and $b(W)\le\rho\mu(W)^2$. Remove cycles having more than $2\rho\mu(W)$ mass of distinct nonneighbors in $W$. The remaining $S$ has mass at least $\sigma_1/2$, with nonneighbor mass at most $4\rho\mu(S)$ per cycle inside $S$.

Select $2m$ groups of $p$ cycles in turn. At each round use only candidates in $S$ not already selected and adjacent to all previously chosen cycles. Denote the selected set by $A$. The excluded mass is at most

$$2mp(4\rho\mu(S)+\beta)\le\mu(S)/2.$$

We seek a new group either complete or independent internally, with pairwise disjoint contact sets on each $a\in A$. We show how to choose it or obtain the desired subfamily directly.

Cut $a$ into a line. Two nonadjacent candidates have disjoint and nonalternating contact sets $X,Y$ on $a$. Thus $X$ is wholly before $Y$, wholly inside an internal gap of $Y$, or in one of the two reverse relations. An internal gap is the open interval between consecutive contacts in the linear order. These four relations are strict partial orders. In particular, containment in an internal gap is transitive.

Choose one of the four orders for each $a\in A$ and intersect the chosen orders. This gives at most $4^{2mp}$ partial orders covering some orientation of every missing edge. If one has a chain of $Q$ elements, each pair has disjoint contacts on every $a$. Apply Ramsey within this chain to take $p$ elements forming a clique or an independent set. In the first round $A$ is empty and we can simply take $Q$ candidates, available by the bound on $\beta$.

If every chain has length below $Q$, record for each candidate the maximum length of a chain ending there in each order. There are at most $Q^{4^{2mp}}$ records. Equal records imply adjacency, so some clique has mass at least $\sigma_1/(4Q^{4^{2mp}})$. Its conditional distribution has maximum load at most $\alpha$, proving the lemma in this case.

Otherwise the construction produces $2m$ groups. Select $m$ of the same internal kind. For independent groups use Section 5.1. For complete groups all $mp$ cycles form a clique. At most $p+m-1$ pass through a given vertex. Indeed take one member of the earliest group visiting it. Each later group has at most one member meeting that cycle at the vertex. The uniform distribution meets the load bound.

### 5.3 Every large subset has many missing edges

Finally suppose every $W$ of mass at least $\sigma_1$ has $b(W)>\rho\mu(W)^2$. Begin with all vertices of $J$, in which ordered $m$-cliques have product mass at least $d_m$. Suppose the current region has ordered $s$-clique mass at least $d_s$.

For an ordered $(s-1)$-clique $T$, let $U_T$ be its common neighborhood inside the region. The $T$ with $\mu(U_T)\ge d_s/2$ have total mass at least $d_s/2$, since integrating $\mu(U_T)$ over $T$ gives the $s$-clique mass. For $s=1$ the empty tuple has mass one.

In each such $U_T$ the ordered independent $p$-tuples have mass at least $\sigma_s^p$. Indeed, in a current candidate set $W$, at least $(\rho/2)\mu(W)$ mass consists of elements having at least $(\rho/2)\mu(W)$ mass of distinct nonneighbors in $W$. Otherwise the assumed missing-edge bound fails. Choose such an element and keep only its distinct nonneighbors. Over $p$ steps the candidate mass and the eligible mass at each choice stay at least $\sigma_s\ge\sigma_1$.

Sum the joint mass of $T$ and an independent tuple in the opposite order. We can fix an independent $p$-set whose common neighborhood in the current region has $(s-1)$-clique mass at least $(d_s/2)\sigma_s^p=d_{s-1}$. Restrict to that neighborhood. Repeating $m$ times yields exactly the structure in Section 5.1, completing the extraction lemma.

## 6. Two units of flow in a consistent family

Take

$$N=R_3(5;36),\qquad \alpha=(100 N^5\,36^{10})^{-1}.$$

Suppose an all-consistent family has maximum load at most $\alpha$. Align its $h_i$ by additive constants and write $h(v)$ for the common position. Reducing modulo one gives each vertex a unique time. Along any cycle time increases by the positive arc lengths and advances exactly one per turn. Cut at a time containing no vertex and write the cycles as directed paths from time zero to one. Call these paths lines. Use one common node per original vertex, allowing movement between any incident lines. Keep the arcs of different lines separate.

### 6.1 Choosing two lines with enough detours

Let $F_{ij},L_{ij}$ be the first and last meeting times of two lines. They coincide if the lines meet just once. A triple $x<y<z$ has a ranking of its three first times and one of its three last times. With no ties there are 36 possibilities.

**Sampling.** Sample $N$ lines independently and order them by draw index. We can ensure distinct lines, both rankings free of ties for every triple and the following replacement property. For any ordered five-subset of the sample, fix its second and fourth lines. Redrawing the other three independently reproduces every triple ranking of that five-set, still with distinct lines, with probability greater than $6\alpha$.

Indeed repetition has probability at most $\binom N2\alpha$. A triple tie requires one line to meet the first or last contact of a pair, costing in total at most $6\binom N3\alpha$. With five positions fixed, condition on their second and fourth lines. There are at most $36^{10}$ tie-free records. The total probability of drawing a distinct, tie-free record whose probability is at most $6\alpha$ is at most $6\alpha\,36^{10}$. Taking a union bound over all five-sets still gives total failure probability below one.

By Ramsey choose five lines with the same record on all triples, ordered as

$$k_0<i<k_1<j<k_2.$$

For any two prescribed original vertices the three auxiliary lines can be redrawn to avoid both while preserving every ranking. The probability that one of the three meets either vertex is at most $6\alpha$. We keep $i,j$ fixed.

**Detour lemma.** Starting on either prescribed line $i$ or $j$, we can leave for an auxiliary line before $F_{ij}$ and return to either $i$ or $j$ after $L_{ij}$, with at most one intervening switch. We may instead prescribe the ending line.

It suffices to prescribe start $i$. Reverse the numbering for start $j$, and reverse time and directions and read the result backwards to prescribe an end. In an ordered triple $x<y<z$ let $a,b,c$ stand for the first times of $xy,xz,yz$ respectively, and $A,B,C$ for their last times. Use these letters only for comparisons within one triple.

If there is no detour via a single auxiliary line, the following implications hold.

* If $a<c$, then $C$ is largest, or $k_0$ gives a detour.
* If $a<b$, then $B$ is largest, or $k_1$ gives a detour.
* If $b<a$, then $A$ is largest, or $k_2$ gives a detour.

One of the last two applies, so $c<a$. These are the remaining detours. Use first meetings for the first two switches and a last meeting for the final switch.

| First ranking | Largest last time | Lines |
| --- | --- | --- |
| $c<a<b$ | $B$ | $i\to k_1\to k_0\to j$ |
| $c<b<a$ | $A$ | $i\to k_2\to k_0\to i$ |
| $b<c<a$ | $A$ | $i\to k_2\to k_1\to i$ |

The first row uses $c<b$ on $k_0,i,k_1$ and $a<b$ on $k_0,k_1,j$ for switch order. The comparisons $a<b$ and $B>C$ give departure before $F_{ij}$ and return after $L_{ij}$. The second row uses $c<b<a$ on $k_0,i,k_2$, then $b<a$ and $A>C$. The third uses $b<c<a$ on $i,k_1,k_2$, then $b<a$ and $A>B$. This proves the lemma.

### 6.2 Simultaneous slack at common nodes

In the cut-open network attach a supersource and supersink only at the starts and ends of $i,j$. Give each terminal arc capacity one and split every original vertex with a unit internal arc. Give other arcs capacity three. Trim dangling ends of auxiliary lines. The network is acyclic in time.

Following $i,j$ straight gives an integer vector $x_0$ satisfying conservation and flow value two. It uses two units only on the internal arcs of vertices shared by $i,j$. Call these coincidence vertices.

There is no cut of capacity at most two containing a coincidence arc. To avoid a coincidence vertex $g$ and at most one other unit location $h$, use Section 6.1 to choose auxiliary lines avoiding the corresponding original vertices. A terminal arc $h$ is automatically off the auxiliary lines. If $h$ comes before $F_{ij}$ prescribe a starting line avoiding it. If after $L_{ij}$ prescribe an ending line avoiding it. In between, including equality at either time, the detour stays on auxiliary lines. In every case a source-to-sink path survives both deletions. A single unit location outside the coincidences cannot block both straight paths either.

All cuts thus have capacity at least two and those involving coincidence arcs at least three. Decrease all coincidence capacities by one common sufficiently small positive number. A feasible real flow $y$ of value two remains. A convex combination of $y$ with a sufficiently small positive fraction of $x_0$ is still feasible at the original capacities.

### 6.3 Switching costs modulo two

Give the start of each line $i$ an integer initial value and add original labels along the arcs, obtaining prefixes $P_i(v)$. The initial values can be chosen so that

$$t(v)-P_i(v)=h(v)\pmod {2\mathbb Z},$$

where $t(v)\in(0,1)$ is the time. Indeed $t(v)$ is the fractional part of the aligned position, and both sides change by the same increment along a line. Translate $h$ together with the time cut. Prefixes of meeting lines now agree in parity. Give a switch from $i$ to $j$ at $v$ cost

$$c_v(i,j)=(P_i(v)-P_j(v))/2\pmod2.$$

This cost is linear in the arcs. Choose a reference line through each vertex. Charge an incoming arc half its prefix difference from the reference and an outgoing arc the negative half difference. An arc may receive contributions from both ends. Going straight has total cost zero.

An integral feasible two-unit flow gives two vertex-disjoint paths. Reconnect equal-named starts and ends across the cut to get a collection of cycles in the original graph. Every original vertex appears at only one time and has capacity one, so no vertex repeats. If the paths exchange the line ends, reconnection gives a single cycle. The original sum of the two paths is

$$2+2c(x)\pmod4.$$

This follows by summing prefix differences on successive segments. A full traversal of each selected line contributes 1. Initial values at the two starts cancel those at the two ends. Each switch contributes the corresponding prefix difference. An arc crossing the time cut may be counted entirely at the end of the interval, using each selected cut arc exactly once upon reconnection.

### 6.4 From feasible flows to the straight vector

If no cycle collection has value 2, every integral two-unit flow must have cost $1\bmod2$. Choose one such flow $x$, which exists by Section 6.2 and integrality of maximum flow.

In the residual network of $x$ each simple directed cycle has even signed cost, since augmenting one unit around it produces another feasible integral two-unit flow. We show this forces $x_0$ to have the same parity.

By Section 6.2 there is a feasible real flow $z=(1-\lambda)y+\lambda x_0$ with $\lambda>0$. On an arc where $x_0$ differs from $x$ and $x$ is at a bound, $z$ can be taken strictly away from that bound. For coincidence arcs choose $\lambda$ small enough that $z$ is strictly between both bounds. Elsewhere $x_0$ respects the bounds. If $x$ is already interior on the arc, both residual directions exist. Thus every arc in the support of $x_0-x$ has endpoints in the same strongly connected component of the residual network. For bound arcs this follows by decomposing the real circulation $z-x$ into cycles in residual directions.

It follows that the integer circulation $x_0-x$ is an integer linear combination of residual directed cycles. Write each arc in an available residual direction, allowing negative coefficients. For each negative coefficient add enough copies of a directed cycle through the arc to make it nonnegative. Decompose the resulting nonnegative integer circulation into cycles, then subtract the added cycles. This is a linear combination without any requirement to augment simultaneously.

Thus $c(x_0)=c(x)=1\bmod2$, contradicting the zero cost of going straight. This excludes a consistent family with the specified low loads.

Combining Sections 2–6, if no collection has value 2 then $F<4/\beta$. This proves Theorem B.

## 7. Returning to matchings

Find any perfect matching $M$, rejecting if none exists. Contract each pair to the row vertex. Let $m(i)$ be the column matched to row $i$ and $w_i$ its matched label. Each edge $e=(i,m(j))$ gives an arc

$$i\to j,\qquad g_e=w(e)-w_i.$$

Retain the zero loops of $M$. Another perfect matching selects indegree and outdegree one everywhere. Equivalently, select a cycle collection and fill unused vertices with zero loops. The change in value is the sum of the collection.

If the current value has the wrong parity, find an odd cycle first. Make two parity states per vertex, with each arc changing parity according to its label. Among all vertices $v$ take a globally shortest path from $(v,0)$ to $(v,1)$. If all are unreachable, reject. The projection is an odd closed walk. Positive lengths ensure a globally shortest one is a simple odd cycle. Switch the matching along that cycle and rebuild the digraph. If the target is still missed, its difference is now 2.

Section 8 gives a deterministic polynomial procedure that either certifies a collection of value 2 or gives an absolute bound on $F$. In the latter case enumerate vertex sets in increasing size from zero until a set $T$ hits all odd cycles. By the half-integral packing theorem of Section 1, $t=|T|$ is bounded by an absolute constant.

In each strongly connected component of $D-T$ test for vertex potentials satisfying

$$g_{uv}=\pi(v)-\pi(u)\pmod4.$$

Propagate from a root along directed paths. The same test modulo two detects remaining odd cycles. Indeed if all simple cycle sums vanish, all closed walk sums vanish. Two paths to one vertex can be closed by the same return path and must have equal sums. If the test passes modulo two but fails modulo four, a nonzero even cycle exists and has value 2. Accept.

Otherwise each remaining strongly connected component has known potentials modulo four. Split each vertex of $T$ into a row at the beginning and a column at the end. Order the intermediate components topologically, with equal row and column counts per component. Cross-block arcs go from earlier rows to later columns.

**Dynamic programming.** Choose one edge from each of the first $t$ rows, requiring distinct destination columns. The state records the set of occupied yet unprocessed columns and the accumulated arc value. Exactly $t$ columns stay reserved. If $h$ columns of the current component $B$ are already occupied, exactly $h$ of its rows must go to later columns. Enumerate these rows and their outgoing edges, with distinct unoccupied destinations. Delete these rows and the occupied columns of the block. Test ordinary bipartite matching for the remainder. Every completion has value

$$\sum_{\text{remaining columns }v}\pi(v)-\sum_{\text{remaining rows }u}\pi(u).$$

Thus updating the state is independent of the choice of local completion. At the end require the reserved columns to be precisely the final $T$ and the accumulated value to be 2. Each matching gives a state path. Conversely choose completions along a successful path to recover a matching.

First merge parallel edges with identical endpoints and labels. State count and time are at most $n^{O(1+t)}$ for $n$ vertices per side. Construct witnesses by tracing the dynamic program or by self-reduction, requiring candidate edges in turn, deleting endpoints, shifting the target and retesting. This proves Theorem A.

## 8. An effective large constant and an algorithm avoiding linear programming

The packing linear program was used only for existence. We give an implementation independent of the unknown size of the hitting set.

Write $T_0(x)=x$ and $T_{h+1}(x)=2^{T_h(x)}$. We may take

$$K=T_{128}(256)\ \ge\ 4/\beta.$$

For a coarse bound, when $k\le4,c\le64$ use $R_k(t;c)\le T_{10}(\max(t,256))$. Start with $R_1(t;c)\le ct$. At each step put $L=R_{k-1}(t;c)+1$. Then $(L+1)c^{L^k}$ suffices. Select $L$ points in turn. After point $j$, partition the remaining points by the colors they form with the $\binom{j-1}{k-2}$ new $(k-1)$-tuples and retain a largest class. The total loss factor is at most $c^{L^k}$ plus the selected points. Each $(k-1)$-tuple has constant color with later single points. Apply the previous bound. For $x\ge256$ and $L\le x+1$, we have $(L+1)c^{L^k}\le T_2(x)$. These recurrences can be used as the Ramsey bounds throughout.

Abbreviate $T_h(256)$ by $T_h$. Successively bound $r_0\le T_{40}$, $N\le T_{10}$, $\alpha^{-1}\le T_{11}$, $p\le T_{13}$, $m\le T_{14}$ and $H,Q\le T_{50}$. Put $L_s=\log_2(1/d_s)$ and $C=1+p\log_2(2/\rho)$. Then

$$L_m=H+1,\quad L_{s-1}=(p+1)L_s+1+pC,\quad
\log_2(1/\sigma_1)=L_1+C.$$

In particular $L_1+C\le(p+2)^m(H+C+2)$. As $p,m,H,Q,C\le T_{51}$, the right side is below $T_{53}$ and $Q^{4^{2mp}}<T_{55}$. Substituting in the formula for $\beta$ gives $4/\beta<T_{60}$. The implementation leaves additional slack. If $n<K$, then $F\le n<K$. Compare by capped arithmetic without ever constructing the full constant.

For $n\ge K$, initialize each vertex usage count $a_v$ to zero. Repeat $n^2$ steps, each time finding a shortest odd cycle under positive lengths $2^{a_v}$ and incrementing usage at its vertices. If none exists then $F=0$. Use nonnegative shortest paths in the two parity layers of Section 7.

For $F>0$ put $W=\sum_v2^{a_v}$. Averaging over an optimal fractional packing gives a chosen cycle of length at most $W/F$. Each round multiplies $W$ by at most $1+1/F$. At the end,

$$\max_v a_v\le\log_2 n+n^2\log_2(1+1/F)
\le\log_2 n+2n^2/F\le 3n^2/F.$$

Give each selected occurrence weight $1/\max_v a_v$, adding weights of repeated cycles. This is a feasible packing of mass $F'=n^2/\max_v a_v$ with $F/3\le F'\le F$. If $F'\ge K$ accept directly. Otherwise $F<3K$. The integers have $O(n^2+\log n)$ bits. Use $k=6K$ in the theorem cited in Section 1 to bound the size of $T$ in the enumeration whenever it is needed. The program does not call an algorithm from that paper.

## 9. Verification and limits

~~~sh
python3 -B -m unittest -v test_mod4
python3 -B verify_four.py
~~~

The first suite compares to an independent subset enumerator. It covers infeasibility, parallel edges, negative labels, parity switches, multiple reserved columns, shortest odd cycles and the packing procedure. The second checks all 36 first/last rankings and all six positions of one separating pair. On three rows and columns, fix a zero diagonal matching and allow the other six positions to be absent or have one of four labels. Among the 15,625 boards, direct enumeration finds 8,300 with value 2. The other boards have minimum hitting set sizes 0, 1 and 2 in 1,477, 5,592 and 256 cases respectively. Every computed residue set agrees with enumeration. These finite checks are separate from the proof.

**Algorithmic limits.** The theoretical constant exceeds any practical instance size. The implementation relies on short cycles, ordinary matching and searching for small hitting sets. Actual worst-case runtime can be very long. Small examples do not exercise the huge-threshold branch or prove the structural lemmas. Modulo four only gives congruences. A 16-cycle alternating red and blue has red counts 0 and 8. Target 4 has the same residue but is unattainable.
