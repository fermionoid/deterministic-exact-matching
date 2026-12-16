# Exact Matching at the half-degree threshold and in graphs with short repairs

> **Research draft · Awaiting independent review**
>
> We study [Problem 1 on Chao Xu's Open Problems page](https://chaoxu.prof/pages/open-problems.html). The results below give deterministic polynomial time on the stated classes. They leave the unrestricted question open. We make no priority claim.

[Illustrated proof](output/pdf/robust.pdf) · [TeX](robust.tex) · [Algorithm](robust_search.py) · [Checks](verify_robust.py) · [Lean theorem](Robust/Theorem.lean) · [General subexponential search](general-search.md) · [Bipartite reserve argument](residue-window.md)

## 1. Statements

Edges of a finite loopless undirected graph have arbitrary red or blue colors. Distinct parallel choices are permitted. Degrees count distinct neighbors. The output is the full set of attainable numbers of red edges in a perfect matching, with a matching for every number. An empty set denotes absence of a perfect matching.

**Theorem A.** On a graph of order $n$, suppose every two distinct nonadjacent vertices satisfy

$$\deg(x)+\deg(y)\ \ge\ n-c,\qquad c\ge0.$$

There is a deterministic algorithm with running time $n^{O(c+1)}\operatorname{poly}(n+|E|)$. In particular the problem is in deterministic polynomial time for minimum degree at least $n/2-C$, for every fixed $C$.

**Bipartite form.** With $m$ vertices on each shore, use $m-c$ in place of $n-c$ and test only missing pairs on opposite shores. In particular minimum degree at least $m/2-C$ suffices for every fixed $C$.

**Theorem B.** For every fixed $\epsilon>0$ the same problem has a deterministic polynomial-time algorithm on a class containing $G(n,\rho)$ with probability tending to one, uniformly for $\rho\ge n^{-1+\epsilon}$. The probability is only over the uncolored graph. On a qualifying graph the guarantee holds simultaneously for **every coloring and every target**. Section 8 gives a deterministic polynomial-time sufficient test.

For context, [El Maalouly, Haslebacher and Wulf, STACS 2024](https://arxiv.org/abs/2401.03924) treat several dense classes and give a quasipolynomial-time result for $G(n,1/2)$. Minimum degree near half permits two disjoint sets of unbounded size with no edge between them. We use short paths that can go outside a given alternating cycle. No chord condition on that cycle is imposed.

The algorithm below never compares an unknown matching with a reference in a fixed order. Its main operation is to set aside a small set of vertices, list its local weights, and combine them with a sequence of ordinary perfect matchings on the remainder. The small set exists for each desired weight separately. The polynomial exponents in these bounds are large.

## 2. The search

An **allowed** edge belongs to some perfect matching. Test this by deleting its endpoints. After dropping disallowed edges, all perfect matchings are products across connected components. A sumset of two lists consists of all sums of one entry from each, retaining one witness for every distinct sum.

Fix a budget $b$ in **vertices**. Try each even set $W$ of at most $b$ vertices, including the empty set.

1. List all weights of perfect matchings of $G[W]$ by the usual subset recurrence. Pair the first vertex with each possible mate and recurse on the other vertices. Ignore edges across the boundary of $W$ in this trial.
2. On $G-W$ find the allowed components. Discard the trial if either side has no perfect matching. For each component, produce the list in Section 3.
3. Take the sumset of all these lists with the list on $W$. Take the union over trials.

Every reported weight comes with an actual perfect matching. Intermediate lists have at most $n/2+1$ entries. The time is bounded by

$$
\left(\sum_{i\le\min(n,b)}\binom ni 2^i\right)\operatorname{poly}(n+|E|).
$$

The algorithm uses no witness supplied by the proof. In particular it never needs to recognize the special sets used to prove Theorem A.

## 3. Short repairs and an interpolation list

Length of an augmenting path counts edges **added** to the matching. For integers $R\ge1,F\ge0$ say that a graph has the **repair property** at $(R,F)$ if the following holds. Delete any set of at most $F$ vertices. Every matching covering all but two of the remaining vertices has an augmenting path of length at most $R$. The requirement includes that such a matching can be augmented. In a bipartite graph we will only require the property for deletions leaving the two shores balanced. In that case the two holes are on opposite shores.

Put $p=2R+1$. For any one component, start with an ordinary minimum-red perfect matching and finish with an ordinary maximum-red one. Flip one cycle of their symmetric difference at a time. For one cycle write the old pairs as $a_i b_i$ and the new edges as $b_i a_{i+1}$ in cyclic order, starting at zero. For each nonempty proper prefix of $l$ new edges, remove the first $l+1$ old pairs and insert the prefix. This leaves two holes. Complete by a perfect matching with maximum overlap with the partial matching, using ordinary weighted matching. Record every such completion and both ends of each flip. A parallel switch just changes one edge.

If every two-hole matching on this graph has a repair within length $R$, each completion adds at most $R$ edges and removes at most $R-1$ of the partial matching. Successive proper prefixes differ in cost by at most one. Thus the recorded sequence changes by at most $p$ per step. The first and last steps change by at most $R+2$ and $R+1$ respectively. These are at most $p$. The list contains both extrema and leaves no successive gap larger than $p$ when sorted. Monotonicity of the recorded sequence is unnecessary.

This gap guarantee also holds if the graph is first split into allowed components. Indeed, extend any partial matching in a component by perfect matchings in the others. A repair projected back onto the component uses at most as many added edges. The repaired matching respects the components because it is perfect. Process one component at a time, taking the minimum in the components yet to start and the maximum in those already finished. The sumset contains this whole sequence.

## 4. From short switches to all changes

Let $M$ be **any** perfect matching. Write $\bar x$ for the partner of $x$. A switch is an $M$-alternating cycle. Its length counts pairs of $M$, and its gain is the change in red count on flipping. We can also map the gains to any abelian group, in particular to a quotient of the integers.

**Local generation lemma.** Suppose the repair property holds at $(R,4R+4)$. If all switches of length at most $p$ have zero gain in the group, then every perfect matching has the same group value as $M$.

For an edge $xy$ outside $M$ use an arc $x\to\bar y$ of gain $w(xy)-w(y\bar y)$, where $w$ is the red indicator. Also use the opposite traversal. A path is valid if the matched pairs occupied by its successive vertices are all distinct. In a closed path only the final return to the starting vertex is exempt. A valid closed path is a switch. We use this condition because an unrestricted walk in a general graph can visit both ends of the same matched pair.

Take two vertices $x,z$ in different pairs, and forbid at most $2R$ other whole pairs. In the bipartite case take $x,z$ on the same shore. Delete the forbidden pairs and also $\bar x,z$. This deletes at most $4R+2$ vertices and preserves balance in the bipartite case. The restriction of $M$ exposes exactly $x,\bar z$. A short augmentation from $x$ to $\bar z$, followed by the matched edge $\bar z z$, gives a valid path from $x$ to $z$ of length at most $R$ avoiding the forbidden pairs.

Compare a valid path of length at most $R+1$ from $x$ to $z$ with one of length at most $R$. Their internal vertices occupy at most $2R-1$ pairs. Take a common return path from $z$ to $x$ of length at most $R$ avoiding them. Both closed paths are valid and have length at most $p$. Subtracting their gains shows that the two paths have the same gain. Call that gain $\pi_x(z)$.

Now fix a switch of any length at least two and use its first vertex $x$ as the root. The initial arc has gain $\pi_x(z)$ at its end $z$. For an internal arc $y\to z$, take a short path from $x$ to $y$ avoiding the pair of $z$, and append the arc. Its gain is $\pi_x(z)$ by the comparison. Thus the arc has gain $\pi_x(z)-\pi_x(y)$. A final arc $y\to x$ has gain $-\pi_x(y)$ by closing a short path directly. Summing gives zero. A switch on one pair is short already. The symmetric difference with any perfect matching is a disjoint collection of switches, proving the lemma.

## 5. A bounded number of pairs is enough

Define the following bounds in matching edges and vertices respectively.

$$
B=\max\{p^2(p-1),4p^2-p\},\qquad F=2B+4R+4.
$$

**Theorem C.** On any graph having the repair property at $(R,F)$, the search in Section 2 with budget $2B$ lists all attainable counts. The time is polynomial for each fixed $R$. The same holds under the balanced version for bipartite graphs.

Fix a perfect matching $M$ attaining the desired count. The proof specifies whole pairs of $M$ to place in $W$. After any deletion of at most $B$ such pairs, the local generation lemma applies to the rest. All subsequent switches are taken with respect to the restriction of $M$.

### 5.1 The first set of switches

Greedily take disjoint nonzero switches of length at most $p$. Stop as soon as $p$ of the chosen switches have the same **absolute** gain $d$, or when there is none left.

If the search runs out first, each of the $p$ possible magnitudes occurs at most $p-1$ times. Put all selected pairs into $W$, using at most $p^2(p-1)$ pairs. The remaining short switches have zero integer gain. Section 4 with the integers shows that the whole remaining graph has just one weight. The trial succeeds.

Otherwise keep only $p$ switches of magnitude $d$, returning all other pairs to the active graph. Put the pairs of these $p$ switches into $W$. If $a$ of them have gain $+d$ and $b$ have gain $-d$, they can supply all multiples of $d$ in $[-bd,ad]$, with $a+b=p$. At most $p^2$ pairs have been set aside.

### 5.2 The second set of switches

Start with the subset sums $S=\{0\}$ in $\mathbb Z/d\mathbb Z$. While there is a switch of length at most $p$ in the remaining graph with gain $g$ such that $S+g\ne S$, put all its pairs in $W$ and replace $S$ by $S\cup(S+g)$. This happens at most $d-1$ times, using at most $(d-1)p$ further pairs. Denote by $z_-$ and $z_+$ the sums of the negative and positive gains of this second set respectively. Thus

$$z_-\le0\le z_+,\qquad z_+-z_-\le(d-1)p.$$

The stabilizer $H=\{g:S+g=S\}$ is a subgroup contained in $S$. All short switches that remain have gain in $H$ modulo $d$. Apply Section 4 to $(\mathbb Z/d\mathbb Z)/H$. The change from $M$ to **any** perfect matching on the active graph is now in $H$ modulo $d$.

### 5.3 Reaching the target

Write $t_0$ for the cost of $M$ on the active graph and $l,h$ for its ordinary minimum and maximum costs. If $t_0-l\le p^2$ or $h-t_0\le p^2$, at most $2p^2$ additional pairs of $M$ make its weight optimal for the corresponding sign by [El Maalouly, Haslebacher, Taubner and Wulf, Theorem 9](https://arxiv.org/pdf/2506.22619#page=8). See also the [self-contained derivation](recovery.md#why-two-pins-per-unit-suffice). Put those pairs into $W$, for a total of at most $4p^2-p$. The interpolation list includes the required extremum. Take the restriction of $M$ on $W$.

Otherwise the interval $[t_0-h,t_0-l]$ contains $[-p^2,p^2]$. In particular it contains

$$I=[z_+-bd,\ z_-+ad].$$

Its length is $pd-(z_+-z_-)\ge p$. The list from Section 3 supplies a matching of cost $t_0-u$ for some $u\in I$. Since $H$ is a subgroup, $u\bmod d\in H\subseteq S$. Choose a subset of the second switches with actual gain $z\equiv u\pmod d$. We have $z_-\le z\le z_+$. It follows that

$$-bd\le u-z\le ad,\qquad d\mid u-z.$$

The first switches supply $u-z$. Thus the total change is $-u+z+(u-z)=0$. The two sets of switches have disjoint vertices entirely inside $W$. The local table on $W$ includes the corresponding matching. This proves Theorem C. This case is where the two collections are used for decoding. Their choices can restore the target even if the matching placed on the rest is different from the one used in the proof.

## 6. A failed three-edge repair forces a large empty rectangle

Here and below $R=3$ gives $p=7$, $B=294$, $F=604$. For $R=2$ the corresponding values are $5,100,212$.

If a graph fails the repair property at $(3,604)$, let $S$ be a set of at most 604 deleted vertices and $P$ a matching on the remaining graph with holes $x,y$ and no augmentation adding at most three edges. In particular $x,y$ are nonadjacent. Write

$$ A=P(N_{G-S}(x)),\qquad B=P(N_{G-S}(y)) $$

for the sets of mates of their surviving neighbors. Here $B$ denotes a vertex set. There is no edge from $A$ to $B$, even though the sets can overlap. Indeed for $i\in A$ and $j\in B$ in distinct matched pairs, an edge $ij$ gives the augmentation

$$x,\ P(i),\ i,\ j,\ P(j),\ y.$$

If $i=P(j)$ then $x,j,i,y$ already augments. Equal vertices do not form an edge. The two sizes are exactly the residual degrees of $x,y$.

The following observations will be useful in both versions of Theorem A.

**Combining pieces.** If a small vertex set $W_0$ consists of pairs of the target matching, remove it. In the remainder we may drop disallowed edges and split into independent parts. For any part satisfying Theorem C we may add its successful set to $W_0$. Other parts can be put into $W_0$ in full when they are small. All these sets are unions of target pairs. After taking their union $W$, no new allowed edge can join different parts. Any remaining perfect matching extends by the fixed target pairs of $W\setminus W_0$ to one on $G-W_0$. Within a part the final allowed components are exactly those obtained by deleting its own extra set, since all other parts have completions. Thus a single trial on $W$ works. The extra weights in its local table are harmless.

**One dense shore.** Let $D\ge1280$ be an integer. Suppose a balanced bipartite piece with $m$ vertices per side has a perfect matching, and every left vertex misses at most $4D$ right vertices. If $m\le32D$ put the whole piece aside, using at most $64D$ vertices. Otherwise at most $16D$ columns have degree below $3m/4$, by counting missing pairs. Put these columns and their target partners aside. Write $m'$ for the remaining size per side. Each remaining row misses at most $4D$ columns, and each remaining column misses at most $m/4$ rows. Thus the degree sum of a row and column exceeds $m'$ by at least

$$m'-4D-m/4\ \ge\ 3m/4-20D>4D.$$

After any balanced deletion of at most 212 vertices, the degree sum of opposite holes still exceeds the current side size. Unless adjacent, their neighbors and the mates of the opposite neighbors overlap, giving a repair adding two edges. Hence Theorem C at $R=2$ applies to the remainder. Removing the exceptional pairs and then using Theorem C needs at most $32D+200$ vertices in this case. In either case $64D$ vertices suffice.

## 7. Proof of the degree-sum bounds

Assume there is a target matching $M$. Set $D=c+1280$, increasing $c$ to an integer if necessary. Use the search budget $160D$ vertices. If the repair property at $(3,604)$ holds, Theorem C already suffices. Otherwise take $S,x,y,A,B$ as in Section 6.

### 7.1 General graphs

The degree-sum assumption on $x,y$ gives $|A|+|B|\ge n-D$. Put $I=A\cap B$ and $Z=V\setminus(A\cup B)$. Thus $|Z|\le D+|I|$.

**At most one vertex in the intersection.** Put $I\cup Z$ and their mates under $M$ into $W_0$. This uses at most $2(D+2)$ vertices. What remains consists of two sides with no edges between them. Each vertex misses at most $4D$ other vertices on its own side. For example, if $B$ is nonempty, a vertex $b\in B$ has degree at most $n-|A|$. For any $a\in A\setminus I$ the nonedge $ab$ gives $\deg(a)\ge |A|-c$. All its neighbors lie in $(A\setminus I)\cup Z$, giving the claimed bound even before deleting the mates. If $B$ is empty, $y$ has no neighbors outside $S$. Thus every remaining vertex of $A$ has degree at least $n-c-|S|$ in $G$. The other side is symmetric.

Any side of size at most $12D$ can be put aside in full. In a larger side, after at most 212 deletions the remaining order $m$ satisfies $m>8D+2$. The minimum degree is at least $m-1-4D>m/2$. Two nonadjacent holes have an augmenting path adding two edges by the same neighborhood intersection argument. Theorem C therefore needs at most 200 vertices there. Both sides together with $W_0$ use fewer than $160D$ vertices.

**At least two vertices in the intersection.** The set $I$ is independent, and all its neighbors are in $Z$. Applying the degree-sum assumption to two of its members gives

$$ n-c\le2|Z|\le2D+2|I|.$$

Put $T=V\setminus I$. Since $M$ must match $I$ into $T$, precisely $|T|-|I|\le2D+c\le3D$ vertices of $T$ are matched within $T$. Put those vertices into $W_0$. Every remaining perfect matching is now bipartite between $I$ and $T\setminus W_0$ by counting, even if there are edges within the latter set. For $i\in I$ use another member of $I$ of degree at most $|T|$ to get $\deg(i)\ge |I|-c$. Thus $i$ misses at most $|T|-|I|+c\le4D$ members of $T$. Apply the one-dense-shore observation using at most $64D$ more vertices.

### 7.2 Bipartite graphs

Let $x$ be a row and $y$ a column. Here $A$ consists of rows, $B$ of columns, and $|A|+|B|\ge m-D$ by the degree-sum assumption. A perfect matching must use exactly $m-|A|-|B|$ edges from outside $A$ to outside $B$. Put their endpoints in $W_0$ using at most $2D$ vertices. The remaining allowed graph splits between two balanced pieces, one with row set $A$, the other with column set $B$. Indeed all remaining columns outside $B$ must serve $A$ and all remaining rows outside $A$ must serve $B$.

Every row of $A$ misses at most $2D$ columns outside $B$ in the original graph. When $B$ is nonempty, each member of $B$ has degree at most $m-|A|$, so each row of $A$ has degree at least $|A|-c$. Of the $m-|B|$ columns outside $B$, this leaves at most $m-|A|-|B|+c\le 2D$ missing. When $B$ is empty, use the missing edge to $y$ as in the general case. The same argument applies to columns in $B$. Use the one-dense-shore observation on each piece, exchanging the shores when needed. The budget is sufficient.

This proves Theorem A. The branch for a failed repair is an existence proof. The search has the same form whether or not the repair property holds.

## 8. A spectral sufficient condition and random graphs

Here we use ordinary simple graphs before coloring. Let $\delta$ be the minimum degree, $b$ the average degree, $A$ the adjacency matrix, $J$ the all-ones matrix, and $\lambda=\|A-(b/n)J\|_2$ the operator norm. Fix $k\ge1$, take $R=2k+1$, and take $F$ from Section 5. The following conditions suffice for Theorem C.

$$
\delta\ge 4(F+2)+128\lceil\log_2(4n)\rceil+64(k+1),\qquad
b\le2\delta,\qquad
\lambda\le\frac{\delta}{128\,n^{1/(2k)}}. \tag{2}
$$

### 8.1 Building two disjoint searches

After deleting at most $F$ vertices take a matching with two holes. Assign each of its pairs independently to one of two groups with equal probabilities. There exists a division such that **every** remaining vertex has at least $\delta/8$ neighbors in each group. Indeed it has at least $\delta/2$ neighbors in matched pairs. The contribution of a pair to a particular group lies in $[0,2]$. Divide the contributions by two and apply the multiplicative Chernoff lower-tail bound at half the mean. Failure for a fixed vertex and group has probability at most $\exp(-\delta/64)$. A union bound over both groups and all vertices is below one. This is only an existence argument.

Grow even alternating paths from each hole using just its own group. At step $i<k$ let $S$ be the reached vertices on one side, including the hole. For each $u\in S$ choose one simple witnessing path of at most $2i$ edges. Keep the neighbors of $u$ in its group off this path. Each such neighbor can be followed by its mate without a repetition, since every pair used so far occupies two vertices of the path. There are at least $\delta/16$ choices from each $u$. Let $T$ be their union before following the matching. The next reached set has size at least $|T|$.

By the definition of $\lambda$, for $s=|S|$ and $t=|T|$ we have

$$\delta s/16\le \mathbf 1_S^\top A\mathbf 1_T
\le bst/n+\lambda\sqrt{st}.$$

If $t<n/64$ the first term on the right is at most $\delta s/32$. Thus $t\ge n^{1/k}s$ by (2). In at most $k$ steps the reached set has size at least $n/64$. The other search does as well. They are disjoint. The same norm inequality in the lower direction gives an edge between the two reached sets since $b/64>\lambda$. This edge joins two disjoint even paths to an augmentation of length at most $2k+1$. This proves the assertion.

### 8.2 An exact test and the probability statement

One can check a stronger condition in polynomial time using integer arithmetic. Let $q=4k$ and $B=A-(b/n)J$. Require

$$
128^{2q} n^{q/k}\operatorname{tr}(B^{2q})\le\delta^{2q}. \tag{3}
$$

Clear denominators. Since $B$ is symmetric and $\lambda^{2q}\le\operatorname{tr}(B^{2q})$, (3) suffices. The certificate is allowed to fail on some graphs satisfying (2).

For $G(n,\rho)$ put $d=n\rho\ge n^\epsilon$. Take any fixed integer $k>4/\epsilon$. With probability tending to one all degrees differ from $d$ by at most $2d^{3/4}$ by a Chernoff bound and a union bound. In particular the first two conditions in (2) hold and $|b-d|\le 2d^{3/4}$.

Write $X=A-\rho(J-I)$. For fixed $q$,

$$\mathbb E\,\operatorname{tr}(X^{2q})\le C_q n d^q.$$

Indeed only closed walks using each unordered edge at least twice contribute. With $u\le q$ distinct edges they visit at most $u+1$ vertices. There are at most $C_q n^{u+1}$ choices, and the absolute expectation of any term of this type is at most $\rho^u$ by independence and the bound on the second moment of a centered edge bit. Summing proves the estimate. Markov's inequality gives $\|X\|_2\le n^{1/q}\sqrt d$ with probability at least $1-C_q/n$.

Thus $\|B\|_2\le n^{1/q}\sqrt d+2d^{3/4}+\rho=O(d^{3/4})$ with probability tending to one. The trace is at most $n\|B\|_2^{2q}$. Since $1/(2k)+1/(2q)<\epsilon/4$, we have $128n^{1/(2k)+1/(2q)}\|B\|_2=o(d)$. This proves (3) with probability tending to one, uniformly in the given range of $\rho$.

There is no need to sample any auxiliary partition or random perturbation when solving an input. The deterministic test and the deterministic list algorithm establish Theorem B.


## 9. A second sufficient condition in general graphs

Fix $0<\eta<1$. Consider a graph of even order $n$ in which every deletion of an even number of at most $\eta n$ vertices leaves a perfect matching. Theorem C gives a deterministic polynomial algorithm on this promise class as well. No recognition of the promise is needed.

To see this, take $T\ge6$ a constant large enough that

$$ (T-4)\eta/2>10+4H_{T+1},\qquad H_j=\sum_{i=1}^j1/i.$$

Take $R=2T+1$ and let $F$ have its value in Theorem C. For $n<2(F+2)/\eta$ use the subset recurrence on the whole graph. Otherwise, after at most $F$ deletions leaving even order, the resulting graph still has the same perfect completion guarantee for any further even deletion of at most $s+2$ vertices, where $s$ is the largest even integer at most $\eta n/2$.

Suppose some matching with holes $x,y$ requires an augmentation of length greater than $2T+1$. Use the [exposure sets and layers](augment-separator.md#4-a-matching-close-to-maximum-inside-the-reached-set) with no previous clique. For $0\le t\le T-5$ the holes belong to distinct connected components of $S_t$. Otherwise [the clique inequality](augment-separator.md#2-short-exposure-paths-and-adding-a-clique) would let us join the two holes directly at a loss of at most $2t$ in the original minimum length.

In the layer notation, $A\cup B_t$ therefore disconnects the holes. Indeed both are in $D\subseteq S_t$ and no edge joins $D$ to the remainder. A disconnecting set has size greater than $s$. If its removal leaves an odd component, keep that component and correct the parity of the deletion by removing one vertex in another component if necessary. If all components are even, delete one vertex in each of two of them. This always gives an even deletion of size at most $s+2$ leaving no perfect matching if the disconnecting set had size at most $s$.

In the [refined partition](augment-separator.md#5-the-partition-or-a-larger-clique), $X\supseteq A\cup B_t$. Delete $s$ vertices of $X$. The remaining vertices of $X$ must suffice for all $b$ odd parts. Hence $|B_t|+2k_t=|X|-b+2\ge s+2$. Each vertex occurs in at most five windows and $|B_t|\le2|Y_t|$. The reciprocal estimate for $k_t$ gives

$$
(T-4)(s+2)\le\sum_t (|B_t|+2k_t)\le n(10+4H_{T+1}),
$$

a contradiction. This establishes the repair property.

## 10. How far can the degree threshold be relaxed?

**Reduction.** Fix any $\gamma>0$. A deterministic polynomial algorithm for graphs with minimum degree at least $N/2-N^\gamma$ would solve unrestricted Exact Matching in deterministic polynomial time. This remains true on connected simple graphs where every edge occurs in a perfect matching. A corresponding statement for balanced bipartite inputs holds with $N$ denoting one shore. These are implications about algorithms, with no lower bound on the difficulty of the original problem.

### 10.1 Doubling the count

First check ordinary perfect matching and reject if none exists. Replace every original edge $uv$ of color bit $w$ by a private path $u,a,b,v$ with color bits $w,0,w$. Its matching uses either both outer edges or the middle one. The expanded graph $H$ has a perfect matching and its red counts are exactly twice the original counts.

Assign potential zero to the old vertices and potential $w$ to both new vertices. Each edge has color equal to the sum of its two endpoint potentials modulo two. The sum of all potentials is even.

### 10.2 General input

Let $h=|V(H)|$. Add two independent sets $S,T$ of equal size $m\ge2$ joined by a complete blue block. Join every $y\in V(H)$ to all vertices of $T$ in the color of its potential. Join a distinguished $s\in S$ to every such $y$ in the **opposite** color. These last edges are called gate edges. The new vertices have potential zero. The only violations of the potential rule are the gate edges, of which at most one can be used. Thus the red count is even exactly when no gate edge is used. In that case $S$ uses all of $T$, so the matching on $H$ is internal and perfect. The even red counts are exactly the doubled old counts.

Every edge is allowed. Fix a perfect matching of $H$. Each blue block edge extends inside its block. To use an edge from $y$ to the new vertices, send $y$ and its mate to $s$ and a vertex of $T$, in the desired order. To use an edge $uv$ in $H$ outside the fixed matching, send the former mates of $u,v$ to those same two destinations and use $uv$. Complete all unassigned positions inside the blue block.

The graph has order $N=2m+h$, minimum degree $m$, and vertex connectivity $m$ since it contains a spanning complete bipartite graph with parts $T$ and $S\cup V(H)$.

### 10.3 Bipartite input

Here let $h$ be the size of a shore of $H$. Add sets $U,V$ on the left and $X,Y$ on the right, all of size $m$. Use complete blue blocks $U$ to $X$, $V$ to $Y$, and $V$ to $X$. Join all original left vertices of $H$ to $X$ and all original right vertices to $V$, with colors given by their respective potentials. From a distinguished row of $U$ join all columns of $Y$ in red. These last edges are the only gate edges.

Again an even count forbids the gate. Without it, $U$ consumes $X$ and $Y$ consumes $V$, leaving a perfect matching of $H$. With one gate edge, one vertex is free on each of $X,V$. These two can match to each other or take one vertex of $H$ on each shore. That proves every edge allowed by the same mate argument as before. Both shore sizes are $N=2m+h$ and minimum degree is $m$. Deleting fewer than $m$ vertices leaves the nonempty blocks $U,X,V,Y$ connected in this order, with every remaining old vertex attached. Hence the vertex connectivity is also $m$.

In either construction take $m=\max(2,h^{\lceil1/\gamma\rceil})$. For fixed $\gamma$ the construction is polynomial, and $N/2-m=h/2\le N^\gamma$. A witness at twice the target projects directly. The [implementation](degree_padding.py) also lets one evaluate the size formula without allocating the graph.


## 11. What Lean checks

[`Robust.degreeSum`, `Robust.balancedDegreeSum` and `Robust.minimumDegree`](Robust/Theorem.lean) prove the two directions of the decision statement in Theorem A, including the bound $160(c+1280)$ on the number of vertices set aside. [`Robust.fastGraph`](Robust/Theorem.lean) does this for Theorem C. They concern finite simple graphs. The score `weight` is the **number of red edges**, since the sum of the incidence scores has already been divided by two.

The formal specification in [Products](Robust/Products.lean) and [Components](Robust/Components.lean) ranges over vertex subsets $W$, the attainable costs inside $W$, and sums of local lists for the allowed components in the complement. An allowed component is a minimal nonempty subset closed under every local perfect matching. All four theorems quantify over any fixed choice of component lists satisfying [`Tour`](Robust/Snapshots.lean). In particular a list is chosen independently of the target.

The tour requirements are verifiable using ordinary matching. Every reported cost must be witnessed, both optima must occur, and each integer $v$ between them must have one of two certificates. Either the list contains $v$ or there is a matching of cost $v$ with two holes using allowed edges, and the list contains the cost of a closest perfect completion. The procedure of Section 3 gives these certificates. Start at the minimum and consider the first time an uncorrected partial matching or a completed cycle reaches or exceeds $v$. An upward step cannot exceed one, so that first arrival has cost $v$. All its edges are from the two optima and hence are allowed.

[Intermediate](Robust/Intermediate.lean) proves existence of an intermediate matching using just two endpoint matchings. [Theorem](Robust/Theorem.lean) proves existence of tables using such witnesses and nearest completions. [Together](Robust/Together.lean) verifies the sumset operation, including the interaction with nearest completions. The proofs in [Ore](Robust/Ore.lean) and [Bipartite](Robust/Bipartite.lean) cover the degree-sum cases. The [local generation proof](Robust/Generation.lean) uses a second formulation, completing two small exposures of the same pair by a common repair. It works for every additive subgroup of the integers. The [two-pins bound](Recovery/Forcing.lean) is also derived in the proof.

This is a mathematical specification. The actual enumeration time, the algorithms for ordinary matching, the Python implementation, parallel edges, the spectral and random graph claims, the deletion promise and the padding reduction are outside this Lean statement. The code and proof need independent review.

## 12. Reproduction and internal checks

From `research/`, with Python 3.10 or newer, NetworkX 3.x and assertions enabled, run

~~~sh
python3 -B robust_search.py ../cases/square.json
python3 -B verify_robust.py
python3 -B verify_padding.py
~~~

Append `--full` to either verification program for the full ranges. [The search](robust_search.py) accepts `--cap` in vertices. A smaller cap can return `unknown`. It first tries one interpolation on the whole graph, and can stop on a witness or an ordinary extremal exclusion. If the budget covers the entire graph it may go straight to the full subset recurrence. This can be prohibitive for moderate input sizes. The optional `--spectral k` requests the integer test of Section 8, which is also expensive. All conclusions on a supplied instance can be checked without estimating its probability.

| Internal check | Scope and outcome |
| --- | --- |
| Weights versus independent enumeration | 38,564 graphs, 129,022 distinct counts summed over inputs. All returned witnesses checked. On these small orders the default budget allows the entire graph to be set aside. |
| Interpolation alone | With $W$ empty, 102,828 of the 129,022 counts were found. For orders at most ten, trials on just two vertices recovered all 25,920 missing counts. This does not establish a two-vertex bound. |
| Generating long switches | 4,000 long alternating cycles in general or bipartite graphs of order 20 through 44. The test reconstructs the full signed edge-incidence change as an integer combination of 116,276 short changes. Thus the identity on each tested cycle is simultaneous over all colorings. |
| Failed three-edge repairs | 14,861 failures in 40,000 sampled two-hole matchings. All obeyed the empty-rectangle implication. The two sets overlapped in at least two vertices in 35 cases. |
| Two reserves | 114,941 requested changes in 6,000 tests, compared with exact subset sums. An explicit trial on 64 vertices uses changes of $+2$ and $+1$ to correct a loss of three. |
| Padding | Of 1,385 inputs, 174 were rejected at the ordinary matching test. For all 1,211 embeddings the [checker](verify_padding.py) recovered the exact even spectrum and verified that every one of the 78,018 padded edges occurred in a perfect matching. |

For the formal result, use Lean 4.37.0 and run

~~~sh
python3 -B verify_density.py
python3 -B verify_density.py --full
~~~

The [driver](verify_density.py) builds all prerequisites and 24 local modules from source in a temporary directory. The second command also requires `leanexport`, `leanchecker`, `leanchecker-paranoid`, `lean4lean` and `nanoda_bin`. Our internal run passed all four proof replays. The axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.
