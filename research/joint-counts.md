# What simultaneous integer projections can miss in Exact Matching

> **Research draft · Awaiting independent review**
>
> This note addresses a proposed approach to [Chao Xu's Deterministic Exact Matching problem](https://chaoxu.prof/pages/open-problems.html). The general problem remains open. We make no priority claim.

[Decision procedure](decision.md) · [Projection witnesses](joint_counts.py) · [Solver](decision.py) · [Verification](verify_decision.py)

## 1. The question about the decision procedure

Suppose we want exactly $t$ red edges. We can optimize the red count, check its congruences and test both conditions again after forcing or forbidding edges. Could we make these checks complete by tracking several other sums at once?

Let $\mathcal M$ contain all perfect matchings consistent with decisions made so far. Give each edge **any** vector $b_e\in\mathbb Z^d$. Write $b(M)=\sum_{e\in M}b_e$ and

$$
S=\{(w(M),b(M)):M\in\mathcal M\},
\qquad w(M)=|M\cap R|.
$$

Use the exact convex hull of $S$ and the exact affine lattice

$$
\operatorname{aff}_{\mathbb Z}S=
\left\{\sum_{s\in S} a_s s : a_s\in\mathbb Z,\ \sum_s a_s=1\right\}.
$$

The test passes when there exists a $j\in\mathbb Z^d$ such that

$$(t,j)\in\operatorname{conv}S\ \cap\ \operatorname{aff}_{\mathbb Z}S. \tag{1}$$

This grants the test both sets for free. In particular it gives at least as much information for this test as the interval and lattice computations in [Section 7](decision.md#7-joint-integer-projections-and-pinned-edges).

**Theorem.** For every $d\ge1$ and $h\ge0$ there is a simple connected bipartite graph with an even number $N$ of vertices on each side. It has all-blue and all-red perfect matchings. It has **no** perfect matching with $t=N/2$ red edges. Yet (1) passes for every choice of the $d$ labels, even after any consistent set of at most $h$ edge decisions. Here consistency means that the required edges are disjoint and none is also forbidden. For fixed $d$ the graph has size polynomial in $h+1$. For $d=1$ we can take $N=O((h+1)^3)$.

The labels may depend on the input, the target and the decisions. An unlimited number of such tests can be run separately. Their witnessing points can differ. The theorem does not cover a method that reuses additional constraints from one projection in the next, nor does it assert hardness of Exact Matching. In fact the first two bounds in the solver settle this entire family in polynomial time.

**Consequence for branching.** Consider binary decision trees allowed to certify failure only by inconsistent edge decisions or a failed test (1), with any labels at each node. Discard queries already decided by the edge history, including edges touching a required edge. For the first $h$ levels, either outcome of every remaining query is consistent. Neither branch can close by (1). Such a tree needs at least $2^h$ leaves. For the three-ring examples this is $2^{\Omega(N^{1/3})}$. This lower bound is specific to this rule for closing branches.

### A concrete case

In the case $d=h=1$ there are 1,032 vertices and 8,160 edges. The possible counts are exactly

$$10a+12b+55c,\qquad 0\le a\le9,\quad 0\le b\le8,\quad 0\le c\le6$$

for integer $a,b,c$. Counts 257 and 259 occur at $(2,6,3)$ and $(7,2,3)$. For 258, parity forces $c$ even. At $c=0$ the sum is too small and at $c=6$ it is too large. At $c=2$ we need $5a+6b=74$, forcing $a=4$ and $b=9$. At $c=4$ we need $5a+6b=19$, forcing $a\ge5$. Both fail.

The two witnesses in the previous paragraph can also be produced by the algorithm below without supplying the three periods or the partition. To reproduce the negative input, use

~~~sh
python3 decision_cases.py periods > periods.json
python3 decision.py --probe periods.json
python3 -B -m unittest -v test_decision.DecisionTests.test_periods
~~~

## 2. Realizing a box by a red and blue graph

Take positive integer widths $U_1,\ldots,U_k$ and periods $p_1,\ldots,p_k\ge2$. A group of size $s$ has $s$ rows and $s$ columns. Make one central group of size $\sum_i U_i$. For each $i$, form a directed ring starting at the central group, passing through $p_i-1$ private groups of size $U_i$ and returning to the center. These directions only specify which edges to put in the undirected bipartite graph.

Add all blue edges within each group and all red edges from the rows of each group to the columns of its successor on each ring. There are $N=\sum_i p_i U_i$ vertices on each side. Every perfect matching uses the same number $x_i$ of red edges on each transition of a given ring. At a private group the rows and columns left after blue matches must be equal in number. Hence the red total is $p\cdot x$ with $0\le x_i\le U_i$.

Conversely index the private groups of ring $i$ by $U_i$ positions, and set aside a corresponding set of $U_i$ positions at the center. At each position independently use the blue diagonal throughout or go once around the ring in red. Thus all integer points of the box occur.

### 2.1 Keeping a box after arbitrary edge decisions

Assume $U_i>2h$. In each private group reserve $2h$ rows and $2h$ columns. At the center reserve $2kh$ on each side. Include all endpoints of named edges in these reserves. For $h=0$ the reserve is empty.

Use exactly $h$ red edges on each transition inside the reserves. This leaves $h$ blue positions per private group and $kh$ blue positions at the center. Every specified edge type has capacity at least $h$, so any prescribed matching of at most $h$ edges fits. For each type subtract the number prescribed. Split the remaining rows according to the remaining outgoing counts and the remaining columns according to the incoming counts. Each resulting block is complete and balanced.

To avoid forbidden edges, consider a uniform choice among completions with these counts and prescribed edges. All still free columns of a given group are interchangeable. If $a$ edges are prescribed, any one forbidden edge is therefore used with probability at most $1/(2h-a)$, or zero if an endpoint is already taken. At most $h-a$ edges are forbidden and $(h-a)/(2h-a)<1$. This proves existence. One can also find a completion by using the conditional expectations of these counts.

Fix that completion. At every remaining position use independent blue or red choices as above, with widths $s_i=U_i-2h$. The reserve has contributed $h\sum_i p_i$, so the required count on these choices is exactly $p\cdot s/2$.

## 3. A criterion for all choices of auxiliary labels

Subtract the contributions of the fixed completion and of the blue choices. Write $c_{ij}\in\mathbb Z^d$ for the difference in labels when free position $j$ in ring $i$ goes red. Let $C$ be the linear map whose columns are these vectors. In these coordinates the convex hull contains all images of $[0,1]^{\sum s_i}$, retaining the red count as a separate coordinate. The affine lattice contains the corresponding images of **every integer vector**. Indeed, the zero vector and all unit vectors are actual choices.

**Lemma.** Suppose $s_i>2d$ for all $i$. Let $G$ be an integer matrix with $k$ rows and any number of columns satisfying the following conditions.

1. $p^\top G=0$.
2. $s+G\mathbf{1}$ is even in every coordinate.
3. For every $0\le a\le d$, the sum of the largest $d-a$ absolute entries of row $i$, padding by zeros if needed, is at most $s_i-2a$.

Then (1) passes for all labels on the graph after any of the decisions in Section 2.1.

**Proof.** Choose disjoint pairs of positions within rings, greedily keeping a pair when the difference between its two labels is independent of the previous differences over $\mathbb Q$. Stop at a maximal list. Say there are $a\le d$ pairs and let $V$ be the span of their differences. The unpaired labels in ring $i$ all agree modulo $V$. Write $B$ for the map from ring counts to these common labels in $\mathbb Q^d/V$.

Reserve one red choice per selected pair. With $a_i$ pairs in ring $i$, the remaining widths are $s'_i=s_i-2a_i>0$. Work around $s'/2$. The vector of half-integers $u=\mathbf{1}/2$ gives the integral count vector $s'/2+Gu$ by condition 2. It may be outside the box.

Represent $BGu$ as a linear combination of independent columns of $BG$, using at most $d-a$ columns. Let $v$ be the coefficient vector, extended by zeros. Round it to a nearest integer vector $z$. The two points

$$
x_{\rm int}=s'/2+G(u-z),\qquad x_{\rm frac}=s'/2+G(v-z)
$$

have the same image under $B$. Both have the desired remaining red count by condition 1. The first is integral. In the second, each displacement has magnitude at most $(s_i-2a)/2\le s'_i/2$ by condition 3, so it lies in the box.

Realize the first counts by arbitrary integer entries on the unpaired positions, allowing entries outside $[0,1]$. Realize the second by fractional choices in $[0,1]$, for instance uniformly within each ring. Their label difference is in $V$. For a chosen pair write its two labels as $l,l+\delta$. Use entries $(1-r,r)$ on the pair, giving label $l+r\delta$. If the integral minus fractional discrepancy has coefficient $\alpha$ on this difference vector, use $r=-\lfloor\alpha\rfloor$ on the integral side and $r=\alpha-\lfloor\alpha\rfloor$ on the fractional side. This cancels the discrepancy without changing either red count. The common image is an integer point of (1). $\square$

The [exact rational implementation](joint_counts.py) constructs both preimages. In particular the proof allows unrelated integer labels at different positions of the same ring.

## 4. Three rings defeat one arbitrary extra count

Put $L=2h+3$ and take

$$
p=(2L,2L+2,L(2L+1)),\qquad U=(L+2+2h,L+1+2h,4+2h).
$$

Let $G$ have columns $u=(L,L,-2)$ and $v=(L+1,-L,0)$. The free widths are $(L+2,L+1,4)$. The three conditions of the lemma follow by substitution for $d=1$. Both the full and free boxes attain their central total plus or minus one by moving from their centers by $\pm(L/2,(1-L)/2,0)$.

To exclude the midpoint, $u\times v=-p$ and the gcd of $p$ is one. Thus $u,v$ form an integer basis of the kernel. Indeed choose an integer vector $b$ with $p\cdot b=1$. The matrix with columns $u,v,b$ has determinant $-1$. Since $U/2+(u+v)/2$ is integral, any integer vector of the central total differs from $U/2$ by $\alpha u+\beta v$ with both coefficients in $\mathbb Z+1/2$. If the signs agree the absolute displacement in coordinate 1 is at least $L+1/2$. Otherwise the absolute displacement in coordinate 2 is at least $L$. These exceed their respective half widths. This proves the negative answer, including when every auxiliary test passes.

## 5. Arbitrarily many simultaneous labels

For fixed $d\ge1$ take a power of two $m\ge(d+1)^2$. Use the $m\times m$ sign matrix $H_{ij}=(-1)^{\langle i,j\rangle}$, where indices are binary vectors and the exponent is their dot product modulo two. Distinct rows cancel in the inner product by flipping a bit on which the indices differ. Thus $H^\top H=mI$.

Put $\lambda=2h+2d+2$, $A=\lambda+1$ and $B=(d+1)\lambda-2$. Use $m$ widths $A$ and $m$ widths $B$. First impose the centered equations

$$
y-B\mathbf{1}/2=\lambda H(x-A\mathbf{1}/2).
$$

For integer $x$, each entry of $x-A\mathbf{1}/2$ has absolute value at least $1/2$. By orthogonality at least one coordinate on the right has magnitude at least $\lambda\sqrt m/2>B/2$. There is no integer solution in the box.

**Encoding by one red count.** Choose radix $C=1+B+\lambda m A$. Multiply the centered equations by two, weight row $i$ by $C^i$ and add. Each doubled residual is an integer of absolute value below $C$, so a zero sum forces the first residual to vanish modulo $C$ and hence exactly. Divide by $C$ and continue. Let $q$ be the resulting vector of coefficients on $(x,y)$. No coefficient is zero since a power of $C$ dominates all preceding powers. Reflect coordinates with negative coefficients by $x_j\mapsto U_j-x_j$ and take $p_j=|q_j|$. This converts the equation into $p\cdot x=p\cdot U/2$. Each period is even and at least two.

Before reflection use the stacked matrix with blocks $I$ and $\lambda H$ as $G$. Negate the rows for the reflected coordinates. Its columns preserve the central equation, and its row sums have the parity of the corresponding widths. In the first block one absolute unit per row fits. In the second, even after removing $2d$ reserved positions per ring, $B-2h-2d=d\lambda$. This proves condition 3. All free widths exceed $2d$. The lemma applies.

For fixed $d$, $C=O_d((h+1)^2)$ and $m$ is a constant, so all periods and the graph size are polynomial in $h+1$. This statement counts the actual vertices, including every position used to encode a coefficient. A description by periods alone can be much shorter.

## 6. Why the solver still succeeds on these graphs

The implementation of `price_probe` in [decision.py](decision.py) receives the original graph, without the group partition or the period list. The following argument works for any rings from Section 2 with periods at least two.

**An upper bound.** Start a breadth-first traversal at a vertex of maximum degree. For at least two rings this is a central vertex. If there is just one ring, choose any group as the center. Assign integer potentials $a_v$ so the discovery edges have $w_{uv}-a_u-a_v=0$. The code doubles these quantities. Exchange the two sides and reverse the ring order if the root is a column.

After identifying copies of the same group on the same side, each ring is an alternating cycle of length $2p_i$ sharing the central blue edge. All copies have the same potential. They have identical neighbors, so the first discovery reaches them together. The additional copies on the root side get the root potential from a common neighbor. The paths through the other rings cannot shorten the central blue edge.

The breadth-first tree on each cycle leaves just one link outside its two shortest-path branches, incident to the antipodal group. Its adjusted price is $p_i$ on a red link or $-p_i$ on a blue link, by summing with alternating signs around the cycle. The matching uses $x_i$ copies on a red link and $U_i-x_i$ copies on a private blue link. All these links have at most $U_i$ disjoint edges. For equal signed prices the bound from the smaller number of distinct incident vertices on either side is at most the sum of their widths. Indeed the exceptional links lie between private groups except possibly at period two. At period two all red exceptions incident to the center touch it on the same side.

Thus the outer sumset computed by the solver is contained in the box of Section 2 after undoing the fixed potential shift. It already contains all actual totals, hence is exact.

**Witnesses.** Take any all-blue assignment and contract its pairs. Direct the red edges from the rows to the rows assigned to their destination columns. A shortest cycle through a chosen remaining vertex goes around one ring exactly once. It can return on its first visit to its starting group because consecutive groups are completely joined. Delete the cycle and repeat. One private width and the available capacity at the center decrease by one together. At every step the remaining center size equals the sum of remaining widths. Consequently the cycles found have lengths $p_i$, each repeated $U_i$ times. Any subset can be flipped. This realizes all the upper-bound totals and constructs a perfect matching for each.

**The general gap.** In an arbitrary graph, a set of independent switches can fail to realize the joint upper bounds. A hit in the outer sumset alone never justifies a positive answer. The test leaves that case to the other stages of the decision procedure.

## 7. Reproduction

~~~sh
python3 -B -m unittest -v test_decision
python3 -B verify_decision.py --family ring_boxes
python3 -B verify_decision.py --family joint
~~~

The ring comparison uses expanded, shuffled graphs and checks the returned edge indices. On 110 graphs we checked 3,981 target queries, with 2,425 positive and 1,556 negative answers. We compared the arithmetic description with direct matching enumeration on the 14 graphs of order at most 16. The projection check uses exact rationals on the free positions. We checked 560 matching projections across 160 instances, including labels that vary within rings. The code stores large Hadamard examples by their period descriptions. It would be impractical to expand many of them. Both checks are internal reproductions. The proofs, particularly the quantifiers in (1) and the lifting in Section 3, await independent review.
