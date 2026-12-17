# Exact Matching as a search for an equal split

**Research draft for independent review.** Developed with Codex for @fermionoid on [Problem 1 of Chao Xu (许超)](https://chaoxu.prof/pages/open-problems.html). These reductions isolate a remaining search problem. They give no polynomial algorithm for general inputs.

[Construction and recovery](partitions.py) · [Checks](test_partitions.py) · [Recorded results](partition-checks.json) · [Multiplier rank](rank-table.md)

## 1. The problem left after fixing both group sizes

Fix a vertex order and a red count $r$. For a set $S$ let $A_S(Y)$ be the skew adjacency matrix of the induced graph, with upper entries 1 on blue edges and $Y$ on red edges, summed for parallel copies. Call $S$ successful when

$$
[Y^r]\,\mathrm{Pf}(A_S(Y))\,\mathrm{Pf}(A_{\bar S}(Y))\ne0.
$$

Both factors use the **same** variable. Counts allocated differently between the two factors may cancel. A candidate set is checkable in polynomial time by interpolation. On a board in shore order one can use determinants of balanced subboards instead.

**Theorem.** Any Exact Matching instance reduces in polynomial time to a simple graph of order divisible by four on which one need only find a successful set containing **exactly half the vertices**. A no input has no successful set of any size. A yes input has a successful half. The reduction works for general graphs. It preserves bipartiteness for bipartite inputs. The basic construction has linear size in vertices plus edges at fixed parameter. Both witness conversions are deterministic polynomial time.

The promise is important. A yes input of the original problem can have no successful set before transformation. On the complete blue three-by-three board every split has an unbalanced part or a singular subboard. The new question is equivalent to Exact Matching **on the stated promise**. A search procedure may return failure when no successful half exists. On the output graphs this decides feasibility. In the other direction one can find an ordinary witness by repeated Exact Matching decisions and convert it on the constructed instances with their layout. For an arbitrary promised graph, a matching found on that graph alone need not specify a successful split.

The construction can also force every successful split to be nearly balanced, while making vertex connectivity large. On boards an alternative construction forces exact balance for **every** successful split. No ordering of a successful set is supplied.

## 2. Why rank two sees these sets

Write $P_G$ for the signed matching sum at the target as a polynomial in individual edge multipliers. For a vertex set $S$ let $C_G(S)$ be the signed sum with multiplier one on pairs within the two classes, zero across them. This equals the product coefficient in §1 times the sign of grouping the classes. Write $x_S=\prod_{i\in S}x_i$. Expansion gives

$$
Q_G(z,x)=P_G((1+zx_u x_v)_{uv})
=\sum_{S\text{ even}} C_G(S)\,z^{|S|/2} x_S.
$$

Indeed the terms marked by $z$ cover precisely $S$ and all other edges cover its complement. In particular $C_G(S)=C_G(\bar S)$. We call the set of possible $|S|/2$ with nonzero coefficient the spectrum of split sizes. [The partition argument](rank-table.md#1-which-rank) identifies nonemptiness with success of some rank-at-most-two multiplier table. For parallel positions here the table uses the same value on each pair of endpoints.

## 3. Paths and the minimum split size

Let $G$ have $2h$ vertices and $m$ indexed edges. Form $J$ by the [three-edge replacement](rank-table.md#5-how-the-full-problem-returns-at-rank-two), with old vertices first and each private pair consecutive. The graph is simple even for parallel input. A selected old edge uses both end edges of its path. Every other path uses its middle edge. The new order is $2(h+m)$.

For a feasible old target define $d$ to be the least total degree occurring in $P_G(1+X)$. Equivalently it is the smallest number of old entries one must change from one to obtain a nonzero sum. Multilinearity gives this equivalence by taking the variables in a minimum-degree monomial and setting the rest to zero.

**Exact lower endpoint.** The least split size in pair units on $J$ equals $d$. To see this, for edge $e=uv$ denote the two private vertices by $a,b$ in path order. Factoring the inactive weights gives the formal power series identity

$$
Q_J(z,x)=(-1)^h\prod_e(1+zx_a x_b)
\,P_G\left(\left(
\frac{(1+zx_u x_a)(1+zx_b x_v)}{1+zx_a x_b}
\right)_e\right).
$$

Every argument starts at one and all denominators are units at zero. Thus degrees below $d$ vanish. Set the old labels to one and the private labels on edge $e$ to $X_e,0$. The right hand side becomes exactly $(-1)^h P_G(1+zX)$. This proves attainment, including cancellation between different old solutions. The upper endpoint is $h+m-d$ by complementation.

**A whole interval.** For every $d\le j\le m-h$ there is a successful split of size $j$ in pair units. Choose a degree-$d$ monomial. Setting its variables to $-1$ and all others to zero in the shifted polynomial keeps just that monomial, so deleting its $d$ old edges gives a nonzero signed coefficient. For a deleted set $D$ let $B(D)$ denote the remaining old coefficient. Double counting gives

$$
\sum_{e\notin D} B(D\cup\{e\})=(m-|D|-h)B(D).
$$

Until $m-h$ deletions some next deletion preserves nonzeroness. In $J$ take just the two private vertices of each deleted edge for the selected side, keeping all old vertices on the other side. The signed sum is $(-1)^h B(D)$. If $m\ge3h-1$, this interval meets or is consecutive to its reflection, so the **entire spectrum** is the interval $[d,h+m-d]$ of integers.

**Forcing a half.** Elementary exclusions handle $m < h$, odd order and targets outside range. Replace the old edge list by three copies and add one more copy of the first edge if needed, so that the new number $m'$ of slots is at least $3h$ and $h+m'$ is even. Feasibility is unchanged. The path graph on these slots now has a successful half whenever feasible. This step alone proves the basic decision reduction in §1.

## 4. Constructing and recovering the certificate

Given a witness, use its edges in the first copy. Require all those edges and begin with all other slots available. The constrained signed sum is a single signed term. Release one required edge at a time. If the relaxed sum is nonzero, keep it. Otherwise delete the released edge. Indeed the relaxed family is the disjoint union of the previous family and the family excluding this edge. In the second case the latter has the negative of the previous nonzero sum. Forced edges are evaluated by removing their endpoints and subtracting their red count, with an irrelevant common sign.

After $h$ steps there are at most $h$ deletions and no requirements. Apply the deletion identity from §3 until there are exactly $(m'+h)/2$ deletions. This is possible since $m'\ge3h$. All these operations work even modulo one prime larger than $m'$ because the initial value is a sign and every positive multiplicity in the identity is below that prime. This is the algorithm in the balance routine.

Conversely a nonzero split gives a nonzero signed sum on the union of the two induced subgraphs. [Coefficient-guided deletion](response.md#3-numerical-tables-and-certified-witnesses) recovers a perfect matching, which contracts along the paths and maps parallel copies back to the original edges. An arbitrary successful split over the integers may vanish at a particular prime. Use exact coefficients or sufficiently many primes in that case. The sample recovery routine checks one prime and reports an inconclusive residue explicitly.

## 5. Moving the entire spectrum towards the middle

Here is a second construction that preserves **each** split coefficient, with a shift in size. Apply it to any ordered graph $G$ on $2h$ vertices. It can be composed with §3.

For an integer $t\ge1$ replace every vertex by $2t$ ports and $2t-1$ guards, in that order, keeping the original cluster order. Group the ports into $t$ consecutive pairs. The guards form $t-1$ consecutive pairs followed by a singleton $s_v$. Guard pair $i$ sees every port except port pair $i$. The singleton sees all ports. All internal edges are blue. For every old edge join its two sets of ports by a full rectangle in the old colour. Denote the graph by $F$.

Every perfect matching uses all guards internally and leaves exactly one port in each cluster for an external edge. Conversely one may expose at least one port for every parameter, and any port for $t\ge3$. Indeed, with one port removed each subset of guards from just one paired type sees at least $2t-3$ ports, sufficient for $t\ge3$. Any two different types or the singleton see all remaining ports. For $t=2$ one may expose a port of the first pair, and for $t=1$ either port. Thus in all cases the projection preserves feasibility. At $t=2$ exposing a port of the second pair would leave too few neighbors for the paired guards.

**Exact identity.** Let the product run over all consecutive twin pairs $(a,b)$ within clusters, in their specified order. Then

$$
Q_F(z,x)=z^{h(2t-1)}
\left(\prod_{(a,b)}(x_b-x_a)\right)
Q_G(z,(x_{s_v})_v).
$$

In particular, the entire spectrum is translated by $h(2t-1)$, including all holes. If a split works, it separates every twin pair. Removing those pairs gives a successful old split on the singleton bits and preserves equality of the class sizes. On $F$ the selected fraction of any successful split is within $1/(2(4t-1))$ of one half.

**Proof.** Swapping two adjacent members of a twin pair preserves every incidence and colour and changes the Pfaffian sign. If their bits agree the sum cancels. If they differ, reversing their order negates the sum. It therefore suffices to compute the coefficient with every pair assigned $(0,1)$.

In each cluster, let the bit of its singleton be $s$. Each bit occurs on $t$ ports. The bit $s$ has $t$ guards, and the other bit has $t-1$. The external port must have bit $1-s$. Thus admissible old matchings are exactly those staying within the singleton classes. The red count is unchanged.

For a fixed old matching group the choices within each cluster, with the exposed port first. Moving that port to the front gives its alternating cofactor sign. Each remaining cluster has even size, so moving these remaining groups past the exposed ports contributes no sign. The sign on the exposed ports is the old sign. Within one cluster the sum over the exposed port is, up to a common sign, the determinant of the guard-by-port matrix restricted to equal bits, bordered by an extra row indicating the possible exposed ports. This follows by expansion in that row and the row-before-column Pfaffian formula on the rest.

Group this square matrix by bits. Each of the two resulting blocks has $t-1$ rows of ones missing the respective diagonal positions, followed by a row of ones. One last row is the singleton and the other is the extra row. Subtracting the last row from the others proves determinant magnitude one. The signed local factor depends only on $t$ and $s$. Each singleton bit occurs an even number of times whenever an old matching respects the split. Hence the product of all local signs is one. If no such matching exists the sum vanishes. We have proved exact equality of the canonical coefficients. Reversing arbitrary twin pairs supplies the difference factors, and the $2h(2t-1)$ split pairs supply the stated power of $z$. This proves the identity.

**Connectivity and allowed edges.** Suppose $G$ is simple, connected and nontrivial. For $t\ge3$ the vertex connectivity of $F$ is $2t-2$. Fewer deletions leave ports in every cluster, connected through all external rectangles. Every surviving guard has a neighbor. Isolating a paired guard proves the reverse bound. If every old edge occurs in some target matching, the same holds in $F$. To prescribe an internal edge, choose a different exposed port and delete the chosen guard and both occupied ports. The remaining groups of at most two guards of one type see at least $2t-4\ge2$ ports. Two distinct types or a singleton together with any others see all remaining ports. Hall's condition holds. The external claim uses the free choice of exposed ports.

To obtain these extra promises from an arbitrary input one can first use the [connected target-coverage reduction](fullrank.md#1-what-the-reduction-preserves). Then copy and subdivide the slots as in §3. On feasible instances every path can be active by choosing its particular copy, and inactive by choosing another copy whenever necessary. Thus every edge is still allowed. Apply the twin construction last. The graph stays simple. This optional preprocessing changes the target according to the linked reduction. A polynomially growing $t$ is permitted, with the corresponding polynomial growth in graph size.

## 6. A board with only the middle size visible

There is a shorter way to force *exact* balance on bipartite inputs. Start with a square board with $h$ rows and $h$ columns. Double every column into consecutive identical copies. Add one private row for each old column, with blue edges just to its two copies. Order the old rows first, then the private rows in column order, then the column pairs. Every perfect matching projects to an old matching, and every old matching lifts.

In a successful split the two copies of every column must be opposite, since otherwise swapping them reverses signs. The private row takes the copy of its own bit. The other copy must take an old row of the opposite bit. This induces an old split with the old row bits unchanged and the old column bits opposite the respective private rows. The extra sign is common. In Pfaffian order, when each copy pair is labelled $(0,1)$, the factor is $(-1)^{h+a}$ for $a$ old columns labelled one. Indeed, interleaving each matched old row with its private row costs the old permutation sign times $(-1)^{h(h-1)/2}$, and reversing the order in the $a$ pairs contributes $(-1)^a$. Converting between the two determinant and Pfaffian conventions supplies the remaining sign. Each reversed copy pair negates the result.

Consequently each retained coefficient is a signed copy of the old one. Every old successful split extends by this rule. Exactly $h$ columns of the new board lie on each side and nonvanishing requires exactly as many rows, proving balance. The doubled matrix has ordinary rank exactly $h$ over rational functions in $Y$, by the private rows and the column repetitions. Apply the operation **after** the path substitution, with its vertices in shore order. Reordering the path construction from §3 changes the sign by a constant independent of the matching. Each active path has two end edges, each idle path one middle edge, and there are fixed numbers of both. Thus this half-rank board test already contains arbitrary bipartite Exact Matching. Unlike the equal-size argument of §3, this version does not need extra slots.

## 7. Internal checks

The [record](partition-checks.json) lists the arguments and outputs. The following commands use CPython 3.13.17, the standard library and enabled assertions.

~~~sh
python3 -B test_partitions.py all4
python3 -B test_partitions.py twins
for start in 0 6561 13122
do
    python3 -B test_partitions.py boards "$start" 6561
done
python3 -B test_partitions.py arbitrary 923702 288
python3 -B test_partitions.py roundtrips 7412 80
python3 -B test_partitions.py half
~~~

* For all 729 labelled four-vertex simple graphs of absent, blue or red unordered pairs, enumeration checked 2,187 targets in §3. There were 820 feasible cases, including 88 with zero unit coefficient. All 442 feasible cases with $m\ge3h-1$ had the entire predicted interval.
* For the twin transformation we compared the complete signed split polynomials on all 729 graphs at $t=1$ and two small cases at $t=2$, including parallel edges. There were 54,912 nonzero terms. In addition, 288 direct Pfaffian evaluations on graphs of up to 184 vertices verified the identity at field points modulo 1,000,003 with $1\le t\le6$, including repeated labels.
* On all 19,683 three-by-three boards the complete split polynomials of the column construction matched every predicted term and sign, with 1,727,040 nonzero terms in total. As a separate example the board with only its first row red, all entries present, has six solutions at one red edge and no successful split. Subdivision and column doubling produced 48 vertices. A split into 24 and 24 gave residue $-1$ modulo 1,000,003.
* Eighty planted solutions on small inputs were converted to balanced certificates and back, with output order up to 1,100. All recovered matchings had the correct count, and 23 differed from the planted one. Recovery used the smaller path graph after dropping twin pairs. Ten small cases also checked the full physical coefficient.

These are finite internal checks. The [unique-matching strengthening](halves.md) uses a different way of choosing the path lengths and does not need the deletion search.
