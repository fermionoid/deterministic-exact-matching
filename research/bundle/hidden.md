# Detecting a target without seeing its smaller graph

**Research draft for independent review.** Developed with Codex for @fermionoid on [Chao Xu's Exact Matching problem](https://chaoxu.prof/pages/open-problems.html). The result is conditional on the exchange structure described below. It does not bound that structure for unrestricted inputs.

[Rank-two assignments](hidden.py) · [Examples and checks](test_hidden.py) · [Growing targets](test_triangles.py) · [Results](hidden-checks.json) · [Related direction argument](explicit.md)

## 1. What information is missing?

In the [prime test](blind.md), an old edge belonging to only one solution can prevent cancellation. That hypothesis fails when many independent choices remain. Here we allow every old edge of a solution to occur in many other solutions. We give one assignment for all vertex permutations of a class of graphs. Its generation uses only the new order $N$ and an upper bound $L$ on the number of exchanges in §2. There is no decoding of the old graph.

**Theorem for chains.** Replace every edge of a bipartite graph by a nonempty chain of the [two-state switches](serial.md#2-a-switch-with-two-completions-in-either-state). The lengths may differ. An old edge has cost equal to the number of its switches with a red meter. A matching of the new graph has the same red count as its projection. Assume that the old solutions at the requested count admit at most $L$ different exchange directions in a decomposition as in §2. Then a polynomial list of rank-at-most-two tables hits every feasible target of this kind, without being given the lengths, the smaller graph or its directions. One positive integer table of polynomial bit length suffices as well. The bounds are polynomial in $N+L$.

The conclusion also applies to the bipartite [serial construction with selector and anchor](serial.md), with the direction bound on the old target solutions before adding the anchor. The examples in §§5–6 have no private old edge. In §6 the target, treewidth, number of exceptions needed for low binary sign rank, and number of primitive physical changes can all grow. The algorithm does not use these parameters.

## 2. Which directions count?

A direction is a nonzero difference of incidence vectors of old solutions, identified with its negative. For any two solutions $M,M'$, require a partition of their changed positions into pieces. Switching either solution on **any subcollection** of the pieces must again give a solution. Each individual piece, with its signs from $M'-M$, must be among the $L$ directions. In particular, one may take decompositions into primitive zero-gain exchanges with at most $L$ direction types. For our proof it suffices to exhibit some such decompositions, even using larger pieces.

For example, alternating cycles grouped into minimal sets with total gain zero work. We can also restrict to solutions minimizing a secondary linear cost. In a decomposition between two minima each piece has zero cost difference. Indeed each change has nonnegative cost from the first minimum, and the sum of those differences is zero. This observation also applies at successive linear tie breakers. It suffices for the direction promise to hold **within the face of minimum total chain length**. There is no bound on the number of physical solutions.

## 3. A label trick that does not disturb the local choices

Number the $N=2h$ physical vertices from zero in whatever order is supplied. Use a prime $\pi>L(N-1)$ and try each seed $\theta$ in its field. For a small polynomial list choose the first prime above $L(N-1)+1$. In a fixed trial put

$$
a_i=(i+1)\pi+(\theta^i\bmod\pi),\qquad
W_{uv}=1+zT^{a_u+a_v}.
$$

Use the least nonnegative residue, including $0^0=1$. Labels are strictly increasing for **every** seed. This fixes the leading choices at individual switches while leaving a second way to break ties among entire matchings.

For any nonzero vector $\delta$ of length $N$ with entries in $\{-1,0,1\}$, the integer equality $a\cdot\delta=0$ implies

$$
\sum_{i=0}^{N-1}\delta_i\theta^i=0\pmod\pi.
$$

The right side is a nonzero polynomial equation of degree at most $N-1$. Thus among at most $L$ fixed vectors some single seed avoids all ties. The vectors need not be found. The proof requires them to be fixed independently of the seed.

**Why the hash can be applied after summing the switches.** Use $P$ for the signed sum at the target in shore order. For a switch in the active state, with square rows $u,b$ and columns $v,c$, the determinant on that square is exactly

$$
z(T^{a_u}-T^{a_b})(T^{a_v}-T^{a_c}).
$$

Other forced multipliers have constant term one. An inactive switch has signed constant of magnitude two. In a chain the joining edges force all states to agree. Let $d$ be the minimum total number of active switches in a feasible projection. No power below $z^d$ survives. At $z^d$, every minimum projection contributes a nonzero signed constant times a product of the displayed pairs of differences, with the $z$ removed. Indeed every active square must supply its first degree, and the rest of that configuration supplies the constant term. For the serial variant, [the same degree calculation](blind.md#3-how-a-private-edge-survives-cancellation) leaves only A with its fully real solution, the anchor, the entirely dummy B state and the corresponding selector. Use the unscaled square identity above.

The largest $T$-power in each product takes the larger vertex of each of its pairs. Its coefficient is nonzero. Write $b(M)$ for the zero-one vector of those vertices. There are no repeats because active squares within a matching are disjoint. This vector is a fixed linear image of the old incidence vector, plus a fixed shift if there is an anchor. It is **injective** on old solutions. In every chain a chosen vertex from the private column pair occurs exactly when that old edge is present. The construction of the vector only uses the relative order of the vertex names, which does not change with the seed.

It follows that the images of the individual exchange directions are nonzero signed vectors with entries in $\{-1,0,1\}$. Take the seed avoiding all those ties. If two different minimum projections maximized $a\cdot b(M)$, each piece in a decomposition between them would have to preserve that maximum, a contradiction. Thus one product has a unique largest exponent among all products. Its coefficient survives and $P(W)$ is not the zero polynomial in $z,T$. This argument works even if lower powers within different products coincide.

**A graph-independent version.** For a general ordered simple graph consider any nonzero coefficient of $z^j$ in the [vertex polynomial](partitions.md#2-why-rank-two-sees-these-sets)

$$
P((1+zx_u x_v)_{uv})=\sum_S C(S) z^{|S|/2} x_S .
$$

It suffices that the convex hull of the indicator vectors of sets with $|S|=2j$ and $C(S)\ne0$ have at most $L$ edge directions joining **opposite coefficient signs**. No graph decomposition is then needed in the proof. Avoid ties in those directions as above. All the vertices on the maximizing face have the same sign, since the edge graph of a face is connected. Every zero-one support point is a vertex, so the highest coefficient cannot vanish. One can apply this criterion only after proving that a nonzero layer exists under the promise. A feasible graph can have the zero vertex polynomial.

## 4. From formal weights to one numerical table

We work with simple physical inputs. Put $B=2h(N+1)\pi$. Then $P(W)$ has degrees at most $h,B$ in $z,T$ and coefficient norm (sum of absolute values) at most $(2N^2)^h$. The field grid in [hidden.py](hidden.py) uses the [two ordinary root bounds](rank-table.md#2-a-construction-with-no-layout-information). Use $1+h\cdot\mathrm{bitlength}(2N^2)$ primes above $\max(B,h)+2$. Try $T=2,\ldots,B+2$ and $z=0,\ldots,h$ at each prime and seed. At least one prime preserves a nonzero coefficient. Each numerical test can be evaluated by interpolating only the red variable.

**Combining the seeds.** This version trades entry size for just one assignment over the integers. Use a power of two $T_0>(2N^2)^h$. Put $v_i(\theta)=T_0^{a_i(\theta)}$. For the successful seed at least one coefficient $G_j(v(\theta))$ of the vertex polynomial in §3 is nonzero, by reducing at the least exponent modulo $T_0$. Here $G_j$ is homogeneous of vertex degree $2j$.

For each seed use a separate prime power $q_\theta>T_0^{B+1}$, with distinct underlying primes. Write $D_\theta$ for the product of all the other powers and take

$$
x_i=\sum_\theta D_\theta v_i(\theta).
$$

Modulo the successful seed's power only its summand remains. The surviving homogeneous coefficient is therefore congruent to $D_\theta^{2j}G_j(v(\theta))$. The multiplier is a unit and the nonzero coefficient has magnitude below $q_\theta$, so $G_j(x)\ne0$. This avoids computing any modular inverses. Finally take an integer $z>(2N^2)^h(\max_i x_i)^N$ and use $1+z x_u x_v$. Reduction at the least nonzero $z$-degree proves the claim. All bit lengths are polynomial, although the constants and degrees make this form impractical at large orders. The rank bound is before applying the graph mask and the red variable.

In contrast, the practical program uses one seed and one field point on the large examples. A nonzero residue is a certificate. A zero residue at a single point is inconclusive.

## 5. A dense set of alternatives with no private solution edge

Use $a\ge4$ diagonal blue two-by-two blocks. In each block designate the first row and column as ports. Add red edges from the port row of each block to the port column of each other block. Give every blue edge a chain of $a$ switches and each red edge just one switch with a red meter. The physical graph has $38a^2-10a$ vertices and $49a^2-13a$ edges.

Every block receiving an external edge must also send one by balance. Target two requires a transposition between two blocks. The other blocks may take either internal permutation. The old target has exactly $\binom a2 2^{a-2}$ solutions and no edge is private to one of them. There are $5a^2-a$ physical switches, each with two choices in either state. Target one is impossible.

For the direction bound, a change between transpositions affects at most four blocks. Fix both transpositions and the at most four local binary choices on the blocks active in just one transposition. This specifies the entire affected change. Every unaffected block can be switched separately. There are at most $a+16\binom a2^2$ types. The theorem applies for every numbering.

## 6. A growing target with both a rank obstruction and many physical trades

Use $a\ge4$, a hub block, $a$ left blocks and $a$ right blocks. Each block is a complete three-by-three board with port row and column zero. Within a left block only position $(2,2)$ is red, counting from zero. All other internal positions are blue. Add blue edges on the ports directed from hub to left, from every left to every right, and from right to hub. Here an arrow means a row in the source and a column in the destination. Each internal edge uses a chain of $a$ switches, with its red bit on the first meter. Each external edge uses one switch. Thus

$$
N=150a^2+60a-12,\qquad |E|=189a^2+90a-9 .
$$

Balance gives at most one incoming and one outgoing port edge per block, with the two numbers equal. Every nonempty directed cycle goes once through the hub. Thus a solution has either no external edges or exactly one triangle visiting a left and a right block. An untouched block chooses a permutation of three, and a visited one chooses a permutation on the two remaining indices. Either way each left block can contribute zero or one red edge. All counts from zero through $a$ are feasible, and no higher count is feasible. We use the middle count $\lfloor a/2\rfloor$ for the following separations.

**Few directions in the smaller graph.** Compare two solutions. Their external choices touch at most five blocks, including at most two left blocks. Group all changes there together. Their net red gain has magnitude at most two. From the other blocks include at most two compensating unit changes of the opposite sign. All remaining changes split into single zero-gain changes and pairs of opposite unit changes. Any subset of these pieces is applicable independently. Each changed block has at most 36 ordered pairs of local choices once the external edges are fixed. A generous bound is

$$
L=(1+a^2)^2 36^5(1+36a)^2 +36(2a+1)+(36a)^2.
$$

The solution minimizing total chain length uses a triangle when $a>1$. Section 3 applies irrespective of the identity of that triangle. The underlying port graph contains a complete bipartite graph with $a$ vertices on each side as a minor, by contracting the replacement paths. Its treewidth is therefore at least $a$.

**Many physical directions.** Leave all port edges unused and fix the red count using the left blocks. Compare two permutations differing on one square in a right block. Within the four changed chains, use the diagonal completion for every inactive switch. In an active switch the first completion differs from the diagonal by the path $u,y_0,x_0,v$ of [the switch notation](serial.md#2-a-switch-with-two-completions-in-either-state). The other completion gives the path $u,y_2,x_2,y_0,x_0,v$. Both contain no further component in the difference. Joining the paths and the changing links makes one alternating cycle and preserves the target. Varying the completions independently on just one chain produces at least $2^a$ distinct primitive physical directions. Switching a path length from three to five changes the sign of this cycle comparison, so at least $2^{a-1}$ reverse sign. This excludes an argument based only on a polynomial bound for the physical primitive trades.

**Large binary sign rank.** Freeze the left permutations at the target, with no external edges used. Let each of the $a+1$ other blocks use all six permutations independently. In each switch choose one fixed inactive completion and one fixed active completion. The physical indicators are affine binary functions of the old edge indicators. The determinant sign differs from the old product of permutation signs only by a fixed sign and factors depending separately on each old edge state. This follows by comparing an active chain with its inactive reference plus a direct edge, or by the local determinant expansion. The [six-permutation argument](trade-barrier.md#5-the-rank-lower-bound) now forces polar rank at least $2(a+1)$ in any binary quadratic giving the sign on the entire target layer. Setting aside $j$ physical edge positions touches at most $j$ of these independent blocks. Freezing the touched blocks leaves the bound $2(a+1-j)$ when $j\le a+1$. This statement concerns the number of positions set aside, not the number selected from a larger set. A rank-two numerical multiplier table in §3 is a different object and only has to retain a nonzero sum.

At the middle count every old position occurs in some solution and is avoidable in another. For internal positions choose the no-triangle case, specify the local permutation and adjust the other left blocks. For a port edge choose a triangle containing it. Varying other blocks also rules out a private old edge. Both states of every physical chain therefore occur. The union of the two inactive and two active completions covers the switch edges. All links occur in the inactive state.

## 7. A failure for consecutive endpoint sums

Use the [eight-cycle example](rank-table.md#4-a-ten-vertex-failure-of-endpoint-sums) without the extra edge. Its row labels are $(9,6,5,8)$ and its column labels are $(1,2,4,3)$. Replace every edge by a single blue switch. For each distinct old endpoint sum assign an index $j$ from zero in increasing order. For an edge with endpoints $u,v$ assign the three new rows $u+10(1+3j+i)$ and columns $v+10(1+3j+i)$ for $i=0,1,2$. Complete the unused labels between 1 and 130 by consecutive pairs of the unused list, each joined by one forced edge.

The labels are distinct, since within a sum class the endpoint pairs are disjoint. In any two switches with the same old endpoint sum each corresponding physical edge has the same endpoint sum. Under every assignment of the form $f(i+j)$, the active and inactive amplitudes depend only on the old sum. Each of the two opposite-sign old permutations uses exactly one edge from each sum class. The other edge in that class is inactive. The two products are identical, including when some local amplitudes vanish. Thus the entire assignment family fails. The hashed labels break this particular equality.

## 8. Internal checks

Use CPython 3.13.17 with assertions enabled. The [full record](hidden-checks.json) gives every argument and output. Numerical checks used seed $\theta=7$, $T=2$, $z=1$, and determinant prime 1,000,003. The hashing primes were $2^{61}-1$ in §5 and §7 and $2^{127}-1$ in §6, checked by the Lucas–Lehmer test. They exceed the bounds needed on these finite sizes. The asymptotic construction takes primes depending on the size.

~~~sh
python3 -B test_hidden.py field
python3 -B test_hidden.py sums
python3 -B test_hidden.py crt 4
python3 -B test_hidden.py crt 8
python3 -B test_hidden.py block 64 926674 2
python3 -B test_hidden.py block 32 926642 1
python3 -B test_triangles.py 32 65094 16
~~~

The main path receives a shuffled physical edge list, including independently reversed endpoint orders. It reconstructs the shores, evaluates sparse determinants and interpolates at the target. For comparison the second path **knows** the layout. It computes the two signed amplitudes of each chain, then sums over all allowed port choices and multiplies the small local red polynomials. It uses no division by a zero inactive amplitude. The comparison includes the row and column permutation signs. In the generator a joining column precedes three private columns while the corresponding joining row follows the three private rows. This adds a minus sign per join, corrected after the first small even-length check. The two paths share the assignment generator.

| Family | Parameter | Vertices | Edges | Target | Determinants | Residue |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Transpositions | 32 | 38,592 | 49,760 | 1 | 33 | 0 |
| Transpositions | 32 | 38,592 | 49,760 | 2 | 33 | 285,189 |
| Transpositions | 64 | 155,008 | 199,872 | 2 | 65 | 966,708 |
| Triangles | 24 | 87,828 | 111,015 | 12 | 25 | 208,288 |
| Triangles | 32 | 155,508 | 196,407 | 16 | 33 | 819,729 |

The two computations agreed for six transposition sizes at target two, three at target one, seven triangle sizes at the middle count and all eight counts of the same shuffled triangle graph at $a=7$. Every feasible trial gave a modular nonzero. The zeros at one in §5 are explained by the separate balance argument. The adversarial example of §7 gave zero on 36 sampled endpoint-sum tables and residue 571,309 with the new labels.

An initial integer implementation combined full evaluations and exceeded a size cap at order eight. Combining just the homogeneous coefficient as in §4 passed the cap. On four and eight vertices the largest coordinates used 6,799 and 749,538 bits. The implementation checked separation of all choices of two rows and two other columns, and the signed form $x_0x_3-x_1x_2$. This is a warning about the gap between a polynomial bound and a practical test.

These examples measure cancellation and the information used to prevent it. Their spectra have direct combinatorial descriptions. The result still needs a polynomial exchange bound in a hidden representation or another sufficient condition such as the sign criterion in §3. [Subdivision](rank-table.md#5-how-the-full-problem-returns-at-rank-two) explains why the existence of a successful table alone is insufficient.
