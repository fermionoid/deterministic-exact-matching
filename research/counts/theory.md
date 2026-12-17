# A parameter from the balance equations of Exact Matching

[Overview and executable](README.md) · [Deficiency identity](deficiency.md) · [Stress families](stress.md)

> Proposed proof for review. The algorithm in the last section uses fixed-dimensional integer programming. The Python implementation uses a simpler search and has a different running time.

## Count red blocks, then match

Fix a loopless undirected graph on $n$ vertices with red and blue edges and target $k$. Trivially reject odd order or a target outside $[0,n/2]$. Identical parallel edges of the same color may be coalesced. Opposite-colored choices on the same pair remain distinct.

Supply a list of $t$ complete red bipartite blocks $(L_i,R_i)$ with disjoint, nonempty shores **within** each block, whose union is exactly the set of red pairs. Different blocks can overlap arbitrarily. Single edges always suffice as a cover. Verifying a cover takes polynomial time in its explicit encoding. No minimum-cover algorithm is assumed.

Build an auxiliary graph $H$ from the blue edges and all original vertices. For each block add two new vertices called ports, each adjacent to the vertices of one shore. Give originals degree demand one and **both** ports of block $i$ demand $x_i$. Require

$$
\sum_i x_i=k,\qquad 0\le x_i\le u_i=\min(k,|L_i|,|R_i|),\qquad x_i\in\mathbb Z.
$$

**Equivalence.** A PM of count $k$ assigns each selected red edge to one covering block. Redirect each endpoint to the corresponding port and retain the blue edges. Conversely, a subgraph meeting these demands selects $x_i$ vertices on each shore, which can be paired arbitrarily within block $i$. Demand one prevents reuse across all blocks and blue edges. For fixed $x$, replace each port by $x_i$ independent copies having that port's neighborhood. A PM in this expanded graph realizes exactly those demands. It has $n+2k\le2n$ vertices. Zero demand removes the port.

## The parameter

For each bipartite connected component $C$ of $H$, choose signs $\sigma_v$ equal to $+1$ and $-1$ on its two sides. Every edge has opposite signs at its ends, hence

$$
\sum_{p\ {\rm port\ in}\ C}\sigma_p x_{i(p)}
=-\sum_{v\ {\rm original\ in}\ C}\sigma_v .
$$

Here $i(p)$ denotes the block of port $p$. Even an isolated original contributes a row, which rejects the instance. Let $Ax=b$ consist of these rows and the target equation. Reject an inconsistent system. Write

$$
d=\dim_{\mathbb Q}\ker A.
$$

Compute this **before** box constraints and integrality. It depends on the cover. Nonbipartite components still need to be matched. They just contribute no signed balance. A balanced vector need not be realizable.

## A second formulation by counting endpoints

Each distinct shore is a vertex of a graph $J$. Each block is an edge of $J$, retaining multiplicities. Suppose a new variable $y_S$ counts all red endpoints assigned to shore $S$. With $Q$ the unsigned incidence matrix of $J$, these are $y=Qx$. The target becomes $\sum_S y_S=2k$.

[The second solver](endpoints.py) implements this change by constructing another instance. Keep the original vertices and blue edges. For every shore $S$, add $|S|$ private pairs $(p_{S,j},q_{S,j})$ joined by blue edges. Add a complete red block between $S$ and its set of $p$ vertices. Whenever $ST$ is an edge of $J$, join all $q$ vertices of $S$ to all $q$ vertices of $T$ by blue edges. There are no other edges. Use the displayed red blocks, even if other covers also exist.

A private pair is matched internally, or its $p$ selects an original in $S$ while its $q$ is paired across an edge of $J$. Thus every original red edge in an assigned block lifts to the path $u,p,q,q',p',v$ with first, middle and last edges selected. Conversely these selected paths give original red edges. A shore never needs more slots than its size, even with overlaps. Witnesses project back to the original edge indices.

**Dimension change for the same cover.** For consistent balances the new rational nullity is

$$
d_{\rm end}=d-\dim\ker Q
=d-\bigl(|E(J)|-|V(J)|+b(J)\bigr),
$$

where $b(J)$ counts bipartite components. To see this, in $H$ all ports for the same shore have a common neighbor and are on the same side whenever the component is bipartite. Identifying these ports preserves components and bipartiteness. The original-side balances now use $y$, and substituting $Qx$ restores the old equations including twice the target. The other side of the lift has one component per component of $J$. Its $q$ groups inherit the bipartiteness of $J$ (an odd cycle lifts, and a bipartition extends). For each $S$, the $p$ vertices cancel the $q$ vertices in its balance, leaving the port on the $q$ side. Thus these extra rows require exactly the signed balances of $J$. They cut out $\operatorname{im}_{\mathbb Q}Q$ since every left-kernel vector must alternate sign on edges, giving one degree of freedom per bipartite component. The map from the old affine solution space onto the new one has kernel $\ker Q$. All statements here concern rational dimension only. The lifted PM test enforces the integer constraints that balances omit.

**Cover choice matters.** The default in [block_counts.py](block_counts.py) groups vertices with identical red neighborhoods, then charges edges to the earlier class, pooling all later neighbors. In [endpoints.py](endpoints.py) every compatible **pair** of such classes first gives an edge of $J$. These are generally different covers, so the formula does not compare their default dimensions. For the second default the shores partition the red endpoints, and the lift has at most $3n$ vertices.

## One free variable

Use rational elimination with free coordinates chosen among the original $x_i$. With $d=0$, test the sole vector if integral and in bounds. With $d=1$, let the free coordinate be $z$. Every $x_i$ is rational affine in $z$. Each box cuts out an interval or is constant. Clearing denominators converts integrality to one linear congruence per coordinate. Combining congruences by gcd and modular inverse yields an empty set or a finite progression in $[0,n]$.

Take **alternate entries** of that progression to form two subsequences. Each step of the original progression adds the same integral vector to $x$ when at least two entries exist. Thus all port counts have fixed parity on each subsequence. Splitting by the parity of $z$ itself would not suffice if the step were even.

Write $D$ for the number of uncovered vertices in a maximum matching of the expanded graph. By the [deficiency identity](deficiency.md), $D$ on either subsequence is the maximum of affine functions of the index, hence discretely convex. The successive differences are nondecreasing. Comparing a midpoint to its successor discards one half while keeping a minimizer. A value zero gives a witness. This takes $O(\log(n+2))$ ordinary matching calls with no enumeration of the affine functions.

[LineSearch.lean](LineSearch.lean) proves the abstract bisection rule, including the early zero exit and the tie case. Its hypothesis `Supported` is exactly the existence of an integral affine lower bound attaining the value at each index. One maximizing sign vector in the identity supplies that bound, since each degree is integral affine in the subsequence index. `CountLine.split_zero_iff` joins the two searches and handles an empty odd subsequence. The matching identity and translation from the Python implementation are not formalized.

A concrete check in [test_block_counts.py](test_block_counts.py) uses disjoint red $K_{6,6}$ and $K_{5,5}$, with respectively one and two disjoint blue pairs inside **each** shore. At $k=5$ the deficits for counts $(i,5-i)$, $0\le i\le5$, are

| $i$ | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- |
| $D$ | 8 | 8 | 4 | 4 | **0** | 4 |

The tie at 2 and 3 can cause unsplit bisection to discard 4. The even subsequence $8,4,0$ retains it.

The general executable enumerates all but the last free coordinate, then uses this method. There are at most $(n+1)^{\max(0,d-1)}$ choices. In particular, if every free capacity is at most $B$, the factor becomes $(B+1)^{\max(0,d-1)}$. The full algorithm below avoids an input-dependent exponent.

## A fixed-parameter algorithm in the balance nullity

**Claim.** For a given cover, Exact Matching and witness recovery take deterministic time $f(d)\operatorname{poly}(L)$, where $L$ is the input length including the cover and the vertices. This does not bound $d$ on arbitrary graphs.

**Local bound.** Call a coordinate varying if some rational kernel vector is nonzero there. Let $m$ count varying coordinates. For each component $C$ of $H$ let $q_C$ count varying port occurrences, including both ends if applicable. Let $c$ count bipartite components with $q_C>0$. Each such component has $q_C\ge2$, since a lone varying occurrence has coefficient $+1$ or $-1$ in that balance and would be constant.

Restricting $A$ to the $m$ varying columns preserves kernel dimension, because all omitted entries vanish in every kernel vector. Only those $c$ rows and the target can contribute rank. Thus $m-d\le c+1$, and

$$
\sum_{\substack{C\ \mathrm{bipartite}\\q_C>0}}(q_C-2)
+\sum_{C\ \mathrm{nonbipartite}}q_C
=2m-2c\le2d+2.
$$

All summands are nonnegative. In particular $q_C\le2d+4$ even with arbitrarily many blocks. Count components before replacing ports of fixed degree zero.

**The integer programs.** Use [integer normal forms with transformation matrices](https://doi.org/10.1137/0208040) to reject if $Ax=b$ has no integer solution, or parameterize every solution as $x=x_0+Nz$ with $z\in\mathbb Z^d$ and a basis $N$ of the integer kernel. Check constant coordinates against their bounds. Replace fixed ports by their independent copies in the base graph of each original component. Split into $2^d$ cases $z=2w+\tau$, $\tau\in\{0,1\}^d$. This fixes all port parities.

In each component let $y$ be the list of its $q_C$ varying port degrees, repeating an $x_i$ if necessary. For each $a\in\{-1,0,1\}^{q_C}$ impose

$$
a\cdot y-|X_a|+D(G_a)\le0 .
$$

The neighborhood union $X_a$ and graph $G_a$ are exactly as in the [identity](deficiency.md). Each constant is computed by ordinary maximum matching on a polynomial-size graph. Include the box constraints. Components with no varying port are just checked once. The identity and nonnegativity of deficiency prove both directions, since a PM must cover each component separately.

After substitution these are explicit integer linear inequalities in $d$ variables, at most $3^{2d+4}$ per component plus the boxes per parity case. All coefficients have polynomial bit length. Use [fixed-dimensional integer programming, Gavenčiak, Knop and Koutecký, Theorem 19](https://arxiv.org/pdf/1711.02032#page=22) for feasibility. The fixed-dimensional bound applies to the explicitly constructed list. One can recover counts by fixing each bounded $x_i$ in turn with additional feasibility calls and then run the fixed-count PM test. This completes the proof. The exponential dependence on $d$ remains.
