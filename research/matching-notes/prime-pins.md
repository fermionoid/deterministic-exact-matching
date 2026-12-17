# Bounded pins for a missing residue of prime order in general graphs

> **Proposal for review.** Target [EM-17](../../tasks/EM-17.md) at [c7d1e2e](https://github.com/fermionoid/deterministic-exact-matching/tree/c7d1e2e7f23a1e1a047b08f6b3491aee748b83ce). This note proves a conditional implication. The inputs are stated explicitly below. The [proof guide](prime-guide.md) traces their proposed proofs through the source manuscripts and internal corrections. See the [algebra review](algebra-review.md) and the [algorithmic consequence](prime-algorithm.md).

## 1. Proposed statement and scope

Let $G$ be a finite loopless undirected multigraph with separately indexed edges, $w:E\to\mathbb Z$, and $q$ a prime. Write $A_q(G)$ for the set of perfect matching weights modulo $q$. Suppose $M$ is **any supplied perfect matching** and $A_q(G)\ne\mathbb F_q$.

**Proposed prime pin theorem.** There is a computable function $f$ of the prime alone and a set $T\subseteq M$ with $|T|\le f(q)$ such that every perfect matching containing $T$ has weight $w(M)$ modulo $q$.

At $q=3$ the conjecture in [two-pins, §1](../two-pins.md) allows choosing the matching and asks for **two** pins. Our quantifier on the matching is stronger, and our proposed bound is much weaker. This leaves the two-pin question open. The case of one attainable residue takes zero pins, in particular $f(2)=0$. For odd $q$, disjoint copies of $q-2$ four-cycles, each with its two matching weights equal to 0 and 1, show that even a freely chosen certificate can require $q-2$ pins. Their sums are $0,\ldots,q-2$, and any untouched cycle can change the sum.

The intended application is polynomial time for each **fixed** prime. The dependence on $q$ leaves exact integer counts open.

## 2. Packing, transversals and the induction

Subtract endpoint potentials from the weights so each edge of $M$ has weight zero. This subtracts the same total from every perfect matching. Call an edge of $M$ together with its endpoints a *position*. Fixing a position requires that edge and deletes its endpoints for subsequent work. On any induced subgraph of whole positions the missing residue is still missing, since one can restore the other edges of $M$.

An $M$-alternating simple cycle is *nonzero* if flipping it changes the weight modulo $q$. A parallel replacement gives a cycle of length two. Write $\nu$ for the maximum number of vertex-disjoint nonzero cycles and $\tau$ for the minimum number of positions meeting all of them. By the symmetric difference decomposition, $\tau$ is exactly the least number of pins from $M$ forcing its weight. Indeed a surviving nonzero cycle can be flipped by itself, and a change in total weight requires at least one such cycle.

For a nonempty proper set $A\subset\mathbb F_q$ and $a\ne0$, the union $A\cup(A+a)$ strictly enlarges $A$ because $a$ generates the group. All subsets of a disjoint family can be flipped. Starting at $\{0\}$ gives $\nu<q-1$.

For $1\le k\le q-1$ let $t_k$ be a proposed bound on $\tau$ under the missing-residue hypothesis and $\nu<k$. Take $t_1=0$. For the step $k\ge2$ write $t=t_{k-1}$ and let $T$ be a minimum transversal.

**Concentration after fixing positions.** Call a component of the union of the edges used by perfect matchings an allowed component. If $\tau>p+(k-1)t$, then after fixing any at most $p$ positions there is one allowed component containing all nonzero cycles and at least $|T|-p$ positions of $T$.

To see this, every alternating cycle lies in an allowed component by flipping it. Packings in different components combine. If each component has packing number below $k-1$, at most $k-1$ need a transversal and induction gives total cost at most $p+(k-1)t$. Otherwise one component attains $k-1$ and no other has a nonzero cycle. The fixed positions and the members of $T$ inside that component suffice. Minimality gives the count. This argument allows the fixed positions to lie outside $T$.

## 3. Parameters and inputs to the proof

The following is a conditional bound. Its effectivity requires effective thresholds in the inputs below. Throughout the rest of the note $q$ is odd. Work over $K_0=\overline{\mathbb F_q}(z_e:e\in E)$ with one independent variable per edge, including every edge of $M$. Let $K$ be the skew Tutte matrix with a chosen sign for each edge and let $\mathcal R=-K^{-1}$. Indexing by a position always takes both endpoints, ordered in consecutive pairs.

**Input B (bipartite bound).** Use the statement of §1 on bipartite graphs with bound $B=B(q)$. For existence, [fixed-group, Theorem 2](../fixed-group.md) would suffice. Contract the reference matching, direct each replacement from its left position to its right position, and keep loops from parallel replacements. Disjoint cycle collections encode all matching differences. A proper subgroup of $\mathbb F_q$ is zero, so the deleted vertices in that theorem are pins. We use this draft result as an input. A computable bound is an additional requirement if only existence is supplied. The [adaptive algorithm](prime-algorithm.md) can run without evaluating any bound.

Choose the following parameters in order.

$$
r=64q,\quad c=2^{q+2}(r+1),\quad d=6c+4,\quad
a_0=4c+4,\quad d_0=3c+2.
$$

Take the first $L\ge3$ with $\binom{2L^2+w_0}{w_0}(4/5)^{L^2-2L}<1$, where $w_0=(3d+4)L$. Such an $L$ exists since the logarithm of the binomial is $O_d(L\log L)$. Set

$$
\begin{aligned}
D&=d_0+4La_0,\qquad s=\max\{4L(a_0+1),D+B+2La_0+2\},\\
\ell&=s+L,\qquad h=\ell+8,\qquad d_*=qr+4\ell,\\
d_1&=(1+4h)d_*,\qquad d_2=981d_1,\qquad
b=10^7d_1,\qquad m=2(b+1)^2 .
\end{aligned}
$$

Let $n\ge m$ meet the array threshold in §4 for all missing residues, put $u_0=30n$ and $a=u_0+1$. Let $N$ be a finite Ramsey bound for selecting $2a$ ordered positions from $T$ so that for any separated sets $A<B$ of sizes $i,j\le a$, the rank of $\mathcal R[A,B]$ depends only on $i,j$. Use the vector of ranks over all such splits of each ordered subset, successively for subset sizes $2,\ldots,2a$. All color sets are finite. The proposed recurrence is

$$
t_k=\max\{N,\ u_0+(k-1)t,\ D+B+(k-1)t,\ d_2+(k-1)t\},
\qquad f(q)=t_{q-1}.
$$

Assume $\tau>t_k$. We spell out how the remaining inputs lead to a contradiction.

## 4. Sampling and the truncated Pfaffian identity

**Input S (separation).** For disjoint sets $A,B$ of positions, suppose that after quotienting the row space of $\mathcal R[*,B]$ by an $e$-dimensional subspace the two rows of each position in $A$ span at most one dimension. At most $15e$ positions can then be fixed so that no remaining allowed component meets both sets.

Use the first and last $a$ positions of the Ramsey sample as $A,B$. Greedily take positions of $A$ whose two rows on $B$ increase rank by two. If fewer than $n$ can be taken, quotient by the selected rows. Input S separates the sets with at most $30n$ pins, contradicting concentration since both sets have size $30n+1$. The same argument applies in reverse.

Write $\rho(i,j)$ for the homogeneous ranks. We have $\rho(i,a)=\rho(a,i)=2i$ for $i\le n$. If $\rho(i,i)<2i$, adding one row pair alone and one column pair alone each increase rank by at least one. Otherwise diminishing marginal rank at fixed opposite set and homogeneity would preclude reaching $2i$. Their combined gain is at least two, by restricting the new columns to the old rows. From a full square block the next deficiency is at most two. Thus $\rho(j,j)\ge2j-2$ through $j=n$. Keep $n$ positions.

In $K_0[\epsilon]/(\epsilon^q)$ replace $z_e$ by $(1+\epsilon)^{w_e}z_e$ in $K$, writing $K(\epsilon)$ for the result, $P(\epsilon)=\operatorname{Pf}K(\epsilon)$ and $\mathcal R(\epsilon)=-K(\epsilon)^{-1}$. Negative weights are legitimate since $(1+\epsilon)^q=1$. Let $\Lambda$ extract the coefficient of the missing residue $r_0$ in the triangular basis $(1+\epsilon)^j$, $0\le j<q$. For every set $I$ of sampled positions, including the empty set,

$$
P(\epsilon)\operatorname{Pf}\mathcal R(\epsilon)[I]
 =\operatorname{Pf}K(\epsilon)[\overline I],
\qquad
\Lambda\big(P(\epsilon)\operatorname{Pf}\mathcal R(\epsilon)[I]\big)=0 .
$$

The first equality follows by eliminating the complement, which has invertible constant term because it contains a reference matching. Permuting whole pairs gives positive sign. Every term on the right extends by reference edges and therefore avoids $r_0$. The nonzero polynomial $P(0)$ has distinct physical-edge monomials. The identity $1/P(\epsilon)=P(\epsilon)^{q-1}/P(0)^q$ and the two-vertex complementary Pfaffians bound numerator and denominator degrees of every coefficient by $q$ in each variable separately. At order zero there is a common multiaffine denominator with multiaffine numerators. Changing one edge variable changes the inverse by rank at most two. The polynomial relation spaces of all coefficients through total degree $n$ are defined over $\mathbb F_q$ by clearing denominators and comparing monomials.

**Input A (truncated array).** For arrays with these bounds, the preceding $\Lambda$ identities and separated cross ranks at least $2j-2$, an effective threshold $n$ yields $m$ positions $F$ with the following properties. Write $R=\mathcal R[F,F]$.

1. $R[I,F\setminus I]$ has full row rank for $|I|\le b$. Cross ranks between disjoint equal sets of $j$ positions are at least $2j-2$ even when interleaved.
2. For disjoint $A,B'$ of size $L$, arbitrary nonzero two-columns $l_i$ and scalars with $\alpha_i\ne\beta_j$ for every cross pair, the block matrix $[(\alpha_i-\beta_j)l_i^\top R[i,j]]_{i\in A,j\in B'}$ has rank greater than $d$. This exclusion is over the algebraic closure.
3. Either there are nonzero columns $h_i$ over a common extension of $K_0$ of degree at most two with $\operatorname{rank}[h_i^\top R[i,j]h_j]\le3r$, or some block diagonal $H=\operatorname{diag}(H_i)$ over $K_0$ with traceless two-by-two blocks satisfies

$$
\operatorname{rank}(\delta R+HR+RH^\top)\le r,
\qquad \delta=\sum_e w_e z_e\partial_{z_e}.
$$

Here the first-order coefficient is exactly $\delta R$. The finite threshold and dichotomy are substantive assumptions. The displayed Pfaffian identities alone do not establish them.

## 5. Excluding compression by one column per position

**Input O (odd sets).** Under the first two conclusions of A, suppose that on $s$ positions a choice of nonzero two-columns over a finite separable extension gives compression rank at most $c$. Then at least $s-2La_0$ of those positions can be marked, and there are $a'$ pairwise disjoint odd vertex sets with no edges between them, with common exterior neighborhood union $Z$ of size at most $a'+D$. Every marked position touches one of these sets and each set touches at most one marked position.

Here is the reduction from this input. Choose one exiting edge of $M$ per odd set. These use $a'$ different vertices of $Z$. Pin the edges of $M$ incident to the other vertices of $Z$, at cost at most $D$. Each set loses an even number of vertices since it originally had an odd number of exiting matching edges. Each remaining odd set must use exactly one exit in every completion, exhausting the remaining $Z$. The outside remainder $U$ must match internally.

Form a bipartite multigraph between the odd sets and remaining $Z$. One option is a physical exit together with an internal completion of its odd set after deleting the exit endpoint, weighted by their total. For the chosen reference exit retain just the reference internal completion. These reference options form a perfect matching. Any option matching expands using the reference matching on $U$ and the pinned edges, so a residue is missing. This graph is used only for existence. By B pin at most $B$ reference options and impose their **physical exits** in the original graph.

In a surviving matching, temporarily replace internal completions at all unchanged reference exits by the reference completions. The resulting option matching has constant weight. For changed exits the actual internal completions are already included in their options. The only remaining variations are on $U$ and the internal graphs obtained by removing the reference exit endpoint from each odd set. These are disjoint unions of whole reference positions, each containing at most one marked position. In imposing internal pins one may further restrict the changed-exit cases, which is harmless.

If every internal graph has packing number below $k-1$, induction costs at most $(k-1)t$ more pins, contradicting $\tau>t_k$. Otherwise a single internal graph attains $k-1$ and the others have no nonzero cycle. The members of $T$ wholly inside that graph then suffice for the internal work. Minimality implies at most $D+B$ members of $T$ lie outside it or cross its boundary. Yet at least $s-2La_0-1>D+B$ marked positions do so, including any removed earlier. This contradiction excludes compression on any $s$ or more positions over a finite separable extension.

In particular $3r\le c$ and an extension of degree at most two in odd characteristic is separable. We obtain the traceless alternative of A. No descent of arbitrary inseparable solutions is being assumed.

## 6. Required lifting statement and the surviving cycle

**Input L (local equations and lifting).** Under the rank exclusions and traceless alternative just obtained, the following simultaneous conclusions are required. The [algebra review](algebra-review.md) discusses the intermediate steps and the single-observation obstruction.

* Retire at most $\ell+h d_*$ positions of $F$. A first deletion costs at most $d_1$ additional positions, counting also any observation whose auxiliary terminal is lost. Write $G^\circ$ for the graph after **only the physical part of the first deletion**. Every surviving nonretired observation is eligible as a source.
* There is a common collection of exceptional edges. A further set of at most $913d_2$ pins contains a distinguished second physical deletion of size at most $d_2$. If a surviving alternating cycle through a surviving observation uses an exceptional edge, its allowed component after **only the second physical deletion** contains at most $d_2+1$ positions of $F$.
* For an eligible source $o$ on an exceptional-edge-free cycle let $K^\circ$ be the Tutte matrix of $G^\circ$, $R^\circ=-(K^\circ)^{-1}$ and $Z=R^\circ[*,o]$, with rows $z_v^\circ$. There are two-component rows $y_v$ such that $y[o]=-H_oZ[o]$ and, on every nonexceptional edge $e=uv$ of $G^\circ$,

$$
D_e=w_e\det(z_u^\circ,z_v^\circ)
       +\det(y_u,z_v^\circ)+\det(z_u^\circ,y_v)=0.
$$

At each endpoint of an exceptional edge, $y_v$ is zero or $a_v z_v^\circ$, where $a_v$ has no pole at $\eta=0$ when an arbitrary subset of original variables is multiplied by $\eta$.

The revised estimate for the further pins is $d_2+15(57d_2)=856d_2$. We kept the looser bound in the recurrence argument. The correction requires independence of the two endpoint rows on a surviving cycle even when it meets **one** observation. It can be seen by restricting to that observation's two inverse columns. The determinant for edge $e$ is, up to sign, the derivative of the source inverse entry with respect to its variable. Keeping just the cycle and reference edges, the entry becomes $\pm U/(z_{M_o}(U+V))$ for the two signed matching monomials $U,V$ on the cycle. Its derivative is nonzero for every cycle variable, including $z_{M_o}$. This check explains why a second observation on the cycle is unnecessary. It alone does not prove the simultaneous deletion bounds.

Now pin the three batches in L and also $T\setminus F$. Their combined cost is at most

$$
\tau-m+\ell+h d_*+d_1+913d_2<\tau .
$$

A nonzero cycle $C$ survives, necessarily meeting $F$ because $T$ hits all such cycles. After just the second physical deletion, concentration places $C$ in a component containing at least $m-d_2>d_2+1$ observations. Therefore $C$ uses no exceptional edge. Pick any observation $o$ on it. The rest of the proof uses the inverse on $G^\circ$ alone. It never transports a row relation to the union of the deletions.

## 7. Summing the edge equations

Orient each physical edge $e=uv$ and let $x_{uv}=\pm z_e$ be its own contribution to $K^\circ[u,v]$. Reversing orientation negates both factors in $x_{uv}D_e$. Summing over physical edges gives

$$
\begin{aligned}
\sum_e x_{uv}D_e
 &= (Z^\top(\delta K^\circ)Z)_{12}
       +\sum_u\det(y_u,(K^\circ Z)_u)\\
 &=-\big(\delta R^\circ[o,o]\big)_{12}.
\end{aligned}
$$

The first term collects the weight contributions once per edge. Collecting the other two determinants at each endpoint gives the second term. Since $K^\circ Z$ is minus the embedding of the source coordinates, that term is $y[o]_{12}-y[o]_{21}=0$. Indeed $Z[o]$ is skew and $H_o$ is traceless, so $-H_oZ[o]$ is symmetric. The sign on the right follows from $\delta R^\circ=R^\circ(\delta K^\circ)R^\circ$ and skew symmetry.

First cancel all nonexceptional terms identically. Scale every variable outside $C\cup M$ by $\eta$, keeping the original variables independent and setting $\delta\eta=0$. At zero the Pfaffian is nonzero because the two signed cycle monomials are distinct. The rows of $Z$ are regular and vanish off the cycle there. By L this regularity suffices at both endpoints of every remaining term. Every exceptional edge is either scaled or a reference edge off the cycle. Hence the whole left side vanishes at zero. No regularity assumption on $y_v$ at the other vertices is needed.

The substitution and evaluation commute with $\delta$ on the regular expressions on the right. Write $U$ for the signed reference monomial on $C$ and $V$ for the flipped one. Complementary Pfaffians cancel the factors outside $C$. Up to sign the source entry and its derivative at zero are

$$
\frac{U}{z_{M_o}(U+V)},\qquad
-\frac{U\,w(C)V}{z_{M_o}(U+V)^2}.
$$

Here $w(C)$ is the flip gain and $\delta U=0$. The derivative is nonzero, including for parallel edges forming a two-cycle. This contradicts the sum identity.

Thus **given B, S, A, O and L**, the recurrence bounds $\tau$ through $k=q-1$. The main review task is to establish those inputs at the stated strength, in particular A in characteristic $q$ and L with one common exceptional set. This note does not claim an unconditional proof of those inputs.
