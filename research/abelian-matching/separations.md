# Two separation arguments for small-spectrum pinning

> @syoummer · Codex-assisted research draft for review. These appendices adapt [the two-terminal rank calculation][rank], [the paired separation argument][pairs], [response lifting][response] and [the odd-set argument][odd] from [PR #2](https://github.com/fermionoid/deterministic-exact-matching/pull/2). I also used @fermionoid's reconstruction of [separation][recon-c] and [odd sets][recon-d] at [437bec55](https://github.com/fermionoid/deterministic-exact-matching/tree/437bec55d3589f12e4ea5d81da67498deda4eb65/research/prime-pinning). This is a proof-aware adaptation to the characteristic-zero argument.

The [sampling step in §5.2](small-spectrum.md) uses C.3. The only later lemma needed for C.3 is the response statement in §6.4, proved directly for an internally matched graph with terminals. It does not require the sample or the small-spectrum conclusion. Appendix D assumes the two rank bounds stated in D.1. It does not establish the array extraction that supplies them.

Fix a finite loopless undirected multigraph with perfect matching $M$. A position is a reference edge together with its two endpoints. A pin fixes that edge and removes both endpoints. An allowed component is a connected component of the union of the edges appearing in perfect matchings of the current graph. Further pins cannot join previously separated allowed components, since one can restore the additional reference edges to any completion.

Give every physical edge its own independent variable $x_e$, including parallel copies. In an ordering of the vertices, let $K$ be the alternating Tutte matrix with upper entries equal to the sums of the corresponding variables. Write $\mathcal R=-K^{-1}$. A position index in a matrix includes both vertices. A vertex index includes only that vertex. All ranks are symbolic.

## Appendix C. Cross ranks and allowed components

### C.1. A rectangular rank bound

Take disjoint sets of positions $A,B$. Let $L=V(A)$, $R=V(B)$ and $U=V(G)\setminus(L\cup R)$. Work over a rational function field over any field. The restriction $M_U$ of $M$ matches $U$, so $K[U,U]$ is invertible, as is seen by retaining only the reference variables. Define

$$
r=\operatorname{rank}\left(K[L,R]-K[L,U]K[U,U]^{-1}K[U,R]\right).
$$

Equivalently $D=K[L\cup U,R\cup U]$ has rank $|U|+r$ by elimination. Edges within $L$ or within $R$ are absent from this matrix.

**Claim.** At most $r$ pins suffice to partition the surviving vertices into three sets $H_L,H_R,H_0$ each matched internally by every remaining perfect matching. All surviving vertices of $L$ are in $H_L$ and all surviving vertices of $R$ in $H_R$. If $G[U]$ has the unique perfect matching $M_U$, the part $H_0$ has only its reference completion. The parts may be empty. Physical edges may cross the partition.

Let $P$ be the union of the supports of all left null vectors of $D$. Restricting to rows $P$ preserves precisely this left nullspace under zero extension, so

$$
\operatorname{rank}D[P,*]=|P|-|L|+r .
$$

Let $Z\subseteq R\cup(U\setminus P)$ be the column vertices outside $P$ adjacent to it. Set $C=D[P,P\cap U]$. Each column in $Z$ is independent of all the other columns of $D[P,*]$. Indeed for left and right null vectors $u,v$ differentiate $u^\top D[P,*]v=0$ in a variable of an edge $iz$ with $i\in P,z\in Z$. The terms differentiating the null vectors vanish. Row $z$ is absent, so $u_i v_z=0$. Some $u$ has $u_i\ne0$, hence every $v$ has $v_z=0$. All remaining columns outside $C$ and $Z$ vanish. Thus

$$
\operatorname{rank}D[P,*]=|Z|+\operatorname{rank} C .
$$

Choose a left null vector $u$ nonzero throughout $P$ by avoiding finitely many proper subspaces, adjoining an indeterminate if necessary. This vector also annihilates $C$. Extend any right null vector $v$ of $C$ by zero on $P\cap L$. The same differentiation on an edge $ij$ inside $P$ gives $u_i v_j=u_j v_i$. For an edge inside $L$ both sides are already zero. Thus $v_i/u_i$ is constant on each component of $G[P]$ and zero on any component meeting $L$. On each other component the block is square and alternating, and the restriction of $u$ itself gives a nonzero right null vector. Its nullity is exactly one, so its order is odd by evenness of alternating rank.

Writing $h$ for the number of components avoiding $L$ gives $\operatorname{rank}C=|P\cap U|-h$, whence

$$
r=|L\setminus P|+|Z|-h . \tag{C.1}
$$

Each of these $h$ odd components $J$ has an $M_U$ edge to $Z\cap U$. Keep one such edge per component, calling its outside endpoint $z_J$. The endpoints are distinct. Pin all reference edges incident to

$$
(L\setminus P)\ \cup\ (Z\setminus\{z_J:J\text{ as above}\}).
$$

Equation (C.1) bounds the number of pins by $r$. The reserved edges survive. Each $J$ originally had an odd number of reference exits and loses the internal endpoints of all but one of them. Its remainder therefore has odd size. The remainders have no edges to one another and can exit only to the $h$ reserved vertices. Every perfect matching must use one exit per remainder, exhausting the reserved vertices, possibly with a different assignment.

Take all these remainders and reserved vertices together as $H_0$. Put the other remaining vertices of $P$ in $H_L$ and the rest in $H_R$. Every neighbor of $P$ outside $P$ was in $L\setminus P$ or $Z$, hence removed or already occupied. This proves the partition property. Since $H_0\subseteq U$ is a union of reference pairs, an alternative matching there would extend by $M_U$ elsewhere, proving the uniqueness clause.

### C.2. Whole positions and a single pair

If $\operatorname{rank}\mathcal R[A,B]\le r$, at most $r$ pins separate surviving positions of $A$ and $B$ into disjoint sets of allowed components. Indeed eliminate $U$ first. The cross block of the resulting Schur complement has the rank in C.1. Its inverse cross block has the same rank by block inversion, since the diagonal block used for the second elimination and its Schur complement are invertible. These invertibilities follow by retaining whole reference pairs. The partition in C.1 gives the result.

There is a sharper test for a single position $i\notin B$. If $\operatorname{rank}\mathcal R[i,B]\le1$, then $i$ is already in a different allowed component from every position in $B$.

For $b=uv\in B$, differentiating $\mathcal R_{uv}$ in the variable of $i$ gives, up to sign, the determinant of the two-by-two cross block, by $\partial_i\mathcal R=\mathcal R(\partial_i K)\mathcal R$. This vanishes by the rank bound. To see why it cannot vanish inside one allowed component, factor the Pfaffian over allowed components, up to a global sign. Each component Pfaffian $P$ is irreducible. In the grading by variables incident with one vertex it is homogeneous of degree one. Comparing lowest and highest degrees shows that each factor is homogeneous in that grading. Thus each vertex belongs to exactly one nonconstant factor, and each allowed edge, occurring in a matching monomial, puts its two ends in the same factor. Connectivity finishes the argument. Unused edges do not enter the polynomial.

Within the component of $b$ the complementary Pfaffian identity gives $\mathcal R_{uv}=\pm(\partial_b P)/P$. If $i$ is also there, a vanishing derivative forces $P$ to divide $(\partial_bP)(\partial_iP)$. Both derivatives are nonzero of smaller degree, since each edge occurs and has individual degree one. This is impossible.

### C.3. Separation after a quotient

Suppose that after quotienting the row space of $\mathcal R[*,B]$ by a subspace of dimension $d$, the two rows at each position of $A$ span at most one dimension. Then **at most $15d$ pins suffice** to separate $A$ from $B$ in the allowed-component sense.

Set $X=V(B)$ and now let $U$ be its complement. Define the terminal response

$$
N_X=I_X,\qquad N_U=-K[U,U]^{-1}K[U,X].
$$

Then $\mathcal R[*,B]=N\mathcal R[B,B]$ with invertible right factor, so transport the quotient to the rows of $N$. Write $n_v$ for the projected rows.

Use the [local response lemma, §6.4](small-spectrum.md) in the following form. A deletion removes either one terminal or a whole internal reference pair. Recompute the response, padding missing rows and columns with zeros. A single batch of at most $d$ deletions gives $N^*$ zero on every row with $n_v=0$. Among relations $\sum_v a_{iv} n_v=0$ with $\sum_v a_{iv} N_v^*\ne0$ whose projected support spans form a direct sum, at most $13d$ can occur. This is the formal edge-derivative argument of the [response proof][recon-c]. For a quotient defined over an extension, we require that the edge derivations extend there, for example for a finite separable extension. Only characteristic zero is needed in the application here.

Call a position in $A$ exceptional if its two rows in $N^*$ are independent. Its two projected rows are then both nonzero on the same line. Their dependence fails in $N^*$. Choose a maximal independent collection of these projected lines. By the response lemma it has size at most $13d$. Together all exceptional positions thus have original row rank at most $13d+d=14d$. Apply C.2 to those positions in the **original graph** to get a second batch of at most $14d$ pins.

Complete the first batch's single terminal deletions to whole positions. This still costs at most $d$ pins and only removes more terminal columns from the response on retained vertices, since the internal equations are unchanged. The surviving nonexceptional pairs still have dependent rows. The invertible right factor in the new graph and the single-pair test in C.2 give separation for them. Take the union of the two batches. Separation persists under further pins, which is all that is needed about the union.

In particular let $I\subseteq A$ be inclusion-maximal with $\mathcal R[I,B]$ of full row rank and set $h=|I|$. Quotient by these $2h$ rows. No other pair can add two dimensions, and the chosen rows vanish. Hence **$30h$ pins suffice**.

## Appendix D. Odd sets from compression in one direction per position

### D.1. Hypotheses and conclusion

Work over the rational function field in all physical edge variables over an algebraically closed field of characteristic zero, allowing a common finite separable extension. The partial derivatives below are with respect to the original variables. They extend by differentiating minimal polynomials at simple roots. Use the **full** negative inverse $\mathcal R$ even when the hypotheses concern only its restriction to a sample. The constants and matrices in this appendix are local.

Take $m$ observed positions $F$. For integers $c>0,L\ge3$ put

$$
d=6c+4,\qquad a_0=4c+4,\qquad d_0=3c+2,\qquad D=d_0+4La_0 .
$$

Assume $m\ge4L(a_0+1)$ and the following properties.

1. For any two disjoint $j$-sets of positions in $F$ the cross block of $\mathcal R$ has rank at least $2j-2$. Interleaving is allowed.
2. For disjoint $L$-sets $A,B\subseteq F$, nonzero two-columns $l_i$ on $A$ and scalars with $s_i\ne t_j$ at every cross pair, the $L$-by-$2L$ matrix of blocks $(s_i-t_j)l_i^\top\mathcal R[i,j]$ has rank strictly greater than $d$. This is the difference-quotient exclusion in [§5.1](small-spectrum.md).
3. There are nonzero two-columns $h_i$ in the common extension, one per observed position. Pad each with zeros outside its own pair and assemble the columns in $H$. Suppose

$$
Y=H^\top\mathcal R H,\qquad \operatorname{rank}Y\le c . \tag{D.1}
$$

**Conclusion.** All but at most $2La_0$ positions of $F$ can be marked active. There exist disjoint nonempty odd vertex sets $J$, with no edges between different sets, such that every active position meets some $J$ and each $J$ meets at most one active position. For $a$ such sets, the union $Z$ of their outside neighborhoods satisfies

$$
a\le |Z|\le a+D .
$$

There is no requirement that every odd set meet an active position. The conclusion does not specify internal matching completions.

### D.2. One quotient for all edge derivatives

Let $G=\mathcal R H$ in this appendix, so $KG=-H$. Choose $b_i$ with $\det[h_i,b_i]=1$, set $\rho_i=b_i^\top G[i,*]$, and let $Y_i$ denote the $i$th row of $Y$. Then

$$
J_2=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
G[i,*]=(-J_2h_i)\rho_i+(J_2b_i)Y_i .
$$

Write $\epsilon_i$ for the $i$th unit row of length $m$ and $x\wedge y=x^\top y-y^\top x$. For one physical edge derivative write $\dot h_i=\alpha_i h_i+\beta_i b_i$. Since $\dot{\mathcal R}=\mathcal R\dot K\mathcal R$ and $\mathcal R$ is skew-symmetric,

$$
\begin{aligned}
\dot Y&=\operatorname{diag}(\alpha)Y+Y\operatorname{diag}(\alpha)
          +E(\beta)-G^\top\dot K G,\\
E(\beta)&=\sum_i\beta_i\epsilon_i\wedge\rho_i .
\end{aligned}\tag{D.2}
$$

Project both tensor factors modulo the row space of $Y$. A rank factorization of $Y$ has its two factors in the corresponding column and row spaces. After differentiation each term still has one original factor, so $\dot Y$ projects to zero. The two diagonal terms also disappear. Since $\dot K$ has rank two, the projected $E(\beta)$ has rank at most two. Restoring at most $c$ dimensions on each side shows that its original rank is at most $r=2c+2$.

If $\beta$ has at least $L$ zeros and $L$ nonzeros, choose those row and column sets respectively. On this rectangle $E(\beta)_{ij}=-\rho_{ji}\beta_j$, so $[\rho_{ji}]$ has rank at most $r$. Changing column bases of $[h_i^\top\mathcal R[i,j]]$ by $[h_j,b_j]$ gives the two entries $Y_{ij},-\rho_{ji}$ per block. The rank is at most $c+r$, contradicting hypothesis 2 with $s_i=1,t_j=0$. Hence each derivative has support smaller than $L$ or fewer than $L$ zeros.

If a derivative with fewer than $L$ zeros exists, fix its vector $\beta$ once and add the row space of $E(\beta)$ to the quotient kernel. For any derivative vector $\gamma$, write $s_i=\gamma_i/\beta_i$ on the support of $\beta$. There

$$
E(\gamma)_{ij}-s_i E(\beta)_{ij}
=(s_i-s_j)\rho_{ji}\beta_j .
$$

If two disjoint $L$-sets on this support have unequal ratios at every cross pair, the weighted $\rho$ block has rank at most $2r$ by this identity. The weighted $Y$ block has rank at most $2c$ as the difference of two diagonal products. The same column basis change gives total rank at most $2r+2c=d$, again impossible.

The support has at least $3L$ indices. If one value occurs at least $L$ times, fewer than $L$ indices can take other values. Otherwise accumulate whole value classes until reaching at least $L$ indices. This uses fewer than $2L$ indices and leaves at least $L$ with different values, a contradiction. Subtract the common ratio times $\beta$ from $\gamma$. The result has support smaller than $2L$, accounting for the zeros of $\beta$ as well, and the projected equation is unchanged.

Thus in either case a **single** initial quotient costs at most $c+r=d_0$ dimensions. In it every equation (D.2) uses fewer than $2L$ coefficient indices, which may depend on the edge.

### D.3. Removing small dependent families

For $S\subseteq F$ with $j=|S|\le m/2$,

$$
\dim\langle\epsilon_i,\rho_i:i\in S\rangle\ge2j-2-c .
$$

Indeed use any disjoint $j$-set of column positions. Restricting each column pair of the cross block to the direction $h_i$ loses at most $j$ ranks. Changing row bases to $h_i^\top,b_i^\top$ gives rows of $Y$ contributing at most $c$, so the $\rho_i$ have rank at least $j-2-c$ on columns where all the displayed $\epsilon_i$ vanish.

Whenever some nonempty batch of at most $2L$ remaining positions has dependent rows $\epsilon_i,\rho_i$ in the current quotient, remove the batch from consideration and add all its rows to the quotient kernel. There are at most $a_0$ rounds. Otherwise the first $a_0+1$ batches use at most $2L(a_0+1)\le m/2$ positions. Each batch contributes at least one unit of rank deficit in the initial quotient relative to twice the size of their union, by counting rank increments in order. The displayed inequality bounds the total deficit by $2+c+d_0=a_0$.

Let $C$ be the final kernel. Its dimension is at most $d_0+4La_0=D$. Mark the surviving positions active. Write $g_v$ for the image of the row $G_v$, and continue to denote images of the paired rows by $\epsilon_i,\rho_i$. Equation (D.2) at an edge $uv$ gives

$$
\pm g_u\wedge g_v=\sum_{i\text{ active}}\gamma_i\epsilon_i\wedge\rho_i . \tag{D.3}
$$

Fewer than $2L$ coefficients are nonzero. On those indices the paired rows are independent, so the rank on the right is exactly twice the number of nonzero terms. The left side has rank at most two. Consequently either $g_u,g_v$ are dependent or they span a single plane $P_i=\langle\epsilon_i,\rho_i\rangle$. Distinct active planes intersect only at zero.

### D.4. Components with nonzero rows

Take the components $J$ induced by $N=\{v:g_v\ne0\}$. In any component containing an edge with independent endpoints, (D.3) propagates its plane to every vertex. A proportional neighbor stays in the same plane, and an independent neighbor must use a plane sharing a nonzero vector with it. Otherwise all rows in the component lie on one line.

For each active position $i$, its two rows equal $(-J_2h_i)\rho_i$ in the quotient, with at least one nonzero. If both are nonzero the reference edge joins them. Removed positions of $F$ have zero rows. The plane intersections therefore ensure that each $J$ touches at most one active position.

We show that the kernel of $K_J=K[J,J]$ has support union equal to $J$. In the projected equation $KG=-H$ all neighbors outside $J$ have zero projected row.

* If $J$ meets no active position, or just one endpoint of $i$, then $K_Jg[J]=0$. In the latter case the coordinate of $h_i$ at that endpoint vanishes because the opposite row is zero. Every row of $g[J]$ is nonzero, so the coordinate columns witness full support.
* If $J$ contains both endpoints of $i$, write $g[J]=x\rho_i+y\epsilon_i$ with $x[i]=-J_2h_i$ and $y[i]=0$. This also covers the case of a single line. Then $K_J x=0$ and $K_J y=-h_i$, padding the latter right side by zero outside $i$. Differentiate the first equality in the variable of the reference edge $M_i$, whose derivative block in $K_J$ is $\sigma J_2$, $\sigma=\pm1$. We obtain $K_J\dot x=-\sigma h_i$, so $y-\sigma\dot x$ is in the kernel. Wherever $x_v=0$ as a field element, $\dot x_v=0$ and $y_v\ne0$. This supplies every missing coordinate. We have differentiated an equality of scalar columns over the extension field.

Choose a kernel column $x'$ nonzero everywhere and take any other kernel column $y'$. Differentiating $(x')^\top K_Jy'=0$ in each internal edge variable gives $x'_u y'_v=x'_v y'_u$. Connectivity makes the ratio constant. Thus the kernel has dimension one and alternation makes $|J|$ odd. Since $K_J$ uses only internal variables, Gaussian elimination gives a generator $r_J$ rational in those variables alone.

### D.5. Counting distinct outside neighbors

Let $Z$ consist of vertices outside $N$ adjacent to $N$. Each odd component needs at least one reference exit and their outside endpoints are distinct. Hence $a\le |Z|$. Form the $|Z|$-by-$a$ matrix $A$ with columns $K[Z,J]r_J$.

For a component containing both ends of an active position $i$, the column $x$ of D.4 is $c_i r_J$ with $c_i\ne0$, and $h_i=c_i J_2 r_J[i]$. Put $t_J=\sigma\partial_{M_i}r_J$. Differentiation gives $K_Jt_J=-J_2r_J[i]$ padded at $i$, so $y-c_i t_J$ is a multiple of $r_J$. For some row $B_J$ in the quotient we have

$$
g[J]=r_J B_J+c_i t_J\epsilon_i,\qquad f_i=K[Z,J]t_J .
$$

Every other component has $g[J]=r_J B_J$. If it contains one endpoint of $i$, the other endpoint $v$ is in $Z$. Set $c_i$ equal to the nonzero coordinate of $h_i$ at $v$, and $f_i$ equal to the corresponding unit column on $Z$.

Choose arbitrary lifts of the $B_J$ as rows of $\widetilde B$ over the same field. Let $C_*$ have as rows a basis of $C$. The equation $KG=-H$ on $Z$ after projection and lifting gives the following identity in the original coordinates for some matrix $W$ with $\dim C$ columns. Here $e_i$ denotes the **original** unit row.

$$
A\widetilde B+\sum_{i\text{ active}}c_i f_i e_i=W C_* . \tag{D.4}
$$

Taking column $i$ shows $f_i\in\operatorname{col}[A,W]$ since $c_i\ne0$.

For an exit $uv$ with $u\in J$ and $v\in Z$, first differentiate (D.4) in its edge variable. **Only then** project the column factor modulo $\operatorname{col}[A,W]$ and the row factor modulo $C$. This kills $A\dot{\widetilde B}$, $\dot c_i f_i e_i$, $W\dot C_*$ and $\dot W C_*$. The vectors $r_J,t_J$ use only internal variables. The term from $\dot A\widetilde B$ and, for a full active pair in $J$, the term $c_i\dot f_i e_i$ therefore give exactly

$$
\pm [e_v^\top]\otimes g_u=0 ,
$$

where $e_v^\top$ is the unit column on $Z$. This calculation accounts for possible variation of both the lifts and the quotient kernel. Since $g_u\ne0$, the unit column belongs to $\operatorname{col}[A,W]$. Every $v\in Z$ has such an exit. We conclude

$$
|Z|\le\operatorname{rank}[A,W]\le a+\dim C\le a+D .
$$

This proves the claimed separation under D.1's hypotheses.

[rank]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/terminal_rank.md
[pairs]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/partial_links.md
[response]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/response_lift.md
[odd]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/isotropic_cut.md
[recon-c]: https://github.com/fermionoid/deterministic-exact-matching/blob/437bec55d3589f12e4ea5d81da67498deda4eb65/research/prime-pinning/separation.tex#L1-L67
[recon-d]: https://github.com/fermionoid/deterministic-exact-matching/blob/437bec55d3589f12e4ea5d81da67498deda4eb65/research/prime-pinning/odd.tex#L1-L79
