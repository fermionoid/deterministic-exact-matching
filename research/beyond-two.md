# A collision bound with exponential base strictly above two for additive labels

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[PDF](output/pdf/beyond-two.pdf) · [TeX](beyond-two.tex) · [Basic bound](birkhoff.md) · [Interior targets](interior.md) · [Code](phase.py) · [Verification](verify_phase.py) · [Tests](test_phase.py)

This draft studies a limitation of fixed determinant tests. No priority claim is made.

## 1. Result

Assign each edge of $K_{n,n}$ a label $a_{ij}$ in an abelian group $G$. A simple cycle is balanced if its alternating sum of labels is zero. Condition $(*)$ requires every simple cycle of length divisible by four to be unbalanced. Balanced cycles of length $4j+2$ are allowed.

Take independent uniform permutations $\pi,\sigma$ and put $a(\pi)=\sum_i a_{i,\pi(i)}$. Logarithms are natural unless indicated. We have not optimized the constants.

**Theorem.** Under $(*)$, for all sufficiently large $n$,

$$p=\Pr(a(\pi)=a(\sigma))\le (2+2^{-256})^{-n}.\tag{1}$$

By Cauchy–Schwarz there are at least $(2+2^{-256})^n$ distinct matching sums. In particular, for $d$-bit labels with nonzero XOR on every simple cycle, $d\ge n\log_2(2+2^{-256})$. For the relation to grid codes see [Kane, Lovett and Rao, Section 1.1](https://arxiv.org/pdf/1702.05773#page=2). General independent sets in the Birkhoff graph as studied by [Coregliano and Jeronimo](https://arxiv.org/pdf/2007.05841#page=4) need not arise from additive labels. The strict improvement here depends on additivity.

**Proof plan.** A random group character turns the labels into a matrix of complex numbers of modulus one. We show that the probability of operator norm at least $n/32$ is exponentially small, then transfer this to the first row of a partition. The last step uses only cycles of length proportional to $n$. To avoid circularity, the first step uses only a starting bound of base $\sqrt2$.

It suffices to consider finite groups. The labels generate a finitely generated abelian group. Reducing the free coordinates modulo a large enough integer simultaneously preserves the equality relations among all matching sums and alternating cycle sums on this graph.

## 2. Starting bound and partial matchings

For an order-$b$ board satisfying $(*)$, the [single-cycle calculation in Section 6 of the basic note](birkhoff.md) gives

$$p_b\le 2^{33}\,2^{-b/2}.\tag{2}$$

Here we use collision probability directly. Maximize $p_m2^{m/2}$ over even-order submatrices. If the original order is odd, first group by one row's image and use convexity of the squared norm to pass to a submatrix one order smaller with no loss of collision probability. Failure of (2) would give a maximum at least $2^{32}$ and hence $m\ge64$. From here Section 6 uses just $p_m\ge2^{-m/2}$ and maximality. It produces equal-sum permutations differing by a single $m$-cycle, contrary to $(*)$.

For an incomplete board of order $b$, fill each absent position with a unit vector in its own new coordinate, setting all new coordinates of old positions to zero. Every simple cycle through a filled position is unbalanced. The number of ordered equal-sum pairs among the original perfect matchings is therefore at most $(b!)^2 2^{33}2^{-b/2}$. The filling is only for the bound.

Let $H$ be any bipartite graph with $t$ vertices per side satisfying $(*)$, possibly with missing edges. Take a uniform character $\xi$ of $G$. Expectations and $L^2$ norms below are for this distribution unless specified. Put $z_e=\xi(a_e)$ and $u=2^{-10}$. Include the empty matching in

$$Z_H(\xi)=\sum_{M\text{ a matching}}(u/t)^{|M|}\prod_{e\in M} z_e.$$

For fixed sets of $b$ rows and columns, the expectation of the squared modulus of the corresponding permanent equals the ordered collision count. Group by endpoint sets and use the triangle inequality to get

$$\|Z_H\|_2\le 2^{17}\sum_{b=0}^t\binom tb^2 b!(u/t)^b 2^{-b/4}
\le 2^{17}\exp(2^{-1/4}ut).\tag{3}$$

On the other hand, for any fixed unit phases,

$$\log|Z_H|\ge (u/t)\sum_{e\in H}\Re z_e-8u^2t.\tag{4}$$

**Proof.** For every subgraph $D$ use the original $t$. The vertex-deletion recurrence with $R(D,v)=Z_D/Z_{D-v}$ gives

$$R(D,v)=1+\sum_{vw\in D}\frac{(u/t)z_{vw}}{R(D-v,w)}.$$

Induction on the number of vertices yields $|R-1|\le u/(1-2u)\le2u$, proving that numerator and denominator are nonzero. Replacing all reciprocals by 1 costs at most $2u^2/(1-2u)\le3u^2$. For $|y|\le2u$, the logarithmic series gives $\log|1+y|\ge\Re y-|y|^2$. Delete only the $t$ row vertices in sequence so every edge appears once. Summing gives (4).

## 3. Raising the mean real parts of the same frequencies

Let $\mathcal A$ be a nonempty subset of the character group of uniform measure $\alpha$. For $S\subseteq G$, assume each $s\in S$ satisfies

$$\mathbb E_{\xi\in\mathcal A}\Re\xi(s)\ge\delta,\qquad \delta=2^{-21}.$$

**Lemma.** There is a nonnegative probability density $g$ on the character group with

$$\mathbb Eg=1,\qquad
\log\|g\|_\infty\le 2^{52}\log(1/\alpha),\qquad
\mathbb E g(\xi)\Re \xi(s)\ge1-2^{-10}\quad(s\in S).\tag{5}$$

The support of $g$ need not lie in $\mathcal A$. We first form a finite Riesz product and then smooth the distribution given by its Fourier coefficients. The first step is related to [James R. Lee's generalized Riesz products and large-spectrum covering](https://arxiv.org/abs/1508.07109). We give the details needed here.

**Step 1.** Start with $f=1$. While some $s\in S$ gives $Y(\xi)=\Re \xi(s)$ with $\mathbb E f Y<\delta/2$, multiply $f$ by $(1+\theta Y)^2$ and divide by its new mean, with $\theta=\delta/6$.

At each step $\mathbb E_{\mathcal A}\log f$ increases by at least $\theta\delta-3\theta^2=\delta^2/12$. Use $2\log(1+\theta Y)\ge2\theta Y-2\theta^2$ for the multiplier. The log of the normalization constant is at most $\theta\delta+\theta^2$. Jensen gives $\mathbb E_{\mathcal A}\log f\le\log(1/\alpha)$, so the process stops after $D\le12\delta^{-2}\log(1/\alpha)$ steps.

Write $\sqrt f=\sum_{v\in G} h_v\,\xi(v)$. Each $1+\theta Y$ is positive, giving a product of linear factors with $h_v\ge0$, supported on sums of the $D$ chosen elements with coefficients $0,\pm1$. By orthogonality $Q(v)=h_v^2$ is a probability distribution. At termination each $s\in S$ has affinity

$$\sum_v\sqrt{Q(v)Q(v+s)}=\mathbb E f\Re\xi(s)\ge\delta/2.$$

Cauchy–Schwarz on the sums and differences of square roots bounds total variation by $\sqrt{1-\delta^2/4}$. Thus the overlap satisfies

$$\rho=\sum_v\min(Q(v),Q(v+s))\ge\delta^2/8=2^{-45}.$$

**Step 2.** Fix $s$ and let $Q_k$ be the $k=2^{65}$ fold convolution of $Q$. With probability $\rho$ choose $v$ proportionally to $\min(Q(v),Q(v+s))$, then choose $v$ or $v+s$ with a fair coin. At each point this uses at most its mass under $Q$. Fill the residual mass directly. In $k$ independent draws the number $J$ of coin uses has the binomial distribution with parameters $(k,\rho)$.

Conditional on this number, the base points and the other outcomes, the sum equals a fixed element plus $\operatorname{Bin}(J,1/2)$ times $s$. Translation by $s$ has total variation cost at most the peak fair-binomial probability. A unimodal sequence of probabilities on the integers has this distance from its unit translate, and mapping to the group can only decrease it. The peak is at most $1/\sqrt{J+1}$. For $J=2a$ use induction from zero with successive peak ratio $(2a+1)/(2a+2)$. For odd $J$ the peak equals that of the next even index. Thus

$$d_{\rm TV}(Q_k,Q_k(\cdot+s))\le \mathbb E(J+1)^{-1/2}
\le\sqrt{\frac{1-(1-\rho)^{k+1}}{(k+1)\rho}}\le 2^{-10}.$$

Finally take $g(\xi)=|\sum_v\sqrt{Q_k(v)}\,\xi(v)|^2$. The same $g$ works for every $s$. Its expectation is one, and the needed affinity is at least the overlap. By the support bound,

$$\log\|g\|_\infty\le D\log(2k+1)\le 2^{52}\log(1/\alpha).$$

This proves (5). Since $|1-z_1z_2z_3|\le\sum_j |1-z_j|$, squaring and using Cauchy–Schwarz shows that any signed sum $v$ of three members of $S$ satisfies

$$\mathbb E g(\xi)\Re\xi(v)\ge1-9\cdot 2^{-10}.\tag{6}$$

## 4. From dense good edges to an almost complete board

**Lemma.** Suppose an order-$n$ bipartite graph has at least $\delta n^2$ edges, satisfies $(*)$ and $\delta=2^{-21}$. For sufficiently large $n$ there exists a bipartite graph $H$ of order $t\ge2^{-161}n$ with density at least $127/128$ satisfying $(*)$, each new label being the alternating sum of three old labels.

**Endpoints.** Set $\beta=2^{-76}$. Call $(i,j)$ poor if there are fewer than $\beta n^2$ walks $i,v,u,j$ of length three from row $i$ to column $j$. For each middle edge $(u_0,v_0)$ count the poor pairs in $I=N(v_0)$ and $J=N(u_0)$. Summed over middle edges, the count is at most $\beta n^4$, since each pair is counted once per walk.

At least $\delta n^2/2$ middle edges have both endpoint degrees at least $\delta n/4$. Thus one has poor fraction at most $32\beta/\delta^3=1/256$ in $I\times J$ and $|I|,|J|\ge\delta n/4$.

**Internal vertices.** Set $L=2^{80}$ and $t=\lfloor\beta n/(8(L+1))\rfloor$. Sample $t$ center rows and $t$ terminal columns uniformly without replacement from $I,J$ respectively. From unused rows and columns, randomly allocate $L$ pairs $(u,v)$ of internal vertices to each center row in succession. Never reuse a row or column in the allocation. If $i,v,u,j$ is a walk, the pair can realize a new edge $ij$ of label $a_{iv}-a_{uv}+a_{uj}$. Several edges of the same center row may use the same allocated pair.

For any nonpoor endpoints, at most $(L+1)t$ vertices on either side are unavailable at each draw. This excludes at most $2(L+1)tn$ pairs, leaving success probability at least $\beta/2$. All trials fail with probability at most $e^{-\beta L/2}=e^{-8}<1/256$. By expectation some allocation leaves at most a $1/128$ fraction of missing edges. Fix one realization per present edge.

**Cycles.** Whenever a simple cycle visits a center row and uses distinct internal pairs on its two incident edges, expansion gives six edges. If it uses the same pair, the two common initial edges cancel in reverse order, leaving two edges from row $u$ to the terminal columns. Both lengths are 2 modulo 4. Internal vertices for different centers are disjoint and outside the terminal sets. After cancellation the expanded cycle is simple, with unchanged alternating sum and unchanged length modulo 4. Thus $(*)$ persists.

## 5. Operator norm of the phase matrix

Let $Z(\xi)=(\xi(a_{ij}))$ and let the operator norm be the largest singular value. Under $(*)$, for sufficiently large $n$,

$$\Pr_\xi\{\|Z(\xi)\|_{\rm op}\ge n/32\}\le \exp(-2^{-226}n).\tag{7}$$

Call the event $\mathcal A$, of probability $\alpha$, assumed positive. On the event,

$$n^{-4}\operatorname{tr}((ZZ^*)^2)
=\mathbb E_{i,i',j,j'}\Re\xi(a_{ij}-a_{i'j}+a_{i'j'}-a_{ij'})
\ge 32^{-4}=2\delta.$$

Average over $\mathcal A$, then fix $i',j'$ so that the average over $i,j$ remains at least $2\delta$. At least a $\delta$ fraction of the positions therefore have mean real character value at least $\delta$ on $\mathcal A$ for the adjusted label in parentheses. Subtracting row and column potentials preserves alternating sums. The label set $S$ of these good edges satisfies the hypothesis of Section 3.

Use Section 4 to turn the good edges into an order-$t$ graph $H$. By (6) the mean real part of each new edge phase under $g$ is at least $1-9/1024$. Equation (4) gives

$$\mathbb E g\log |Z_H|\ge
\left(\frac{127}{128}\left(1-\frac9{1024}\right)-8u\right)ut>0.97ut.$$

Jensen's inequality and (3) give

$$\mathbb E g\log |Z_H|
\le\tfrac12\log\|g\|_\infty+\log\|Z_H\|_2
\le\tfrac12\log\|g\|_\infty+17\log2+0.85ut.$$

For sufficiently large $n$ it follows that $\log\|g\|_\infty\ge2^{-13}t$. Now (5) and $t\ge2^{-161}n$ prove (7).

## 6. From operator norm to the probability of a long row

Use the notation of [Sections 2–4 of the basic note](birkhoff.md). Assume first that $n$ is even and let $\Pi$ be the distribution in case B there. Put $v_\xi(\pi)=\xi(a(\pi))$ and define for each character

$$Y^\xi_\lambda=\mathbb E_{\pi,\sigma}v_\xi(\pi)\overline{v_\xi(\sigma)}\chi^\lambda(\sigma^{-1}\pi),
\qquad \Pi^\xi_\lambda=f^\lambda Y^\xi_\lambda.$$

Here $\pi,\sigma$ are independent uniform permutations without conditioning. Each $Y^\xi_\lambda$ is the squared Frobenius norm of an average of weighted unitary matrices. Since $|v_\xi|=1$, the regular character gives $\sum_\lambda\Pi^\xi_\lambda=1$. Orthogonality of group characters gives $\mathbb E_\xi\Pi^\xi=\Pi$.

Use the ordered fixed-point branching rule with $n-b$ common positions. It gives

$$\sum_{\lambda}f^{\lambda/(b)}Y^\xi_\lambda
=\mathbb E_{I,J}\left|\frac{\operatorname{per} Z(\xi)_{I,J}}{b!}\right|^2.$$

Here $I,J$ are independent uniform $b$-element sets of rows and columns. The phases on the fixed positions cancel. As in (3) of the basic note, the order of the fixed positions and their common image bijection contribute $((n-b)!)^2$. For $\lambda=(b,\mu)$ the multiplicity is $f^\mu$ and $f^\lambda\le\binom nb f^\mu$, so

$$\Pi^\xi\{\lambda_1=b\}\le\binom nb\max_{I,J}
\left|\frac{\operatorname{per} Z(\xi)_{I,J}}{b!}\right|^2.\tag{8}$$

For a $b$-by-$b$ matrix $T$, we have $|\operatorname{per} T|\le\|T\|_{\rm op}^b$. The vector $(b!)^{-1/2}\sum_{\pi\in S_b} e_{\pi(1)}\otimes\cdots\otimes e_{\pi(b)}$ has norm one and its matrix element under $T^{\otimes b}$ is the permanent.

When $\|Z\|_{\rm op}<n/32$ and $b\ge n/3$, (8) gives the bound $2^n(3e/32)^{2n/3}<0.82^n$. On the exceptional event use total mass one for $\Pi^\xi$. Average over $\xi$ and use (7) to get

$$\Pi\{\lambda_1\ge n/3\}\le e^{-\gamma n},\qquad\gamma=2^{-228}.\tag{9}$$

Also, summing (3) of the basic note with $L=\lambda'_1$ gives

$$\Pi\{L>n/\sqrt{\log n}\}\le
\sum_{b>n/\sqrt{\log n}}\binom nb\,b^b/(b!)^2
\le e^{-\Omega(n\sqrt{\log n})}.\tag{10}$$

The last step uses $\binom nb\le2^n$ and $b!\ge(b/e)^b$ term by term.

## 7. Cycles of linear length suffice

Take $A=2^{-117}$ and $W=An$. Write

$$\Psi_\lambda=\sum_{\substack{2\le\ell\le n-W\\\ell\ {\rm even}}}
\ell\,2^{-\ell}\chi^\lambda((n-\ell)).$$

Condition $(*)$ excludes all these cycle types, so by (1) of the basic note,

$$\mathbb E_\Pi\,\Psi_\lambda/f^\lambda=0,\qquad
\Pi_{(n)}=p,\qquad\Psi_{(n)}\ge1/2.\tag{11}$$

Since $|\Psi_\lambda|/f^\lambda\le2$, the long columns in (10) can be discarded together at a negligible cost. Assume $L\le n/\sqrt{\log n}$.

Let $r=n-\lambda_1$ and let $\mu$ be the shape below the first row. By (5) of the basic note, the ribbons beginning in the first row contribute $\sum_i(-1)^i w^*_{r-i} f^{\mu/(1^i)}$, where

$$w^*_j=\sum_{\substack{2\le\ell\le n-W\\\ell\ {\rm even}}}\ell\,2^{-\ell}\binom\ell j,\qquad
w_j=2j+1+\frac{(-1)^j(2j-1)}{3^{j+2}}.$$

This formula only concerns the first-row part of the character.

* For $r\le n/2-W$, uniformly in $j\le r$ we have $0\le w_j-w^*_j=o(1)$. Use $2^{-\ell}\binom\ell j\le e^{-W^2/(4n)}$ for $n-W<\ell\le2n$ and $e^{-\ell/8}$ thereafter. Since $w_{j+1}-w_j>1$, the truncated weights still increase. Multiplication by tableau counts nonincreasing in $i$ gives a nonnegative alternating sum. The [conditional criterion for this step](even-cycle.md) was checked in Lean.
* For $|r-n/2|\le W$, before division by $f^\lambda$ the first-row term has absolute value at most $O(n^2) f^\mu$. The hook ratio and binomial estimates in [Section 5 of the quantitative note](birkhoff-quant.md) give $f^\mu/f^\lambda\le n^{O(1)}2^{-n}e^{4A^2 n}$. Multiply by (9) to bound the expected negative part here by $2^{-n}\exp(-\gamma n/2)$, since $4A^2<\gamma/2$.

**Remaining ribbons.** Consider a ribbon starting in row $i\ge2$, or in row one with $\lambda_1<n/2-W$. Write $c=n-\ell\ge W$ and let the remaining shape be $\tau$. Put $l_j=\lambda_j+L-j$. A valid move decreases $l_i$ by $c$, and $c\le l_i\le n/2+L$. By [the Vandermonde dimension formula (Q2)](birkhoff-quant.md),

$$2^c\frac{f^\tau}{f^\lambda}
=\prod_{v=0}^{c-1}\frac{2(l_i-v)}{n-v}
 \prod_{j\ne i}\frac{|l_i-l_j-c|}{|l_i-l_j|}.$$

The second product is at most $\binom{c+L}L^2=e^{o(n)}$, since $|l_i-l_j|\ge|i-j|$ and $L/n\to0$. The logarithm of the first product is at most

$$\sum_{v=0}^{c-1}\frac{2L-v}{n-v}
\le O(L^2/n)-\frac{(c-1-2L)^2}{2n}
\le -(A^2/2-o(1))n.$$

Bound the nonnegative terms for $v\le2L$ first. For the remaining negative terms replace the denominator $n-v$ by $n$. For sufficiently large $n$, $2L+1<c$. The normalized absolute contribution is the product above times $\ell\,2^{-n}$. There are at most $n$ lengths and $n$ starting rows. These losses together are at most $2^{-n}\exp(-2^{-237}n)$.

Combining the three estimates in (11) gives $p\le 2^{-n}\exp(-2^{-238}n)$ for sufficiently large even $n$. For odd $n$, pass to a submatrix with no smaller collision probability by fixing a row image. The exponential margin absorbs this loss. Now $\log(1+2^{-257})\le2^{-257}$ gives (1).

## 8. Application and scope of checks

In [Section 7 of the basic note](birkhoff.md) and the [interior-target construction](interior.md), a sufficiently large order-$k$ block with fewer than $(2+2^{-256})^k$ joint products admits two permutations canceling simultaneously. Indeed collision probability is at least the reciprocal of the product count. A balanced $4j$-cycle can be completed to equal-product permutations of opposite signs.

The result is asymptotic. Any positive fixed increment raises the exponential base strictly above two. The explicit constants make the slack in the estimates traceable. We have no practical threshold for the first order at which the result applies. It does not bound the running time of general algorithms choosing weights after seeing the entire graph.

The [finite checks](verify_phase.py) cover path expansion, translations in the convolution argument, fixed-point moments of phase matrices and collision counts. The [Lean file](EvenCycle.lean) covers only the weighted criterion and weight formulas. The remaining arguments await independent review.

~~~sh
python3 -B -m unittest test_phase
python3 -B verify_phase.py
~~~

As an example, read the following integers as four-bit vectors with bitwise XOR as the group operation.

~~~text
0  0  0   0
0  8  4  13
0  3 14   4
0 12  5   1
~~~

The 24 permutations give 14 distinct totals and 48 ordered collision pairs, so $p=1/12$. Excluding the diagonal, eight of the twelve unordered pairs differ by a single six-cycle and four involve multiple cycles. None differs by a single four- or eight-cycle. Thus $(*)$ can be strictly weaker than forbidding all balanced cycles. The checker also tests 2,856 simple-cycle expansions across 14 allocations of internal vertices, 800 convolution translations, 138 submatrix collision counts and 512 vertex-deletion ratios of matching polynomials.
