# Independent sets in the Birkhoff graph and determinant cancellation

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[Illustrated PDF](output/pdf/birkhoff.pdf) · [TeX](birkhoff.tex) · [Quantitative strengthening](birkhoff-quant.md) · [Exact arithmetic](birkhoff.py) · [Lean certificate](even-cycle.md) · [Partition checks](verify_birkhoff.py) · [Series checks](check_characters.py) · [Tests](test_birkhoff.py)

This note concerns a related extremal problem and limitations of a fixed weighting scheme. We make no priority claim.

## 1. Bounds

The vertices of $B_n$ are the permutations of $n$ elements. Two are adjacent when their quotient has exactly one nontrivial cycle. Equivalently, the corresponding perfect matchings of the complete bipartite graph differ on a single simple cycle.

[Kane, Lovett and Rao](https://arxiv.org/abs/1702.05773) studied this problem through representations of the symmetric group. [Coregliano and Jeronimo, Theorem 1.3](https://arxiv.org/pdf/2007.05841#page=3) obtained $O(n!/1.97^n)$ and proposed base $2-o(1)$ in [Conjecture 1.6](https://arxiv.org/pdf/2007.05841#page=4). We use their character nonnegativity, fixed-point moments and long-cycle constraints. The key is a choice of weights that can be summed explicitly.

**Theorem A.** For every $1<C<2$ the independence number satisfies

$$\alpha(B_n)=O_C(n! C^{-n}).$$

This is the conjectured bound. Sections 2–5 give a short proof. The [quantitative note](birkhoff-quant.md) separately gives an absolute $\eta>0$ such that for sufficiently large $n$,

$$\alpha(B_n)\le n!\,2^{-n} \exp(-\eta\sqrt n).$$

**Theorem B.** Label the edges of $K_{n,n}$ in an abelian group. Suppose every simple cycle of length divisible by four has nonzero alternating sum. Then the probability that two independent uniform permutations have equal label totals is at most $O_C(C^{-n})$ and satisfies the stronger bound $2^{-n}\exp(-\eta\sqrt n)$ as well.

The [additive-label follow-up](beyond-two.md) improves the collision bound in Theorem B to $(2+2^{-256})^{-n}$. See also an [example with the target strictly inside the attainable range](interior.md). This strengthening applies only to Theorem B.

Theorem B forbids just the cycles whose two alternating matchings have opposite permutation signs. Theorem A does not apply directly. With arbitrary vertex colors, coloring by permutation parity already avoids monochromatic edges of that type. Theorem B uses additivity over edges.

## 2. Two sampling rules

Write $\lambda\vdash n$ for a partition, $\lambda'$ for its transpose and $f^{\lambda/\mu}$ for the number of standard Young tableaux of a skew shape. Count the empty tableau and use zero for a nonexistent shape. Write $\chi^\lambda$ for the irreducible character of $S_n$ of dimension $f^\lambda$.

* In A let $p$ be the density of a nonempty independent set in $S_n$. Sample $\pi,\sigma$ independently and uniformly in this set. Start with odd $n$.
* In B let $p$ be the probability that two independent uniform permutations have equal label totals. Sample $(\pi,\sigma)$ conditional on equality. Start with even $n$.

For $\theta=\sigma^{-1}\pi$, put

$$X_\lambda=\mathbb E\chi^\lambda(\theta),\qquad
\Pi_\lambda=p f^\lambda X_\lambda.$$

In both cases $X_\lambda\ge0$. Conditional on a common class the permutations are independent with the same distribution. The expected character is the squared Frobenius norm of the mean unitary representation matrix. In B mix these expectations over the classes. Also $X_{(n)}=1$. The regular character gives $\sum_\lambda f^\lambda X_\lambda=n!\Pr(\pi=\sigma)=1/p$, so $\Pi$ is a probability distribution.

Use $(c)$ to denote a single $c$-cycle with the remaining points fixed, $2\le c\le n$. Whenever this cycle type is absent, column orthogonality gives

$$\sum_{\lambda\vdash n}X_\lambda\chi^\lambda((c))=0.\tag{1}$$

Thus (1) holds for every even $\ell$ with $c=n-\ell\ge2$. In A these cycles have odd lengths. In B they have even lengths, and two equal-sum matchings differing on just such a cycle would yield a forbidden balanced graph cycle.

**Transposition.** We have $\chi^{\lambda'}((c))=(-1)^{c-1}\chi^\lambda((c))$. In A fold each transpose pair onto the representative with $\lambda_1\ge\lambda'_1$, breaking ties arbitrarily. Add the two coefficients and count self-transposes once. In B this folding is unavailable, so we bound the total mass of long columns instead.

## 3. Fixed-point moments and a constraint from additivity

Let $F$ count fixed points of $\theta$ and write $(F)_m=F(F-1)\cdots(F-m+1)$. The permutation action on ordered lists of $m$ distinct positions and the branching rule give

$$\mathbb E(F)_m=\sum_{\lambda} f^{\lambda/(n-m)}X_\lambda.\tag{2}$$

Multiplying the left integrand by the sign replaces $X_\lambda$ by $X_{\lambda'}$ on the right. For the representation theory see [Coregliano and Jeronimo, Section 3](https://arxiv.org/pdf/2007.05841#page=6).

**Long columns in B.** Fix $m$ common positions and their common images. On the remaining $b=n-m$ rows and columns we still condition on collisions of label totals. The unnormalized signed collision count satisfies

$$\sum_g \left|\sum_{\tau:\,w(\tau)=g}\operatorname{sgn}(\tau)\right|^2\le b^b.$$

Indeed the left side is the average squared modulus of the determinant obtained by evaluating edge labels under a unitary character. Apply Hadamard's inequality. For finite groups this uses character orthogonality directly. In an arbitrary abelian group only the subgroup generated by finitely many labels matters. Reduce its free coordinates modulo an integer large enough to preserve equality among all relevant finite sums.

Sum over the common partial bijections and normalize using the original collision probability to get

$$0\le\mathbb E\big[\operatorname{sgn}(\theta)(F)_m\big]\le\frac{b^b}{(b!)^2p}.\tag{3}$$

For fixed unordered sets of $b$ remaining rows and columns, there are $m!$ common bijections and $m!$ orders of the fixed positions. The factor is $\binom nb^2(m!)^2/(n!)^2=1/(b!)^2$.

For $\lambda=(b,\mu)$ with first row of length $b$, the corresponding multiplicity in (2) is $f^\mu$. Also $f^\lambda\le\binom nb f^\mu$, by choosing which entries belong below the first row. For every fixed $\delta>0$ this gives

$$\sum_{\nu:\,\nu'_1\ge\delta n}\Pi_\nu
\le\sum_{b\ge\delta n}\binom nb\, b^b/(b!)^2
=\exp(-\Omega_\delta(n\log n)).\tag{4}$$

## 4. The first-row contribution of a long cycle

Put $r=n-\lambda_1$ and $\mu=(\lambda_2,\lambda_3,\ldots)$. When $\lambda_1>\ell$,

$$\chi^\lambda((n-\ell))=
\sum_{i=0}^r(-1)^i\binom{\ell}{r-i}\,f^{\mu/(1^i)}.\tag{5}$$

In general the right side gives just the contribution of removing a ribbon of length $n-\ell$ starting in the first row. The shape $(1^i)$ is a column of $i$ cells.

**Derivation.** Use [the Frobenius character formula and Jacobi–Trudi determinant](https://www.symmetricfunctions.com/schur.htm). Write $h_j$ for the complete symmetric functions with $h_0=1$ and negative indices zero. Apply $c\,\partial/\partial p_c$ to $s_\lambda=\det(h_{\lambda_i-i+j})$, where $p_c$ is the power sum. Set $p_1=1$, all other power sums zero, and multiply by $\ell!$. This gives $\chi^\lambda((c))$, replacing a differentiated $h_j$ by $h_{j-c}$. Each row term decreases $\lambda_i-i$ by $c$. A collision with another row gives zero. Otherwise reordering into descending order yields the ribbon sign and the tableau count of the remaining shape, with invalid shapes contributing zero. Compare the [Murnaghan–Nakayama rule](https://www.symmetricfunctions.com/murnaghanNakayama.htm).

Expand along the differentiated first row. At column $i+1$ the minor is precisely the skew determinant for $\mu/(1^i)$, evaluating to $f^{\mu/(1^i)}/(r-i)!$. The first-row factor is $1/(\ell-r+i)!$, with reciprocal negative factorials taken as zero. This gives (5). If $\lambda_1>\ell$, removing from below the first row would leave too many cells, so all other terms vanish.

## 5. Short proof

Suppose the bound fails for some $1<C_0<2$. Choose $C_0<C<2$. Infinitely many orders have $p\ge C_0^{-n}$. In A, if the order is even, fix one image so the relative density of the resulting section is at least the original density. In B, if the order is odd, group by the image of one row. The distribution of the original sum is the average of translates of the smaller boards' sum distributions. Convexity of the squared norm gives a smaller board with collision probability at least $p$. A slight increase of $C_0$ absorbs this one-step change in size.

In A keep just the more frequent permutation sign, losing at most a factor two which can again be absorbed by increasing $C_0$ slightly. Among restrictions preserving the chosen parity maximize $p_m C^m$, using partial bijections in A and row-column submatrices in B. The maximizing sizes still tend to infinity since the unrestricted objectives grow at least as $(C/C_0)^n$. Relabel the chosen order $n$. Now $p\ge C^{-n}$ and for each even $m<n$,

$$\mathbb E(F)_m\le C^m.\tag{6}$$

For A, on any ordered list of $m$ positions, each image has probability at most $C^m/(n)_m$. The probability of agreement is at most this maximum. For B, before conditioning on a collision the probability of agreeing there is $1/(n)_m$, and the conditional probability of a collision given the agreement is at most $C^mp$. In both cases multiply by $(n)_m$.

In A use the folded coefficients of Section 2. In B retain only partitions with first row at least as long as first column. For any fixed $\ell$, only $\lambda_1+\lambda'_1-1\ge n-\ell$ can contribute to (1), by the ribbon length bound. Omitted contributors in B have long columns, so (4) and $p\ge C^{-n}$ make their total contribution $o(1)$. Retained contributors satisfy $\lambda_1\ge(n-\ell+1)/2$, $\mu_1\le\ell+1$ and $r\le(n+\ell-1)/2$.

For these shapes at a common $r$, apply (2) and (6) with $m$ the largest even integer at most $\min(2r,n-\ell-1)$. For sufficiently large $n$ we have $m\ge r$. After removing the first $n-m$ cells of row one, its remainder shares no column with $\mu$. The multiplicity is therefore $\binom mr f^\mu$. In A the original moment times two bounds the folded sum, since restricting to a common sign gives $X_{\lambda'}=X_\lambda$ before folding, and further restrictions preserve that property. As $m=2r-O_\ell(1)$ we obtain

$$\sum_{\mu} f^\mu X_{(n-r,\mu)}
\le O_\ell\big((r+1)(C/2)^{2r}\big).\tag{7}$$

Here $X$ in A denotes the folded coefficient. This controls the tail of (5) for fixed $\ell$ because the absolute value is at most $2^\ell f^\mu$.

Take a common subsequence along which the coefficient of each fixed $\mu$ tends to $x_\mu\ge0$, with $x_\varnothing\ge1$. For all fixed tail shapes of size $r$ the limiting bound is $\sum_{\mu\vdash r}f^\mu x_\mu\le 2C^{2r}/\binom{2r}r$, since for fixed $r$ we may take $m=2r$. By (7) we can pass to the limit in (1). The weighted sum of (5) vanishes for each even $\ell$.

Multiply these equations by $\ell\,2^{-\ell}$ and sum. The resulting weight of the binomial term is

$$w_j=\sum_{\ell\ {\rm even}}\ell\,2^{-\ell}\binom\ell j
=2j+1+\frac{(-1)^j(2j-1)}{3^{j+2}}.$$

Apply $x\,d/dx$ to $\sum_{\ell\ge0}\binom\ell j x^\ell=x^j/(1-x)^{j+1}$, then average at $x=\pm1/2$. The weights have $w_0=8/9$ and are strictly increasing. Exponential decay of the limiting coefficients and $w_j=O(j+1)$ justify absolute convergence. Hence

$$0=\sum_{r\ge0}\sum_{\mu\vdash r} x_\mu
\sum_{i=0}^r (-1)^i w_{r-i} f^{\mu/(1^i)}.$$

Every inner sum is nonnegative. The count $f^{\mu/(1^i)}$ is the number of standard tableaux of shape $\mu$ with the smallest $i$ entries all in the first column, so it is nonincreasing in $i$. Multiplying by $w_{r-i}$ keeps it nonincreasing. The alternating sum begins with a positive sign. The empty partition contributes at least $8/9$, a contradiction. This proves the basic bounds in A and B.

**A finite alternative.** The [Lean proof](EvenCycle.lean) supplies a finite criterion for the same weighting. The [accompanying guide](even-cycle.md) explains how to choose the tail-shape cutoff before choosing finitely many cycle classes, avoiding the common subsequence. Only the weighted criterion and related weight formulas are formalized.

## 6. An explicit bound from one cycle length

In B suppose all matching labels take at most $R$ totals. Let $N$ be the largest even integer at most $n$. If

$$N-2\log_2 R\ge64,$$

there is a balanced simple cycle of length divisible by four with at least $2(N-2\log_2 R)$ edges.

Take any submatrix of order $N$. All its sums translate back by the same completion, so its collision probability is at least $1/R$. Within it maximize $p_m 2^{m/2}$ over even-order submatrices. The maximizing order satisfies $m\ge N-2\log_2 R$. We have $p_m\ge2^{-m/2}$ and (6) with $C=\sqrt2$.

For an $m$-cycle the only nonzero characters are on hooks $(m-j,1^j)$ with value $(-1)^j$. Write $H_j$ for the corresponding coefficient. For $j=1$, use (2) with two fixed points and subtract the trivial term to obtain $H_1\le(2-1)/2=1/2$. For odd $3\le j\le(m-4)/2$, use $2j+2$ fixed points to obtain

$$ H_j\le 2^{j+1}/\binom{2j+2}{j}.$$

Starting at $j=3$ the first bound is $2/7$, and the ratio with step two is $(j+1)(j+4)/((2j+3)(2j+5))<1/3$. These terms sum to at most $3/7$. The remaining odd $j$ satisfy $j+1\ge m/2$. Use (3) with $b=j+1$ and $b!\ge(b/e)^b$ to bound their sum by $m(30/m)^{m/2}<1/14$. All odd terms sum to less than one, while $H_0=1$. The left side of (1) is positive, forcing equal-sum permutations differing on one $m$-cycle.

## 7. Limits of fixed determinant tests

Fix a target $r$ on red and blue bipartite graphs of order $n$ per side. Consider several predetermined arrays of edge factors. In each array the entry at $(i,j)$ is a nonzero factor times $z^{[ij\text{ red}]}$ on present edges and zero otherwise. The factor may depend on $n,r,i,j$ and **that edge's own color**. Factors multiply in an abelian group, for instance nonzero field elements or nonzero rational functions. Different arrays can use different fields. The rule accepts if at least one determinant has a nonzero coefficient of $z^r$.

Put $m=\min(r,n-r)$, $k=n-m$. Call the color occurring $m$ times the minority, choosing red on a tie. Look only at the majority factors in the first $k$ rows and columns. Combine the factors of each position across all arrays into one direct-product group label. If the $k!$ permutations realize $R$ distinct joint products, their collision probability is at least $1/R$. Thus for the test to work on every input, sufficiently large $k$ must satisfy

$$R\ge 2^k\exp(\eta\sqrt k)$$

for a possibly smaller $\eta>0$. This includes $m=0$.

**Construction.** If $R$ is smaller, Theorem B gives two permutations with equal joint products differing by a single even cycle. Color only their union in the first $k$ rows with the majority color. Use the minority color everywhere else, including the last $m$ rows. The board can be complete. A target matching must use only majority edges in the first $k$ rows. There are exactly two prefix choices, each completable by any permutation in the last $m$ rows and columns. This gives $2m!$ solutions. Terms with the same suffix have opposite signs, so all target coefficients vanish simultaneously.

Deleting off-diagonal edges in the final $m$-by-$m$ block leaves exactly two target matchings. Every nonempty row set $X$ still has $|N(X)|\ge\min(n,|X|+k)$, and likewise for columns. A set meeting the first $k$ rows sees every column. Otherwise it sees the first $k$ columns and its own diagonal columns.

**Example.** With zero-based indices use the weightings $t^{ij}$ and $t^{ij^2}$. On five majority rows the permutations $(0,2,4,1,3)$ and $(1,0,4,3,2)$ both have exponent sums $(25,75)$ and opposite signs, negative then positive. Add an all-red row, complete the board to order six and take target 1.

~~~text
BBRRRR
BRBRRR
RRRRBR
RBRBRR
RRBBRR
RRRRRR
~~~

Both linear coefficients vanish. This small example is well below the sizes required by the asymptotic argument.

**Scope.** If each array yields just $n^{O(1)}$ products, at least $\Omega(n/\log n)$ arrays are necessary. Examples include univariate monomials with polynomially bounded absolute exponents and optional signs. General polynomial or rational-function factors can have many distinct products even at low degree. Factors depending adaptively on the whole graph are also outside this argument. The construction puts the target at an extremum detectable by ordinary optimization. It gives no general running-time lower bound. A [different fixed-weight example](affine-family.md) addresses another formula.

## 8. Reproduction

Run in this directory using the Python 3 standard library.

~~~bash
python3 -B -m unittest -v test_birkhoff
python3 -B verify_birkhoff.py
python3 -B check_characters.py
~~~

The unit tests include fixed-point moments, signed collision counts and a determinant recurrence over subsets. The second program enumerates ribbons as connected skew shapes and compares with moving partition coordinates. It checks the first-row formula, transpose signs, dimensions and column orthogonality on 3,505 partitions of sizes 1 through 21 and 62,646 cycle character values. The last program independently multiplies formal series for 24,164 values and samples the short-cycle estimate on larger shapes. These are internal finite checks of ingredients of an asymptotic argument.
