# A quantitative improvement using two scales of cycle lengths

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[Basic bounds and applications](birkhoff.md) · [Illustrated PDF](output/pdf/birkhoff.pdf) · [Partition checks](verify_birkhoff.py) · [Series checks](check_characters.py)

We use the notation of [Sections 1–4 of the main note](birkhoff.md). This proof uses neither the density increment nor the limit argument of its Section 5. The independence-number statement addresses [Coregliano and Jeronimo, Conjecture 1.6](https://arxiv.org/pdf/2007.05841#page=4).

**Theorem.** There is an absolute constant $\eta>0$ such that for all sufficiently large $n$,

$$\alpha(B_n)/n!\ \le 2^{-n}e^{-\eta\sqrt n}.$$

If the edges of $K_{n,n}$ have labels in an abelian group and every simple cycle of length divisible by four has nonzero alternating sum, the same upper bound holds for the probability that two independent uniform perfect matchings have equal label sums.

## 1. Two scales

Write $p$ for the relative density of an independent set (A, odd $n$) or the collision probability of label totals (B, even $n$). An empty independent set is immediate. With the sampling rules in the main note, $\Pi_\lambda=p f^\lambda X_\lambda$ is a probability distribution on partitions with $\Pi_{(n)}=p$. For every $2\le c\le n$ with the parity of $n$,

$$\mathbb E_\Pi\frac{\chi^\lambda((c))}{f^\lambda}=0.\tag{Q1}$$

In A transposition preserves these quantities. Fold onto $\lambda_1\ge\lambda'_1$, after which $\Pi_{(n)}\ge p$. In B, equation (4) of the main note gives total mass $e^{-\Omega(n\log n)}$ on $\lambda'_1\ge n/8$. Call this the exceptional set. In A the exceptional set is empty.

Put $M=\max(\lambda_1,\lambda'_1)$. There are two steps.

* Use one cycle of length $c\asymp\sqrt n$ in (Q1) to show $\Pi(M\ge n/3)\le e^{-\gamma\sqrt n}$ for an absolute $\gamma>0$.
* Use all $c\ge W$ with the same parity as $n$, for $W=A n^{3/4}$ and a sufficiently small constant $A>0$ chosen later. Their weighted character is at least $1/2$ on the trivial representation. The expected negative part after normalization is at most $2^{-n}e^{-\Omega_A(\sqrt n)}$.

Take $n$ sufficiently large after fixing the constants. The other parities cost one row. For an independent set, group by that row's image and take the greatest relative density. For collisions, convexity of the squared norm gives a submatrix with collision probability at least the original one. A slight decrease in $\eta$ absorbs the constant loss.

## 2. Coordinates and dimensions

Let $L=\lambda'_1$ and let $D\le\sqrt n$ count the diagonal cells. Define

$$a_i=\lambda_i-i,\qquad b_i=\lambda'_i-i,\qquad \beta_i=b_i+1\quad(1\le i\le D).$$

The diagonal cells and their arms and legs partition the diagram, so $\sum_i(a_i+\beta_i)=n$. Write $l_i=\lambda_i+L-i$. In the Jacobi–Trudi specialization at $p_1=1$ and other power sums zero, multiply row $i$ by $l_i!$ and take the Vandermonde determinant of falling factorial polynomials. This gives

$$f^\lambda=n!\frac{\prod_{i<j}(l_i-l_j)}{\prod_i l_i!}.\tag{Q2}$$

To obtain $\{l_i\}$ from $\{0,1,\dots,L-1\}$, remove $L-\beta_i$ and insert $L+a_i$. Indeed $L-\beta_j$ cannot be any $l_i$. If $i\le\lambda'_j$, then $\lambda_i-i\ge j-i>-\beta_j$. If $i>\lambda'_j$, then $\lambda_i-i\le j-1-i<-\beta_j$. Counting elements proves the identity.

With $\Delta(a)=\prod_{i<j}(a_i-a_j)$ the new coordinates give

$$f^\lambda=n!\frac{\Delta(a)\Delta(b)}
{\prod_i a_i!b_i!\prod_{i,j}(a_i+b_j+1)}.\tag{Q3}$$

For verification, the ratio in (Q2) without $n!$ equals one on the initial points for an empty diagram. Deleting all $h_i=L-\beta_i$ multiplies the absolute Vandermonde-to-factorial ratio by $\Delta(b)/\prod_i b_i!$. The product of distances from $h_i$ to the other initial points is $h_i!b_i!$, and distances between deleted points count only once. For each new $L+a_i$ the product of distances to the initial points is $(L+a_i)!/a_i!$. Divide out distances to deleted points and include those between new points to obtain (Q3).

## 3. The character of a short cycle

Let $m=\max(M,n/4)$ and $(z)_c=z(z-1)\cdots(z-c+1)$. Coefficient extraction below uses the Laurent expansion at infinity. Put

$$T_\lambda(c)=(n)_c\,\frac{\chi^\lambda((c))}{f^\lambda}.$$

**Lemma.** Uniformly for $2\le c\le\sqrt n$,

$$T_\lambda(c)=\sum_{i=1}^D\big[a_i^c-(-\beta_i)^c\big]+O(c^2/n)\,m^c.\tag{Q4}$$

**Coefficient formula.** Differentiate row by row as in Section 4 of the main note, decreasing $l_i$ by $c$. By (Q2) the signed dimension ratio after reordering, multiplied by $(n)_c$, is

$$(l_i)_c\prod_{j\ne i}\frac{l_i-l_j-c}{l_i-l_j}.$$

Negative coordinates and collisions give zero. Summing over $i$ gives $-1/c$ times

$$[z^{-1}]\ (z)_c\prod_{i=1}^L\frac{z-l_i-c}{z-l_i},$$

because this coefficient is the sum of the residues at the finite poles. Translation $z\mapsto z+L$ leaves the coefficient unchanged. For the empty diagram the product telescopes with $(z+L)_c$ to give $(z)_c$. The change of points from Section 2 yields

$$T_\lambda(c)=-\frac1c[z^{-1}]\ (z)_c\prod_{i=1}^D(1-cR_i(z)),\qquad
R_i(z)=\frac{a_i+\beta_i}{(z-a_i)(z+\beta_i-c)}.\tag{Q5}$$

**Error terms.** Write $s_i=a_i+\beta_i$. We have $R_i=O(z^{-2})$ and, for $h\ge2$,

$$|[z^{-h}]R_i|\le 6s_i m^{h-2}.$$

For $s_i\ge m/2$ the poles are at least $m/3$ apart, so use partial fractions. If $s_i<m/2$, both poles have modulus at most $m/2$. Use $(h-1)2^{2-h}\le 2$. Here $n$ is large enough that $c\le m/6$.

In the terms with a single $R_i$, first replace $(z)_c$ by $z^c$. Since $|[z^{c-t}] (z)_c|\le(c^2/2)^t/t!$, the total error is at most

$$6nm^{c-1}(e^{c^2/(2m)}-1).$$

Next replace $R_i$ by $R_i^0=s_i/((z-a_i)(z+\beta_i))$. From $R_i-R_i^0=cR_i/(z+\beta_i)$ the error is at most $6c(c-1)nm^{c-2}$. The main term is $[z^{-c-1}]R_i^0=a_i^c-(-\beta_i)^c$.

For terms with $j\ge2$ factors $R_i$, there are at most $\binom{c-j}{j-1}$ ways to split $c+1-t$ into $j$ ordered parts each at least two. The sum of absolute values of degree-$j$ terms is at most

$$c^{j-1}\frac{(6n)^j}{j!}\binom{c-j}{j-1}m^{c+1-2j}e^{c^2/(2m)},$$

taken as zero when $2j>c+1$. Dividing by $m^c$, summing for $j\ge2$ and using $n/m\le4$ and $c^2/m\le4$ gives the bound

$$e^2\sum_{j\ge2}\frac{24^j(c^2/m)^{j-1}}{j!(j-1)!}=O(c^2/n).$$

The three errors together prove (Q4).

## 4. Probability of a long row or column

Take $c=\delta\sqrt n+O(1)$ of the same parity as $n$ with $\delta>0$ small enough that the error in (Q4) is at most $m^c/8$. From $\sum_i(a_i+\beta_i)=n$, every shape has $|T_\lambda(c)|\le5m^c$.

Outside the exceptional set, $M\ge n/4$ implies $T_\lambda(c)\ge M^c/2$. In A, $c$ is odd, so all main terms are nonnegative and one base is at least $M-1$. In B, $c$ is even but each $\beta_i<n/8$. The negative terms have combined magnitude at most $n(n/8)^{c-1}$ while $a_1=M-1$. In both cases $(1-1/M)^c=1-o(1)$.

By (Q1),

$$\tfrac12(n/3)^c\Pi(M\ge n/3,\ \text{nonexceptional})
\le 5(n/4)^c+5n^c e^{-\Omega(n\log n)}.$$

Thus for some absolute $\gamma>0$,

$$\Pi(M\ge n/3)\le e^{-\gamma\sqrt n}.\tag{Q6}$$

## 5. The first row for long cycles

Fix $A>0$ with $4A^2<\gamma/2$ and let $W=A n^{3/4}$. Consider

$$\Psi_\lambda=\sum_{\substack{2\le\ell\le n-W\\\ell\ {\rm even}}}\ell\,2^{-\ell}\chi^\lambda((n-\ell)).\tag{Q7}$$

We have $\Psi_{(n)}\ge1/2$ and $|\Psi_\lambda|/f^\lambda\le2$. Discarding the exceptional set costs $e^{-\Omega(n\log n)}$. The following estimates are outside that set.

Put $r=n-\lambda_1$ and let $\mu$ be the partition after deleting the first row. By (5) of the main note, the first-row contribution is

$$\Psi_{\lambda,1}=\sum_{i=0}^r(-1)^i w^{*}_{r-i} f^{\mu/(1^i)},\qquad
w_j^*=\sum_{\substack{2\le\ell\le n-W\\ \ell\ {\rm even}}}\ell\,2^{-\ell}\binom\ell j.$$

**Away from the midpoint, $r\le n/2-W$.** The infinite weights $w_j=2j+1+(-1)^j(2j-1)/3^{j+2}$ have adjacent gaps greater than one. Uniformly in $j\le r$ the discarded tail is $o(1)$. For $n-W<\ell\le 2n$ a binomial tail bound gives

$$2^{-\ell}\binom\ell j\le\exp(-(\ell-2j)^2/(2\ell))\le\exp(-W^2/(4n)).$$

For $\ell>2n$ use $e^{-\ell/8}$. Multiply each estimate by $\ell$ and sum over its range. Thus $w_j^*$ is still increasing on the needed interval. Since $f^{\mu/(1^i)}$ is nonincreasing in $i$, we have $\Psi_{\lambda,1}\ge0$.

**Middle range, $|r-n/2|\le W$.** From $w_j^*\le w_j$, we get $|\Psi_{\lambda,1}|\le O(n^2)f^\mu$. Write $h=\lambda_1=n-r\ge n/3$. The hook-length formula gives

$$\frac{f^\mu}{f^\lambda}
=\binom nr^{-1}\prod_{j=1}^h\left(1+\frac{\mu'_j}{h-j+1}\right)
\le \binom nr^{-1}\exp\left(\frac rh\sum_{j=1}^h\frac1j\right).$$

The last step is the rearrangement inequality for oppositely ordered sequences, padding missing column lengths by zero.

Write $H(t)=-t\log t-(1-t)\log(1-t)$ with natural logarithms. The binomial distribution attains its maximum at its mean when that mean is integral. Using also $\log u\le u-1$, we get

$$\binom nr\ge\frac{e^{nH(r/n)}}{n+1},\qquad
\log2-H(t)\le(2t-1)^2.$$

Throughout this range, $|\Psi_{\lambda,1}|/f^\lambda$ is at most $2^{-n}\exp(4W^2/n+O(\log n))$. The whole range lies in $M\ge n/3$. Multiplying by (Q6) bounds the expected negative part here by $2^{-n}e^{-\Omega(\sqrt n)}$.

## 6. The other ribbons

Consider a valid removal of length $c=n-\ell\ge W$ with remaining shape $\tau$, starting in row $i$. Two cases remain.

* $i\ge2$.
* $i=1$ and $\lambda_1<n/2-W$.

We prove term by term that

$$2^c\,f^\tau/f^\lambda\le e^{-\Omega_A(\sqrt n)}.\tag{Q8}$$

Subtracting $c$ from $\lambda_i-i$ gives three kinds of moves. Two nonnegative endpoints shorten one arm. Two negative endpoints shorten one leg. A sign change removes an arm and a leg together, as seen from the missing positions $\{-\beta_j\}$ in Section 2.

### 6.1 Shortening one arm or leg

For an arm $u=a_i$, equation (Q3) gives

$$\frac{f^\tau}{f^\lambda}
=\frac{(u)_c}{(n)_c}\prod_{j\ne i}\frac{|u-c-a_j|}{|u-a_j|}
\prod_j\frac{u+b_j+1}{u-c+b_j+1}.\tag{Q9}$$

Interchange $a,b$ for a leg. In either case $u\le n/2$. For an arm, $\lambda_i\le n/2$ when $i\ge2$, and the first-row case is covered by the restriction above. For a leg, in A we have $\lambda'_1\le\lambda_1$ and $\lambda'_1+\lambda_1\le n+1$, hence $b_1\le(n-1)/2$. In B we have $\lambda'_1<n/8$.

Consequently,

$$2^c\frac{(u)_c}{(n)_c}
\le\prod_{t=0}^{c-1}\left(1-\frac{t}{n-t}\right)
\le e^{-c(c-1)/(2n)}.$$

If $u\le n/4$ we also have $2^{-c}$ as an upper bound. The two products in (Q9) have at most $2\sqrt n$ factors in total, each at most $2n$. This crude estimate suffices for $u\le n/4$ or $c\ge n/10$, since $W\gg\sqrt n\log n$.

It remains to handle $u>n/4$ and $c<n/10$. At most eight coordinates of the same type as $u$ have length at least $n/8$. Allow a factor $2n$ for each. All shorter coordinates of that type lie below $u-c$ and contribute ratios at most one. The product for the opposite type is at most $(1+7c/n)^{\sqrt n}$. The logarithm of the correction is therefore at most $O(\log n+c/\sqrt n)=o(c^2/n)$, proving (Q8).

### 6.2 Removing an arm and a leg together

If the disappearing lengths are $a,b$, then $c=a+b+1$. Delete these two coordinates in (Q3) to obtain

$$\frac{f^\tau}{f^\lambda}=
\frac{c\,a!\,b!}{(n)_c}
\prod_{u\in\{a_i\}\setminus\{a\}}\frac{u+b+1}{|u-a|}
\prod_{v\in\{b_i\}\setminus\{b\}}\frac{a+v+1}{|v-b|}
\le\frac{(2n)^{2\sqrt n}}{\binom nc\binom{c-1}a}.$$

For $c\le 2n/3$, the function $H(t)/t$ is decreasing and $H(2/3)/(2/3)>\log 2$. Thus $\binom nc\ge 2^c e^{\Omega(c)}/(n+1)$, which absorbs the numerator.

For $i\ge2$ the ribbon misses the first row, hence $c\le n-\lambda_1$. In A we also have $c\le 2\lambda_1$, so $c\le2n/3$. In B the first bound suffices if $\lambda_1\ge n/3$. Otherwise $c\le\lambda_1+\lambda'_1-1<2n/3$.

Finally $c>2n/3$ forces $i=1$ and $\lambda_1<n/2-W$, giving $a,b\le n/2-W$. Set $s=n-c$. Then $2W-1\le s<n/3$ and $|a-b|\le s+1$. It follows that

$$\log\binom ns\ge s\log(n/s)\ge s\log 3,\qquad
\log\frac{2^c}{\binom{c-1}a}
\le O(\log n)+\frac{(s+1)^2}{c-1}
\le O(\log n)+(1/2+o(1))s.$$

Since $s\gg\sqrt n\log n$, (Q8) holds here as well.

## 7. Conclusion

After normalization by $f^\lambda$, each remaining ribbon in (Q7) contributes absolute value $\ell\,2^{-n}(2^c f^\tau/f^\lambda)$. There are at most $n$ choices each of length and starting row. By (Q8) their total is at most $2^{-n}e^{-\Omega_A(\sqrt n)}$. Adding the middle range of Section 5 and the exceptional-set error, (Q1) gives

$$0=\mathbb E_\Pi\,\Psi_\lambda/f^\lambda
\ge p/2-2^{-n}e^{-\Omega_A(\sqrt n)}.$$

This proves the theorem. Only the designated parity of cycle lengths was used. The [finite checker](verify_birkhoff.py) checks the dimension ratios for all three types of removal, the first-row contribution and character orthogonality. The [series checker](check_characters.py) checks (Q5) by formal power series. The constants have not been optimized. Finite samples cannot establish the asymptotic estimates.
