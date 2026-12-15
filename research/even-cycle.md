# A finite certificate in Lean

[Lean](EvenCycle.lean) · [Runner](verify_lean.py) · [Paper, pp. 4–6](output/pdf/birkhoff.pdf) · [Birkhoff graph draft](birkhoff.md)

**Research draft awaiting independent review.** The checks cover the weighted-sum argument in the Birkhoff graph draft. The project grew out of [Problem 1 on Chao Xu’s page](https://chaoxu.prof/pages/open-problems.html). The original deterministic Exact Matching problem remains open.

The [Lean file](EvenCycle.lean) uses only Init. It proves a statement for every finite list, with a cutoff that can be chosen before seeing the list. This lets us finish the short proof without taking a diagonal subsequence. The conversion from the graph to the hypotheses of the certificate is still a paper argument.

## What the kernel checks

Let $F(0),\dots,F(r)$ be nonincreasing natural numbers, with $F$ extended arbitrarily beyond $r$. Write

$$U_{r,F}(\ell)=\sum_{i=0}^r(-1)^i\binom{\ell}{r-i}F(i),\qquad
\beta_\ell=\begin{cases}\ell\,2^{-\ell}&\ell\text{ even},\\0&\ell\text{ odd}.\end{cases}$$

* **weight_formula** proves convergence over the rationals of $\sum_{\ell<m}\beta_\ell\binom\ell j$ to $w_j=2j+1+(-1)^j(2j-1)/3^{j+2}$. The proof uses two Pascal recurrences and an elementary contraction estimate. The adjacent gap exceeds one.
* **weighted_limit** and **positive_tail** show that $\sum_{\ell<m}\beta_\ell U_{r,F}(\ell)$ tends to $\sum_{i=0}^r(-1)^i w_{r-i}F(i)$, strictly positive if $F(0)>0$. For the empty shape with one tableau the limit is $8/9$.
* **weighted_bounds** bounds the absolute value of every such partial sum by $(r+1)(r+2)F(0)$. **truncated_nonnegative** gives a sufficient condition on the truncated weights for the sign to hold.
* **finite_obstruction** says that for every $K$ there is an $N$ with the following property. For any $m\ge N$ and any finite list of triples $(r,F,q)$ as above with nonnegative rational masses $q$, if

$$\sum_{r>K}q(r+1)(r+2)F(0)\le\frac14,$$

then for at least one even $0\le\ell<m$ we have

$$1+\sum_{(r,F,q)}q\,U_{r,F}(\ell)>\frac14.$$

Here and above sums over triples count repeats. The term 1 is distinguished. Extra mass on the empty shape is allowed in the list. To see the mechanism, choose $m$ so that all weights through $K$ are within $1/4$ of their limits. Those terms are nonnegative after summation. The distinguished term alone contributes at least $8/9-1/4$, which leaves enough margin after the tail loss.

## How this applies on paper

Use the assumptions and notation leading to (7) on page 5. Fix $1<C<2$ in the density increment. For $r\le n/4$, use (2) with $2r$ pinned positions. The residual first row has no column in common with the lower shape, so, including any folding,

$$\sum_{\mu\vdash r} f^\mu X_{(n-r,\mu)}
\le 2C^{2r}/\binom{2r}r\le 2(2r+1)(C/2)^{2r}.$$

Choose $K$ so that the sum of this last bound times $(r+1)(r+2)$ for $r>K$ is at most $1/8$. Next choose $m\ge N(K)$ and keep it fixed as $n$ grows. Use the retained representatives with $\lambda_1+\lambda'_1-1\ge n-m$ and take $F(i)=f^{\mu/(1^i)}$, $q=X_\lambda$. Split off one unit at the trivial character. The masses are rational because the experiments defining the expectations have finite uniform inputs and the characters are integer valued.

For $r>n/4$ the proof of (7) with cutoff $m$ gives $O_m((r+1)(C/2)^{2r})$ for the aggregate mass times $F(0)$. Its polynomially weighted tail is below $1/8$ for large $n$. The order of choices matters. Only this second error is allowed to depend on $m$.

Now every retained shape has $\lambda_1>m$ for large $n$, so (5) gives its whole character on all the tested classes. Shapes failing the hook length condition contribute zero. The discarded long columns in the additive case give a uniform $o(1)$ by (4) and $p\ge C^{-n}$. Consequently (1) makes every tested equation at most $1/4$, contradicting the finite certificate. This proves the base below two by a finite reduction.

**Scope.** The character identities, the density argument, these tail estimates, the separate quantitative proof and the connection to matchings are outside this formalization. Type checking verifies the mathematical statements encoded in the file. Checking that the encoding matches the application remains a review task.

## Reproduce

Use Lean 4.37.0 on the executable path. From this directory run one of the following.

~~~sh
lean -DwarningAsError=true EvenCycle.lean
python3 -B verify_lean.py
python3 -B verify_lean.py --full
~~~

The script checks seven axiom reports. Its full mode additionally uses leanchecker, leanexport, leanchecker-paranoid, Lean4Lean and Nanoda from the toolchain. It writes a temporary proof export, checks it, and removes the build products. The replay uses the three standard axioms propext, Classical.choice and Quot.sound. No Mathlib checkout is needed. The checks run locally.
