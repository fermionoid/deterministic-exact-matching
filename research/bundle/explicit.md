# An explicit small alphabet when the number of primitive trades is bounded

**Research draft for independent review.** This note complements the [alphabet threshold](palette.md). It gives a deterministic construction under an additional hypothesis. It does not settle [Chao Xu's general question](https://chaoxu.prof/pages/open-problems.html). Developed with Codex for @fermionoid. This proof has not been formalized in Lean.

## 1. Statement

Use $N$ vertices and index the $M$ possible edge positions from zero. For simple graphs take all unordered pairs. For two-colour multigraphs discard loops, keep one copy per pair and colour for decision, and take the two coloured positions per pair. In either convention $M=O(N^2)$. We use a prescribed exact integer red count.

The symmetric difference of two target matchings splits into disjoint alternating cycles. Orient each cycle from the first matching to the second. Its gain is the change in the red count. Call a nonempty collection of these cycles a **primitive trade** if its gains sum to zero and no proper nonempty subcollection has sum zero. Count distinct signed edge difference vectors, identifying opposite vectors. A possible gain of zero on one cycle makes that cycle alone primitive. Joint moves are necessary when several nonzero gains cancel.

**Theorem.** Given only $N$ and a bound $L\ge1$ on the number of different primitive trades, one can deterministically list, in time polynomial in $N+L$, tables of positive integer multipliers such that

* some table gives a nonzero signed target coefficient whenever a solution exists,
* each table uses at most $O(\log(N+2)+\sqrt{L/\log(N+2)})$ different numerical values of polynomial bit length, and
* the same list works for every input satisfying the bound, without discovering the trades.

Thus when $L=O(N)$ the alphabet order matches the lower bound in [§6 of the general calculation](palette.md#6-the-lower-bound-from-disjoint-squares). In fact each all-blue union of $N/4$ independent squares from that lower bound has $2^{N/4}$ solutions and only $N/4$ primitive trades. The lower bound applies even to nonuniform tables. This construction is uniform but its polynomial exponent is large.

A much simpler construction already gives polynomial decision under the trade bound if the alphabet is unrestricted. Assign position $i$ the price $t^i$ reduced modulo a prime larger than $LM+M$, trying every field element $t$. A nonzero trade polynomial has at most $M-1$ roots. The point of the argument below is to shrink the number of distinct prices, attaining the threshold on the linear-trade class.

## 2. Reducing the problem to simultaneous comparisons

Take any at most $L$ unknown vectors $\sigma$ of length $M$ with entries $0,1,-1$ and support size at least three. In the matching application the minimum support size is four. Even a two-edge alternating cycle using parallel copies has nonzero gain after removing same-colour duplicates, so cannot by itself be a trade.

A colouring of positions **separates** a vector if its entries have nonzero integer sum in at least one colour. Here the colours are auxiliary labels, independent of the red and blue input colours. Refinement preserves separation. We construct a polynomial list of colourings, one of which separates every vector at once. The list depends only on $M,L$.

For clarity assume $N\ge4$ and put $k=\lceil\log_2(M+2)\rceil$. Take an odd prime $p$ with

$$
p\ge\max\{3,k,\sqrt{3L/k}\}, \qquad
p=O(k+\sqrt{L/k}).
$$

All finite fields used below have polynomial size in $M+L$. Primes of the specified sizes can be found by trial division and the factor-two prime bound. For extension fields one may enumerate monic polynomials of the required degree and test irreducibility by trial division by lower-degree monic polynomials up to half that degree. Thus this argument only needs polynomial, not fast, finite field construction.

## 3. A first partition leaving at most k failures

Choose an extension $K$ of the field with $p$ elements of the least degree giving $|K|>4Mp^2$. For each $x,y$ in $K$ and each base-field linear functional $\lambda$ on $K^2$, use the $p$-colour map

$$
i\longmapsto \lambda(x^i,y^i).
$$

All $|K|^4$ choices form an explicit list. Interpret zeroth powers as one. For any fixed $\sigma$, let $P(T)=\sum_i\sigma_i T^i$ over the base field. Failure of separation implies that the two moments

$$
\sum_i \sigma_i \lambda(x^i,y^i),\qquad
\sum_i \sigma_i \lambda(x^i,y^i)^2
$$

both vanish.

**Why the second moment adds a condition.** Consider

$$
R(X,Y)=P(Y)^2P(X^2)-2P(X)P(Y)P(XY)+P(X)^2P(Y^2).
$$

It is a nonzero polynomial. Remove the leading power at the origin and normalize its coefficient, writing $P(T)=aT^b F(T)$ with $F=1+U$. This extracts the factor $a^3(XY)^{2b}$ from $R$. For $F$, substitution of $X=0$ gives $U(Y)^2+U(Y^2)$. Let $j<l$ be the two smallest exponents present in $U$, which exist by the support assumption. The coefficient at $j+l$ is twice the product of their coefficients. A term of $U(Y^2)$ at that degree would require an exponent strictly between $j$ and $l$. The characteristic is odd, proving the claim.

The total degree of $R$ is less than $4M$. By the polynomial root bound, a uniform pair $x,y$ has $R(x,y)=0$ with probability below $1/p^2$. Otherwise $(P(x),P(y))$ is nonzero. The first moment is a nonzero linear form in the coordinates of $\lambda$, so its zeros form a hyperplane of relative size $1/p$.

On this hyperplane the second moment is a nonzero polynomial of degree at most two. To check this, allow the coordinates of the functional in a base-field basis to take values in $K$. The $K$-valued base-linear functional

$$
(u,v)\longmapsto P(y)u-P(x)v
$$

lies on the first hyperplane and makes the second moment equal to $R(x,y)\ne0$. A polynomial identically zero on the parametrized hyperplane over the base field would still be the zero polynomial after extending coefficients. This argument concerns polynomial identities, so no assumption about density of finite-field points is needed. The root bound on the base-field hyperplane now gives conditional probability at most $2/p$.

The failure probability for a given vector is therefore at most $3/p^2$. The expected number of failures is at most $3L/p^2\le k$. Some member of the explicit list leaves at most $k$ failures. It remains to repair those failures without knowing where they are.

## 4. A small family for binary linear constraints

We use [Construction 3 of Alon, Goldreich, Håstad and Peralta](https://johanhastad.se/almostindep.pdf#page=10). Here is the direct linear-algebra argument for the property needed below.

For $D$ bit positions, one can explicitly list polynomially many strings meeting every consistent system of at most $k$ binary linear equations, when $D$ is polynomial and $k=O(\log M)$. Take a binary extension field $H$ of size greater than $D2^k$, using the least sufficient extension degree. Enumerate all $z$ in $H$ and all binary linear functionals $b$ on $H$, and output bits $b(z^i)$ for $0\le i<D$.

Indeed take a basis of the constraint rows. Each nonzero binary sum of those rows is a nonzero polynomial of degree less than $D$ on substituting $1,z,\ldots,z^{D-1}$. Avoid their fewer than $D2^k$ roots in total. The evaluated basis rows are then linearly independent over the binary field. A functional can prescribe the desired outcome on them, and consistency gives all other equations. The number of strings is at most $|H|^2$.

## 5. Distributing extra labels without multiplying the alphabet by k

Fix a first partition with at most $k$ failures. Assign each failed vector to any one primary bucket in which its support is nonempty. Let $t_i$ be the number assigned to bucket $i$. We only know $\sum_i t_i\le k$. The assignments and the $t_i$ are used in the proof, never as input to the construction.

We first enumerate capacity vectors of positive integers $c_i$ of total at most $2p+k$ such that **some** vector has $c_i\ge1+t_i$ for every $i$ simultaneously.

Use $p$ rows of $k$ bits. Let $c_i$ be one plus the length of the initial run of ones in row $i$. Keep only strings for which the total capacity is at most $2p+k$. Use the family of §4 with $D=pk$ positions, increasing the field size to exceed $pD2^{2k}$.

To prove coverage, prescribe the first $t_i$ bits of every row to be one. For each row separately consider the union of these at most $k$ prescribed positions with the entire row. Each union has size at most $2k$. The larger field allows a single $z$ making the powers at the positions of **each** union independent. Indeed the total number of forbidden roots over all $p$ unions is less than $pD2^{2k}$. Conditional on the prescribed ones, a uniformly chosen linear functional gives independent fair remaining bits within each individual row. The expected extra run after the prescribed prefix is at most one. Thus the expected total capacity is at most $2p+\sum_i t_i$, and some admissible functional survives the cutoff. Independence between distinct rows is not needed.

Now refine bucket $i$ by $r_i=\lceil\log_2 c_i\rceil$ bits, allocating $2^{r_i}$ different labels within it. The total number of labels is at most $2\sum_i c_i\le4p+2k$.

For every failed vector assigned to this bucket, consider its nonempty restricted support. A choice of one bit on each position gives odd parity on at least half the current supports for some choice of the bit vector, by averaging. Repeat on the remaining supports. Since $2^{r_i}>t_i$, every assigned support has odd parity in at least one bit position. For each support choose just one such bit. This produces **at most $k$ consistent binary linear equations in total**, one per failed vector, even when their supports overlap or are linearly dependent. The family of §4 on $M\lceil\log_2(k+1)\rceil$ positions realizes them simultaneously.

If a failed vector still had integer sum zero in every refined bucket, every refined bucket would contain an even number of its nonzero entries. The union of sub-buckets with a specified refinement bit equal to one would then also contain an even number. This contradicts the chosen parity. All failures have been repaired and prior separations persist.

## 6. From labels to a Pfaffian test

Enumerate the Cartesian product of the three lists above. No feasibility oracle is used. For each refined colouring give its $D'\le4p+2k$ labels distinct indices $0,\ldots,D'-1$. Take a prime $q$ greater than both $M$ and $L(4p+2k)$. Try all $t$ in that prime field. For an edge in auxiliary class $j$ assign the integer price $a_e$ equal to the least nonnegative representative of $t^j$ modulo $q$.

For a separated vector, the polynomial $\sum_i\sigma_i t^{j(i)}$ is nonzero modulo $q$, since every coefficient has magnitude at most $M$. At most $D'-1$ field elements are roots. By the choice of $q$ one trial separates every trade in total price simultaneously. These prices are polynomially bounded, and the number of distinct prices never exceeds $D'$.

If a target matching exists, its cheapest representative is unique for this trial. Otherwise take two distinct minima and partition their difference into primitive trades by successively taking minimal zero-sum subcollections. Applying any one of these trades to the first matching preserves the target. Its price change must be nonnegative. The sum of the changes is zero, so every change is zero, contradicting the separation.

Use multiplier $u_e=2^{a_e}$. After division by the power of two for the cheapest matching, the signed coefficient is odd. Thus a nonzero test is guaranteed. The bit length of each multiplier is at most $q$, and all list sizes and arithmetic bounds are polynomial in $M+L$. On the promised class the full list decides the problem. On an input without the promise a nonzero test remains valid but failure of the list is inconclusive.

This is a construction proof. It is not a recommendation to enumerate the Cartesian product in practice. The [basic test implementation](palette.py) evaluates one assignment and recovers a witness. It does not generate this list.

## 7. Why the promise matters

Even very simple graphs can have exponentially many primitive trades. In an all-blue complete bipartite graph with $a$ rows, fix the diagonal permutation. Every permutation consisting of a single cycle of length $a$ gives one alternating cycle against the diagonal, hence a primitive trade. There are $(a-1)!$ different choices. That graph itself is easy.

The missing step for unrestricted Exact Matching would be a uniform way to handle all inputs without enumerating a superpolynomial collection of relevant comparisons. Bounding the number of solutions is unnecessary for the proof here. Bounding this particular comparison set is sufficient and is not known to be necessary.
