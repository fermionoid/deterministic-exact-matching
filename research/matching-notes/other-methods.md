# A cut lemma, an exact repair step and a budgeted variant

This note records two further lines of work. Sections 1 and 2 isolate arguments that can be checked here. Sections 3 and 4 summarize the estimates developed in the [algorithm guide](algorithm-guide.md) and its linked manuscripts. None of these estimates is used in the [prime pinning proposal](prime-pins.md).

## 1. A cut measured by perfect matchings

For an even-order multigraph with at least one perfect matching, let $n\ge2$ and $\ell=\lceil\log_2(n+2)\rceil$. The [matching porosity](https://www.sciencedirect.com/science/article/pii/S0095895623000783) of a shore $S$ is

$$\mu(S)=\max_{M\ \mathrm{perfect}}|M\cap\delta(S)|.$$

**Lemma.** Given an integer $h\ge1$, in time polynomial in the input length and $h$, one can deterministically find either

* a nonempty shore $S$ of size at most $n/2$ with $\mu(S)<|S|/h$, or
* a list of at most $2^{20}h^3\ell^3$ perfect matchings whose multiset union $F$ satisfies $|\delta_F(S)|\ge\min(|S|,n-|S|)/2$ for all $S$.

Expansion here counts multiplicity and is unnormalized. The two outputs need not be mutually exclusive. The averaging idea is related to the [cut-matching game](https://cs.uwaterloo.ca/~lapchi/cs860-2025/ASGT.pdf#page=249).

**Scalar step.** Given a rational mean-zero column $u$, test all nonempty prefixes through size $n/2$ in both sorted orders by ordinary maximum-weight perfect matching. Return a qualifying shore if found. Otherwise put

$$E=\max_{M\ \mathrm{perfect}}\sum_{ab\in M}(u_a-u_b)^2.$$

In descending order take $i\le n/2$ and $j=i+\lceil i/(2h)\rceil$. A maximizing matching for the $i$-prefix crosses it at least $i/h$ times. At most $j-i-1$ outside endpoints occur before $j$, so $u_i-u_j\le\sqrt{2hE/i}$. Jump repeatedly from $i$ to $j$ until past the middle. The bounds decrease geometrically with ratio at most $(1+1/(2h))^{-1/2}$. For any median $m$ this gives $u_i-m\le8h\sqrt{2hE/i}$. Apply the reverse order to the other half. Squaring and summing and using that the mean minimizes the squared deviations gives

$$\|u\|^2\le512h^3\ell E.$$

**Vector step.** Start with $P=I$, let $J$ have all entries $1/n$, write $v_i$ for row $i$ of $P-J$ and $\Phi=\sum_i\|v_i\|^2$. While $\Phi\ge1/16$, put $k=4\ell$. For independent uniform signs $s$, write $u=(P-J)s$. The expectation of $\|u\|^2$ is $\Phi$. The moment bound $\mathbb E(ws)^{2k}\le(2k)^k\|w\|^{2k}$ follows by pairing equal indices in the expansion. Only even multiplicities survive. The expectation of

$$
\frac{\|u\|^2}{\Phi}-
 n\sum_{a<b,\ v_a\ne v_b}
 \frac{(u_a-u_b)^{2k}}{(8k)^k\|v_a-v_b\|^{2k}}
$$

exceeds $1/2$, since the expected penalty is at most $n\binom n2 4^{-k}$. Fix signs one at a time without lowering the conditional expectation. Moments through $2k$ are computed by binomial convolution, setting odd moments of each unfixed sign to zero. The first term is at most $n$. Hence $\|u\|^2\ge\Phi/2$ and $(u_a-u_b)^2\le8k\|v_a-v_b\|^2$ for every pair. The vector has mean zero since $P$ remains doubly stochastic.

If the scalar step gives no shore, take a matching attaining $E$, with permutation matrix $Y$ exchanging mates. Append it and replace $P$ by $(I+Y)P/2$. The decrease in $\Phi$ is

$$
\tfrac12\sum_{ab\in Y}\|v_a-v_b\|^2
\ge E/(16k)\ge \Phi/(2^{16}h^3\ell^2).
$$

The initial potential is less than $n$, giving the claimed iteration bound. Entries of $P$ have power-of-two denominators with exponent at most the iteration count. Using the additional denominator $n$ for $J$ and moments only up to $2k$ needs polynomial bit length, including sums of polynomially many rational terms. Common denominators clear the weights in each matching call.

For an indicator $a$ of a shore of size at most $n/2$, the final $a^\top P a$ is at most $|S|^2/n+\sqrt\Phi\,|S|\le3|S|/4$. Start with $a$ and apply the averaging matrices in order. Coordinates stay in $[0,1]$. Each round decreases mass on $S$ by at most half the number of crossing matching edges. The sum of the crossing counts is at least $|S|/2$. Taking complements completes the proof.

## 2. Postponing the choice of modulus

Here is the exact repair step of the expanding case. Write $w$ for red count and $r$ for the target. Suppose a reference matching $X$ satisfies $J\le r-w(X)\le J+R$ for positive integers $J,R$. Suppose we have $4J+2R+2$ vertex-disjoint alternating cycles for $X$ with the same positive gain $u$. Only now select the modulus $u$. Suppose also that **whenever** residue $r\bmod u$ is attainable, it is attainable by a matching $Y$ with $|Y\setminus X|\le J$.

Search all such neighbors for the residue. Failure excludes the target by the proximity assumption. Otherwise $0\le r-w(Y)\le2J+R$ and $u$ divides this difference. At most $2J$ vertices changed partners or incident edge IDs. At least $2J+2R+2$ cycles are untouched, enough to flip $(r-w(Y))/u$ of them in $Y$. This gives a genuine target matching. The expensive part is obtaining the cycles and proving a usable proximity radius.

## 3. Scope of the subexponential calculation

The longer draft aims for $2^{O(N^{442/443}\log^3(N+2))}\operatorname{poly}(P)$ bit time for $N$ vertices and explicit input length $P$. [Goel's preprint](https://arxiv.org/abs/2612.04427) gives an asymptotically smaller bound using permanent circuit lower bounds. The question here is whether the matching-based route can dispense with that machinery.

At a subproblem of size $n$, take $h=\max(1,\lfloor n^{1/443}/\ell^2\rfloor)$. For the small shore of size $s$, enumerate each crossing matching of size at most $\mu(S)$ and delete its endpoints. Add the red counts from the two sides and the crossing matching. Retaining a single edge per color and endpoint pair suffices for this computation. The branching cost is $n^{O(s/h)}$, the child sizes sum to at most $n$, and each is at most $n-s$.

The claimed expanding-case cost is $n^{O(1+n/h)}$. The steps developed in the [longer argument](archive/porosity_algorithm.md) include the pruning of reserved pairs, short augmentations after odd-set contraction, the proximity bound in Section 2 and the threshold calculation. Near each extreme the route uses the fixed-edge argument of [El Maalouly et al., Theorem 9](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/LIPIcs.ESA.2025.19/LIPIcs.ESA.2025.19.pdf#page=8). None of these searches has a constant bound on the number of guessed edges in arbitrary graphs.

Conditionally on that expanding-case cost, set $s_i=n_i$ for a final expanding node. Along any recursion path,

$$\sum_i s_i/h_i\le 2\lceil\log_2(N+2)\rceil^2\int_0^N x^{-1/443}\,dx.$$

To count all nodes even when $\mu(S)=0$, give each node its size divided by the product of its ancestors' numbers of crossing choices. At each depth total mass is at most $N$, and depth is at most $N$. This yields the stated exponent. In the earlier small-instance checks all 6,457 expanding calls on the 4,278 test graphs used the subset fallback. They give no evidence of a practical speedup. See [the solver](archive/porosity.py), [small-instance checks](archive/check_porosity.py) and [algorithm guide, §3.4](algorithm-guide.md) for the implementation and its limits.

## 4. One budget held exactly

The separate budget problem assigns signed rational costs $x$ and profits $y$ to edges. Given rational $b$ and $\tau>0$, let $R$ be the difference between the largest and smallest profits over **all** perfect matchings. The proposed guarantee is to detect infeasibility or return a perfect matching $W$ with

$$x(W)\le b,\qquad y(W)\ge\max_{x(M)\le b}y(M)-\tau$$

in $P^{O((1+R/\tau)^{28})}$ bit time. When $R\le\tau$ ordinary cost minimization suffices. Otherwise the proposed proof normalizes by $R$, builds two successive compressions for the two profit signs and expands in reverse order. Each compression uses one joint budget for the fractional choices at a center. Rounding each branch separately can spend the allowed cost more than once. The open review points here are preservation of the relevant optimum under the two compressions and the combined error bound. The [proof manuscript](archive/hard_budget.md) develops those steps. The [budget experiments](algorithm-guide.md) cover components of the argument.

For an application, give each edge an independent integer interval $[l_e,u_e]$. Write $R_l,R_u$ for the respective spans over perfect matchings. Given a target $r$ and fixed rational $\alpha>0$, assume there is a feasible matching with slack at least $\alpha R_u$ at the upper end. Use costs $l$, budget $r$, profits $u$ and tolerance $\alpha R_u$ when $R_u>0$. The proposed guarantee then finds a matching whose interval contains $r$. If $R_u=0$, check the common upper endpoint and minimize $l$. The lower-slack case follows by negating and exchanging endpoints. Consecutive integer intervals add without gaps. In every case one can check the returned interval directly. Without the slack promise failure of this approach is inconclusive. With singleton weights one would in general need error below one, and the exponent could grow. For the related optimization question see [Dürr et al., conclusion](https://arxiv.org/pdf/2307.02205#page=20).
