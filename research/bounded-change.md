# Deterministic Exact Matching with bounded alternating-cycle gains

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[Search algorithm](cycle_step.py) · [Tests](test_cycle_step.py)

## Claim and scope

Let $w(M)=|M\cap R|$, and let $a,b$ be the minimum and maximum red counts. The symmetric difference of two perfect matchings $M,N$ splits into vertex-disjoint alternating cycles. Flipping one cycle $C$ changes the count in $M$ by

$$g_C=w(N\cap C)-w(M\cap C).$$

**Proposition 1.** If a fixed constant $D$ bounds $|g_C|$ for every such cycle, there is a deterministic polynomial-time algorithm on general graphs to decide any target $r$ and recover a witness. Cycle lengths, the independence number and the number of distinct attainable counts may all be unbounded.

The first proof only needs the bound when comparing the chosen minimum and maximum matchings to any other matching. The second gives a different complexity bound and assumes it for all pairs. Substituting the trivial $D=|V|/2$ does not give a uniform polynomial-time result. No priority claim is made.

## Searching near an extremum

We use [El Maalouly, Haslebacher, Taubner and Wulf, ESA 2025, Theorems 9–10](https://arxiv.org/pdf/2506.22619#page=8). The $\ell$-th smallest **distinct** weight can be reached by requiring at most $2(\ell-1)$ edges and then minimizing over completions. In bipartite graphs $\ell-1$ edges suffice. Negate weights to start at the maximum.

For integers $u\in[a,a+h]$, any attainable $u$ is the minimum after requiring at most $2h$ edges. One can recurse only on branches that strictly raise the lower bound. If a target matching is not optimal, it violates a constraint tight on the optimal face of the perfect matching polytope. Either it uses an edge absent from every optimum, or it crosses some odd cut at least three times while every optimum crosses it once. Require that edge in the first case or any two of those crossing edges in the second. This raises the minimum. The argument applies again after removing the endpoints of required edges.

## Proof 1. Moving in one residue class

More generally, suppose all nonzero gain magnitudes lie in a given finite set $S\subset\mathbb Z_{>0}$. For nonempty $S$ take $L=\operatorname{lcm}(S)$ and

$$H=\sum_{d\in S}(L-d).$$

In a multiset from $S$ of total greater than $H$, some $d$ occurs at least $L/d$ times. Otherwise the total is at most $\sum_{d\in S}(L/d-1)d=H$. The indicated equal terms sum to $L$. Any smaller threshold guaranteeing a subset with sum $L$ also works below.

Let $M$ have weight $x$. In going from $M$ to a minimum matching, every cycle gain is nonpositive. A positive gain would improve the minimum by the reverse flip. The signs reverse when going to a maximum. Since the cycles can be flipped separately, we have constructive implications

$$x-a>H\implies x-L\text{ is attainable},\qquad b-x>H\implies x+L\text{ is attainable}.$$

Reject targets outside $[a,b]$. If $b-r\le H$, search directly from the maximum. Otherwise search $[a,\min(a+H,r)]$ for any attainable $y\equiv r\pmod L$. If $r$ is attainable, repeatedly stepping down by $L$ proves such a $y$ exists. Conversely, from a witness at $y$ repeatedly step up by $L$, recomputing the symmetric difference with the **original maximum matching** each time. Whenever the current value is below $r$, its distance from the top is greater than $H$. The process reaches $r$ without needing to retrace a hypothetical descent.

Taking $S=\{1,\ldots,D\}$ proves Proposition 1. If $S$ is empty all matchings have the same weight. For $D=1$ the whole interval is attainable. For $D=2$ we get $L=2,H=1$, so it suffices to search within one step of the ends. Each parity that occurs fills its entire part of $[a,b]$.

**Example.** Take disjoint even cycles of arbitrary lengths, each with a difference of two red edges between the two alternating choices. Only every other count in the interval occurs. The method also applies to nonbipartite graphs under the same gain bound.

## Proof 2. Different moduli at the two ends

Suppose $D\ge2$. Choose positive integers $p,q$ so that each $1\le d\le D$ divides at least one of them. Set

$$B=\max\left\{ D(D-1),\ \left\lfloor\frac{(D-2)D(D+1)}{4}\right\rfloor+1\right\}.$$

If $r-a<(p-1)D+B$, search directly from the minimum. If $b-r<(q-1)D+B$, search from the maximum. In the remaining case seek matchings $Y,Z$ with

$$y=w(Y)\le a+(p-1)D,\quad y\equiv r\pmod p,$$

$$z=w(Z)\ge b-(q-1)D,\quad z\equiv r\pmod q.$$

**Necessity.** Given a target witness, among positive gains from a minimum to that witness choose a subset of fewest terms whose sum is $r-a$ modulo $p$. It has at most $p-1$ terms, since otherwise two prefix sums agree modulo $p$ and the intervening block can be removed. Flipping the selected cycles gives $Y$. The argument for $Z$ is symmetric.

**Sufficiency.** Use any such $Y,Z$, even if obtained independently. Let $P$ be the multiset of positive cycle gains from $Y$ to $Z$, of total $T\ge z-y\ge2B$. Ignore negative gains for now. Some $d$ occurs at least $D-1$ times, since otherwise $T\le(D-2)D(D+1)/2<2B$.

Reserve all copies of $d$. While at least $d$ other terms remain, use prefix sums modulo $d$ to remove a group of at most $d$ terms with sum a positive multiple of $d$. The unused remainder has total at most $(d-1)D\le B$. In units of $d$, the reserved copies realize every integer from zero through at least $D-1$. Each group has value between 1 and $D$ in those units. Adjoining them one at a time keeps the interval gapless. In original units, every multiple of $d$ in $[0,T-B]$ can be formed.

If $d\mid p$, the quantity $r-y$ is such a multiple because $z-r\ge B$. Flip the corresponding cycles from $Y$. If $d\mid q$, reverse cycles totaling $z-r$ from $Z$, using $r-y\ge B$. Ordinary subset-sum dynamic programming also recovers the chosen cycles.

The end searches have depth at most $h=(\max(p,q)-1)D+B$. The total time is $n^{O(h+1)}$ for a simple graph with $n=|V|$. Parallel edges may be deduplicated by endpoints and color. To choose $p,q$, include the highest power in $L$ of every prime at most $\sqrt D$ in both numbers. Then assign each larger prime in $L$ to the currently smaller product. Each $d\le D$ has at most one such larger prime factor, so one of the two numbers is divisible by $d$.

## Reproduction and limits

[cycle_step.py](cycle_step.py) implements the first proof and an exact fallback search without a promise. [test_cycle_step.py](test_cycle_step.py) compares against independent enumeration and checks the arithmetic of the second proof separately. Run `python3 -m unittest -v test_cycle_step.py` here with Python 3.10 or newer and NetworkX.

On a single long even cycle with the two alternating choices entirely red and entirely blue, the only nonzero magnitude is half the cycle length. A singleton $S$ handles that example. General inputs can have many magnitudes with no divisibility relation. Neither argument gives a polynomial bound independent of those magnitudes.
