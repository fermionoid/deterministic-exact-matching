# One cycle, two hubs and two matching decompositions that resist local changes

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[Illustrated proof](output/pdf/unbounded.pdf) · [TeX](unbounded.tex) · [80-edge table for a simple 5-regular graph](degree-five.csv) · [Enumeration](verify_toric.py)

This side result arose while studying [Deterministic Exact Matching](https://chaoxu.prof/pages/open-problems.html). Section 4 identifies the encoding strategy that it rules out. No priority claim is made.

## 1. A cycle at the core

Fix $d\ge3$, with indices modulo $d$. The graph $G_d$ has $2d+2$ vertices $a_i,b_i,x,y$ and edges

$$a_i a_{i+1},\quad a_i b_i,\quad xb_i,\quad yb_i\qquad(0\le i<d).$$

In any perfect matching, $x,y$ select two different $b$ vertices. Each remaining $b$ must match its own $a$. The last two $a$ vertices must be consecutive on the cycle. Thus there are exactly $2d$ perfect matchings. Write $P_i^+$ for the matching choosing $a_i a_{i+1},xb_i,yb_{i+1}$ and $P_i^-$ for the one exchanging the hubs. As incidence vectors they satisfy

$$\sum_i P_i^+=\sum_i P_i^-=m.$$

Each side uses every $a_i b_i$ exactly $d-2$ times and every other edge once. In any integer relation $\sum_i(u_iP_i^++v_iP_i^-)=0$, the coordinates of $a_i a_{i+1}$ and $xb_i$ give

$$u_i+v_i=0,\qquad u_i+v_{i-1}=0.$$

All $u_i$ are therefore equal and all $v_i$ their negatives. In any decomposition of $m$ the multiplicities of $P_i^+,P_i^-$ must be $1-t,t$ with $t=0$ or $1$. These two decompositions have no perfect matching in common.

One can also orient each cycle edge from the end assigned to $x$ toward the end assigned to $y$. Every vertex has outdegree one, so the whole cycle runs clockwise or counterclockwise. The direction of a single edge fixes all others.

## 2. Arbitrarily many color classes must change at once

[Asratian and Casselgren, Problem 1.4](https://arxiv.org/pdf/2512.01614v1#page=3) asks for an absolute bound on the number of color classes that must change in one step when reconfiguring proper edge colorings using the optimal number of colors. Under the [definition on page 2](https://arxiv.org/pdf/2512.01614v1#page=2), a label changes when its edge set changes.

**Theorem.** For every $d\ge3$ there is a connected simple $d$-regular graph $H_d$ with $\chi'_{\rm trans}(H_d)=\chi'(H_d)=d$. This gives a negative answer to the question. For $d\ge5$ it also contradicts the proposed upper bound of four changed classes in [Asratian's 1998 conjecture](https://doi.org/10.1006/jctb.1998.1838).

Replace each $a_i b_i$ by $d-2$ parallel copies to obtain a $d$-regular multigraph $B_d$. Every proper $d$-edge-coloring partitions the graph into $d$ perfect matchings. After forgetting copy identities this must give one of the two decompositions of Section 1. Conversely, distributing the copies extends either decomposition to a coloring. Preserving even one color class preserves the orientation.

To remove parallel edges let $q$ be the least odd integer at least $d$. Replace each $a_i$ by $q$ vertices indexed by $\mathbb Z/q\mathbb Z$. Attach its $d$ external edges at ports $0,\ldots,d-1$ separately. Put in the internal matchings

$$F_j=\{\{j-t,j+t\}:1\le t\le(q-1)/2\},\quad 0\le j<d.$$

Each $F_j$ misses exactly $j$. Its edges have midpoint $j$ modulo $q$, so the matchings are edge-disjoint. Ports have internal degree $d-1$ and all other vertices have internal degree $d$. The minimum internal degree is at least $(q-1)/2$, guaranteeing connectivity. The resulting simple graph has $dq+d+2$ vertices.

Give $F_j$ the color of the external edge at port $j$ to extend any original coloring. Conversely, every color class is a perfect matching and crosses the boundary of this odd cluster an odd number of times. There are only $d$ boundary edges, so each color crosses exactly once. Contraction gives a proper coloring of the multigraph. Preserving an entire class preserves the contracted orientation. Moving between opposite orientations therefore requires some step changing all $d$ classes. Replacing the whole coloring in one step gives the matching upper bound.

There is no constant bound for planar multigraphs either. Deleting $y$ from $B_d$ leaves $d^2$ edges on $2d+1$ vertices. Each color class has at most $d$ edges, hence exactly $d$. Each covers $x$ and all $a_i$, missing one $b_i$. Each $b_i$ misses exactly one color, so the coloring extends uniquely to $B_d$. This planar example allows parallel edges.

## 3. Toric ideals of matching polytopes

Give each matching $M$ a variable $Z_M$. Over any field take the kernel of $Z_M\mapsto s\prod_{e\in M}t_e$. Denote it by $I_{\rm PM}$ for perfect matchings and $I_{\rm M}$ for all matchings. Write $\omega$ for the maximum degree in a minimal homogeneous generating set.

The integer relation of Section 1 shows that $I_{\rm PM}(G_d)$ is principal with generator

$$\prod_i Z_{P_i^+}-\prod_i Z_{P_i^-}.$$

Group monomials by their images. The kernel is spanned by binomials whose two monomials have equal image. After canceling common factors, the terms of any such nonzero binomial are equal powers of the respective displayed monomials. Their difference is divisible by the generator.

Even when all matchings are allowed, the fiber of multidegree $(d,m)$ still contains just the two displayed terms. Each vertex has degree $d$ in $m$, so each of the $d$ matching factors must cover it. The two monomials are coprime. A lower-degree binomial of equal images multiplied by a positive-degree monomial cannot give a nonzero difference in this fiber. Hence $\omega(I_{\rm PM}(G_d))=d$ and $\omega(I_{\rm M}(G_d))\ge d$. This contradicts [Conjectures 1.5 and 1.6 of Mori et al.](https://arxiv.org/pdf/2501.19209v3#page=2).

Two strengthenings follow.

* Delete $y$ and consider size-$d$ matchings covering $x$ and every $a_i$. Exactly one $b_i$ is missed, and the missing coordinate $yb_i$ can be reconstructed as $1-\deg_M(b_i)$. Equal-image relations and the two-term fiber survive. The size condition is automatic in the fiber because the total is $d^2$ and each matching has at most $d$ edges. Embed the graph in $K_n$ with zero multiplicity on all added edges. For $n\ge7$ this yields $\omega(I_{\rm M}(K_n))\ge\lfloor(n-1)/2\rfloor$, contradicting [Conjecture 6.5](https://arxiv.org/pdf/2501.19209v3#page=11).
* Replace the remaining $x$ by a path on $2d-1$ vertices. Attach the $b_i$ in order to the odd positions, numbered from 1. In a matching of size $2d-1$ covering all path vertices and all $a_i$, every even position needs an internal partner. Exactly one odd position connects externally and the internal matching is unique. Path-edge coordinates are linear sums of external choices. Thus $\omega(I_{\rm M})$ remains unbounded even for planar simple graphs of pathwidth at most three and maximum degree three. The path decomposition is on page 3 of the PDF. Replacing both hubs also gives a maximum-degree-three version for perfect matchings, without a planarity claim.

## 4. A limitation for Exact Matching

Even three gain magnitudes may prevent recoding by bounded integer vector weights. On $G_d$ set $w(xb_i)=i$, $w(a_i a_{i+1})=d-1-i$ and all other weights to zero. Then

$$w(P_i^+)=d-1,\quad w(P_i^-)=d\ (i<d-1),\quad w(P_{d-1}^-)=0.$$

Each pair $P_i^+,P_i^-$ differs by a four-cycle. The pair $P_0^-,P_{d-1}^-$ differs by an eight-cycle. Thus the nonzero absolute gains of single flips are exactly $1,d-1,d$. Replace an edge of weight $h\ge1$ by a private path of length $2h-1$ with odd positions red and even positions blue. Color zero-weight edges blue. The two states use the odd or the even positions according to whether the original edge is chosen. This gives a bijection of perfect matchings preserving single flips and the relation of Section 1.

Suppose $w(M)=c+\lambda W(M)$, with $W$ affine on incidence vectors, integer-valued in dimension $k$ on all matchings and $\lambda$ a real linear functional. If every single-cycle flip changes each coordinate by at most $D$ in absolute value, then

$$d-1\le k\,k!\,D^k.$$

Indeed let $v_i=W(P_i^-)-W(P_i^+)$. Their sum is zero. The first $d-1$ have $\lambda$-value 1 and the last has value $-(d-1)$. Choose a basis of rank $r$ among the first vectors and express the last in it by Cramer's rule on a nonsingular $r$-row minor. The denominator is a nonzero integer, so each coefficient has magnitude at most $r!D^r$. Apply $\lambda$ to get the bound.

This also rules out repairing a four-term relation test by increasing the length to any larger fixed constant. Let $\phi(1)=0,\ \phi(d-1)=\phi(d)=1$ and extend by oddness. If $a+(d-1)b+dc=0$ and $|a|+|b|+|c|<d$, then $d|b+c|=|b-a|<d$, giving $b+c=0$. All these short relations survive, yet the induced matching function is zero at $P_{d-1}^-$ and one everywhere else. It violates the relation in Section 1.

**Scope.** These graphs have only $2d$ perfect matchings and can be solved by enumeration. The lower bound applies to this encoding strategy. It gives no general running-time lower bound for Exact Matching.

## 5. Reproduction

The proof applies to all $d\ge3$. Run the following finite check from this directory.

~~~bash
python3 -B verify_toric.py --csv degree-five.csv
~~~

The Python standard-library script checks all core perfect matchings for $d=3,\ldots,12$, the two simple-graph colorings, contracted classes, the specified face of the planar subgraph, path decompositions and actual single-cycle gains after subdivision. Dynamic programming enumerates the core fiber through $d=10$ and the planar subgraph fiber through $d=8$. It does not enumerate every coloring of the expanded graph. The odd-cut argument covers arbitrary colorings.

In the edge table both color columns start at zero. The vertex $b_i$ has number $i$, the hubs $x,y$ have numbers $5,6$ and port $j$ of cluster $i$ has number $7+5i+j$. Both colorings use all five colors at every vertex. They can agree on individual edges but share no entire color class.

To rebuild the illustrated note, run `python3 -B draw_figures.py` with ReportLab, followed by `tectonic -o output/pdf unbounded.tex` with the full font bundle.
