# Why the quadratic rank exponent cannot be decreased

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[PDF](output/pdf/skew.pdf) · [TeX](skew.tex) · [Two constructions](skew.py) · [Enumeration](verify_skew.py) · [Tests](test_skew.py) · [Layered flow and rank](layered.md)

This extremal bound concerns the matching extension tests below. It gives no running-time lower bound for general Exact Matching.

## 1. Results

Use the [matching extension problem](layered.md). A bipartite graph has mandatory rows and columns with a known zero-cost perfect matching. Choose one additional row and one additional column and ask for a perfect matching on the selected vertices of total cost $d$. Costs are nonnegative integers. Write $\nu_d$ for the cost-layered flow after contracting the base matching, and $\rho_d$ for the symbolic rank of the degree-$d$ coefficient of $P(z)=E-DA^{-1}C$, with $A$ the mandatory block.

**Theorem 1.** For every sufficiently large $d$, some negative instance satisfies

$$
\rho_d=\nu_d\ge d^2\exp\big(-O(\sqrt{\log d})\big).
$$

The graph can be connected, simple, bipartite, red and blue, with maximum degree three and pathwidth at most two. Together with the [rank upper bound](layered.md) $\rho_d\le d^2$, this rules out a universal $O(d^{2-\eta})$ bound for any fixed $\eta>0$. Whether $\rho_d=o(d^2)$ always holds is a finer question.

**Theorem 2.** Suppose the undirected graph underlying the contracted internal vertices has treewidth at most $w$. On a negative instance,

$$
\rho_d\le\nu_d\le (w+1)d(d+1).
$$

If each weak component has at most $b$ vertices, a stronger bound is

$$\nu_d\le b(d+1)^2\exp(-\Omega((\log(d+1))^c))$$

for an absolute $c>0$. This allows different positive costs and arbitrary parallel edges. The weighted construction in Theorem 1 already works with $b=1$. After red and blue expansion we retain the pathwidth claim.

**Why $\rho_d\le\nu_d$.** Duplicate the mandatory block by layers. Place the degree-$j$ coefficient of the original matrix in every block from level $i$ to $i+j$. Optional rows occur only at level zero and optional columns only at level $d$. The mandatory part is block upper triangular and invertible. Convolution shows that the corresponding inverse blocks are the series coefficients of $A^{-1}$. Eliminating the mandatory part therefore yields $[z^d]P$. A nonzero minor of order $r$ gives a nonzero determinant of the layered matrix extended by those optional rows and columns, hence a matching. The [layered matching formula](layered.md) gives $\nu_d\ge r$. Copies of the same variable in different layers need not be independent.

## 2. An exact correspondence with skew corners

For $F\subseteq\{0,\ldots,L-1\}^2$ a **skew corner** is a triple

$$(x,p),\ (x,p+h),\ (x+h,q),\qquad h\ne0$$

The step $h$ may be negative and the last point may have any second coordinate. Write $s(L)$ for the maximum size of a set without such a triple.

Take $d\ge4L$. Create one internal vertex for every nonempty row $x$ of $F$ and put

$$s_x=L+x,\qquad a_x=d-s_x>d/2.$$

It has a base diagonal of cost zero and another diagonal of cost $a_x$, which becomes a positive loop upon contraction. Give every point $(x,p)$ a private optional row and column. Entry from the optional row to $x$ costs $p$. Exit from $x$ to the optional column costs $s_x-p$.

**Equivalence.** Every extension enters from the optional row of $(x,u)$ and exits at the optional column of some $(x,v)$ through the same internal vertex. The cost $s_x+u-v$ is below $d$. Exactly one positive loop at a different internal vertex $y$ is required, since each loop costs more than $d/2$. The total is $d$ precisely when

$$ y=x+u-v.$$

Since $y\ne x$, this is a skew corner beginning with $(x,v),(x,u)$. Each ordered pair for which that third row exists gives exactly one matching, regardless of the number of points in the third row.

**Flow and rank.** For every point enter on its private row, take the loop at its own internal vertex once and leave on its paired column. The cost is $d$. The internal levels used are $p$ and $p+a_x$. The first set lies below $L$, the second above $d/2$, and there are no collisions. Thus $\nu_d=|F|$.

Up to nonzero edge-variable factors, a transfer entry within one row has the form

$$
\frac{z^{s_x+u-v}}{\alpha_x+\beta_x z^{a_x}},
$$

where $\alpha_x,\beta_x$ are the diagonal variables. A degree-$d$ contribution requires taking exactly one positive term and $u=v$. Entries across rows vanish. Thus $[z^d]P$ is diagonal and nonsingular, and $\rho_d=|F|$. This still holds with every edge variable evaluated at one.

In this family the maximum of either quantity over negative instances is **exactly $s(L)$**.

## 3. From large sets to simple red and blue graphs

[Adrian Beker, Theorem 1.1 and Section 2](https://arxiv.org/pdf/2402.19169#page=3) gives $s(L)\ge L^2\exp(-O(\sqrt{\log L}))$. We recall the construction to make clear which part comes from additive combinatorics.

In $\{0,\ldots,m-1\}^r$ choose a largest class of common squared length for $x$. For each $x$ choose a largest class of common inner product $x\cdot p$ for $p$. Each partition has at most $1+r(m-1)^2$ classes. Encode vectors in base $2m$. Adding two vectors has no carries, so a skew corner gives the vector identity $x'=x+p'-p$. For $p'\ne p$ the equal inner products yield

$$\|x'\|^2=\|x\|^2+\|p'-p\|^2>\|x\|^2,$$

a contradiction. Set $r=\lfloor\sqrt{\log L}\rfloor$ and $m=\lfloor L^{1/r}/2\rfloor$. There are at least $m^{2r}/(1+r(m-1)^2)^2$ points, giving the bound. Take $L=\lfloor d/4\rfloor$ for Theorem 1.

**Red and blue expansion.** We describe the contracted graph. Expand every internal vertex into a row-column pair with a blue diagonal. Each off-diagonal arc goes from the row of its tail to the column of its head. For each nonempty row $x$, use the following construction.

* Take a center $c$, a red chain $A_{\max p}\to\cdots\to A_0$ and a blue arc $A_0\to c$. Each optional row enters its $A_p$ by a blue arc.
* Use the red chain $c=B_0\to B_1\to\cdots\to B_{\max(s_x-p)}$. Each $B_{s_x-p}$ goes to its corresponding optional column by a blue arc.
* Attach a red directed cycle of length $a_x$ at $c$. The pieces share only $c$.
* Connect consecutive nonempty rows in order. Use a fresh red path of $d+1$ steps from the end of the preceding exit chain to the start of the next entry chain. At cost at most $d$ these bridges cannot be traversed in full, and a partial traversal cannot occur.

The matching counts are preserved. In the layered graph two routes at different $p$ on a common chain segment have paid different amounts, also while traversing the positive cycle. Full flow survives. In the transfer matrix, eliminating directed chain interiors multiplies the edge variables along the chain, divides by nonzero diagonal variables and contributes a sign. The cycle adds a nonzero monomial times $z^{a_x}$ at the center, so the degree-$d$ coefficient again has nonzero diagonal and zero off-diagonal. Bridges contribute only higher terms.

Each chain uses $O(d)$ vertices, giving $O(d^2)$ vertices and edges in total. Internal indegree and outdegree are at most two, so the expanded maximum degree is three. Base edges and main chains form a main path. Optional vertices are leaves. An expanded positive cycle adds an internally disjoint path between the ends of one base edge. Scan the main path to obtain a path decomposition of width two. For a leaf retain it and its neighbor together. For a detour retain its start and the current two consecutive vertices until the far endpoint, then continue on the main path. The underlying undirected contracted graph also has a width-two decomposition.

**Closing the extension problem.** With $m=|F|>0$ optional rows, insert a new column between every consecutive pair, joined to just those two rows in blue. Do the same with rows and columns reversed. Each side leaves exactly one optional vertex for the old graph, and fixing it makes the completion unique. Maximum degree stays at most three. The flow and rank refer to the extension before closure. We make no claim that the same pathwidth survives closure.

## 4. Quadratic upper bound from treewidth

Take any family of disjoint layered paths in a negative instance. Every projected walk of cost $d$ uses an internal vertex, or a direct edge would solve the instance. Each internal vertex occurs at most $d+1$ times in total.

**Growth lemma.** If disjoint internal regions each contain all internal vertices of some source-to-sink walk of cost $d$, there are at most $d$ regions.

Process the regions in any order. Starting with $A=\{0\}$, maintain all sums in $[0,d]$ obtained by choosing at most one simple directed cycle in each processed region. Each new region strictly enlarges $A$. Otherwise $A$ would be closed, up to $d$, under adding the cost of any single cycle there. Decompose the region's walk into a simple path and simple cycles. Even if the cycles intersect, adding their costs one at a time shows that their total belongs to the previous $A$. Realize that total in the other regions and use the new region's simple path to obtain a solution. This contradiction forces at least one new value per region and hence at most $d$ regions.

In a width-$w$ tree decomposition take the bags meeting the internal vertices of each walk. They form a subtree because the internal vertex set is connected. A bag meets at most $(w+1)(d+1)$ walks. Root the tree, choose a subtree whose highest vertex has greatest depth and delete every subtree intersecting it. Each deleted subtree contains the chosen highest vertex, since both highest vertices lie on the root path to a mutual intersection. Thus each round removes at most $(w+1)(d+1)$ walks. Chosen subtrees are disjoint and so are their internal vertex sets. The growth lemma gives at most $d$ rounds, as claimed.

## 5. Bounding flow by skew corners in small components

Suppose the internal weak components have size at most $b$. Put $N=d+1$ with $d\ge1$. Let $L_i\subset[1,d]$ be the positive costs realized by a single simple cycle in component $i$. On a negative instance, for every positive integer $R$ we claim

$$\nu_d\le \frac{2bdN}{R}+4bR^5 s(N).\tag{1}$$

Take a maximum family of disjoint layered paths. Each projected walk uses one component. At most $d$ components are used by the growth lemma, each with at most $bN$ internal visits. Decompose walks by the [cycle removal step in the layered proof](layered.md). The simple path retains the original first edge since a source has no incoming arcs.

1. Discard walks producing more than $R$ positive cycles. Each costs more than $R$ internal visits, so at most $bdN/R$ walks are discarded.
2. A cost $a$ is rare if it belongs to at most $R$ sets $L_i$. Rare costs have at most $Rd$ occurrences across these lists. Discard components offering more than $R^2$ rare costs, losing at most another $bdN/R$ walks.

Group the survivors by component $i$ and first internal vertex $v$. Within a group the entrance costs $p$ are distinct because $(v,p)$ has capacity one. Write $P_{iv}^{(0)}\subseteq[0,d]$ for these costs.

**Filtering entrances.** Do $R$ rounds. Each group starts the round with its preceding set $P$. Delete $p$ if for some rare cost $a\in L_i$ there are fewer than $R$ components $j$ satisfying

$$ j\ne i,\qquad \exists b'\in L_j\quad p+a-b'\in P $$

Replacements may use all other components, including those discarded above. Retain one witnessing $a$ for each deletion.

If an entrance $p$ survives all rounds, take the associated original walk, whose positive cycle costs are $a_1,\ldots,a_t$ with $t\le R$. Work backwards from round $R$, choosing one fresh external component and a simple cycle at each step.

* For a rare $a$, survival gives at least $R$ possible components, so one remains unused. With its cycle cost $b'$, replace $p$ by $p+a-b'$, which belongs to the preceding set.
* For any other cost, at least $R$ other components supply the same cost $b'=a$, so keep the entrance unchanged.

The final $p'$ is an original entrance cost. The optional source may change, so use that entrance to the same $v$, keep the original simple path after $v$ and choose the external cycles. The identity $p'+\sum b'=p+\sum a_j$ gives cost $d$, a contradiction. Thus every entrance was deleted.

**Counting deletions in one round.** Give each deletion $(i,v,p)$ with selected witness $a$ three indices.

* The index of $v$ in its component, at most $b$.
* The index of $a$ among rare costs of $i$, at most $R^2$.
* The index of $i$ among components offering $a$, at most $R$.

At fixed indices, a component specifies a unique $a$, and $a$ specifies a unique component. Thus $(a,p)$ encodes each deletion in this class without repetition. Select each row $a$ independently with probability $1/(2R)$. Keep a point only when its row was selected and the other rows corresponding to the fewer than $R$ candidate components above were all unselected. The union bound gives retention probability at least $1/(4R)$.

The retained points have no skew corner $(a,p),(a,p+h),(a+h,q)$ with $h\ne0$. Otherwise, for the second point the third point's component would offer $b'=a+h$ to change the entrance from $p+h$ back to $p$. The first point shows that $p$ was in the preceding set. The third point's row was also selected, contrary to retention of the second point. Thus each class has at most $4R s(N)$ points. Multiplying by $bR^3$ classes and $R$ rounds proves (1).

Choose $R=\lceil(N^2/s(N))^{1/6}\rceil$ to obtain $\nu_d=O(bN^2(s(N)/N^2)^{1/6})$. Apply the upper bound in [Luka Milićević, Theorem 1](https://arxiv.org/pdf/2404.07180#page=2), which also cites the independent result of Jaber, Lovett and Ostuni. This use of an extremal bound requires no algorithm for computing the sets of cycle costs.

## 6. Reproduction

~~~bash
python3 -B -m unittest -v test_skew
python3 -B verify_skew.py
~~~

The construction uses only the standard library. The checks also require NetworkX. Points have no order or multiplicity. Enumeration covered all 527 nonempty sets of side length one through three, of which 402 contained skew corners. We compared **matching counts** after closure to independent enumeration and checked the layered flow and coefficient matrix. For 65 expanded red and blue graphs we also checked simplicity, connectivity, degrees, cactus structure, flow and matching counts. At side lengths at most two we computed the matrices directly as well.

For a concrete example take the fourfold digitwise product of these nine points.

~~~text
x = 0   p = 0, 3
x = 1   p = 0, 2, 4
x = 2   p = 0, 3
x = 4   p = 0, 1
~~~

There is no skew corner of nonzero step modulo 6. A corner among four-digit base-six numbers would give one modulo 6 by looking at the lowest nonzero digit of the step. This gives side length 1,296 and 6,561 points at $d=5,184$. The program checks the corner condition directly on the point set. The theorem supplies the flow and rank, both already above the linear threshold $d$.
