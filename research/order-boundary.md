# A square-root obstruction for the bipartite decoder

> **Research draft · Awaiting independent review**
>
> This note tests a way of improving the [subexponential algorithm](residue-window.md) for [Chao Xu's Exact Matching problem](https://chaoxu.prof/pages/open-problems.html). It gives a lower bound on that enumeration rule, with a polynomial solution of the examples themselves. General deterministic polynomial time remains open.

[Implicit boards and witnesses](order_boundary.py) · [Checks](verify_boundary.py) · [Bipartite search](short_cycles.py)

## 1. Which algorithm is being tested?

Fix a row order and a strict order of the incident edges in each row. In a trial, force a partial matching, recover a prefix in lexicographic order subject to perfect completion, then minimize or maximize the number of red edges on the remaining rows. These are exactly the decisions of [the short-cycle decoder](short_cycles.py). A pin is one forced edge.

**Two claims.**

1. On the same connected graph with its colors fixed, any single choice of orders, even chosen after seeing the graph, needs $\Omega(\sqrt n)$ pins in some trial to recover all weights. Here $n$ is the number of rows. In fact just two specified target weights suffice.
2. With the uncolored graph and a **single fixed target** known, any family of orders chosen before the colors that guarantees recovery with a sufficiently small constant times $\sqrt n$ pins needs $\exp(\Omega(\sqrt n))$ orders. The pins, prefix length and sign may be chosen with full knowledge of the coloring.

The second claim allows even a different family for every uncolored graph. Neither claim rules out choosing a new order using the colors and the individual target, or splitting the problem by another method.

## 2. Construction

Choose $h\ge1$, $k=8h$ and $m\ge64k$. Put $d=km+1$ and $\ell=d+1$. Each group consists of $k$ rows and $k$ columns. There is a central group and there are $2m$ rings of $\ell$ groups each. Thus

$$ n=k(1+2m\ell). $$

The following edges are present in complete blocks.

- All edges within a group are blue.
- In each ring join the rows of each group to the columns of the next, cyclically. Choose a set $A$ of $m$ rings. Color exactly the first $d$ transitions of each ring in $A$ red and the last blue. In the other $m$ rings, denoted $B$, color all $\ell$ transitions red.
- Between the center and group zero of each ring, join rows to columns in **both** directions in blue.

The graph is connected, and any set of at most $k$ disjoint edges extends to a perfect matching. Indeed, a nonempty row set touching a proper subset of groups sees all columns of those groups plus at least one new group, since the directions connecting the groups are strongly connected. A set touching all groups sees all columns. Thus the neighborhood size is at least $\min(n,|S|+k)$. Apply Hall's theorem after deleting the endpoints of the prescribed edges.

Let $x_i$ count the edges of a perfect matching on one transition in ring $i$. All its transitions have the same count. At every group other than zero, incoming and outgoing counts must agree. This already connects all the transitions in the ring. At group zero the number entering from the center consequently equals the number sent back. At most $k$ rings use any central edges.

Write $a=\sum_{i\in A} x_i$ and $b=\sum_{i\in B} x_i$. Then the red count is exactly

$$d a+(d+1)b,\qquad 0\le a,b\le km.$$

All these pairs occur. Independently choose $x_i$ of the $k$ positions to move one step forward in each group, keeping other positions inside their groups, with the center entirely internal. Since $d>km$, the red count determines $b$ modulo $d$ and hence determines both sums uniquely.

Use the targets given by

$$
 (a,b)=(6hm,hm)\quad\text{and}\quad (hm,6hm). \tag{1}
$$

Even after **any** consistent combination of at most $h$ edge requirements and prohibitions, both targets are still attainable. The required edges must be disjoint and none may be prohibited. For the first target prescribe $x_i=6h$ on $A$ and $h$ on $B$, and interchange these for the second target. For each ring set the two opposite central counts to the larger of the numbers required there in each direction. This uses at most $h$ positions of the center. Every internal group block now has room for at least $k-6h-h=h$ positions. Every block can accommodate its required edges. Fix those and subtract their counts. The remaining row and column totals agree with the free positions at each group. Complete each block by distributing the free positions and pairing them. Under a uniform choice of such completions a fixed forbidden edge with free endpoints has probability at most $1/(k-h)$ by symmetry of the free columns at its destination. The sum over the forbidden edges is less than one, so a permitted completion exists.

## 3. One order can follow only one chain

Temporarily forbid all central connections. With no pins the rings are independent. For each global prefix length, project the trial to each ring. Its lexicographically preferred prefix is independent of the color assignment because the orders are fixed and the edge set is unchanged. As the prefix grows, the allowed local completions form a nested sequence. Minimizing the cost then selects the smallest feasible $x_i$, and maximizing selects the largest. All possible edge-level ties give the same $x_i$.

The vectors obtained by minimization therefore increase coordinatewise. Those obtained by maximization decrease. At the full prefix the two agree. Reading one sequence forward and the other backward gives **one chain** in $[0,k]^{2m}$ with at most $2(n+1)$ entries.

Now consider any feasible trial on the full graph with $p$ pins. Set aside every ring touched by a pin or using an edge to or from the center in the output. There are at most $p+k$ such rings, since a pin touches at most one ring and the traffic at group zero balances. On every other ring the output has exactly the coordinate of the chain for the same prefix and sign. Indeed, fixing the entire output outside this ring leaves every ordinary internal ring assignment feasible. A better prefix on this ring would improve the global prefix, and with that prefix fixed a better remaining cost would improve the global cost.

For the two targets of (1), project the two chain entries onto the sums over $A,B$. They remain comparable. If the entry for the first target is earlier in the chain, use coordinate $a$, otherwise use $b$. In either case the two trials must together overcome a difference of at least $5hm$. With at most $p$ pins each, this implies

$$2k(p+k)\ \ge\ 5hm,\qquad p\ge \frac{5m}{16}-k.$$

Fixing $h$ proves the square-root bound. Taking $h$ growing and $m=64k$ still gives $\Omega(n^{1/4})$ pins while both targets survive $\Theta(n^{1/4})$ arbitrary consistent decisions.

## 4. Many orders chosen before the colors

Keep the target at the first value of (1) and choose $A$ uniformly among all $m$-subsets. For any vector $y$ on the chain, a trial with $p+k\le m/4$ pins and exceptional rings combined can reach the target only if

$$
  \sum_{i\in A} y_i-\sum_{i\notin A}y_i
  \ \ge\ 5hm-k(p+k)\ \ge\ 3mk/8.
$$

To sample $A$, pair the $2m$ positions uniformly, then independently pick one member of each pair. Conditioned on the pairing the difference on the left is a sum of $m$ independent random signs times numbers of absolute value at most $k$. Its exponential moment at $\theta$ is at most $\exp(m\theta^2 k^2/2)$ since $\cosh z\le e^{z^2/2}$. Markov's inequality with $\theta=3/(8k)$ bounds the probability by $e^{-9m/128}$.

For $Q$ orders there are at most $2(n+1)Q$ chain entries. A union bound gives the necessary condition

$$ Q\ge \frac{\exp(9m/128)}{2(n+1)}. $$

The counting argument has already allowed arbitrary exceptional rings for every vector. No additional union bound over pins is needed.

## 5. What changes the conclusion

A target-aware ordering can solve this family directly. Read the two totals from the quotient and remainder in Section 2. Allocate each total across its rings, using at most $k$ units per ring. The explicit completion there gives a matching with no pins. Its selected edges can be put first in their rows. Thus the obstruction concerns a particular way of searching for a description of a solution. It is not a lower bound for Exact Matching itself.

## 6. Checking the examples

Run `python3 -B verify_boundary.py` in this directory. The [generator](order_boundary.py) represents boards implicitly. For $h=1$ and $m=512$ the board has 33,570,824 rows. The two targets are 14,684,160 and 14,686,720. A single choice of orders must allow at least 152 pins to attain both. Each target has an explicit witness computed one row at a time by `assigned`.

For small sizes the [check](verify_boundary.py) constructs and verifies 418 different quota choices. On a 17-row board with unit groups it compares the decoder with complete enumeration for 144 combinations of an order, a prefix, a sign and a sampled pin set. The test checks the chain relation away from the exceptional rings. These small boards test the identities and the implementation. They are below the size regime of the asymptotic lower bound.
