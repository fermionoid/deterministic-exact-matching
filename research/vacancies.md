# What two vacant vertices can tell us about Exact Matching

> **Research draft · Awaiting independent review**
>
> We started with [Chao Xu's Problem 1](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open. No priority claim is made.

[Search](vacancies.py) · [Small example and symbolic checks](verify_vacancies.py) · [Enumeration comparison](audit_vacancies.py)

## 1. The search and the result

Start from a perfect matching. Delete a matched edge, then move either of the two exposed vertices by replacing a matched edge $vw$ with $uv$ where $u$ is exposed. This exposes $w$. When the two exposed vertices are adjacent we can match them to return to a perfect matching. All edges have individual identities, and red edges cost one.

With no pruning, this reaches every perfect matching. Compare the start and the desired matching. Flip the alternating cycles of their symmetric difference one by one. For a cycle with $h$ old edges, one deletion, $h-1$ replacements and one insertion suffice. This also explains how to reach every matching with two exposed vertices, by leaving the alternating path for last.

The following tempting compression has polynomial cost for every fixed $d\ge 0$. The **state** is the exposed set and the current red count. At each state keep a matching $M$ only if the vector

$$
F_d(M)=\left(\prod_{e\in I}1_{e\in M}\right)_{I\subseteq E,\ |I|\le d}
$$

is independent of the vectors already kept at that state. Include the constant coordinate. Use a first-in, first-out queue. On removing a matching from the queue try all of its legal moves. Record an independent arrival immediately. Never replace a recorded matching. Over $\mathbb F_2$, for example, the number of states is $O(n^3)$ and there are at most $\sum_{j=0}^d\binom{|E|}{j}$ retained matchings per state.

**Theorem.** For every fixed $d$, a simple connected bipartite graph, a starting perfect matching and a target exist for which the target has exactly one solution and the above search never generates it. The construction works over every field, with any order of trying the moves at each queue entry.

The theorem concerns this specific search with one starting matching. It puts no lower bound on algorithms which change the state, use other starting matchings or decompose the graph. In fact the graphs in the proof admit elementary subset-sum algorithms.

## 2. A small failure at degree zero

Use six disjoint cycles of length 18, each with a fixed alternating choice of nine edges called inactive. The other nine are active. The changes in red count from inactive to active, in order, are

$$3,\ -2,\ -9,\ -8,\ -1,\ 2.$$

Realize a positive change by putting that many red edges on the active side, a negative change by putting its absolute value on the inactive side. Add two vertices $h,h'$ and a blue edge $hh'$. Join $h$ by one blue edge to each cycle, choosing endpoints on the same shore. The vertex $h'$ forces $hh'$ in any perfect matching. The graph has 110 vertices and 115 edges.

Starting with all cycles inactive gives 20 reds. The attainable counts are exactly $0,\ldots,25$. To get seven, activate all but the second cycle. This is the unique choice. With the ordering in [`example()`](verify_vacancies.py) we get the following internal checks.

| Degree | States visited | Matchings retained | Red counts missed |
| ---: | ---: | ---: | --- |
| 0 | 9,590 | 9,590 | 7 |
| 1 | 10,762 | 17,314 | none |

The table depends on the implementation's ordering. The rest of this note gives larger **order-independent** examples, including at degree one and beyond.

## 3. Realizing positive integer items

Given items with positive integer prices, choose $H\ge2$ at least their maximum. Use one cycle of length $2H$ per item, with the same blue center as in Section 2. All its inactive edges are blue. Color as many active edges red as the price. Full matchings are subsets of items. The starting subset is empty. On full matchings, item bits are edge bits, and all edge bits are affine in the item bits.

Call a matching a **checkpoint** if all cycles are perfect. It is either a full matching or the same edge set with $hh'$ removed, leaving just the two central vacancies. We need both kinds. An exposed center can visit a cycle and return with that cycle changed without first completing a full matching.

Two facts let us work on items while making a statement about the actual queue.

1. Between successive checkpoints at most one item changes. With $hh'$ present, two vacancies must lie on one cycle by parity. With a bridge used, $h'$ and one vertex of that bridge's cycle are exposed. In either case, all vacancies outside the center are on this one cycle, and moving a vacancy can only use that cycle, its bridge or $hh'$. Indeed $h$ is already matched and $h'$ has no other neighbor. The only way to expose $h$ is to return to a checkpoint. To enter a cycle from a checkpoint the first step either deletes a matched edge or installs a bridge. Neither step inserts a new internal cycle edge. A change of one item costs at least $H+1$ moves because all $H$ new internal edges must then be inserted. Thus neither kind of checkpoint on $b$ active items can arrive before depth $(H+1)b$.
2. Suppose a full matching's vector is in the span at its state by depth $a$. Suppose the bit of one item is fixed on the representatives used in that span, with the same value as in the matching. The vector after flipping the item is in the span of the resulting state by depth $a+H+1$. Follow the usual $H+1$ moves around the cycle, avoiding bridges. At every intermediate exposed pair the local matching is forced, since deleting the two vertices leaves even paths. Every representative at that state can therefore continue with the same cost change. Setting or complementing bits on the specified edges acts linearly on the lifted vectors, by substitution and multilinear expansion. Each arrival is recorded or is already in the span of earlier arrivals. FIFO ensures the needed transitions from depth at most $j$ have been tried before any matching of depth $j+1$ is expanded. Applying this argument for the consecutive moves proves the assertion.

In particular, a matching generated by depth $a$ is retained by then if a polynomial of degree at most $d$ is one on it and zero on all other matchings at its state. Indeed the polynomial is a linear functional on the lift. We use this only for full matchings.

## 4. Prices from points and lines

Set $q=d+1$ and $L=10(q+1)^2$. There are $L$ directions, each consisting of $q$ disjoint lines. At each pair of lines from different directions put $R$ new points. Each such point is on just these two lines.

Here is the precise multiplicity. For each subset of at most $q$ of the other $L-2$ directions, put $4(q+1)$ copies at that intersection. The point **forbids** both incident directions and the chosen subset. Consequently

$$
R=4(q+1)\sum_{j=0}^q\binom{L-2}j,\qquad
s=R(L-1)q,\qquad |P|=Lqs/2,
$$

where $s$ is a line size and $P$ is the set of points. Write $\mathbf e_p$ for the unit vector of a point and $\mathbf 1_A$ for a line's incidence vector. The items, each available once, are

- the point $p$ of price $\mathbf e_p$ for every $p\in P$,
- the helper $h(p,A)$ of price $\mathbf 1_A-\mathbf e_p$ whenever $p$ does not forbid the direction of $A$.

Call $p$ the source of that helper. These prices are bookkeeping for **ordinary positive integers**. Number the points from 0 to $|P|-1$ and replace $\mathbf e_p$ by $B^{|P|}+B^p$ with $B$ more than twice the number of items plus one. A helper costs a positive integer since $s\ge 2$. Equality of two subset sums implies equality of their point vectors, by reducing the difference successively modulo $B$ and dividing by $B$. Each low digit difference has magnitude strictly less than $B$. The graph can be enormous. A finite family for each $d$ suffices here.

For a multiset $A$ of lines let $c_A$ count incidences with multiplicity. Its **excess** is $\sum_p\max(0,c_A(p)-1)$. If the lines are not distinct members of one direction, the excess is at least $R(|A|-1)$. For two different directions start with two lines from different directions. Every further line overlaps the union in at least $R$ points. If all directions are the same but there is a repetition, the excess is at least $s$ per repetition. For this last case we need the bound also when $|A|$ is large. There are only $q$ distinct lines in a direction. With $a$ distinct and $b\ge1$ repetitions we have $sb\ge R(a+b-1)$ since $s\ge Rq$.

A sum with every coordinate at most one uses helpers on distinct lines of one direction, if any. Otherwise the excess would have to be absorbed by the helper sources, but $R(k-1)>k$ for $k\ge2$ helpers. All sources are off all of the helper lines in that direction. Every point of every such line therefore has coefficient at least one. At a source the coefficient is at most zero.

It follows that the all-ones target has the unique solution $Y=P$ with no helpers. It also follows that an indicator of a point subset containing no full line has just its obvious representation.

## 5. Replacing changes to the unique solution

Consider any full matching $Z$ at item Hamming distance $q$ from $Y$. The $q$ changes are missing points or extra helpers. Label a change by the point itself or by the source of its helper. These labels can repeat. Choose two distinct directions $D,C$ allowed by every label and different from all the extra helpers' line directions. At most $q(q+2)+q$ directions were excluded. Assign the $q$ lines $B_i$ of $D$ bijectively to the changes.

For a missing point $p$, restore it, remove all the points on $B_i$ and add $h(p,B_i)$. For an extra helper $h(p,A)$ choose $x_i$ on $B_i$ meeting a line of direction $C$, with no additional forbidden directions. Remove the helper, add $h(p,B_i)$ and $h(x_i,A)$, and remove all points of $B_i$ except $x_i$. The two equalities of changes from $Y$ are

$$
-\mathbf e_p=-\mathbf 1_{B_i}+(\mathbf 1_{B_i}-\mathbf e_p),
$$

$$
\mathbf 1_A-\mathbf e_p
=-(\mathbf 1_{B_i}-\mathbf e_{x_i})
+(\mathbf 1_{B_i}-\mathbf e_p)+(\mathbf 1_A-\mathbf e_{x_i}).
$$

These replacements have disjoint supports on the **items**. Indeed the $B_i$ are disjoint and avoid all labels. All new helpers on $B_i$ have different lines and all transferred helpers have fresh distinct sources $x_i$. No old helper line has direction $D$. Each replacement reduces the number of active items by $s-2$.

For $J\subseteq\{1,\ldots,q\}$ perform exactly those replacements, giving $Z_J$, with $Z_\varnothing=Z$. Every edge bit in the full matching is affine in the $q$ replacement bits. Every coordinate of $F_d$ has degree at most $d<q$, hence misses a variable in each monomial. Thus, over any field,

$$\sum_J (-1)^{|J|}F_d(Z_J)=0.$$

All these vectors have the same state. The remaining issue is timing. A dependence among *possible* vectors would not by itself say what the queue actually retains.

## 6. Getting the other vectors into the span first

Fix a nonempty $J$ with $k=|J|$. We give a sequence from the empty set to $Z_J$ using at most $|Z_J|+2$ item flips. At each stage the vector is in the span within $H+1$ moves per flip. Only the argument in Section 3 is needed to transfer a vector.

First set aside the transferred helpers $h(x_i,A)$ for the replaced extra helpers. Write $X$ for their marked points $x_i$. If there are none, mark a single point on a used $B_i$ meeting direction $C$, with no additional forbidden directions. Include it temporarily. In either case $X$ is nonempty, disjoint from the original labels, with at most one mark per used line.

From each unused $B_i$ with $i\notin J$ withhold a point $u$ meeting direction $C$ that additionally forbids every original extra helper line direction. Such a point exists since those directions number at most $q$. These withheld points belong to $Z_J$.

### 6.1 Isolated prefixes

The helpers to insert now are the $k$ new helpers on the used $B_i$ and the unchanged original extras. Their number is at most $q$ because each belongs to a different change. If it is $q$, reserve one of them for the end of this stage.

Insert the other helpers, then the intended ordinary points except those withheld, including any temporary mark. Then insert the reserved helper if there is one. Up to but excluding that last reserved insertion, at most $q-1=d$ helpers are present. The ordinary points contain no entire line. Each used line of $D$ has at most one point present, each unused line lacks its withheld point, and every other line meets a used line in $R$ points.

At every such prefix multiply the indicators of its current helpers. Among subsets of this price including those helpers, subtract their prices. What remains is the indicator of a point set containing no line. Section 4 forces its unique representation. Thus the product isolates the prefix and forces retention whenever generated, including if a previous route reached it earlier. Induction by Section 3 gives the span on schedule and retention for the isolated steps. After inserting any reserved helper only the span is needed.

### 6.2 Which bits are forced

Next insert the withheld points. Finally insert the transferred helpers one by one, or remove the single temporary mark. We prove that each next bit is forced throughout its current full state.

Just before each such flip the price vector is

$$ f=\mathbf 1+c_M-D_0+\mathbf 1_X. \tag{1} $$

Here $M$ is the multiset of unchanged old helper lines and the old lines of already inserted transfers. The vector $D_0$ counts the $q$ original labels with multiplicity and all still withheld points. The set $X$ consists of the marks still awaiting transfer, or the temporary mark. It is nonempty before the last step. We have $|M|\le q$, $\sum_p D_0(p)\le2q$ and $D_0$ vanishes on $X$. Formula (1) follows by canceling the new helper lines against the removed ordinary points. Inserting a transfer adds its old line and cancels one mark.

In any representation of $f$, let $M'$ be the multiset of all helper lines and $D'$ the vector counting missing ordinary points and helper sources. Then $f=\mathbf 1+c_{M'}-D'$.

**All lines of $M$ are present with their multiplicities.** If a line falls short, at its intersection with any line of another direction take a point outside the support of $D_0$. There is one since $R>2q$. At this point $c_{M'}\ge c_M$, so the other line must grow in multiplicity. This would require at least $(L-1)q$ helpers. Summing (1) contradicts that number, since

$$ (s-1)|M'| \le |P|+sq+q < (s-1)(L-1)q. $$

The strict inequality follows from $|P|=Lqs/2$, $L\ge40$ and $s\ge4$.

**The extra lines $N=M'-M$ are distinct and in one direction.** We have

$$D'=D_0+c_N-\mathbf 1_X.$$

At most one unit of $D'$ per point can come from an ordinary point missing there. Hence the excess of $N$ is at most $|M'|+|X|\le |N|+2q$. If $N$ had a repetition or two directions this would contradict $R(|N|-1)> |N|+2q$ for $|N|\ge2$. Every point of $X$ must be covered by $N$ because $D_0$ vanishes there. Thus $N$ is nonempty and its direction is either $D$ or $C$.

A still withheld $u$ cannot be the source of any of these helpers, since its forbidden directions cover those of $M$ and both $D,C$. As $D'(u)\ge1$, it is absent in every representation. At a mark $x\in X$ we instead have $D'(x)=0$. Thus $x$ is present and no helper with that source is present. This proves both kinds of forced flips. Section 3 propagates the span to $Z_J$.

### 6.3 Conclusion

The vector of every nonempty replacement is in the span by depth at most

$$
(H+1)(|Z_J|+2)=(H+1)(|Z|-k(s-2)+2)<(H+1)|Z|.
$$

By the alternating identity the same is true of the vector of $Z$ itself. Removing $hh'$ is legal on every full matching of this state and acts linearly on the lift. One more queue step therefore puts the corresponding two-vacancy vector in its own span. The depth is still strictly below $(H+1)|Z|$ since $s>4$ and $H\ge2$. Neither kind of checkpoint on $Z$ can arrive as an actual matching so early, so neither will ever be retained. The starting checkpoint has distance $|P|>q$ from $Y$, and every excursion between checkpoints changes this distance by at most one. A route to $Y$ would have to expand a checkpoint at distance $q$. This proves the theorem.

## 7. What was checked

Run `python3 -B verify_vacancies.py` from this directory with Python 3.10 or newer. It enumerates the 64 full matchings of Section 2, runs the actual graph search for both degrees, and checks the corresponding counts and the unique witness. It also checks the numerical inequalities through $q=32$ and 1,440 symbolic schedules for $1\le q\le6$. Those tests keep line sums as symbols and check the price identities and helper assignments. They do not expand the very large graphs or verify the universal statements about alternative representations.

The degree-zero search also happened to find all 183,039 attainable red or integer totals on 21,300 seeded comparison graphs in [the small-instance experiment](audit_vacancies.py). Use `python3 -B audit_vacancies.py --full` to repeat that experiment. These are nonempty counts only. They are not a guarantee for other inputs. The 110-vertex graph above was found in a separate directed search on item prices.
