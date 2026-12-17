# A constructive pin bound without solving the fractional program

**Research draft for independent review.** Developed with Codex for @fermionoid on [Chao Xu's Exact Matching question](https://chaoxu.prof/pages/open-problems.html). This is an algorithm for fixing edges of a supplied perfect matching. Finding a matching at a specified red count remains open in deterministic polynomial time.

[Implementation](general_cover.py) · [Tests](verify_general_cover.py) · [Record](general-cover-checks.json) · [Underlying bound](negative-cover.md#7-what-transfers-to-arbitrary-graphs)

## 1. Statement

On a loopless red-blue multigraph let $M$ be a **given** perfect matching of size $n$. A pin forces an edge of $M$. The goal is to make $M$ minimum in red count among extensions of the pins. Equivalently the pins must hit every alternating cycle that improves $M$. Let $\kappa$ be the optimum of the [fractional cover](negative-cover.md#1-three-ways-of-measuring-the-obstruction).

**Claim.** A deterministic polynomial algorithm can find a cover of size

$$
O\left(\sqrt{n\kappa}\,\log^{3/2}(2n)\right)
$$

even if the fractional optimization problem and its separation oracle are unavailable. The result holds for maximization by interchanging the colours. When $\kappa=0$ ordinary minimization detects this and returns no pins.

There are two separate ingredients. First the proof for large negative girth is constructive in an alternative sense. It can give the desired cover **or exhibit an actual short improving cycle**. Second, if we repeatedly pay more attention to those cycles, a bound on their number of returns follows even without having an optimal fractional solution in hand. The [stronger directed estimate](negative-cover.md#4-directed-rounding-using-medians-on-a-cycle) avoids the logarithmic loss in the worst-case ratio on bipartite graphs.

## 2. The alternative on an unweighted set of reference positions

Given a graph with $N$ reference pairs and a threshold $1\le q\le N$, we will either exhibit a negative alternating cycle of fewer than $q$ pairs or return a cover of size

$$
O(N\log^{3/2}(2N)/\sqrt q).
$$

Use the proof of [§7 of the pin bound](negative-cover.md#7-what-transfers-to-arbitrary-graphs) with the following implementation changes. All intermediate matchings are compared with the original reference restricted to the current component. A local improving cycle extends by the unchanged reference elsewhere, including the edges already fixed. We never need to test whether *every* near-perfect matching admits a short repair.

**Selecting one window.** Take the parameters there, so $R=512a(L+1)^2$, and $q>4(R+1)$ in the nontrivial range. Write $w=q-1-R$. On a current set of $m$ reference pairs compute a minimum matching by ordinary weighted matching. If its gap below the reference is at most $mR/w$, use the two-pins method directly. For this method try every single remaining reference edge and every pair of them. If the reference is more expensive, some such choice raises the optimum including the forced costs by at least one, by [the optimal-face argument](general-search.md#5-comparing-the-suffix-with-an-ordinary-optimum). Iterate until equality. There are at most two pins per unit of gap.

Otherwise compare the two matchings. If any negative cycle in their difference has fewer than $q$ reference pairs we are done. Some negative cycle has improvement per pair greater than $R/w$ by averaging. On this cycle some circular interval of $w$ new edges improves upon the corresponding $w$ old edges by more than $R$. Enumerate the starts. To implement that interval, remove one more reference edge at the terminal end. The resulting matching $P$ has two exposed vertices.

Minimize the number of edges outside $P$ among perfect completions on the current vertices, allowing previously used edges to be dropped. This is ordinary weighted matching. If this minimum is at most $R$, the result still improves strictly, because all costs are zero or one. It uses at most $w+R=q-1$ edges outside the reference. The symmetric difference therefore contains a short negative cycle. If the minimum exceeds $R$, every augmenting path of $P$ has length greater than $R$. We have the specific input required by the [adaptive separator](augment-separator.md#8-charging-each-size-scale-across-all-restarts).

**Computing a separator.** In that proof, shortest even exposure distances are obtained by deleting a candidate vertex and one of the two exposed roots, and minimizing the number of edges outside $P$ on the remaining vertices. Take the better choice of root, requiring distinct deleted vertices. This follows by overlaying the matching with $P$ and discarding extra cycles. A Tutte–Berge set in the reached graph is obtainable by the Gallai–Edmonds decomposition. Compute which vertices can be exposed by a maximum matching, using a deletion test for each vertex, and take their outside neighborhood. Thus one can scan the layers of each stage, check the separation inequalities, and if necessary add the clique on the oversized reached component and restart. The graph used for this search is temporary. The partition is used on the original edges.

The program checks the required inequalities directly for a candidate layer. The [stage argument](augment-separator.md#8-charging-each-size-scale-across-all-restarts) guarantees one at the stated parameters. A successful earlier layer also suffices. In particular, when a large part triggers a clique restart its complement has less than half the previous complement size. No exponential search for a separator or two-exposed matching occurs.

Use the split and pin rule of [the general search](general-search.md#3-what-a-long-augmentation-buys). In its notation, pin the reference edges incident to $X$ except those assigning a single crossing edge to a small good odd part. Every remaining vertex of $X$ must go to a different such part, by counting the odd parts. The rest of each other region can only match internally. Recurse on those regions and use the following procedure for the small odd parts. This application of the separator works on the entire current graph, including a graph with disallowed edges. Its hypotheses are a perfect matching and the identified long augmentation, and the odd-part count does not use allowedness.

## 3. Handling the odd parts without exact target queries

The odd parts form an assignment problem. Keep one option per physical entrance, using just one **minimum** internal matching after deleting the entrance vertex. For every deleted vertex this is an ordinary minimum-cost perfect matching computation. We do not need a list of all attainable internal red counts. The reference entrance has an option costing at most its own reference cost.

Use the slots of [the weighted argument](negative-cover.md#7-what-transfers-to-arbitrary-graphs). A slot of size $s_i$ contains $s_i$ reference pairs including its entrance. Subtract its reference cost on all options entering it. Search for a negative directed closed walk of total source-slot size below $q$. For each start, minimize total cost for each exact positive length less than $q$ and current vertex. Each arc adds the positive size of its source, so this dynamic program is acyclic. A shortest negative closed walk found this way is simple. Replacing the reference on its slots gives a cheaper matching on fewer than $q$ reference pairs. Extract a negative alternating cycle. This includes the case of a cheaper loop on the reference entrance itself.

If no such walk exists, the slot argument applies unconditionally. Delete boundary layers in the chain expansion, pinning the reference entrance to each affected slot. The [implementation of the directed split](negative_cover.py) uses a single distant pair whenever there is one. For scale $a$, radius $aL$ suffices on either side by the ordinary doubling bound, so diameter $D=2aL$ suffices in the surviving strong components. Run an integral assignment dual on the surviving slots and pin the slack diagonals. All their reference entrances are available at zero gain before this last step because a cheaper option there would have been a negative loop. The physical internal reference for a fixed entrance is cheapest as well. This proves the alternative with no hypothesis that short improving cycles were absent from the original input.

**Budget accounting.** For the implementation after stretching at most $2n$ pairs we take $L=\lceil\log_2(8n)\rceil$, $a=\lfloor\sqrt{q/(L+1)}\rfloor$, $R=512a(L+1)^2$. In the nontrivial range $a\ge4(L+1)$ and $q>4(R+1)$ the component splits cost at most $1152nL/a$ positions. The terminal two-pin cases cost at most $4nR/(q-1-R)$. Directed splits cost at most $2nL/a$. For the remaining slot costs partition a long cycle of total mass $B$ into successive segments of mass at most $\lfloor q/2\rfloor$. All but the last have mass at least $q/4$, so at most $8B/q$ segments suffice. Each return costs at most $2aL+a$. The final dual step therefore costs at most $16n(2aL+a)/q$. The code sums the floors of these four bounds and caps at $n$ after projection. If a parameter test fails, pinning all original reference edges satisfies the asymptotic guarantee because $q=O((L+1)^3)$ in this case.

## 4. Making light cycles pay for themselves

Suppose $K$ is a positive integer guess for an upper bound on $\kappa$. Give each old reference position positive integer mass $z_i$, initially one, and let $Z=\sum_i z_i$. Stretch as in [the fractional argument](negative-cover.md#3-turn-fractional-length-into-number-of-vertices) with

$$
l_i=\lceil n z_i/Z\rceil,\qquad q=\lfloor n/(4K)\rfloor .
$$

The total number of pairs after stretching is at most $2n$. If $q$ is too small for the nontrivial bound, even the trivial cover suffices at the claimed order. Otherwise run the alternative.

A cover of the stretched graph projects to a cover of the old one. A short cycle of the stretched graph projects to an improving cycle $C$ with

$$
\frac{n}{Z}\sum_{i\in C} z_i\le\sum_{i\in C} l_i < q \le \frac{n}{4K}.
$$

The fact that each changed path must be used in its other state is essential here. Double the masses of the reference positions of $C$. The new total is less than $(1+1/(4K))Z$.

There cannot be $T=2K(1+\lfloor\log_2 n\rfloor)$ consecutive such updates when $\kappa\le K$. Indeed an optimal fractional cover is only used in the proof. On summing its constraints over the returned cycles, some vertex has been paid for at least $T/K$ times. This yields

$$
2^{T/K}\le Z_{\rm final}< n\exp(T/(4K)),
$$

which is impossible because $\ln n\le T\ln(2)/(2K)$ and $1/4 < \ln(2)/2$. The implementation uses $2K\cdot\mathrm{bitlength}(n)$, equal to this $T$. Try $K=1,2,\ldots$ from fresh masses until a cover is returned. We stop by $\lceil\kappa\rceil$, so $q$ or the trivial small-$q$ bound yields the claimed order. Even if a guess was too small, a returned cover is still valid. All mass bit lengths and the number of ordinary matching calls are polynomial.

**A lower certificate for a failed guess.** The list of $T$ improving cycles in such a run also certifies a fractional packing larger than $K$. Let $m$ be the maximum multiplicity of a position. The growth bound implies $2^m < n\exp(T/(4K))<2^{T/K}$. Giving each occurrence weight $1/m$ is feasible in the packing dual and has value $T/m>K$. The current code need not store that list to find a cover.

## 5. What was run

[general_cover.py](general_cover.py) uses CPython and NetworkX. The solve routine takes a physical edge list and the indices of a supplied perfect matching. All vertices must occur in that matching. It tries up to three tighter radii per round before invoking the conservative cap. Smaller radii can fail to find a certified separator. Such a miss is inconclusive and triggers the next choice. A proposed cover must fit the cap and pass an independent ordinary residual minimization. A light cycle must meet the mass inequality. A final pass drops redundant pins. A pin found necessary remains necessary after later releases, since the set of competing matchings only grows.

The constants in §3 are large. On the finite tests below the worst-case cap was the trivial number of reference edges. The examples exercise separate branches, including the direct two-pin fallback. They provide no empirical estimate of the asymptotic ratio.

~~~sh
python3 -B verify_general_cover.py small 0 243
python3 -B verify_general_cover.py random 179619 380
python3 -B verify_general_cover.py region 914577 270
python3 -B verify_general_cover.py window 40 0
python3 -B verify_general_cover.py window 20 1
python3 -B verify_general_cover.py wrap 80
~~~

The [complete record](general-cover-checks.json) uses CPython 3.13.17 and NetworkX 3.6.1. All checks were internal.

* We checked every perfect reference on all 729 simple four-vertex red, blue or absent graphs and a further 890 small seeded inputs including parallel edges. The 1,862 references had 2,560 cheaper competitors in total. Every returned cover blocked all of them, and each retained pin was necessary within its own returned set. Exhaustion found 1,842 minimum-size results. The remaining 20 passed validity but were larger than minimum.
* All matching counts by red total agreed before and after the stretch on those inputs. Two extra thresholds per input gave 3,010 covers and 714 light cycles checked against the explicit competitor lists.
* Of 880 odd-part tests using two different thresholds on each region, 659 gave a short improvement and 221 a cover. On the two separator examples with 40 and 60 matched pairs, the proposed sets shrank from 20 pins to one after the final pass. The 24-pair example at the same aggressive radius required fallback. Dense variants on 12 and 20 pairs returned improving cycles on five and nine pairs.
* On examples with one improving square and 20, 40 and 80 reference pairs, two, three and four successive light-cycle updates respectively led to a single sufficient pin.

This proof uses the existing adaptive separator and two-pins lemmas. The new conversion, size analysis and end-to-end Python implementation do not have Lean verification. The remaining dependency for the original problem is substantial. The algorithm starts with a prescribed matching. It does not find the unknown matching at an exact red count.
