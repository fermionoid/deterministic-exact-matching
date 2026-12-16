# Opposite answers with identical local Pfaffian data

**Research draft for independent review.** This is an observation about a restricted means of testing [Exact Matching](https://chaoxu.prof/pages/open-problems.html). We construct graphs on the same labelled support with the same prescribed count. A bounded number of edits about the unit assignment yields identical signed generating polynomials, even for inputs with different answers. An algorithm is normally allowed to inspect the colours. We give no query lower bound for an algorithm with that additional access. Developed with Codex for @fermionoid.

[Two-colour construction](serial.py) · [Tests](test_serial.py) · [Lean arithmetic](../Serial.lean) · [Encoding arbitrary inputs](template.md)

## 1. A concrete comparison

**Positive control.** One [fixed table of 45 edits](transfer.md) using just 1 and 2 distinguishes the correct answers across all fourteen nonconstant colourings. For a single table covering them all, 45 is optimal.

Take the complete two-by-two board with target one. In row-major edge order, use one of the colour strings in this table. Zero is blue. Apply the construction below with $q=9$.

| Colours of the small board | Original target matchings | New target matchings | New answer |
| --- | ---: | ---: | --- |
| 1001 | 0 | 0 | No |
| 1100 | 2 | $1316\cdot 2^{95}$ | Yes |
| 1000 | 1 | $658\cdot 2^{95}$ | Yes |

All three resulting graphs are simple, connected and bipartite. Their topology and edge numbering coincide. They have 6,772 vertices, 6,998 edges and target 933. The ordinary determinant of the matrix with entries $0,1,Y$ is the same in all three instances, up to the same global sign,

$$
2^{99}\big(Y^{932}+Y^{934}\big).
$$

Even the **whole polynomials** remain identical if one applies the same changes to any eight multipliers. At nine edits one can distinguish two inputs. On the two yes inputs the target itself stays invisible until at least 27 edits. Exactly 27 suffice. Every edge occurs in a target matching on each yes input.

The numbers in the table come from counting closed-form switch choices after enumerating only the states of the outer construction. The determinant checks in §7 are separate.

## 2. A switch with two completions in either state

Use two terminals $u,v$ with $u$ on the left and $v$ on the right. Add three private rows $x_0,x_1,x_2$ and columns $y_0,y_1,y_2$ with subscripts modulo three. Include $x_i y_i$ and $x_i y_{i+1}$, giving a blue six-cycle. Also add the two blue edges $u y_0,u y_2$ and one edge $x_0 v$ whose colour is a bit $c$.

When neither terminal is used, there are two completions of the six-cycle. They are a diagonal permutation and a three-cycle. Their signs agree, giving absolute contribution two at unit weights. When both terminals are used, $x_0v$ and $x_1 y_1$ are forced. The other two pairs use the square on rows $u,x_2$ and columns $y_0,y_2$. The two permutations have opposite signs. The local signed expression includes the factor

$$
x_{u,0} x_{2,2} - x_{u,2} x_{2,0}
$$

in the **multipliers** on that square. This vanishes at one. The only possible red edge lies outside the square and is present exactly in the active state. A single terminal cannot be used because the number of private vertices is even.

All these sign comparisons are independent of the outside matching. On general graphs one can put the two terminals before the private rows and columns, with rows before columns. On bipartite graphs the ordinary row-before-column order gives the same comparison.

## 3. Serial composition

Start with [the neighboring-coefficient construction](adjacent.md), including its mandatory blue anchor. Let $H=h+1$ be the number of real pairs in the active copy and let $m$ be the number of original physical edges **before** the anchor. Each possible real pair previously had two private routes of equal red cost $c$.

Replace the alternatives together by a chain of switches. Use $q$ switches per pair in A and $q+1$ in B, with $q\ge9$. Their outer terminals are the intended real ports. Join the right terminal of one switch to the left terminal of the next by a single blue edge. These intermediate terminals are private. Charge the first $c$ switches one red edge each. All others cost zero. The largest real cost is nine in this construction.

If one switch is active, both adjacent joining edges, where present, are absent. Its neighbors must also be active. The converse gives the wholly inactive configuration, using all joining edges. Thus a chain represents exactly the two states of the old pair. In either state each individual switch has two independent completions. The true matching problem is unchanged after projecting the chains.

The old anchor forces one copy to be fully real. Therefore every matching of the target uses at least $qH$ active switches on disjoint vertices. Every edge still occurs in a target matching when the input is feasible. The outer construction can use or omit each real pair. Taking both internal configurations in each of the two states covers all switch edges, and omitting a real pair covers all its joining edges. The two splices operate outside the switches. Connectivity is preserved.

## 4. Two different edit thresholds

Here we fix the original labelled support, the target and the set of colours present, so the idle selector options agree. The only varying input bits determine the meter colours on $x_0v$. They change no topology or numbering. For the uniform variant see [the fixed template](template.md).

**Entire polynomial, fewer than $q$ edits.** In a matching that uses even one real chain, choose the first active chain and then its first switch with all four square multipliers untouched. Such a switch exists. Toggling the square preserves the red count, reverses the sign and does not change any edited factor. This is an involution. Every remaining term has all chains inactive, so it uses no input-dependent meter edge. The sum is therefore identical on every colouring in the family, as a polynomial even in the edited multipliers. The edits may vary from query to query, provided each query starts at the unit table.

**At $q$ edits the input can be read.** In the A chain of one original edge, add one at $u y_0$ in every switch. All other active chains cancel. The new contributions in addition to the wholly dummy ones come from activating exactly this pair in A. There is a nonzero signed contribution. The idle dummy part is complete after deleting the pair's endpoints. In the bipartite case the complementary minor of $I+J$ is nonzero, since $(I+J)^{-1}=I-J/(H+1)$ has no zero entries. The two surviving selector routes have equal sign. Changing the original edge colour shifts this extra polynomial in red degree by six. It is thus possible to distinguish different colourings. Reading the colours this way does not solve the underlying graph problem.

**Target coefficient, fewer than $qH$ edits.** For any matching at the target, select the first untouched active square across the fully real copy. The same involution works. This also covers arbitrary changes supported on fewer than $qH$ vertex stars, since the active squares are vertex-disjoint. The conclusion does not depend on the magnitude of the multipliers.

**At $qH$ edits the target can be exposed.** Take one old solution together with the anchor. In A increment $u y_0$ at every switch of precisely those $H$ chains. Every switched square now contributes a determinant of magnitude one. All other active chains cancel. The only surviving outer state uses the designated A matching, an entirely dummy B copy and the single selector option for that state. Terms using splices still cancel. Unused switches contribute magnitude two. Thus the absolute target coefficient is

$$
d\cdot 2^{(m+1)(2q+1)-qH},
$$

where $d=H+1$ for the bipartite variant and $d=1$ for the general one. Conversely a successful set of exactly $qH$ edits must touch all active squares of some feasible A matching. B would cost strictly more edits. Projection of the edit locations recovers an old solution.

At unit weights there are $(m+1)(2q+1)$ inactive switches in the only terms surviving the first cancellation. This explains the coefficient magnitude $d^2 2^{(m+1)(2q+1)}$ at the two adjacent degrees of [the previous construction](adjacent.md).

## 5. A sharp blind alphabet bound on connected instances

Fix the third four-vertex input in §1 and vary $q$. Its original solution is unique. Regard the output as an ordinary bipartite matrix on fixed shores, up to arbitrary row and column permutations. Each side has order $n=\Theta(q)$.

These graphs have a useful combination of properties. They are connected with every edge allowed at the target, both neighboring determinant coefficients are nonzero, and the ordinary matrix is nonsingular for every real $Y\ne0$. Even the fraction of target matchings using each edge is bounded below by a positive constant independent of $q$. Indeed the outer states are fixed in number. Each state lifts to the same number of internal switch choices, and in any applicable switch the needed internal edge occurs in at least half its local choices. Every edge can be covered in some outer state. The constant here concerns this fixed small input.

A blind table is chosen before the row and column permutation is known, with at most $s$ distinct entries available for blue edges. For a fixed table randomly permute rows and columns independently. In either anchor chain the squares use disjoint pairs of rows and disjoint pairs of columns. Every target matching activates one of the two anchor chains. If each chain has a singular square, the total target coefficient vanishes. For a given active chain group the terms according to all choices outside a singular square. Summing the two remaining terms produces its zero determinant, regardless of the rest of the graph.

By the [two-row collision bound](palette.md#6-the-lower-bound-from-disjoint-squares), conditionally on any previously exposed $j$ squares in one chain, the next square is nonsingular with probability at most

$$
\left(1-\frac{2s-1}{s^3}\right)
\left(\frac{n-2j}{n-2j-1}\right)^2.
$$

Use the first $q$ squares in each chain and a union bound over the two chains. Since $n\ge4q$, the product of the correction factors over one chain is bounded by an absolute constant. Thus every list covering all permutations needs at least a constant times $(1-(2s-1)/s^3)^{-q}$ tests for $s\ge2$. Below order $\sqrt{n/\log n}$ this is superpolynomial. It suffices to count the available values on the blue positions because the obstructing squares are blue. A one-symbol blue test always fails.

For an upper bound, the first surviving homogeneous part about one has degree $qH$. At that degree the only possible macrostate with nonzero signed sum is the unique A solution and anchor, the entirely dummy B state and the corresponding single selector route. Other modes either require more active switches or have cancelling splices. Every active square must contribute exactly its linear part and every other factor its constant term. Up to a fixed nonzero scalar this gives

$$
\prod_{\text{active switches}}
(X_{u,0}+X_{2,2}-X_{u,2}-X_{2,0}).
$$

Thus the [explicit bounded-factor construction](response-alphabet.md) applies with degree bound one after every row and column permutation. This proves the matching alphabet order on this connected class. It does not give the same constructive bound on general graphs.

## 6. What the observation model hides

In §4 even an adaptive procedure reading just the entire signed polynomials from fewer than $q$ edits **per call** sees the same transcript on the three examples. There is no assumption limiting the number of calls. The statement concerns this oracle, not an agent reading the input graph. The latter can inspect the colour array immediately. The [stronger encoding](template.md) transfers the observation restriction to an entire fixed-size input space.

## 7. Checks

The following internal replays used CPython 3.13.17 and the standard library.

~~~sh
python3 -B test_serial.py graph 9
python3 -B test_serial.py graph 16
python3 -B test_serial.py probes 9 20261217
python3 -B test_serial.py probes 16 228
python3 -B test_serial.py extract 0 9
python3 -B test_serial.py extract 2 9
~~~

The graph checks built all three instances at each length, verified the labelled uncoloured edge sets coincide, and constructed physical covers in the feasible cases. The counts in §1 use the exact number of internal choices per outer configuration. At each length 28 groups of probes, on a total of 84 matrices, gave identical results within each group below the edit threshold. At exactly nine edits and $Y=2$ modulo 1,000,003, the first two instances gave distinct residues 477,440 and 677,957.

Full degree grids at the same set of 27 edited positions gave the coefficient at 933 modulo 1,000,003. The first input gave zero in a 3,003-point interpolation. The third gave 443,902 in a 2,988-point interpolation. The grids used independent upper bounds on red degree from the physical incidences.

[Serial.lean](../Serial.lean) checks the local two-by-two identity, the product bound for untouched switches and arithmetic implications. The matching involutions, graph-level probabilities, complete oracle statement and asymptotic bounds above are paper proofs.
