# Reproduction of the integer layer solver

[signed.py](signed.py) implements [the sign calculation](signed.md), independently of the regional pricing method in [proof.md](proof.md). It uses the Python standard library. Endpoints and edge IDs start at zero. Each edge is a triple consisting of two endpoints and its red bit. Parallel copies keep their identifiers. The exceptional set is specified separately as a subset of edge IDs.

## Example

From this directory run Python with the following input.

~~~python
from signed import solve
edges = [(0, 1, 1), (2, 3, 1), (4, 5, 0),
         (0, 2, 0), (1, 3, 0), (2, 4, 0), (3, 5, 0)]
result = solve(6, edges, target=1, extra={3, 4, 5, 6}, budget=2, rank_cap=0)
print(result)
~~~

The background is a matching, with no crossing. The sole solution for one red edge uses indices 0, 5, 6. Its exceptional endpoints are 2, 3, 4, 5, so the positive coefficient is 12. The tested list holds triples of exceptional count, residual binary rank and coefficient. The number of red edges is fixed throughout.

* **yes** carries a checked matching unless recovery was explicitly disabled. The decision-only mode uses a nonzero coefficient.
* **no** rules out the integer target, including when a trivial condition rules it out before algebraic testing.
* **unknown** means there are untested layers within the automatic upper bound. A zero coefficient still rules out its individual layer. Passing None for both caps gives complete but potentially exponential search.

## Tests on 16 December 2026

CPython 3.13.17, assertions enabled. The following commands identify the input partitions and the seeds used. The rank and dense modes interpret the two integers as size parameters. No remote services, solver libraries or random sign substitutions are needed by the tests.

~~~sh
python3 -B test_signed.py all4 0 729
python3 -B test_signed.py random 81141 100
python3 -B test_signed.py rank 3 10
python3 -B test_signed.py dense 12 8
python3 -B test_signed.py dense 23 16
~~~

| Family | Scope | Result |
| --- | --- | --- |
| Four vertices | All 729 simple absent/blue/red edge assignments, one seeded exceptional set per graph | 5,595 layer coefficients checked, 2,187 targets, 820 witness checks |
| Six or eight vertices | 100 seeded graphs with a repeated physical edge when nonempty | 1,736 layer coefficients checked, 434 targets, 218 witness checks, 60 layers using a nontrivial character sum |
| Rank controls | Antipodal chords on paths with 3 through 12 pairs, plus three boundary cases | 93 target tests including 26 direct layer comparisons in the three boundary cases |
| Mixed background on 24 vertices | 8 red and 4 blue original pairs, target 5, at most 3 extra edges | Certificate 6,128,115,056,640. Recovered original IDs 3 through 11 and 15, 35, 56 |
| Mixed background on 46 vertices | 16 red and 7 blue original pairs, target 13, at most 3 extra edges | Certificate 261,999,858,053,283,840. Decision only |

The small oracle independently generates matchings and sums products of absolute endpoint differences. It compares the integer layer coefficient, including its magnitude, with the solver's value. The first two families also test the incomplete mode. For example the budget-one, rank-zero mode returned unknown on 396 of the four-vertex target queries. These were not counted as negative answers.

The antipodal rank family has a blue spanning path and red chords $(i,i+h)$ on $2h$ vertices. With no exceptional edges the unreduced rank is $h-(h\bmod2)$ and the layer identity makes it zero. Zero red edges are always possible. For a positive count $r$ the two blocks of consecutive selected chord endpoints have even-length intervening gaps exactly when $r$ and $h$ have the same parity. More generally the odd distances between consecutive selected endpoints over a shift of $h$ force that parity, and selecting the first $r$ chords suffices.

For the two dense checks the first $h$ input edges are disjoint pairs $(2i,2i+1)$, the first $a$ red. Every other pair is an exceptional blue edge, in lexicographic order. Removing three red pairs is necessary to reach $a-3$. With a budget of three additional edges this is sufficient precisely when the six exposed vertices are rematched without reusing a removed pair. There are eight such pairings. The analytic check therefore sums eight times the Vandermonde product for each of the $\binom a3$ sets of removed red pairs. Only this separate checking formula loops over those triples. It gives 448 and 4,480 actual matchings on the respective three-edge layers.

There are 264 and 1,012 exceptional candidates, giving 3,031,864 and 172,227,220 raw triples before disjointness checks. These figures illustrate the size of an avoided enumeration. They are neither a runtime comparison nor evidence that the instances are difficult for all other algorithms.

## Coverage

These results check the implementation on the inputs listed. The proof of the character identity and the algorithmic bound are separate. The checks do not establish small rank, a small exceptional budget, or a polynomial running time for general graphs. Raw timings are deliberately omitted as performance depends on the order and the amount of term cancellation.
