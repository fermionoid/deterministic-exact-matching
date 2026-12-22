# Reproducible checks and limitations

**[@syoummer](https://github.com/syoummer), with Codex assistance.** These are internal, proof-aware checks. We compared with the [upstream notes at 437bec5](https://github.com/fermionoid/deterministic-exact-matching/tree/437bec55d3589f12e4ea5d81da67498deda4eb65/research) and the [earlier submission](https://github.com/fermionoid/deterministic-exact-matching/pull/2). No blind check of the manuscript or end-to-end implementation of the proposed algorithms is claimed.

## Running the checks

Run in this directory with assertions enabled. We used CPython 3.11.15 and NetworkX 3.4.2. Only the first script imports NetworkX. Each of the remaining scripts uses the standard library.

```sh
python3.11 -B check_orders.py 3800
python3.11 -B check_replicas.py 6000
python3.11 -B check_faults.py 10000
python3.11 -B check_windows.py
python3.11 -B check_examples.py
python3.11 -B check_segments.py
python3.11 -B check_reopening.py
```

### Reproductions

The first four scripts are cleaned-up versions of our earlier experiments. We reran them after preparation and obtained the same counters.

* [Ordered prefixes](check_orders.py), seed 1080. Compare the omitted-row supports with reachability after blocking the exceptional pairs and inactive sources. Check both sides of 32,314 joins against enumeration. In 55 cases the number of exceptions exceeds the deficit times the group order. The larger bound in [§6](bipartite-fpt.md) is intentional.
* [Replicated determinants](check_replicas.py), seed 1081. Compare direct expansions with signed counting using matching edge multiplicities. 4,815 trials have a permutation term. Some include cancellation across products, some include repeated physical endpoints. The layouts in this test put the columns last.
* [Faults](check_faults.py), seed 1082. Compare exhaustive arc-failure tests with the recursive marking of representatives using small binary matroids and exhaustive minimization. All 9,610 necessary items were marked. Excess marks are allowed.
* [Local windows](check_windows.py), seeds 446 and 7446 for the two join families. Exhaust the small binary path patterns and all nonempty magnitude sets through 12. The join families test local interpolation conditions related to [the dense argument](dense.md). They do not implement its large-constant algorithm.

### Additional enumeration for this submission

* [Examples](check_examples.py). The five-position example in [§3.3](forbidden.md) attains the five lifted totals below. The endpoint of the lifted interval need not escape modulo four. The rectangular example has four columns whose (row, label) lists in order are `[(0,0),(1,0),(2,1)]`, `[(1,0),(0,3),(3,0)]`, `[(2,0),(3,0),(4,1)]` and `[(3,0),(1,1),(2,3)]`. It has five exceptions with deficit one and group order four. Finally a vertex-subset matching oracle compares all 729 absent/blue/red assignments on four vertices against the [parity gate in §6](dense.md). It checks every pair deletion on the 604 matchable inputs. Minimal padding of three tests the equivalence and bicritical property. The degree bound needs the larger size specified in the proof.
* [Segments](check_segments.py), seed 212012. Each input has complete bipartite clusters and straight zero-cost joins. We directly enumerate the gains of all bijections on each requested pair of subsets, then compose the sets. The reported pairs give the first common stationary step and its frequency in 500 trials per group. The script tests the cardinality inequality and a common potential from the star at track zero. Width is three for the group of order two and four otherwise. This does not test localization, arbitrary directed clusters, or the external grid theorem.
* [Reopening](check_reopening.py). Enumerate matching totals in the [Petersen example from the earlier deletion note](../holes.md) before and after removing two nonadjacent outer vertices, and for the upper triangular family in [§8.1](reopening.md) at orders two through ten. The latter explains why a bound on the number of states alone cannot control explicit output size.

## Observed output in command order

```text
[('above_dq', 55), ('distinct', 3748), ('gaps', 37212), ('instances', 3800), ('joins', 32314), ('max_bad', 21), ('max_d', 9), ('signals', 74285), ('signals_bad', 22124)]
[('cancel_between_products', 159), ('identical_parallel', 2349), ('multiplicity', 193), ('nonzero', 1623), ('order_1', 1761), ('order_2', 1705), ('order_3', 1349), ('tested', 4815)]
[('cases', 10000), ('essential', 9610), ('faults', 49089), ('loose', 2342), ('marked', 14111), ('nodes', 71518), ('unmarked', 20903)]
path {'colorings': 559240, 'targets': 170745, 'tight': 201}
join {'nontrivial': 2885, 'h=2': 959, 'h=1': 1078, 'single_side': 1066, 'h=4': 257, 'h=3': 514, 'h=5': 77}
reserve {'sets': 4095}
long {'targets': 2946, 'fills': 1652}
lifted totals [(0, 5), (1, 4), (2, 4), (3, 4), (4, 1)]
column covers 17 exceptions [[1], [2, 3], [3], [1]]
padding 729 matchable 604 pair deletions 59268
Z2 [(1, 13), (2, 436), (3, 51)]
Z3 [(1, 11), (2, 410), (3, 79)]
Z4 [(1, 9), (2, 303), (3, 185), (4, 3)]
V4 [(1, 6), (2, 306), (3, 186), (4, 2)]
Petersen [0] [0, 1]
triangular [1, 2, 4, 8, 16, 32, 64, 128, 256]
```

The [two checks of the prime-pinning reconstruction](reconstruction.md) are mathematical comparisons. The numerical tests above check neither the geometry in Appendix A nor all the hypotheses of the lifting argument.
