# Supplement verification

[Archive](README.md) · [Initial five checks](../checks.md) · [Algorithm guide](../algorithm-guide.md)

This is a set of internal reproductions. All 26 commands below completed with exit status zero and assertions enabled. The lines below each command are its standard output. The first five commands rerun the initial checks. The other 21 run the archived programs. No unpublished input is required. The scripts contain their own seeds or enumerate fixed inputs. Iteration order and timing can differ.

Run with CPython 3.11.15 and NetworkX 3.2.1. Start in `research/matching-notes/`. The remaining archive contains additional experiments with other dependencies.

Each archived Python file also compiled in memory, and each C++ translation unit passed a syntax check with Apple Clang 21.0.0. These checks establish neither correctness nor the ability to link every optional dependency. To repeat the syntax checks from `archive/`, run

```sh
python3.11 -B -c 'from pathlib import Path; [compile(p.read_bytes(), p.name, "exec") for p in Path(".").glob("*.py")]'
for f in *.cpp; do clang++ -std=c++17 -fsyntax-only "$f" || exit 1; done
```

A result such as `inconclusive` for a limited search is an allowed return value. In particular, the bipartite pin tests check the answers actually returned under a budget. All 6,457 calls to the expanding branch in the small porosity test fell back to subset enumeration. Neither the general pin theorem nor the asymptotic running time follows from these runs.

### 1. [check_algebra.py](../check_algebra.py)

```sh
python3.11 -B check_algebra.py
```

```text
PMs 9 artificial paths [[8, 0, 4, 2, 6, 3, 7, 11], [8, 0, 4, 3, 7, 11], [8, 0, 4, 9], [9, 4, 0, 5, 1, 7, 3, 10], [9, 4, 0, 7, 3, 10], [10, 3, 7, 11]] cycle [0, 5, 1, 6, 2, 4, 0]
dependent pairs on edges mod C [(1, 6)] C ['67/578', '-200/2023', '1/289', '2/2023']
all path edges project to independent pairs
field 3 signed edge sums 240, including 80 cycle-only tests
field 5 signed edge sums 240, including 80 cycle-only tests
field 7 signed edge sums 240, including 80 cycle-only tests
field 19 signed edge sums 240, including 80 cycle-only tests
```

### 2. [check_deletions.py](../check_deletions.py)

```sh
python3.11 -B check_deletions.py
```

```text
restricted vs free [18] [17, 18]
restricted vs free [17] [17, 18]
proxy branches Counter({'free': 30230, 'two': 26940, 'relink': 20916, 'self': 15409, 'other': 4622}) different with nonempty restricted Counter({'free': 2})
Petersen costs [0, 2, 2, 2, 2, 2] half-difference pairing 5
Counter({'split': 46264, 'freeX': 1212, 'freeY': 909, 'reopen masks': 512})
```

### 3. [check_odd_cycles.py](../check_odd_cycles.py)

```sh
python3.11 -B check_odd_cycles.py
```

```text
closures=59 completed=57 core_matchings=3078 graphs=686 max_size=129529 new_starts=17520 odd_pairs=372 roundtrips=44 solutions=1100 targets=2080
All checks passed.
```

### 4. [check_pins.py](../check_pins.py)

```sh
python3.11 -B check_pins.py
```

```text
Four vertices, q=3 {'empty': 343, (0, 0): 1971, (1, 1): 1620, 'full': 162}
Complete K6, normalized, q=3 {(0, 0): 1, (1, 1): 150, 'full': 19482, (1, 2): 20, (2, 2): 30}
K3,3, q=3, minimum pin count at every reference: 2
Parallel pairs, prime 3 minimum pins 1
Parallel pairs, prime 5 minimum pins 3
Parallel pairs, prime 7 minimum pins 5
```

### 5. [check_relations.py](../check_relations.py)

```sh
python3.11 -B check_relations.py
```

```text
Our matching indices in public order [5, 4, 6, 7, 3, 2, 1, 0]
1 8 []
2 36 []
3 120 []
4 330 []
5 791 [[(0, 2, 5, 7, 7), (1, 3, 4, 4, 6)]]
independent rows on M1..M7 modulo two [0, 1, 2, 3, 4, 6, 8]
{'graphs': 52, 'perfect matchings': 1560, 'two-deletions': 6734}
```

## Archive runs

Change directory once before the remaining commands.

```sh
cd archive
```

### 6. [verify_matching.py](../archive/verify_matching.py)

```sh
python3.11 -B verify_matching.py
```

```text
完全二分图的颜色矩阵
RRBRBRRRRR
BBRRRRRRRR
BRBBRRRRRR
BBRRRRRRRR
RRBRBRRRRR
RRRRRRRBBB
RRRRRBBRRR
RRRRRRBBBB
RRRRRBBRRR
RRRRRRRBBB
检查 3628800 个排列，恰含一条红边的完美匹配共 144 个。
一个见证（每行对应的列号，从 0 开始） (2, 0, 3, 1, 4, 7, 5, 6, 8, 9)
一次红边项的 46 个整数系数（从常数项到 45 次项） (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
A 块，0 条红边，匹配数为 4，系数为 (0, 0, -4096, -10240, -10496, -5632, -1664, -256, -16, 0, 0)
A 块，1 条红边，匹配数为 8，系数为 (0, 0, -6144, -15360, -15744, -8448, -2496, -384, -24, 0, 0)
B 块，0 条红边，匹配数为 12，系数为 (0, 0, -2048, -3072, -1664, -384, -32, 0, 0, 0, 0)
B 块，1 条红边，匹配数为 12，系数为 (0, 0, 3072, 4608, 2496, 576, 48, 0, 0, 0, 0)
全部核验通过。
```

### 7. [check_affine.py](../archive/check_affine.py)

```sh
python3.11 -B check_affine.py
```

```text
12 68 4095 105504 48 (0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10)
all zero coefficients 67
det evaluations 67
variation 61 1388678893080865165107891293023291957978485470689862484508959462915788184355331075211264000000000000000000000000
variation 61 18725786814356614498313809428683341552507203449280891232054029928173800125678736091425560564294487054788266797162593222255047067968750000000000000000000
variation 61 3202129768468027695054626004046095240187084800000000000000
```

### 8. [verify_mod_three.py](../archive/verify_mod_three.py)

```sh
python3.11 -B verify_mod_three.py
```

```text
controls passed, including K3,3 without a real affine lift and dense K10,10
random multigraphs 420 all witnesses checked by number of residues [(0, 104), (1, 127), (2, 76), (3, 113)]
exhaustive 1 x 1 graphs 4 by number of residues [(0, 1), (1, 3)]
exhaustive 2 x 2 graphs 256 by number of residues [(0, 49), (1, 153), (2, 54)]
exhaustive 3 x 3 graphs 262144 by number of residues [(0, 25057), (1, 77679), (2, 109836), (3, 49572)]
```

### 9. [check_blue_slots.py](../archive/check_blue_slots.py)

```sh
python3.11 -B check_blue_slots.py
```

```text
2 Counter({'templates': 15, 'instances': 15, 'yes': 15, 'choices': 15, 'trace': 15, 'best': 15, 'full_yes': 15})
4 Counter({'choices': 14548, 'collision': 12389, 'negative': 6183, 'templates': 875, 'trace': 875, 'best': 158, 'instances': 135, 'yes': 101, 'full_yes': 101, 'only_p2_fails': 42, 'full_no': 34, 'nonempty_no': 19})
6 Counter({'choices': 157559, 'collision': 116480, 'negative': 58215, 'templates': 2106, 'trace': 2054, 'instances': 260, 'best': 252, 'yes': 167, 'full_yes': 167, 'full_no': 89, 'only_p2_fails': 74, 'nonempty_no': 47})
8 Counter({'choices': 526508, 'collision': 436272, 'negative': 218116, 'templates': 2474, 'trace': 2095, 'instances': 295, 'best': 262, 'yes': 176, 'full_yes': 176, 'full_no': 112, 'only_p2_fails': 80, 'nonempty_no': 57})
done Counter({'choices': 999884, 'collision': 800780, 'negative': 400372, 'templates': 4022, 'trace': 2105, 'instances': 299, 'best': 266, 'yes': 180, 'full_yes': 176, 'full_no': 112, 'only_p2_fails': 84, 'nonempty_no': 57})
stack and both slow NO examples passed, subset checks 1350
```

### 10. [ultra_check_80_rank.py](../archive/ultra_check_80_rank.py)

```sh
python3.11 -B ultra_check_80_rank.py
```

```text
graphs with exact width 96 minimizations checked 480
width-one matching 8 minimizations 1 tree (0, (1, (2, (3, ((6, 7), (4, 5))))))
width-one matching 12 minimizations 2 tree (0, (1, (2, (3, ((8, 9), (4, (5, ((10, 11), (6, 7)))))))))
width-one matching 18 minimizations 3 tree (0, (1, (2, (3, ((11, 12), (4, (5, ((13, 14), (6, (7, ((15, 16), (8, (9, (10, 17))))))))))))))
```

### 11. [ultra_check_80_shortcuts.py](../archive/ultra_check_80_shortcuts.py)

```sh
python3.11 -B ultra_check_80_shortcuts.py
```

```text
tight path [[0, 4, 1, 5, 6, 2, 7, 3]] completions 2
unrestricted K(h,h) nonminimal family checked
{'graphs': 1135, 'optimal': 44827, 'path M': 3, 'path N': 2, 'cut types': 1443718}
```

### 12. [ultra_check_80_slots.py](../archive/ultra_check_80_slots.py)

```sh
python3.11 -B ultra_check_80_slots.py
```

```text
{'graphs': 23, 'empty rows': 0, 'largest': 2688, 'yes': 294, 'no': 201}
large 3096 max bag 198 positive lower bounds [('x', 2, 26), ('x', 2, 26), ('z', 2, 26)]
positive shifts decoded
```

### 13. [check_paired_ridges.py](../archive/check_paired_ridges.py)

```sh
python3.11 -B check_paired_ridges.py
```

```text
{'permutations': 410, 'gcd_moves': 6, 'final_shifts': 0, 'layers': 1273, 'diagonal_hit': 1248, 'tree_edges': 8158}
```

### 14. [check_ridge_walk.py](../archive/check_ridge_walk.py)

```sh
python3.11 -B check_ridge_walk.py
```

```text
D=3 layers=1 ridges=3 successful=3 negatives=0 max_distance_to_success=0
D=5 layers=24 ridges=180 successful=170 negatives=1 max_distance_to_success=1
D=7 layers=1080 ridges=18144 successful=15792 negatives=23 max_distance_to_success=2
D=9 layers=80640 ridges=2903040 successful=2309904 negatives=1571 max_distance_to_success=4
D=11 layers=400 ridges=30004 successful=21656 negatives=8 max_distance_to_success=5
D=13 layers=480 ridges=73375 successful=48709 negatives=12 max_distance_to_success=4
```

### 15. [check_third_turn.py](../archive/check_third_turn.py)

```sh
python3.11 -B check_third_turn.py
```

```text
Counter({'minors': 30360, 'cube': 26008})
padded 60 positions 401412
0 0 0 44985 1
1 0 0 52473 0
2 3 1 93393 2
2 1 1 52473 0
4 4 2 342879 2
4 4 1 322719 2
roundtrips 7
```

### 16. [check_budget_center.py](../archive/check_budget_center.py)

```sh
python3.11 -B check_budget_center.py
```

```text
{'edge and set inequalities': 3600, 'independent inside/outside labels': 7414, 'genuinely fractional bag': 304, 'joint rounding': 2578, 'non-root center': 1863, 'two large directions': 172}
```

### 17. [ultra_check_228_round.py](../archive/ultra_check_228_round.py)

```sh
python3.11 -B ultra_check_228_round.py
```

```text
{'grid optima': 31750, 'mixed': 7514, 'nonintegral vertices': 791, 'same cost': 9134, 'two-stage cases': 1000}
```

### 18. [ultra_check_228_tree.py](../archive/ultra_check_228_tree.py)

```sh
python3.11 -B ultra_check_228_tree.py
```

```text
{'center reconstructions': 112987, 'centers': 5982, 'coincident cuts': 82, 'crossed trees': 1376, 'double large': 16, 'forced labels': 1085, 'graphs': 1596, 'internal directions': 49252, 'multiple crossing cases': 994, 'nontrivial projections': 357, 'old sign packages': 98236, 'two directions': 12337}
```

### 19. [ultra_check_228_score.py](../archive/ultra_check_228_score.py)

```sh
python3.11 -B ultra_check_228_score.py
```

```text
{'constant cases': 4, 'graphs': 480, 'restorations': 112672, 'shores': 53760}
```

### 20. [check_porosity.py](../archive/check_porosity.py)

```sh
python3.11 -B check_porosity.py
```

```text
Counter({'opt': 56042, 'shore': 40142, 'pin': 8503, 'expand': 6457, 'subset': 6457, 'graph': 4278, 'branch': 2652, 'near': 1854, 'cut': 1552, 'mix-expand': 178, 'mix-cut': 158, 'center-yes': 49, 'force': 22, 'center-no': 7, 'big-no': 3, 'big-yes': 3})
```

### 21. [ultra_check_291_cases.py](../archive/ultra_check_291_cases.py)

```sh
python3.11 -B ultra_check_291_cases.py
```

```text
all 2+2 mod 3 {'graphs': 4096, 'matchings': 18432, 'tables': 9978, 'pinned_tables': 7486, 'inconclusive': 2310, 'checked_cycles': 7998, 'full_inconclusive': 1392}
additional {'graphs': 804, 'matchings': 9996, 'tables': 2240, 'pinned_tables': 1826, 'checked_cycles': 1734, 'inconclusive': 608, 'full_inconclusive': 161}
one pair None {2: (2,), 1: (1,), 0: (0,)}
CPython 3.11.15 NetworkX 3.2.1 recursion limit 1000
chain 4 0 ok [0]
chain 1000 0 ok [0]
star 5 4 ok [1, 0]
star 510 509 ok [1, 0]
star 1010 1008 ok [1, 0]
```

### 22. [ultra_check_291_revision.py](../archive/ultra_check_291_revision.py)

```sh
python3.11 -B ultra_check_291_revision.py
```

```text
SCCs [{1}, {3, 4}, {5}, {2}] residues [0, 1, 2, 3]
SCCs [{2, 3, 4, 5}] residues [0, 1, 4]
direct preselection and augmenting chain passed 2000
```

### 23. [ultra_check_301_routes.py](../archive/ultra_check_301_routes.py)

```sh
python3.11 -B ultra_check_301_routes.py
```

```text
PMs 9 artificial paths [[8, 0, 4, 2, 6, 3, 7, 11], [8, 0, 4, 3, 7, 11], [8, 0, 4, 9], [9, 4, 0, 5, 1, 7, 3, 10], [9, 4, 0, 7, 3, 10], [10, 3, 7, 11]] cycle [0, 5, 1, 6, 2, 4, 0]
dependent pairs on edges mod C [(1, 6)] C ['67/578', '-200/2023', '1/289', '2/2023']
all path edges project to independent pairs
```

### 24. [ultra_check_302_edges.py](../archive/ultra_check_302_edges.py)

```sh
python3.11 -B ultra_check_302_edges.py
```

```text
field 3 signed edge sums 240, including 80 cycle-only tests
field 5 signed edge sums 240, including 80 cycle-only tests
field 7 signed edge sums 240, including 80 cycle-only tests
field 19 signed edge sums 240, including 80 cycle-only tests
```

### 25. [ultra_check_304_ports.py](../archive/ultra_check_304_ports.py)

```sh
python3.11 -B ultra_check_304_ports.py
```

```text
restricted vs free [18] [17, 18]
restricted vs free [17] [17, 18]
proxy branches Counter({'free': 30230, 'two': 26940, 'relink': 20916, 'self': 15409, 'other': 4622}) different with nonempty restricted Counter({'free': 2})
```

### 26. [ultra_check_304_cuts.py](../archive/ultra_check_304_cuts.py)

```sh
python3.11 -B ultra_check_304_cuts.py
```

```text
Petersen costs [0, 2, 2, 2, 2, 2] half-difference pairing 5
Counter({'split': 46264, 'freeX': 1212, 'freeY': 909, 'reopen masks': 512})
```
