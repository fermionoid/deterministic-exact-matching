# What was tested

[Main proof](tu-feasibility.md) · [Marker-tree appendix](marker-tree.md) · [Directed deletion](directed-deletion.md)

These checks were written and run by Codex as part of the same investigation. They are internal tests. Run the commands below from `research/strict-delta/`. The seed index runs from 0 through 63 in each large suite. The reproducible pseudorandom seeds are 3286801 plus that index for the graphic suite, 731561 plus the index for the mixed suite and 1990701 plus the index for the ideal suite.

All tests are finite. They check the indicated algorithmic steps and examples. They do not establish a universal bound for directed deletion, implement a general matroid recognizer, or verify the whole proof formally. Python 3.10+ and only the standard library are needed. Run from this folder with assertions enabled.

## Graphic center

~~~sh
python3 -B graphic_tables.py
python3 -B verify_transfer.py
python3 -B verify_transfer.py --first 0 --count 64 --cases 200
~~~

[graphic_tables.py](graphic_tables.py) implements the full table algorithm of §3, including reference flow, reserves, cycle subgroup computation, component transitions, subgroup recursion, adaptive budgets and witness recovery. It enumerates sets of whole blocks instead of sets of ports. Each deletion of b ports is covered by deleting their at most b blocks. The class is intended to expose the proof logic on small inputs.

[verify_transfer.py](verify_transfer.py) generates small tables from bounded arcs, hidden potential choices, an explicit nonlinear three-port table and linear box tables with optional extra labels. It checks the box and exchange properties. For every instance it independently enumerates the joint choices of port positions and labels, checking balances and group coordinates. It tests a zero-budget upper bound, an adequate-budget equality, the final result, and all returned witnesses. The suite includes repeated node incidences, signed reference shifts, infeasible requirements, cyclic groups of composite order and noncyclic groups. The 16 representations include isomorphic groups in different coordinates.

The recorded run used 64 independent seeds with 200 instances per seed on Python 3.13.17.

|Quantity|Observed|
|---|---:|
|Instances|12,800|
|Assignments in the direct enumeration|7,039,661|
|Infeasible instances|1,552|
|Full spectra|6,059|
|Witnesses checked|60,952|
|Strict supersets at budget zero|2,331|
|Largest budget actually needed for recovery|3|
|Maximum proper-subgroup recursion depth observed|3|
|Disagreements or failed seeds|0|

A fixed coordinate has no residual arc. If its port and hub are in different components, it contributes zero deviation. The first smoke test exposed an implementation oversight on this case. The solver now classifies the port by endpoint components even in the absence of a residual arc. The recorded run used this correction.

## Two orientations of a mixed 3-sum

~~~sh
python3 -B cographic_tables.py
python3 -B verify_star.py
python3 -B verify_star.py --count 64 --cases 32
~~~

[verify_star.py](verify_star.py) fixes a triangle of the complete graph $K_5$ and a three-edge star of $K_{3,3}$ representing a triangle of its dual. After gluing there are seven real graphic coordinates $x$ and six real cographic coordinates $y$. At the graphic side the three net changes are the cyclic differences of the three right-hand potentials of the cographic side. Direct elimination gives a six-row matrix on 13 columns. The check finds 351 negative and 384 positive unit maximal minors and 981 zero maximal minors. Of the 127 nonzero binary cycles, 74 are support-minimal. The test enumerates all signings on each such support up to global reversal and finds exactly one kernel signing. The eight one-side circuits give zero port change and the 66 crossing circuits give permutations of $(-1,0,1)$.

For every trial choose independently a signed binary interval per real coordinate and a group label per column. Test all $2^{13}$ assignments in the original equations. Then enumerate the right child and call the graphic solver. Independently enumerate the left child and use [cographic_tables.py](cographic_tables.py) on the right. The latter implements the threshold poset and supports both the exchange-based bound and the more general finite Ramsey bound. The mixed suite was replayed with the two bounds and they gave the same spectra. The counts below count each instance only once. Both orientations reconstruct full vectors and check them against the raw equations.

|Quantity|Observed|
|---|---:|
|Trials|2,048|
|Assignments in the direct equation check|16,777,216|
|Assignments satisfying the equations|14,308|
|Child entries with multiple labels|7,061|
|Full spectra|391|
|Reconstructed witnesses checked, both orientations combined|15,030|
|Disagreements or failed seeds|0|

Both suites used three workers, with 64 separately recorded seeds per suite. Each seed was counted once.

## Cographic generator and pin checks

~~~sh
python3 -B verify_ideals.py --count 64 --cases 32
~~~

[verify_ideals.py](verify_ideals.py) adds 2,048 separate instances with Boolean potentials, random implications and local label choices from eliminating a hidden potential. It checks the new $4(q-1)$ bound in §4.1 against 800,960 assignments, including 314 instances in which an ideal with more maximal generators than the bound was actually excluded. All 6,839 returned witnesses passed. For 745 target references satisfying the no-coset hypothesis, the script also tried the structural pin test in [the optimization note](conditional-optimization.md). Of these, 107 used at least one exceptional table and 168 had nonzero changes in both directions. All tests passed. This checks the pinned-label assertion on the selected instances, not an implementation of the price LP.

The last suite and mixed replay used 64 seeds in a separate verified run with three workers and no failures. The three finite suites together cover 16,896 instances, with different kinds of checks.

## Scope limits

* The second suite uses one fixed mixed matrix, not 2,048 different decompositions. Its small potential domains do not stress the large theoretical Ramsey threshold.
* The graph suite tests the adaptive rule through exact answers on small instances. It cannot certify the asymptotic upper bound on the necessary deletion budget.
* The [earlier paired example](check_h4.py) concerns the information lost by restricted residue queries. The new table solver keeps additional structure.

## Lean check of local implications

[TableCore.lean](TableCore.lean) was compiled twice from the same content on Lean 4.37.0 using only Init. Reproduce the check with

~~~sh
lean -j 1 TableCore.lean
~~~

The SHA-256 of the verified source was
~~~text
42bff62037ba314269a508ee93eda300432da915c8e058b1863ac9a34b3514a2
~~~

The exit code was zero with no warnings on the final source. The eight printed axiom reports use at most the standard Lean axioms propext, Classical.choice and Quot.sound. There are no proof placeholders.

|Declaration in PortTransfer|What it checks|
|---|---|
|every_intermediate|For conformal three-port steps written after permutation/sign as pairs of nonnegative counts summing to at most one, any permitted intermediate count pair is selectable.|
|merge_zero, simultaneous|From table exchange and the unique projected baseline, simultaneous internal arcs whose incoming and outgoing loads are separately at most one give a true combined displacement and label.|
|potential_recovery|If all allowed unit increments agree with an additive potential, exchange and the unique reference label propagate it to any conformal sequence with its actual final label.|
|can_correct|A translation stabilizing a set containing zero belongs to the set.|
|tension_pair|The two potential differences after min and max are intermediate and preserve the sum.|
|sum_on_union|The private-witness induction in the optimization note under its stated exchange and proper-subset hypotheses.|
|triangle_coordinates|Equality of the three cyclic differences is equivalence modulo a common integer shift.|

The Lean development assumes the relevant abstract table properties as explicit parameters. It does not prove regular matroid decomposition, total unimodularity of the port lifts, existence of the directed wall, the dynamic-programming running time, or the main theorem end to end.

## Separate checks of the extensions

Run the [small exact arithmetic script](verify_extensions.py) with
~~~sh
python3 -B verify_extensions.py
~~~

The script checks 513 rank-two matrix inputs, including 192 with regular row matroid and 17 satisfying the sum-free-product sufficient condition of [§3.4](beyond-strict.md). On the regular cases it tests 951 row bases and 23,775 vectors of basis coordinates. The output-integrality test kept 14,487, of which 1,552 failed the saturation-index test, exactly as predicted by directly inverting the basis. Twenty regular inputs had gcd one without a unit-determinant row basis. This does not check higher-dimensional circuit interpolation.

The same run verifies the modulo-six obstruction for n = 2, 3, 4 by enumerating all distinct sets of fewer than n pins after merging identical pin effects. There were 9, 121 and 2,325 such sets respectively. Each left increments generating the whole group. These extension examples are separate from the 16,896 center and transfer checks.

## Filled wall strips

[verify_cross.py](verify_cross.py) tests the change to the definition of the cross in [the deletion argument](directed-deletion.md). On a subdivided wall of order 16, for the dimensions corresponding to m = 2, the first selected row's outgoing end provides an entry with no exit reachable in the literal union. In the filled region (1,806 vertices) all 28 exits are reachable from every one of the 28 entries. For every deletion of one vertex and every pair of entries the test computes the set of exits missed by both. This set never has size two or more. By Menger this checks all 142,884 choices of two entries and two exits, with arbitrary pairing. Separately, 3,510 middle-column rotations for m from 2 through 7 were checked for clear routes, restoration of the occupied rows and exactly one wrap. These checks do not address the linked-wall existence theorem or all values of m.

~~~sh
python3 -B verify_cross.py
~~~
