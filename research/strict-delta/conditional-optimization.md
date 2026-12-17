# A limited optimization consequence and a failed direct generalization

[Main feasibility argument](tu-feasibility.md) · [Directed deletion (DD)](directed-deletion.md)

## 1. The scope of the optimization claim

Let $P=\{x\in\mathbb Z^n:Tx\le b\}$ with $T$ totally unimodular, and $A=\{\gamma^Tx:x\in P\}\subseteq G$ with $G$ a fixed finite abelian group of order $q$. Consider a prescribed $r\in A$ satisfying
$$
\text{there is no } H\le G,\quad H\ne\{0\},\quad r+H\subseteq A. \tag{1}
$$
The test includes $H=G$. For a cyclic group of prime order, (1) just says that the spectrum is proper. For general groups the condition is local to the target and can be checked by the feasibility algorithm.

**Claim under the same DD input as the main proof.** For every fixed $G$, there exists a polynomial-time algorithm minimizing any integral binary linear cost over the fiber of each target satisfying (1), including detection of unboundedness. The variant in §4.1 searches for a verifiable deletion around any feasible point of the specified label. It does not require knowing the DD constants. Merely finding a feasible point with a trial budget would not certify its optimality.

The condition is restrictive. In particular it does not give a general optimization algorithm for targets that lie in complete cosets. Even a proper spectrum alone for a larger group can encode a full spectrum in a subgroup by adding an unused group factor.

## 2. Cost proximity

Run the main feasibility algorithm first. A negative rational recession direction of the relaxed problem can be scaled to an integral direction and then multiplied by $q$ to preserve every group value. Thus any nonempty target fiber is unbounded below in that case. Otherwise take an integral optimum $x^0$ ignoring the group, by TU. This works with ordinary LP and the nonnegative split-variable formulation in the main proof.

In the translated kernel of Section 1 of the main proof, every conformal circuit in a feasible difference is individually feasible from $x^0$ and has nonnegative cost there. Hence deleting a zero-label subsum cannot increase the cost. Starting from an optimal target point gives an optimal representative using at most $q-1$ such circuits. Consequently both the real-coordinate clipping and the port bounds of the main proof preserve **one optimum** per residue. At any recursive call anchor the box at an unconstrained optimum of that call and keep the cost offset. All sign changes are also applied to the costs.

For every child position compute its attainable labels as in the main proof and compute minimum costs recursively only for the local labels satisfying (1) in that table entry. A label used in any complete solution of label $r$ automatically satisfies this local condition. Otherwise changing the child alone would exhibit $r+H$ in the original spectrum. This observation applies also to a clipped parent because every retained assignment is genuine. In a bounded-rank center retain the lowest cost for each row sum and group value, ignoring unpriced child options. This keeps any required optimum.

## 3. The unlabelled LP after fixing interfaces

For a graphic or cographic center we will fix **positions and labels of a bounded number of tables**, and in the cographic case also a bounded number of node potentials relative to prescribed roots. The fixed tables are costed from their computed entries. For all other tables return to their original TU linear systems, with no group constraint, including all of their real columns and their original linear costs. Keep the clipped interval bounds at this center. No independent choices of arbitrary nonlinear prices are assumed.

This unlabeled LP has integral optima. Here is a vertex proof. Keep the central arc values or the normalized central potentials, the port vectors and the actual internal variables of every unfixed child. Local extended systems with the ports are TU by the calculation in Section 2.4 of the main proof. They consist of equations and integral boxes, after using the two-coordinate representative of a triangle. At a vertex of the whole LP take in each child the minimal face containing its local point. These faces just fix additional tight bounds. Their real port projections are still boxes intersected with the fixed-sum plane, with integral extrema, by that same proof. A fixed table contributes a point in port space.

Consider the resulting central polytope with these projected bounds. It is an integral flow polytope in the graphic case, or an integral difference-constraint polytope in the cographic case. The hub construction for a flow can be used with the ports as the arc variables. Fix roots, and keep any additional fixed potentials at integer values. If the central point were not a vertex, take two distinct central points on opposite sides of it and lift each into the chosen local faces. Their difference gives a nonzero direction respecting all homogeneous gluing equations and tight local bounds. A sufficiently small step in both signs from the original point is feasible by relative interior in each face, a contradiction. Hence the central point is integral. With it fixed, each local lift is a vertex of its fixed-port TU fiber and is integral. This proves the assertion. Remaining gauges are removed by roots. Only bounded real variables and polynomially bounded potentials are needed, so ordinary polynomial-time LP followed by vertex selection suffices.

## 4. Bounded choices around an unknown optimum

We need the following elementary observation. A sequence of $q-1$ nonzero group elements has subset sums containing a whole nontrivial subgroup. Start with $\{0\}$ and successively add the two-element sets $\{0,g_i\}$. Either the cardinality increases each time, giving the whole group, or a nonempty intermediate sumset containing zero is invariant under a nonzero translation. In the latter case it contains the cyclic subgroup generated by that translation. Later summands preserve this inclusion. For $q=1$ use ordinary LP throughout.

Take any solution of the target class as a reference. For the cographic argument below take an optimum, for the proof only. At most $q-2$ of its active table entries have multiple labels. Otherwise choose a nonzero increment in each and vary them independently at fixed positions to contradict (1). Fix these exceptional tables at their chosen positions and labels. The others have singleton labels at the reference. We show that a bounded number of additional guesses makes the total label constant on all remaining assignments.

### 4.1 Graphic piece

Use the port digraph of Section 3 of the main proof at this reference, with the exceptional tables removed and no quotient initially. Every disjoint cycle collection gives a genuine change from the reference. Thus its spectrum cannot contain a nontrivial subgroup. DD deletes boundedly many ports to reduce the subgroup generated by cycles. Remove their entire tables, fixing those tables at their reference positions and labels.

If the surviving cycle subgroup $J$ is nontrivial, work inside each strongly connected component with potentials making all internal arc labels lie in $J$, and ignore intercomponent arcs. The union of these components has proper spectrum in $J$ by (1). Apply DD to this union labelled in $J$, again deleting the touched blocks entirely. No new cycles are created by deletion. Continue until all surviving cycles have value zero. This takes at most $\lfloor\log_2 q\rfloor$ strict subgroup decreases.

Now any other assignment agreeing on the fixed tables differs on the rest by a balanced multiset of unit transfers with their actual total label change, by reverse label decomposition in Section 3.3. Pair the arrivals and departures at each original node using the zero connectors, allowing a zero-length connection on the identical port. The result splits into closed walks. Each has label zero. Thus every such assignment has the reference total. No unknown potential has to be guessed by the algorithm. This already suffices if DD bounds are supplied and the fixed entries are guessed around an optimum.

**Removing the numerical bound.** Use the feasibility algorithm at this center to get one assignment of label $r$ with the clipped bounds. At its reference positions remove the multi-label tables as above. Enumerate further block deletions by increasing number until every surviving cycle has value zero. This is testable by potentials, and the previous argument guarantees bounded size for this reference as well. Do **not** assume that an optimum agrees with the reference on the removed blocks. Reopen all of them by the component dynamic program in §3.4 of the main proof, with subgroup $K=\{0\}$ and a minimum price per state.

More explicitly, try all priced positions and labels of each removed block. For each component and its transition also enumerate whole positions and priced labels at every hub touched by a nonzero crossing. An unpriced option cannot occur in a solution of label $r$ by §2. In the remaining local flow instance the label is constant for these chosen boundary values because the potential formula in the main proof has residual group zero. For this instance solve the LP of §3, using the unlabelled child lifts, fixing ports of zero external deviation and using the remaining nodal demands. All choices returned by this LP have the same total label, and the minimum is attained integrally. Count costs once at each hub. Use minimum plus addition over transitions with the same crossing state and label. This keeps the cheapest realization of each state and in particular the target optimum, without an a priori DD budget.

### 4.2 Cographic piece

Normalize one potential per connected component to zero. Keep the positions of the exceptional tables fixed. All remaining feasibility constraints on potentials are integral difference bounds. Write $p^*$ for the reference. Consider the feasible positive unit changes $p^*+\mathbf1_U$ where $U$ contains no normalized root. Let $D(U)$ be the possible total label increments relative to the reference at that change. Fixed tables keep their chosen label. In particular $D(\varnothing)=\{0\}$.

The family of feasible $U$ is closed under unions and intersections because difference constraints are preserved by coordinatewise maxima and minima. In addition
$$
D(U)+D(V)\ \subseteq\ D(U\cap V)+D(U\cup V). \tag{2}
$$
For each port formed from two potentials, the new differences at the minimum and maximum lie between the two old differences and add to their sum. This follows from monotonicity and translation equivariance of min and max. Apply the table exchange property separately in each block. Subtracting twice the reference gives (2).

Take an inclusion-minimal vertex set $Z$ hitting every feasible $U$ with a nonzero possible increment. For each $z\in Z$ there is a witness $U_z$ meeting $Z$ just at $z$. Shrink it to an inclusion-minimal feasible set admitting a nonzero increment. The shrunken set must still contain $z$ since $Z$ hits every witness. Pick $g_z\in D(U_z)\setminus\{0\}$. For any subfamily, add its members successively by (2). At each stage the intersection of the next member with the previous union is a proper feasible subset of that member, since its private $z$ is missing. Its only increment is zero. Thus the union admits the sum of the selected $g_z$. If $|Z|\ge q-1$, the subset-sum observation contradicts (1). At most $q-2$ fixed potentials therefore kill all nonzero positive unit changes. The same proof applies to negative unit changes $p^*-\mathbf1_U$, with min and max interchanged.

Fix both sets of potentials at their reference values. For any other assignment of potentials take the difference from $p^*$, split it into its positive upper level sets and negative lower level sets, and use the corresponding unit changes separately. Each difference across a pair of vertices changes conformally under these steps. Hence each single step is feasible, leaves all named potentials and fixed table positions unchanged, and has only zero total increment. To see that this suffices for the final assignment with its actual labels, decompose those changes of labels **block by block**. For a step the local port change is zero or a unit transfer, since there are at most three ports. With the reference label singleton, exchange between the reference and the final local assignment splits off that particular step and leaves the remaining changes, exactly as in Section 3.3. Zero changes can be assigned zero increment. Repeat in the same order on every block. The sum across blocks at each step is in its $D(U)$ or negative counterpart, hence zero. This proves constancy on the pinned set.

## 5. Algorithm and scope

Use the adaptive procedure in §4.1 at a graphic center. At a cographic center enumerate up to $q-2$ exceptional tables, their positions and their priced labels. Also enumerate at most $2(q-2)$ prescribed potentials and their values in the normalized polynomial range. For each guess solve the LP of Section 3, combine the actual witnesses and check the target label and cost. Discard wrong labels. It is unnecessary to decide whether a guess has the constancy property. The guess belonging to an optimum has it, so the cheapest accepted solution is optimal. No false witness is accepted. The number of local enumeration choices is polynomial for fixed group by DD. The table recursion is balanced as before. Costs have polynomial bit length by clipping and ordinary LP, and the original cost is evaluated at reconstructed solutions.

For each table we compute the unweighted spectrum and optimal prices for the indicated targets. These can be computed together bottom up at each recursive call. Retain the full feasible tables for the proofs about alternatives, even when a given label has no price. In a bounded-rank piece omit unpriced options only in the price calculation. The existence of an optimal assignment of priced entries for every required target was proved in Section 2.

A limitation of this argument is visible already in the graphic case. If the target lies in a full coset, the deletion iteration can stop at a nontrivial subgroup whose cycle spectrum is full. Even having polynomial-time existence witnesses for every residue does not supply the cheapest ones.

## 6. A counterexample to bounded original-coordinate pinning

A stronger conjecture would say that whenever a group value is missing, at every reference one can fix a bounded number of original coordinates or individual slacks at their reference values so that the residual changes generate a proper subgroup. The next family refutes that claim.

For arbitrary $n$ take
$$
0\le x_i\le1,\qquad -1\le y_j\le0,\qquad x_i-y_j\le1
\quad(1\le i,j\le n),
$$
with integers and label $2\sum_i x_i-3\sum_j y_j\bmod6$. The matrix is TU, being a transpose of incidence with unit rows. At the zero reference positive $x$ and negative $y$ cannot coexist. For $n\ge2$ the spectrum is $\{0,2,4\}\cup\{0,3\}$, missing 1 and 5. Any one original coordinate or slack touches at most one index of each type. With fewer than $n$ pins, some untouched $x_i$ can be increased alone and some untouched $y_j$ decreased alone. Their increments 2 and 3 generate the whole group, even though they cannot be taken together. Pinning all $x_i$ suffices, so the minimum here is exactly $n$.

This example also gives a regular-kernel version through slack variables and translated coordinates. It does not contradict the main feasibility theorem, which processes the cographic piece by ideals, or the optimization statement here, because the reference label zero lies in full nontrivial subgroups.
