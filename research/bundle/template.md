# One labelled topology for all inputs of a given order

**Research draft for independent review.** This extends the [serial comparison](serial.md) and the [adjacent-count construction](adjacent.md). It is an oracle limitation for a particular family of tests on [Chao Xu's Exact Matching question](https://chaoxu.prof/pages/open-problems.html). No lower bound for algorithms given the colour array is claimed. Developed with Codex for @fermionoid.

## 1. The input and the oracle

Fix $2m$ old vertices with $m\ge2$. For each sufficiently large integer $q$ specified below there is a single connected, simple, labelled, uncoloured graph and a single target $T$. Its number of vertices and edges is $O(m^2q)$. Every simple input and target $0\le r\le m$ can be encoded by changing **only the edge colours** of this graph. A separate bipartite template works for all balanced bipartite inputs in the given shore order.

* The feasibility answers agree. Witnesses project and lift. In a yes instance every physical edge belongs to some target solution.
* Up to a common global sign the unit generating polynomial is always $C(Y^{T-1}+Y^{T+1})$, with the same nonzero $C$ for the entire family.
* Allow a query to return the entire signed generating polynomial after assigning arbitrary multipliers on positions of its choice and keeping every other multiplier at one. Every query with fewer than $q$ edited positions has the same answer on every encoding. This holds even for formal indeterminates on those positions.
* Conversely, $q$ edits detect a change to any one specified input slot between two encodings. At most a polynomial number of such calls suffices to read back the encoded input. This does not decide that input automatically.
* On a yes instance the minimum edit count to make the target coefficient nonzero is $q(2m+3)$. A support achieving that minimum identifies an old solution.

For example one may take $q$ linear in $m$. The graph then has order $\Theta(m^3)$ and in a yes instance revealing the target requires $\Theta(m^2)$ edits near this centre. These statements concern each query separately. A procedure changing a growing collection of entries cumulatively leaves the model once it exceeds the budget relative to the unit table.

## 2. Fixed real slots and an extra digit

Put $H=2m+3$, $R=m+1$ and $B=6H$. Add $m$ private vertex pairs to the input. Of these pairs, the first $m-r$ are forced red and the other $r$ are forced blue. Add one more red pair and one more blue pair, as well as the separate blue anchor from [the preceding argument](adjacent.md#2-an-anchor-bit-for-each-copy). Thus there are $2H$ vertices per input copy. A full real matching using only allowed positions must use all added pairs. Its real red count is $R$ exactly when the old red count is $r$.

Use all unordered pairs among the $2H-2$ nonanchor vertices as real slots, or all opposite-shore pairs for the bipartite construction. A slot is either **blue**, **red** or **missing**. Every position other than an input edge or one of the specified extra pairs is declared missing. A missing position is still physically present. Its extra charge will prevent its use in the active copy. All three slot types occur for every input. The only real slot incident to either anchor vertex is the anchor itself.

For the two copies put $k,l$ for the numbers of real pairs, $u,v$ for missing slots used, and $x,y$ for red slots used. Use the code

$$
C=B^2(2k+3(H-l))+B(2u+3v)+2x+3y .
$$

It is implemented with charges at the same gates as before. For a real port in A the guard pays $B^2$ in the unscaled code. For a dummy port in B it pays $3B^2/2$. The other two guard choices cost zero. The unscaled real charges in A for blue, red and missing are respectively $0,2,2B$, and those in B are $0,3,3B$.

Let $a,b$ indicate use of the two anchor edges. Triple the unscaled code and add guard charges to obtain

$$
F=3C+q_A(1-a)+q_B b,\qquad
q_A=3(2HB^2+2R)-1,\qquad q_B=3(3HB^2-3R)-1 .
$$

Write $F_0=9HB^2+q_A$ and $T=F_0+6B^2+6B+10$. The idle options $(j,d,c)$, specifying the number of real, missing and red pairs, are exactly

$$
(0,0,0),\quad (1,0,0),\quad (1,0,1),\quad (1,1,0).
$$

With A active the desired charge is $F_0+1-9jB^2+9dB+9c$, and with B active it is $F_0-1+6jB^2+6dB+6c$. For each, use the selector charge $T$ minus this value. Every selector cost is at least five. As before there is one route for each zero-idle option and two cancelling routes for every other option. Preserve the two blue splices.

After undoing the splices, reduction modulo three forces the prescribed anchor bits because $F-F_0$ is congruent to $a-b$. Now the two lower digits in base $B$ of $C$ are at most $5H<B$, so the three digits are read separately. The top digit fixes both counts $k,l$ by the same two-versus-three argument as [the original decoder](fullrank.md#3-two-copies-and-a-selector). At each lower digit the idle entry is zero or one. Thus the two scaled sums determine both entries, since a nonzero change in the idle entry cannot be divisible by two or three. In particular the active copy uses no missing slots and has real red count $R$. This proves both directions of the decision reduction. [Serial.lean](../Serial.lean) gives the digit and recovery implications.

## 3. Keeping every edge and hiding the input

Give every real slot the [chain of switches](serial.md#2-a-switch-with-two-completions-in-either-state) of length $q$ in A or $q+1$ in B, taking $q\ge9B$. Put the scaled charge on that many meter edges, one per switch, and leave all other meter edges blue. The largest such charge is $9B$. Hence no topology depends on the slot type. Only meter colours encode information. The guards, selector, dummy paths, splices and their ordering are fixed by $m,q$ and the choice of general or bipartite template. The number of slots is $O(m^2)$. Guard and selector subdivisions cost $O(m^3)$ vertices, absorbed in the stated bound.

In any yes instance an arbitrary nonanchor slot may be activated in idle mode, even a missing one. It leaves a completely matchable dummy remainder. The anchor has both states available by selecting which copy is active. The additional fixed pairs guarantee both colours among nonanchor idle choices, and a missing cross position between added pairs guarantees the last choice. Thus the [target coverage argument](fullrank.md#4-connecting-the-three-even-pieces) and the two completions per switch apply to every edge.

For a query changing fewer than $q$ entries, cancel all terms with at least one active chain by switching on its first untouched square. This is a weight-preserving sign reversal. Every remaining term has every real chain inactive, so all input-dependent meter edges are absent. The polynomial is identical across encodings. With no edits the remaining cancellation is exactly the two-selector calculation. If there are $M$ real slots per copy including the anchor, the common coefficient magnitude is $d^2 2^{M(2q+1)}$, with $d=H+1$ in the bipartite case and $d=1$ in the general one.

Editing one active-only square edge in each of the $q$ switches on a given A slot exposes its charge, as in [the sharp threshold argument](serial.md#4-two-different-edit-thresholds). All other active chains still cancel. Thus the extra polynomial has a nonzero coefficient and the two degrees in it are shifted by an amount that distinguishes all three slot types. Inspecting all slots reads back the input, including the target from the extra forced pairs.

Finally the activated copy always contains $H$ real pairs. For the requested coefficient fewer than $qH$ edits leave an untouched square among them. At exactly $qH$ edits a chosen solution in A together with all forced pairs can be exposed and recovered as in the preceding note. For a fixed simple input family, the graph size and the inverse transformations are polynomial whenever $q$ is polynomial in $m$.

## 4. Verification boundary

This uniform three-symbol template is a construction proof. The materialized tests in [serial.py](serial.py) concern the two-colour variant. Decoding of the three digits was also checked by enumerating the aggregate states up to the following bounds, including flag consistency. These tests exercised 248 mode and target combinations.

~~~sh
python3 -B test_serial.py balance 3
python3 -B test_serial.py balance 7
python3 -B test_serial.py balance 9
python3 -B test_serial.py balance 12
~~~

The graph-level proof uses the stated local switch and connection rules. Neither the finite tests nor Lean constitute a formalization of the complete reduction.
