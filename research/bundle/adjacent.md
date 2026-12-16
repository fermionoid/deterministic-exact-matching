# Both adjacent coefficients can survive while the middle one hides Exact Matching

**Research draft for independent review.** This strengthens the [invertible-centre reduction](fullrank.md) for [Chao Xu's problem](https://chaoxu.prof/pages/open-problems.html). It is a reduction, not an assertion of computational hardness for all algorithms. Developed with Codex for @fermionoid.

[Construction](fullrank.py) · [Tests](test_adjacent.py) · [Lean arithmetic](../Adjacent.lean)

## 1. Statement

Given a graph on $2h$ vertices with $h\ge2$ and a target $0\le r\le h$, we construct in polynomial time a simple connected graph with a target $T$. The new count $T$ is attainable exactly when $r$ was attainable in the input. Witnesses map in both directions. The usual unweighted signed generating polynomial in the new red variable $Y$ is exactly

$$
c\big(Y^{T-1}+Y^{T+1}\big),\qquad c\ne0.
$$

For general graphs this is the Pfaffian in the stated vertex order. For balanced bipartite input we obtain a bipartite instance with this property for the ordinary determinant of the matrix with entries $0,1,Y$. In particular the matrix is invertible at every nonzero real value. Both adjacent red counts occur, with the **same sign** in the signed polynomial.

On a yes instance every edge occurs in a matching at $T$. Changing the multipliers of fewer than $h+1$ edges leaves the target coefficient zero. Exactly $h+1$ increments by one suffice. As before, the minimum successful support determines a solution of the old problem. For simple inputs the new order is $\Theta(h^2)$. The [connectivity amplification](fullrank.md#6-amplification-without-disturbing-the-unit-evaluation) applies unchanged.

The statement does not require detecting whether all edges are extendible at the desired count. It says that an algorithm correct under these promises would solve arbitrary inputs. In particular an algorithm that works only when the two known neighboring counts differ by two would still have to handle the transformed problem.

## 2. An anchor bit for each copy

Add one disjoint blue edge to the old graph. Write $H=h+1$. Every perfect matching of the augmented input uses this **anchor** and the target is unchanged. In the bipartite version add one endpoint per shore.

Use the two copies, gates and selector of [the first reduction](fullrank.md#3-two-copies-and-a-selector), with $H$ in place of $h$. In this note put $B=6H$ and use

$$
C(k,l,x,y)=B(2k+3(H-l))+2x+3y .
$$

Here $k,l$ are the numbers of real pairs, $x,y$ their original red counts and $a,b$ the indicators that the anchor is used in copies A and B. The guard state of the first anchor endpoint in each copy detects its indicator, since this endpoint has exactly one real neighbor. Let

$$
D_A=2HB+2r,\qquad D_B=-3HB+3r,\qquad
q_A=3D_A-1,\qquad q_B=-3D_B-1.
$$

Both charges $q_A,q_B$ are positive. Triple the old copy costs. Add $q_A$ to the guard route used at that endpoint when A does not use the anchor. Add $q_B$ to the guard route used there when B uses it. These are ordinary nonnegative integer costs. Use the same odd paths as before to realize them with red and blue edges. The total in the two copies is

$$
F=3 C(k,l,x,y)+q_A(1-a)+q_B b.
$$

Let $F_0=3 C(0,0,0,0)+q_A$ be the cost of two wholly dummy copies. Then

$$
F-F_0=3\left(C(k,l,x,y)-C(0,0,0,0)-D_A a-D_B b\right)+a-b .
$$

This leaves a separate residue that identifies which copy uses the anchor.

## 3. Decoding and target coverage

Put $T=F_0+6B+10$. The idle states $(j,c)$ are $(0,0)$ and a single original edge of a colour present **before** adding the anchor. In particular there is no need to add a new blue idle option just because the anchor is blue.

For active A take the cost $F^*$ at $(k,l,x,y,a,b)=(H,j,r,c,1,0)$. For active B use $(j,H,c,r,0,1)$. The selector route costs $T-F^*$. The values of $F^*$ in the two cases are respectively

$$
F_0+1-9Bj+9c,\qquad F_0-1+6Bj+6c .
$$

All selector costs are at least five. Use one route for **each** zero-idle option and two cancelling alternatives for each one-edge idle option. Use the same two blue splices as in [§4 of the first reduction](fullrank.md#4-connecting-the-three-even-pieces).

After undoing any splices, attaining $T$ forces $F=F^*$. Modulo three, $a-b$ must be the prescribed $1$ or $-1$. The three possible differences $0,1,-1$ have distinct residues. Thus the two bits are forced. Subtracting the two known extra charges and dividing by three recovers the first reduction's digit comparison. It forces all four values $k,l,x,y$. In particular the idle copy cannot use the anchor, and the active copy projects to a true old solution.

In a yes instance any original edge may be taken as a single idle edge. The anchor is always taken in the active copy and always absent in the idle one. Guards, dummy routes, selector routes and splices can be covered exactly as in [the first reduction](fullrank.md#4-connecting-the-three-even-pieces). Hence the promise on all edges still holds. Only a constant number of guard charges have order $H^2$. The other guard charges have order $H$, and each real or dummy pair uses constant space.

## 4. Why the signs are equal

At the unit evaluation, cancel the two alternatives on the first active splice if present, then on the first real pair if present, then on a paired selector option. Only the two single selector paths with both copies entirely dummy remain. Their costs are $F_0+(T-F_0-1)=T-1$ and $F_0+(T-F_0+1)=T+1$.

For the general ordered graph both selector routes have the ordinary private path order and therefore the same sign. Their common coefficient has magnitude one by the complete-graph dummy calculation.

For bipartite input put all actual left vertices before all actual right vertices. Replace the order swap used to realize a cancelling pair by two **lengths differing by two** at the same red cost. The two odd paths form a cycle divisible in length by four, and toggling reverses the permutation sign. A direct blue edge and its alternate path of length three work by the same rule. The two single selector routes have costs differing by two and lengths differing by four. Their union cycle has length two modulo four, so these two signs agree. Dummy routes all have length three. Relative to the ordinary dummy determinant, each selected dummy route has a common extra sign. Both copies together give coefficient magnitude $(H+1)^2$ because both dummy matrices are $J+I$. The Pfaffian-to-determinant conversion introduces only a common sign.

For the edit bound use the untouched-alternative involution on the $H$ real pairs in the active copy. To reveal a solution, change one multiplier on each of the $H$ chosen A routes including the anchor. Terms with B active still have an untouched B pair. The argument for the surviving A terms is unchanged. All these comparisons concern exact signed sums, not parity of the number of solutions.

## 5. Checks

Use CPython 3.13.17 and Lean 4.37.0. Exact integer recursions distinguish the unsigned target count from the signed coefficient. Independently, the sparse scalar test builds the actual bipartite matrix and eliminates it without contracting paths, modulo 1,000,003.

~~~sh
python3 -B test_adjacent.py decode 25
python3 -B test_adjacent.py even
for i in 0 1 2 3 4 5 6 7 8 9 10 11
do
    python3 -B test_adjacent.py graph "$i"
done
for i in 0 1 4 7
do
    python3 -B test_adjacent.py natural "$i"
done
python3 -B test_adjacent.py natural 0 4
cd ..
python3 -B verify_all_lean.py Adjacent
~~~

| Index | Vertices | Target | Target matchings | Only nonzero Pfaffian degrees | Common coefficient |
| ---: | ---: | ---: | ---: | --- | ---: |
| 0 | 6,186 | 927 | 9,488 | 926 and 928 | -16 |
| 1 | 6,180 | 933 | 0 | 932 and 934 | 16 |
| 4 | 6,124 | 933 | 8,912 | 932 and 934 | 16 |
| 6 | 10,008 | 1,599 | 2,346,624 | 1,598 and 1,600 | -1 |
| 7 | 13,990 | 2,451 | 11,223,168 | 2,450 and 2,452 | 36 |

The twelve graph checks comprised eight yes cases and four no cases. In each yes case all physical edges were covered and a revealing edit set was verified. The arithmetic check considered 1,932 option codes. The simple even-chain regression covered four targets in each of 720 vertex orders. The sparse test checked four field values on each of four bipartite outputs and on a 43,302-vertex amplification.

A test implementation initially lost one half of a split even chain when the new endpoint had a smaller vertex number. Sorting those two endpoints repaired it. A separate run was stopped when the memoized largest case used excessive memory. Branching on the vertex with the fewest available partners and bounding the cache resolved this. The replay including the original tests completed all 34 work items.

[Adjacent.lean](../Adjacent.lean) checks the anchor residues, neighboring offsets and the two decoding implications, importing [FullRank.lean](../FullRank.lean). It does not certify the matching construction, determinant sign analysis or implementation.
