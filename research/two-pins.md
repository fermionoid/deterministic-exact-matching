# Matchings modulo three in general graphs. Do two pinned edges suffice?

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[Five-pair enumeration](verify_pins.py) · [SAT generator](pins_cnf.py) · [Tests](test_pins.py) · [Related vertex-deletion algorithm](holes.md)

## 1. The question

Give edges weights in $\mathbb Z/3\mathbb Z$. Allow undirected parallel edges but no loops. Write $A(G)$ for the set of perfect matching sums. An edge set $P$ is a **certificate** if some perfect matching contains $P$ and all perfect matchings containing $P$ have the same sum. The certificate may be empty.

**Conjecture.** If $1\le |A(G)|\le2$, a certificate of size at most two exists. We may choose the matching freely. The statement for arbitrary orders remains open.

* **One edge is insufficient.** In $K_{3,3}$ number both sides $0,1,2$ and set $w_{ij}=[j-i\equiv1\pmod3]$. Of the six permutations, the even ones have weight 0 and the odd ones weight 1. Prescribing a single edge leaves two permutations of opposite parity.
* **Motivation.** Removing the certificate endpoints leaves a graph with a perfect matching and a constant matching weight. If the conjecture holds, enumerate up to four vertices with the [deletion algorithm](holes.md). If successful, recover the original graph's full residue table. If a matching exists but no such deletion works, all three residues must occur. Any absolute constant bound would suffice. This concerns modulo three alone.
* **Progress.** Section 3 gives a hand proof through ten vertices and a local restriction for arbitrary graphs. Section 4 extends the finite check to twelve vertices. Section 5 gives reductions valid at all sizes. Testing one proposed certificate and proving the conjecture are separate questions.

## 2. Necessary properties of a counterexample

Assume a counterexample. Normalize one matching sum to 0 and the other residue to 1 using vertex potentials and, if needed, negating all weights. Adding $\pi_u+\pi_v$ to each edge $uv$ shifts every perfect matching by the same total. For a fixed reference matching $M$ we can set every edge of $M$ to zero.

**Mutual exclusion.** For a partition of the vertices into $X,Y$, we have $A(G[X])+A(G[Y])\subseteq A(G)$. Two sets of at least two elements each sum to the entire group modulo 3. If one side has two values and the other side is matchable, the other side must have constant weight.

Call an even cycle **conformal** if its vertex deletion leaves a perfect matching, and **weight-changing** if its two alternating edge sets have different weights. Two parallel edges count as a cycle of length two. Symmetric differences guarantee a conformal weight-changing cycle.

* One alternating choice on such a cycle is a certificate, since the exterior has constant weight by mutual exclusion. Every such cycle in a counterexample has length at least six. Usable parallel edges therefore have identical weights and can be merged.
* Prescribe any two edges of $M$. A matching of different weight still contains them. Its symmetric difference with $M$ contains a weight-changing cycle avoiding them. There is exactly one, since two disjoint weight-changing alternating cycles could be flipped independently.
* If a shortest conformal weight-changing cycle has length $2s$, then $3\le s\le |V(G)|/2-2$. There is no chord between opposite parities of positions on it. Such a chord splits the cycle into two odd-length paths. Match the chord and the interiors of the paths to obtain a third matching. It differs from the two original choices by shorter conformal even cycles, which cannot both preserve weight.

## 3. A restriction on five reference edges

**Proposition.** Suppose every conformal cycle of length two or four preserves weight and there are exactly two perfect matching sums. No perfect matching can contain five edges such that every three of them are the reference edges of a weight-changing alternating six-cycle.

**Proof.** Call the five reference edges pairs, each with two endpoints. Suppose every triple has such a cycle. Normalize the reference weights to zero so every replacement has gain 1. Keep only the reference edges and edges used in those cycles. Each pair of distinct pairs $i,j$ has at least one connecting edge.

If a connector $uv$ occurs in one of these cycles, the edge joining the reference mates of $u,v$ cannot exist. It would be a chord between opposite parities of a shortest conformal weight-changing cycle. The four possible connectors split into two opposite pairs. At most two can be retained and two retained ones must meet.

Say $i$ is **fixed toward** $j$ if all retained connectors between them use the same endpoint at $i$. At least one side of each pair of pairs is fixed. Each endpoint can be fixed toward at most one other pair, or the six-cycle on the corresponding triple would use the endpoint twice. We need at least $\binom52=10$ fixed endpoints and have exactly ten. Equality holds throughout. Every pair of pairs has two connectors. Direct an arrow from the fixed side to the other. Each pair sends two arrows from distinct endpoints and receives two.

In any triple of pairs, if the arrows form a directed triangle, the outgoing endpoint at each pair is prescribed and the incoming arrow must use the remaining endpoint. There is a unique replacement. In a transitive triple the two incoming arrows at the sink can exchange endpoints, giving two replacements. These differ by a conformal four-cycle, so both gains are 1.

Record two replacements for each triple, repeating the unique choice when necessary. Fix the two physical edges of an arrow $i\to j$ and consider the three choices of the third pair.

* With the other in-neighbor of $j$, each landing endpoint is used once.
* With an out-neighbor of $j$, the incoming arrow uses the endpoint left over by the outgoing one, twice. The two out-neighbors use distinct endpoints.

Every physical connector is therefore counted three times. The total gain must be zero modulo 3. But it is also $2\binom53=20\equiv2\pmod3$, a contradiction.

**Corollary.** The conjecture holds through ten vertices. Otherwise Section 2 leaves only $|V|=10,s=3$. After any two of the five pairs are fixed, the remaining three must support a weight-changing six-cycle, contrary to the proposition.

The [enumerator](verify_pins.py) does not assume the arrow structure. It chooses a six-cycle for each triple and rejects opposite connectors. The 24,576 surviving lists give 768 distinct labeled union graphs. Replacement counts and edge multiplicities were checked on every one.

## 4. Finite computation on twelve vertices

Take a counterexample of minimum order. Remove unusable edges and coalesce equal parallel copies. It is connected, since mutual exclusion leaves just one component with varying weight, and a certificate there would also work in the original graph. By Section 2 it suffices to examine simple graphs and, at order twelve, $s=3,4$.

The [formula generator](pins_cnf.py) performs an exhaustive Boolean satisfiability (SAT) check. A counterexample would make the corresponding conjunctive normal form (CNF) satisfiable. Here are the normalizations and constraints for independent checking.

### Numbering and weights

1. Number a shortest conformal weight-changing cycle consecutively $0,\ldots,2s-1$. Fix an exterior perfect matching. Use the adjacent pairs $\{2i,2i+1\}$ as the reference matching. We may take 0 to be a cycle vertex with an exterior neighbor by connectivity and the freedom to interchange the alternating choices.
2. Set the entire cycle path except its closing edge to zero by vertex potentials, then zero the exterior reference edges. The closing edge has value 1 or 2, made 1 by negation if necessary. Forbid noncycle chords joining opposite parities of cycle positions.
3. Number the exterior matching edges pair by pair. At each step choose the least numbered vertex $b$ adjacent to an unnumbered vertex. Give an adjacent new pair numbers $a,a+1$, with $a$ adjacent to $b$. Connectivity permits continuation and the first pair has $b=0$. The chosen $b$ values are nondecreasing. Add opposite potentials on the new pair to make $ba$ have weight zero, preserving previously fixed weights.
4. Each remaining possible edge is absent or has one of three weights. For every present $uv$ require that $G-u-v$ have a perfect matching.

Step 3 removes some symmetry. Unique representatives of isomorphism classes are unnecessary.

### Subset recurrence and logical constraints

For every even vertex set $X$ and residue $i$, let $D_{X,i}$ mean that $G[X]$ has a perfect matching of weight $i$. The empty set admits only 0. For nonempty $X$, choose its least vertex $u$ and disjoin over $v\in X-\{u\}$ and $a\in\mathbb Z/3\mathbb Z$,

$$
D_{X,i}\ \longleftrightarrow\
\bigvee_{v,a} \big([w(uv)=a]\wedge D_{X-\{u,v\},i-a}\big).
$$

All three edge flags are false for an absent edge. Encode all AND and OR gates by equivalences in both directions. For each partition into even sets $X,Y$ impose the following.

* Forbid simultaneous truth of $D_{X,i}$ and $D_{Y,2-i}$.
* If $|X|<2s$ and $Y$ is matchable, $X$ has at most one attainable value. Otherwise $X$ contains a shorter conformal weight-changing cycle.
* If $|X|\le4$, $D_{X,i}$ holds and $Y$ is matchable, both $D_{Y,-i}$ and $D_{Y,1-i}$ must hold. The matching on $X$ fixes at most two edges and is extendible.

Apply the last two conditions also with $X,Y$ exchanged. The generator enumerates unordered partitions by the part not containing vertex 0. The conditions are necessary. Conversely a satisfying assignment gives exactly weights 0 and 1, with the third condition excluding every extendible certificate of size zero, one or two. A separate subset recurrence tests any candidate obtained from a satisfying assignment.

### Reproduction

Use Python 3.10 or newer in this directory. The default tests and DIMACS generation use only the standard library. Use a new output filename on each run.

~~~sh
python3 -B -m unittest -v test_pins
python3 -B verify_pins.py
python3 -B pins_cnf.py 12 3 --cnf example.cnf
~~~

Full verification uses [PySAT](https://pysathq.github.io/docs/html/api/solvers.html) and [DRAT-trim](https://github.com/marijnheule/drat-trim). Install the solver in a virtual environment and put the independent checker on the executable path. The following commands use CaDiCaL 1.9.5. The twelve-vertex, six-cycle case is the slowest. Large formulas and proofs are generated locally on demand.

~~~sh
python3 -m pip install 'python-sat==1.9.dev27'
python3 -B pins_cnf.py 10 3 --cnf q103.cnf --solve --proof q103.drat
drat-trim q103.cnf q103.drat
python3 -B pins_cnf.py 12 4 --cnf q124.cnf --solve --proof q124.drat
drat-trim q124.cnf q124.drat
python3 -B pins_cnf.py 12 3 --cnf q123.cnf --solve --proof q123.drat
drat-trim q123.cnf q123.drat
~~~

| Vertices | Shortest changing cycle | Variables | Clauses | DIMACS SHA-256 with LF endings |
| --- | --- | --- | --- | --- |
| 10 | 6 | 13,001 | 55,928 | `c5641e073d8643a725bcb80b45e1a83d67731d5918f20368b4c5b9e0dbe18b26` |
| 12 | 8 | 63,340 | 265,822 | `81c34261f9dcc250d67657dd62f75f547489d13879250c43dcb040bd7dfeb106` |
| 12 | 6 | 73,181 | 296,974 | `ed35ab45d9641677b2365fad24e72da86b8adc4cd2d0b2ee2ff0dd6aeced1ca6` |

All three formulas returned `UNSAT` and all three separate DRAT-trim proof checks returned `s VERIFIED`. The SHA-256 of `drat-trim.c` used here was `d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee`. In the twelve-vertex, six-cycle case the core contained 72,729 original clauses and the checker reported 13,935,672 resolution steps. The checker establishes unsatisfiability of the formulas. The graph-to-formula reduction still needs separate review, especially the numbering and normalization in Step 3. Larger counterexamples are not excluded by this computation.

## 5. Reductions for arbitrary orders

### 5.1 A sufficient condition

Name the two residues $0,1$ and read them as ordinary real values $f(M)\in\{0,1\}$. If there is a real affine representation

$$
f(M)=c+\sum_{e\in M}a_e,
$$

then a certificate of at most two edges exists. The zero-valued matchings form a nonempty proper face of the perfect matching polytope. By Edmonds' description, recalled in [Section 6 of the deletion note](holes.md), some inequality is tight on the face and slack on a matching of value 1. Equivalently, if the average of all zero-valued matchings were strict for every nonidentical inequality, we could extend the line from a value-1 point through that average a little farther, producing a negative value.

For a nonnegativity inequality, pin the corresponding edge. For an odd-cut lower bound, a value-1 matching uses at least three cut edges, and pinning any two rules out all value-0 matchings. This sufficient condition misses the example of Section 1. The three even permutations and three odd ones have equal sums of incidence vectors but different sums of $f$.

### 5.2 Leaves and degree-two vertices

The simple support of usable edges in a minimum-order counterexample has minimum degree at least three. For a leaf, delete both endpoints of the forced edge. For a vertex $v$ with just two neighbors $u,w$, contract $u,v,w$ to a single vertex. Add the weight of $vw$ to each external edge formerly leaving $u$ and the weight of $uv$ to each formerly leaving $w$. Retain copy identities and discard loops. This gives a weight-preserving bijection of matchings. Lifting the edges of a certificate gives a certificate in the original graph. Parallel copies are handled as in Section 2.

### 5.3 Reducing the algorithmic problem even if the conjecture fails

**Proposition.** If the full modulo-three spectrum of perfect matchings can be computed in deterministic polynomial time on 3-connected bicritical graphs, it can be computed in the same complexity class on general graphs. A graph is bicritical if deleting any two distinct vertices leaves a perfect matching. The proof uses the constant-weight test and two-vertex queries in the [deletion draft](holes.md), and the [bipartite modulo-three draft](mod3.md). It does not require lifting a certificate through an arbitrary deletion.

Reject graphs with no matching and discard unusable edges. Combine separate components by adding their residue sets. In a connected graph with a nontrivial tight cut of shores $L,R$, each matching uses just one crossing edge $e=xy$, $x\in L,y\in R$. Its attainable residues are

$$
w(e)+A(G[L]-x)+A(G[R]-y).
$$

Check the internal graph at each possible endpoint for constant weight. If both ends of one edge vary, all residues occur. If one shore has constant weight at each endpoint, contract it to a single vertex and add the internal constant for each endpoint to its crossing edges. This preserves the spectrum and requires just one recursive call on a smaller graph.

In the remaining case each shore has some endpoint with a constant internal graph. On the left choose such an $a$ and put $H=G[L]-a$. To compute the table at $x\ne a$, enumerate the internal matching edge $az$ with $z\ne x$. Then

$$
A(G[L]-x)=\bigcup_{az}\big(w(az)+A(H-\{x,z\})\big).
$$

The right shore is symmetric. Two-vertex queries give all tables without recursing on every crossing edge.

**Finding a cut.** For a graph that is not bicritical use the [barrier decomposition](holes.md) to find $X$ and $|X|$ odd components. If they are all singletons, removing unusable edges leaves a bipartite graph. Otherwise any nonsingleton component gives a nontrivial tight cut. In a bicritical graph with a two-vertex cut $u,v$, every component after deletion has even order. Choose one such component $C$. Then $C\cup\{u\}$ gives a nontrivial tight cut, since a matching either covers $C$ internally or sends both $u,v$ into it. Only small graphs and 3-connected bicritical graphs remain.

This takes polynomially many basic operations and calls to the constant-weight, deletion and bipartite procedures. For a witness, fix edges one at a time and retest after deleting their endpoints. In a 3-connected bicritical multigraph, check whether parallel copies have equal weight. If two differ and the complement of their endpoints also has varying weight, all three residues occur. Otherwise that complement has constant weight and the two-vertex deletion algorithm applies to the original graph. A subroutine for simple 3-connected bicritical graphs thus suffices.

**Next question.** In every 3-connected bicritical graph missing a residue, can we delete at most a constant number of vertices to leave a matchable constant-weight graph? Even without pairing the deleted vertices by original edges, this would suffice for modulo-three decision using the reduction above.
