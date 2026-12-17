# What can be inferred from extremal matchings or modular tests?

[Algorithm and test commands](README.md) · [Related papers](routes.md) · [Task EM-04](../../tasks/EM-04.md)

> Research proposals for review. The full [decision problem](https://chaoxu.prof/pages/open-problems.html) remains open.

A perfect matching (PM) covers every vertex exactly once. Write $c(M)$ for its number of red edges. These tests concern **information retained by particular rules**, with no computational lower bound for Exact Matching.

* A YES family needs many pinned extrema even though two simultaneous counts give an immediate decision.
* A NO family passes separate small-modulus tests, even with a bounded number of edge decisions.
* A scaling reduction describes an approximation guarantee that would suffice for the original problem. The reduction supplies no such approximation algorithm.

## Can a few forced edges and several extrema reach the middle?

Here is a test of a tempting extension of the endpoint theorem. Take $t$ PMs. Each independently minimizes or maximizes red count after imposing up to $h$ required edges, called pins. Allow arbitrary ties and any recombination that forms a PM using only the union of these $t$ edge sets. For two PMs this includes every subset of the alternating cycles of their symmetric difference.

**Claim.** For every even $r\ge2$ there is a connected bipartite graph on $2r(r+2)$ vertices in which every partial matching of size at most $r$ extends to a PM. A PM at the target $k=r(r+2)/2$ exists. The union strategy can contain such a PM **if and only if** $th\ge r/2$ for $t\ge1$.

**Construction.** Use $r+2$ layers $C,S,L_1,\ldots,L_r$, each with $r$ rows and $r$ columns. An arrow denotes all undirected edges from rows of the first layer to columns of the second. Include every internal row-to-column edge in blue. The complete list of other blocks is

* $C\to S$ red and $S\to C$ blue,
* $C\to L_1\to\cdots\to L_r\to C$ all red.

Every layer has equal incoming and outgoing transfer counts. Write $a$ for the count on each short transfer and $b$ for the count on each long transfer. Hence $c(M)=a+(r+1)b$, where $a,b\ge0$ and $a+b\le r$. Every integer pair in this triangle occurs, since the prescribed counts can be filled in complete blocks. Taking the target modulo $r+1$ forces $a=b=r/2$.

**Pins.** For any pinned partial matching, let $a_0,b_0$ be the largest numbers of pins on any single short and long transfer respectively. Let $f_i$ count internal pins in layer $i$ and $f=\max_j f_{L_j}$. The precise feasibility conditions are

$$
a_0\le a\le r-f_S,\quad b_0\le b\le r-f,\quad a+b\le r-f_C.
$$

Indeed, these ensure that every required block count dominates the pins already there. Subtract the pins, partition the unused rows and columns separately by their remaining block counts, and pair arbitrarily within each block. For at most $r$ pins the choice $(a_0,b_0)$ works, since the pins charged to any one inequality come from disjoint blocks.

**Bounds.** A minimum uses $a=a_0$. A maximum first maximizes $b$ because $r+1>r$. Thus $b=\min(r-f,r-f_C-a_0)$, so $a\le\max(a_0,f-f_C)$. Each extremum has at most $h$ edges in $C\to S$. Its union with $t-1$ others supplies at most $th$ such edges.

Conversely label the rows and columns in every layer by the same $r$ indices. Split the first $r/2$ indices into $t$ groups of size at most $h$, allowing empty groups. In each group pin the same-index $C\to S$ edges. For each of the first $t-1$ PMs route just its group around the short cycle and use internal edges elsewhere, a minimum. In the last PM route its group around the short cycle and all other indices around the long one, a maximum. The union contains a target PM by taking each short index from its own PM and the last $r/2$ long indices from the last PM.

**What survives.** At $r=6$, a minimum and a maximum with one independent pin each can supply only two of the three short transfers required. Yet the entire spectrum on this family follows by testing the quotient and remainder of a target divided by $r+1$ against the triangle. This suggests keeping counts across interchangeable vertices, then testing that those counts can be realized simultaneously. If even one block is incomplete, the arbitrary-pairing step needs a new proof. The bound leaves open using a polynomial list or an adaptive method with other operations.

### Two stress tests of the same strategy

**No duplicate neighborhoods.** For even $r\ge4$ remove each internal edge from index $j$ to index $j+1\bmod r$. Every neighborhood is now distinct. The only partially visible layer identifies the vertex's layer and the omitted neighbor identifies its index. With at most $r-2$ pins, the same inequalities suffice. This covers the lower-bound regime $th<r/2$. Assign each residual internal block first. For a single edge there are at least two free columns. For $q\ge2$ edges, any $q$ free rows and $q$ free columns form a complete bipartite graph minus part of a matching, so Hall's condition holds. The remaining transfers use complete blocks. This retains the lower bound and all same-index witnesses.

**Exactly three gains, as in [EM-04](../../tasks/EM-04.md).** Instead keep only same-index edges in every original block. Add one blue hub pair $H$ and both blue arrows between $H$ and each $C_i$. All hub arrows are usable by exchanging the hub with that center. The graph is connected and each edge belongs to a PM. Contract each internal pair to a location. A PM is a permutation of these locations. Each private lane chooses fixed points, a short cycle or a long cycle of costs $0,1,r+1$. The hub can exchange places with at most one center, replacing that lane's choice by cost zero.

If two PMs differ by one alternating cycle, a changed private lane outside the old and new hub positions is a separate component of the difference. With a fixed hub state, only one private lane can change. Activating or releasing the hub changes one lane's value, while moving it compares the private values of the two lanes involved. Thus all nonzero absolute gains lie in $\{1,r,r+1\}$. All three occur by comparing the three choices on a single lane. The two nontrivial permutations share just their center among moved locations, so their PMs differ by a single alternating cycle as well.

The same target and threshold hold. A short lane without a pin could switch privately to cost zero or $r+1$, excluding either extremum. The upper construction keeps the hub fixed. In the [hexagon draft's coordinates](../hexagon.md), $(X,Y)=(a+b,b)$ and $X-Y=a$. Both unpinned extrema have $a=0$ while the target requires $a=r/2$. This tests the interpolation rule only. The graph's own private choices make the two sloping bounds easy to find.

## A NO family that survives local modular tests

Here is a complementary stress test to the two-channel YES family. Its exact answer follows from two counts. Any test using only the red-count interval, its lattice gcd, and separate small-modulus feasibility can miss the obstruction even after some edge decisions.

For any integer $s\ge2$, put $a=4s+4$. There are $N=2a(2a+1)$ vertices. Use a bipartite graph with row and column copies of each layer. A common layer $H$ has $2a$ copies on each side. Two directed rings of lengths $a$ and $a+1$ share just $H$. Each private layer has $a$ copies per side.

- Inside a layer, put all blue row-to-column edges except those joining equal indices.
- For each directed ring step, put all red edges from the preceding rows to the next columns. There are no other edges.

Every layer is internally connected, and the deleted diagonals make neighborhoods distinct even without colors. Each vertex sees its own column or row layer partially, and every other layer either fully or not at all.

### The exact answer

Conservation at each private layer forces the same count $i$ along the first ring and the same count $j$ along the second, both between 0 and $a$. Each perfect matching has red count $ai+(a+1)j$. The target

$$
k=a^2-a-1
$$

is impossible. Modulo $a$, it requires $j=a-1$, but then $(a+1)j=a^2-1>k$. Both neighbors are feasible. Use $(i,j)=(0,a-2)$ for $k-1$ and $(a-1,0)$ for $k+1$. To realize either pair, first choose the required number of internal edges in each layer from a fixed cyclic shift of the indices. All transfers are complete and the remaining rows and columns can be paired by their specified counts.

Use price zero on $H$ and prices $-h$ on rows and $h$ on columns at distance $h$ from $H$ along each ring. The prices cancel in total. Subtracting endpoint prices leaves only the two complete return blocks, with residual costs $a,a+1$. This gives a second description of the gap with only two nonzero-cost blocks.

### What local checks miss

Pin any matching of $p$ edges to be included and forbid any $d$ other edges, with $p+d\le s$. The constrained instance still realizes **every** pair of counts

$$
s+2\le i,j\le a-s-2.
$$

Indeed each transfer and each internal block has planned size at least $s+2$. Internal sizes are $a-i,a-j,2a-i-j$. Subtract pins block by block. Row and column totals still balance, so partition remaining rows and columns arbitrarily according to the remaining block sizes. A residual block of size $q$ has $q\ge d+2$ and is complete except for a partial matching of missing diagonal edges and at most $d$ forbidden edges. Relabel columns to put the partial matching on the diagonal. There are $q-1>d$ edge-disjoint nonzero cyclic shifts, at least one of which avoids every forbidden edge. Combining these choices proves the claim.

Take $(i,j)=(s+2+u,2s+1-u)$ for $u=0,\ldots,s-1$. This gives $s$ consecutive totals below $k$, since $(2a+1)(2s+1)<k$. Replacing each pair by $(a-i,a-j)$ gives $s$ consecutive totals above $k$. In particular the gcd of attainable differences stays one, and for **each** modulus $m\le s$ the target residue occurs both below and above $k$. These witnesses can differ by modulus. The claim says nothing about a joint witness for multiple moduli.

For $s=2$ the graph has 600 vertices. The target is 131, bracketed by 130 and 132 before any pins. The two counts decide this instance directly. The executable in [the main note](README.md) discovers the balance constraints from the unmodified edge list without receiving the prices or the rings.

## A sufficient approximation guarantee for the original problem

**Reduction.** Fix any constant $0<\delta<1$. It suffices to distinguish these cases deterministically in polynomial time on simple $N$-vertex graphs of maximum degree three and girth at least $N^{1-\delta}$, with the red edges forming an induced matching.

1. Some PM has exactly $K$ red edges.
2. Every PM has red count at distance greater than $N^{1-\delta}$ from $K$, including the case of no PM.

The routine may choose either answer in the intermediate region. A deterministic routine that runs in polynomial time on all promised inputs and returns a PM within that error on YES inputs also suffices. On the constructed instances we simply check for a valid PM with count exactly $K$.

This is a corollary of elementary path gadgets. The vertex path and weight encoding also occur in [the repository’s earlier construction](../unbounded.md). The odd-path weight encoding appears in [Gurjar et al., p. 4](https://www.cse.iitb.ac.in/~rgurjar/papers/gadget.pdf#page=4) and [El Maalouly, Lemma 15](https://arxiv.org/pdf/2203.13899#page=12). We spell out the degree bound, color spacing and scaling together, without a priority claim.

After trivial empty and isolated-vertex cases, let the original graph have $n$ vertices and $m>0$ edges. Set $L=(10m+1)^{\lceil1/\delta\rceil}$.

* Replace each vertex of degree $d$ by a blue path on $2d-1$ vertices. Give each incidence its own odd-numbered vertex, starting from 1. The even positions require distinct internal partners, so exactly one odd position must use a connector. Any choice leaves two even subpaths with unique internal matchings.
* Replace each original edge by a private path of $4L+3$ edges between its assigned positions. On a red connector color positions $3,7,\ldots,4L-1$ red, counting **edges** from 1. All other edges are blue. A connector covers both ends or neither. It uses all odd positions in the first case and all even positions in the second.

This gives a bijection of PMs and scales their red counts by $L$. The graph is simple even for loopless parallel input edges. It preserves bipartiteness when present. The red edges have pairwise nonadjacent endpoint sets. Every cycle contains a whole connector, and

$$
N=(4L+6)m-n\le 10mL,\qquad N^{1-\delta}<L
$$

because $L^\delta\ge 10m+1$. The transformed target is $K=Lk$. A miss by one now costs at least $L$, completing the reduction. A relative error such as $K/2$ also scales by $L$, so it gives no such separation. A graph with two exposed vertices can break the alternating pattern on a connector, which explains the requirement of a full PM.

### Consequences of the path construction

**Preserving individual flips.** In the symmetric difference of two lifted PMs, a connector occurs in full or is absent. At a vertex where the two chosen slots differ, the internal matchings differ exactly on the subpath between those slots. Thus components of the two symmetric differences correspond bijectively. In particular the set of nonzero absolute single-cycle gains is multiplied by $L$.

**Keeping all edges usable.** If desired, first find out whether a PM exists. Test each edge by removing its endpoints and discard it if the remainder has no PM. Different connected components of the remaining graph can be solved separately for each local target, combining their spectra by addition of sets. Resolve isolated pairs directly, including any parallel edges. Every larger component has minimum degree at least two (a leaf forces its neighbor) and each edge is used in some PM and omitted in another. Thus after stretching this component all connector edges are usable. Every vertex-path edge is usable by choosing the first or last slot externally. The resulting graph is connected, has degrees two or three, and every edge belongs to a PM. This stronger restriction uses a polynomial-time Turing reduction. Simply contracting the long paths reintroduces the original count problem.

**Applying this to the hub family.** Even after stretching, the threshold $th\ge r/2$ holds for the scaled target. The gains are $L,rL,(r+1)L$. Keep the hub state fixed. Changing any short lane to a zero or long choice affects only its private edges and paths. Each short lane of a pinned extremum must therefore contain a pin in its private part, even if pins can be placed inside gadgets. A recombined PM taking a short route uses its first connector edge, so that short lane occurred in at least one of the $t$ extrema. Conversely, pin the first edges of the corresponding connectors in the previous construction and keep the hub fixed. The target lift takes each whole lane, with its internal paths, from the appropriate extremum. If only the raw gains are of interest, mark just edge 3 on each originally red connector. This retains the gains and the girth, giving up the gap amplification.

## Reproduction

Run from this directory with Python 3.10+ (tested on 3.13.11), assertions enabled. These three scripts use only the standard library.

~~~sh
python3 stretch.py
python3 channels.py
python3 rings.py
~~~

* [Gap check](stretch.py) compares complete red-count histograms before and after scaling for all 636 simple four-vertex colorings without isolates at scales 1, 2 and 3. It also checks parallel edges, a degree-five input, and a square at scale 64. The latter has 1,044 vertices, girth 1,044, counts 0 and 128 and target 64. The small scales test the gadget, independent of the sufficient asymptotic choice of $L$.
* [Endpoint check](channels.py) lists 496 PMs at $r=2$ and checks all 535 partial matchings of sizes zero through two. A row recursion using remaining column multiplicities checks the unpinned case and every single-pin block type at $r=2,4,6,8$, plus witnesses for two extrema at $h=\lceil r/4\rceil$. Use `python3 channels.py --emit 6` to produce the 96-vertex example in the repository's JSON format. The JSON field `r` denotes the target, not the layer width.

* Add `--variant holes` or `--variant hub` to the emission command for the two controls. The former check verifies the explicit witnesses and distinct neighborhoods for widths 4, 6 and 8. The latter enumerates all PMs and all their alternating cycles at widths 4 and 6. It finds 189 and 2,187 PMs, with nonzero absolute gains 1, 4, 5 and 1, 6, 7 respectively.

* [Ring check](rings.py) uses $s=2,3,4,7$ with seed $19+s$ for each size. Across 64 pin/deletion cases it realizes 596 constrained witnesses (including unconstrained controls) and checks the two neighboring counts for each size. Use `python3 rings.py --emit 2` to print the 600-vertex case.

These finite checks share the graph constructions with the proofs. They are internal checks, separate from an independent review.
