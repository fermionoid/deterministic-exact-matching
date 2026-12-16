# A linear vertex kernel for Exact Matching near the half-degree threshold

> **Research draft · Awaiting independent review**
>
> We study [Chao Xu's Problem 1](https://chaoxu.prof/pages/open-problems.html). This gives a polynomial-time reduction to a smaller instance of the same problem. The unrestricted polynomial-time question remains open. We make no priority claim.

[Illustrated proof](output/pdf/degree-gap.pdf) · [TeX](degree-gap.tex) · [Code](degree_kernel.py) · [Lean lemmas](Kernel.lean) · [Previous degree-sum theorem](robust.md) · [Padding in the reverse direction](robust.md#10-how-far-can-the-degree-threshold-be-relaxed) · [Subexponential search](general-search.md)

## 1. Statement and consequences

The spectrum $\mathcal A(G)$ of a graph with red and blue edges is the set of red counts of its perfect matchings. An instance asks whether $r\in\mathcal A(G)$. We allow arbitrary finite loopless undirected graphs. Keep one edge per pair per color and remember how to lift choices to the original edge indices. Count distinct neighbors in degrees. Write

$$
c=\max\bigl(\{0\}\cup\{n-\deg x-\deg y:x\ne y,\ xy\notin E\}\bigr)
$$

where $n$ is the order. On a balanced bipartite graph we can instead use the number of vertices **per shore** in place of $n$ and take only missing pairs across the two shores.

**Theorem.** There is a deterministic polynomial-time algorithm with the following alternatives.

1. Report the complete spectrum with witnesses.
2. Return a graph $H$ on $O(c+1)$ vertices and nonnegative integers $\alpha,L$ such that

$$
\mathcal A(G)=\alpha+\mathcal A(H)+\{0,2,\ldots,2L\}. \tag{1}
$$

Every representation on the right can be lifted in polynomial time to a matching of $G$. The graph $H$ is simple when the input is simple, and it can be kept bipartite in the bipartite version. Section 8 turns (1) into a **single** smaller Exact Matching instance on $O(c+1)$ vertices for a given target. This is a bound on vertices. The graph can have quadratically many edges.

The reduction uses a polynomial number of ordinary matching computations and polynomial discrete operations. The fixed polynomial exponents are large. Consequences include the following.

- The usual subset recurrence on $H$ gives deterministic $2^{O(c)}\operatorname{poly}(n+|E|)$ time. In particular minimum degree $n/2-C\log(2n)$ suffices for polynomial time for every fixed $C$. The [preceding argument](robust.md) gave $n^{O(c+1)}\operatorname{poly}(n+|E|)$.
- With our [direct combinatorial search](general-search.md) the exponential factor becomes $2^{O((c+1)^{3/4}\log^{5/2}(c+2))}$. For example this gives polynomial time for $c=O(\log^{4/3-\epsilon}(2n))$ for any fixed $\epsilon>0$.
- Using the deterministic $2^{m^{o(1)}}$ algorithm on $m$ vertices stated in [Goel's preprint](https://arxiv.org/abs/2612.04427) gives a factor $2^{(c+1)^{o(1)}}$. This implication would give polynomial time at minimum degree $n/2-(\log(2n))^C$ for **every fixed $C$**. It uses that external result. The kernel below is independent of it.

The [padding reduction](robust.md#10-how-far-can-the-degree-threshold-be-relaxed) shows that a polynomial algorithm at minimum degree $n/2-n^\gamma$ for any fixed $\gamma>0$ would solve the general problem, even if the guarantee only covered connected simple graphs with every edge allowed. The distinctions between a constant, logarithmic, polylogarithmic and fixed power gap matter here.

## 2. The central idea

A failed short repair identifies a graph with one or two large dense blocks, a small exceptional set, and possibly unrestricted edges on the second shores of the blocks. We use two very different cases for the colors on the dense blocks.

**Many changes of one.** Four disjoint changes give five consecutive costs. They fill the gaps of an interpolation between ordinary optima. We use different fixed exceptional assignments at the two ends and prove that the two resulting intervals meet. Only a constant distance from the global optima needs a separate search.

**Few changes of one.** Removing a small number of vertices forces the ordinary colors to be given by two vertex types in each block. We can fill in the missing ordinary edges with the implied colors without changing the spectrum. Missing exceptional edges remain a constraint. For each type, a single maximum matching identifies a small set of possible partners that suffices simultaneously for every selection of exceptional vertices and colors. The large remaining populations of interchangeable vertices can be cut down to size, with the precise even interval in (1) accounting for the lost choices.

This treatment keeps the arbitrary graph on the exceptional set. It can carry an entire smaller instance of the original problem.

## 3. The structural input

A set $P$ of exceptional vertices can have arbitrary incident edges. On the remaining vertices allow the following two forms.

- **Clique form.** At most two disjoint blocks, with all edges internal to their own block. These internal edges will be called ordinary.
- **Bipartite form.** One or two blocks $(A_i,B_i)$ with ordinary edges across $A_i,B_i$. With one block there may be arbitrary extra edges internal to $B_1$. With two blocks the only extra edges allowed are between $B_1$ and $B_2$. We call these extra edges special.

The blocks need only be close to the indicated complete graphs. No bipartiteness condition is imposed on the whole graph in the one-block form. In particular the special edges are a general graph on the second shore.

An initial description has parameter $K\ge200$ if $|P|\le K$ and the following hold.

- In clique form every vertex misses at most $K$ vertices in its own block, counting itself.
- In bipartite form every vertex of $A_i$ misses at most $K$ vertices of $B_i$. Also $\sum_i(|B_i|-|A_i|)\le K$.

All these tests are elementary. Under either description at most $4K$ vertices of any perfect matching are outside ordinary edges, including the exceptional vertices. Indeed in clique form at most $2|P|$ vertices are involved. In bipartite form at least $\sum_i|A_i|-|P|$ ordinary edges are used.

### 3.1 How to find a description

Let $D=c+1280$ and $K=64D$. We will use the [short-repair algorithm](robust.md#2-the-search) with budget **588 vertices** only if we find no description. If the repair property at $(3,604)$ holds, that calculation is complete. If it fails, we now show how to find a description with the stated $K$ in polynomial time. The algorithm can try all the constructions below and use the first passing the structural tests. If no description is found, the short-repair calculation suffices. No test of the universal repair property is required.

**General input.** A failed repair supplies the sets $A,B,I,Z$ of [the degree-sum proof](robust.md#71-general-graphs). There are no edges from $A$ to $B$, $I=A\cap B$, $Z$ is outside their union and $|Z|\le D+|I|$.

If $|I|\le1$, each of the sets $A\setminus I,B\setminus I$ is missing at most $4D$ neighbors per vertex inside itself, counting the vertex. Choose any vertex $v$ of the first nonempty one and rename that side first. The algorithm tries each vertex. Its closed neighborhood and the complement give a tentative split. At most $4D$ vertices of the first side are misplaced, and none of the second side is in the neighborhood. Treat the misplaced vertices and $I\cup Z$ as errors for this argument only. There are at most $6D$ errors.

Put the endpoints of a maximal matching of crossing edges in $P$. There are at most $12D$ such endpoints since every crossing edge touches an error. All crossing edges are covered. Now put into $P$ every remaining vertex missing more than $12D$ neighbors in its own remaining block. Only errors can require this. This gives clique form. If both sides were empty then $n\le D+2$ and we can use $P=V$.

If $|I|\ge2$, the independent set $I$ has size at least $(n-3D)/2$ and every member misses at most $4D$ vertices outside it. For $v\in I$ take $A_1=V\setminus N(v)$, including $v$, and $B_1=N(v)$. The algorithm tries all $v$. There are at most $4D$ extra vertices in $A_1$ beyond $I$. Move to $P$ both endpoints of each edge in a maximal matching inside $A_1$, and then every remaining $A_1$ vertex missing more than $4D$ vertices of $B_1$. This moves at most $12D$ vertices in total. The residual $A_1$ is independent, and the size imbalance is at most $3D+12D$. This gives the one-block bipartite form.

**Bipartite input.** On shores $L,R$ of size $m$ the failed repair gives $A\subseteq L$, $B\subseteq R$ with no edges between them and $|A|+|B|\ge m-D$. We may assume an ordinary perfect matching exists. If $A,B$ are both nonempty take $x\in A,y\in B$. Try each possible pair. Set

$$A_1=L\setminus N(y),\quad A_2=R\setminus N(x),\quad B_1=R\setminus A_2,\quad B_2=L\setminus A_1.$$

The sets $A_1,A_2$ contain $A,B$ with at most $2D$ extra vertices each, by [the bipartite degree-sum proof](robust.md#72-bipartite-graphs). Put into $P$ the endpoints of a maximal matching between $A_1,A_2$, then each remaining $A_i$ vertex missing more than $2D$ members of $B_i$. Only the extra vertices can cause these violations, so at most $12D$ vertices move. Before the moves the total imbalance was at most $2D$, and the moves add at most $12D$. This gives the two-block form. If one of $A,B$ is empty, the other contains all but at most $D$ vertices of its shore and each member misses at most $2D$ vertices across. Use the two original shores as one block, trying either orientation and moving the offending vertices on the first shore to $P$.

### 3.2 Accounting and preparation

Throughout, reject if an ordinary perfect matching does not exist. Let $k$ be the maximum number of missing neighbors on the tested rows of the description, taking all vertices as rows in clique form. Keep this initial $k\le K$ fixed. A move to $P$ leaves every edge present but removes its endpoint from the block. Define

$$
s=\max\left(1,k,
\begin{cases}
2|P|&\text{in clique form},\\
3|P|+\sum_i(|B_i|-|A_i|)&\text{in bipartite form}.
\end{cases}\right) \tag{2}
$$

In either form at most $s$ vertices of any perfect matching are outside ordinary edges, by the same counting as above. This also works when permitted edge classes are filled in later. In particular $s\ge |P|$. Each move to $P$ increases $s$ by at most four and never decreases it. Each block's two shore sizes differ by at most $s$ whenever the graph has a perfect matching. Initially $s\le4K$.

In bipartite form move to $P$ those columns of each $B_i$ missing more than $|A_i|/8$ neighbors in $A_i$. There are at most $8k$ per block by counting missing pairs. Next, while a block has size less than $48s+40$, move all its vertices to $P$ and update (2). Size means the order of a clique block or the smaller shore size of a bipartite block. Moving one block costs $O(s)$ vertices by the imbalance bound. At most two blocks can move. Thus $s=O(K)$. Empty blocks can simply be ignored. Special edges formerly incident to a removed block are now incident to $P$.

In a retained block of size $N$, each vertex misses at most $N/6$ ordinary neighbors in the intended set. Indeed the column bound is at most $(N+s)/8$ and other rows miss at most $k$. Even after removing up to $13s+16$ vertices, every remaining vertex sees more than half its current intended set. We use only even residual clique blocks and balanced residual bipartite blocks. These admit perfect matchings and any matching with holes can be augmented with at most two added edges. Join adjacent holes if possible. If no two holes are adjacent, take two holes, on opposite shores when required. Intersect the neighbors of one with the mates of the neighbors of the other. The strict half bound makes the intersection nonempty.

## 4. Many disjoint changes of one

Call an ordinary four-cycle a **unit change** when its two opposite edge pairs have costs differing by one. A pair of parallel edges of opposite colors also counts. Each choice covers the same vertices and changes the cost by one. Take a maximal vertex-disjoint collection by greedy search. This is polynomial even by enumeration.

Suppose there are at least $5s+4$ changes. Compute a minimum-red perfect matching $M_-$ and a maximum-red perfect matching $M_+$ of the whole graph. Each uses at most $s$ vertices outside ordinary edges. At least $3s+4$ of our changes avoid these two sets simultaneously. Take four of them on a vertex set $W$, of size at most 16. Keep another $3s$ changes for the argument below.

For each of $M_-,M_+$ separately, freeze the matching edges outside the ordinary blocks, including special edges. Call their cost $e$ and remove their endpoints. Also remove $W$. Denote the remaining ordinary domain by $U$. Every block in it is even or balanced since each change removes equal numbers on the two shores. Use only ordinary edges on $U$.

Let $a,b$ be the ordinary minimum and maximum on $U$. The [short-repair interpolation](robust.md#3-short-repairs-and-an-interpolation-list) with radius two produces an explicit list from $a$ to $b$ with gaps at most five. One can process the blocks separately. Let $w$ be the sum of the four lower costs on $W$. Their choices supply all five integers from $w$ to $w+4$. Therefore we have witnesses for every integer in

$$
[e+a+w,\ e+b+w+4]. \tag{3}
$$

**The intervals meet.** In either domain $b-a\ge3s$. To see this, remove the other $3s$ changes, match the remainder by Section 3.2 and restore the changes at either extreme. At most $s+16+12s$ vertices of any block were removed.

For the two domains $U,U'$ each of $U\setminus U'$ and $U'\setminus U$ has size at most $s$. Transfer a minimum on $U$ to $U'$ by keeping its edges internal to $U'$. This leaves at most $2s$ holes, filled by at most $s$ augmentations adding at most two edges each. It follows that $a'\le a+2s$ and conversely. The two values of $e$ differ by at most $s/2$. Thus the left endpoints of the two intervals differ by at most $3s$. Each interval has length at least $3s$.

**Reaching the ends.** For the global minimum fix the outside edges as above. Deleting $W$ from the matched ordinary vertices leaves at most $|W|$ holes. Augmenting adds at most $|W|$ edges, and replacing $W$ costs at most $|W|/2$. The left endpoint of (3) is within 24 of the global minimum. Applying the same calculation with the colors interchanged gives the right endpoint within 24 of the global maximum.

By [El Maalouly, Haslebacher, Taubner and Wulf, Theorem 9](https://arxiv.org/pdf/2506.22619#page=8), or the [self-contained two-pins argument](recovery.md#why-two-pins-per-unit-suffice), every attainable count within 24 of either end can be obtained by fixing at most 48 edges and taking an ordinary optimum of the appropriate sign. Try them all. This completes the first alternative of the theorem.

## 5. Few changes force two types

Now the collection has fewer than $5s+4$ changes. Move all their vertices to $P$, at most $20s+12$ moves with this pre-move value of $s$. No ordinary unit change survives. Update (2). Below, $s$ always denotes the updated bound unless indicated. Parallel edges of the same color have already been combined. Every surviving ordinary four-cycle has equal sums on its two opposite pairs **modulo two**, since these costs lie between zero and two.

**Type lemma.** In each remaining block we can assign a bit $h_x$ to each vertex and a bit $\theta$ to the block so all its ordinary edges satisfy

$$ w_{xy}=h_x\mathbin{\mathrm{xor}}h_y\mathbin{\mathrm{xor}}\theta . \tag{4}$$

Use the size $N$ and value $s_0$ before removing the changes. Every intended neighbor set still has size at least $N-20s_0-12>N/2$ because $N\ge48s_0+40$. Each vertex misses at most $N/6$ neighbors there. Any three vertices of the same clique block or shore have a common ordinary neighbor. This also implies that the block is connected.

Choose an anchor on each shore, or one for the whole clique block. Take its bit to be zero. For any other vertex $x$ with anchor $a$, set $h_x=w_{xv}+w_{av}\bmod2$ for a common neighbor $v$. This is independent of $v$ by the four-cycle equality. For $x,y$ with the same anchor, use a common neighbor of all three and then the four-cycle equality to obtain $h_x+h_y=w_{xv}+w_{yv}\bmod2$ for **any** common neighbor $v$ of $x,y$. Therefore $w_{uv}+h_u+h_v\bmod2$ is the same on edges with a common endpoint. Connectivity gives (4). In bipartite form one may absorb $\theta$ into the bits of the second shore.

A **type** records block, shore if any, and bit. There are at most eight types. Ordinary colors on any permitted type pair are now fixed. The following steps justify treating such pairs as complete.


### 5.1 Cleaning up the types

For each nonempty first-shore type $D$ in bipartite form move into $P$ every column of its block missing more than $|D|/4$ rows in $D$. At most $4k$ columns per type move since each row misses at most $k$ columns. When $D$ is retained below, no vertex of $D$ is lost.

A special class records the two types of its endpoints and the edge color. There are only constantly many classes. Iterate these steps, updating $s$ after each step, until neither is possible.

1. Move any nonempty clique type or first-shore type of size at most $4s$ entirely to $P$.
2. For a nonempty special class take a maximal matching. If it has at most $s$ edges, move all its endpoints to $P$.

Step 2 removes the entire class since a maximal matching touches every edge. It moves only second-shore vertices. A removed type or class never returns. Thus the number of iterations is bounded by an absolute constant. Each costs $O(s)$ moves, so the final $s=O(K)$. Keep a matching of more than $s$ edges in every surviving special class. No minimum size condition is needed on the second-shore types.

### 5.2 Filling in edges

Complete every ordinary pair of types with color (4), excluding loops. Also complete each surviving special class in its color. Leave edges at $P$ unchanged. The following constructive argument shows that the spectrum is unchanged.

Start with any perfect matching after these additions. Freeze its edges touching $P$. Count its requests for edges of each special class. Supply one request at a time from the saved matching of the corresponding class. At any time at most $s$ vertices are forbidden by the frozen and previously supplied edges, by (2). A saved matching has more than $s$ edges, so one avoids all forbidden vertices. Replacing the requested edges this way uses the same number of vertices of each type. Redistribute the ordinary assignments to the remaining vertices within each type, initially allowing all completed ordinary pairs. The color count has stayed fixed.

Now suppose an ordinary edge $uv$ in this assignment is missing from the input. In bipartite form let $u$ be on a first shore. Let $D$ be the type of $u$. We seek a vertex $u'$ in $D$ currently matched by an ordinary edge to $v'$ such that $u'v$ and $uv'$ are both original ordinary edges. At most $s$ members of $D$ are not currently matched by ordinary edges. At most $|D|/4$ members fail adjacency to $v$, by the column test, or in clique form because $k\le s<|D|/4$ including self. At most $k$ further choices have a mate missing at $u$, since the mates are distinct. This excludes fewer than $|D|$ choices. The original $u$ fails the test at $v$, and $v$ cannot be its own neighbor. Replacing $uv,u'v'$ by $u'v,uv'$ preserves the two type pairs and removes at least one missing edge. Repeat. This constructs a perfect matching on the original graph with the same cost.

## 6. A small set of partners works for every assignment

For each type $D$ form a bipartite graph with left vertices $(x,b)$ for $x\in P$ and $b\in\{0,1\}$, and right vertices $y\in D$. Put an edge when $xy$ of color $b$ exists. Take any maximum matching $J$ and protect its set $T_D$ of used right vertices, of size at most $2|P|$.

**Simultaneous property.** Every subset of left vertices admitting a matching into $D$ admits one into $T_D$. Indeed, take a matching for this subset. Starting from a used right vertex outside $T_D$, follow the alternating path in its symmetric difference with $J$. It cannot end at a left vertex missed by $J$, since that would augment $J$. It ends at a right vertex used by $J$ and missed by the subset matching. Flipping the path retains all left assignments and decreases the number of used right vertices outside $T_D$. Iterate.

Keep the edges inside $P$ and restrict all other edges from $P$ to protected vertices of their respective types. The simultaneous property permits this for all assignments, with every color unchanged. Within a type the remaining ordinary and special assignments can be permuted freely because the pairs were completed. We have now reduced the arbitrary interactions with $P$ to $O(s)$ possible partners overall.

Finally retain just $s+1$ edges from the saved matching in each special class, deleting all other special edges. Protect their endpoints as well. This operation preserves all costs by the same greedy choice as in Section 5.2. In a simple input, even if both special colors had been added on one pair at the intermediate completion step, the saved edges are original and therefore simple. Only a constant number of classes is present. The enlarged protected sets $C_D$ still have $O(s)$ vertices in total.

## 7. Cutting down the populations

Write $[0,t]_2=\{0,2,\ldots,t\}$ for even $t\ge0$. The next operations turn the graph of Section 6 into $H$. They delete only unprotected vertices. We accumulate a fixed offset and even intervals in (1). Each deletion rule applies with all external choices fixed. Here **external** means all edges other than ordinary ones, including those inside $P$.

Fix the actual external edges. Every endpoint they use outside $P$ is protected since Section 6. Thus these choices survive any deletion of unprotected vertices. Write $p_i$ for the number of protected vertices in type $i$. All $p_i=O(s)$. The following rules compare the costs of ordinary completions for every external choice at once.

### 7.1 Clique blocks

Let the two populations be $a_0,a_1$ before external uses, allowing an empty type. Remove $t$ vertices **of each type**, where $t$ is the largest even integer at most $\min_i(a_i-p_i)$.

After external uses let the available sizes before this operation be $x,y$. Their sum must be even. The number $z$ of mixed pairs takes exactly the values

$$
x\bmod2,\ x\bmod2+2,\ \ldots,\ \min(x,y).
$$

Pair $z$ vertices across and pair the rest within each type. Removing $t$ from both changes only the upper endpoint, by $t$. If mixed pairs are red this adds $[0,t]_2$ to the smaller spectrum. If mixed pairs are blue the red count is $(x+y)/2-z$. The total pair count drops by $t$ as well, giving exactly the same addition $[0,t]_2$.

Some population now has at most one unprotected vertex. Let its size be $d$. Write $a$ for the other size and $p$ for the number protected there. Set $u$ to the largest even number at most $\max(0,a-p-d)$. At least $u$ vertices of this other type must have partners of that same type, since it has at least $a-p$ available vertices and at most $d$ mixed pairs. Within the type we can permute the ordinary vertices to delete $u$ unprotected ones. Remove these $u/2$ pairs or restore them in the reverse direction. This contributes the fixed offset $\theta u/2$. The reduced sizes are $O(s)$.

### 7.2 Bipartite blocks

There are four populations, two on each shore. Let $t$ be the smallest number of unprotected vertices in any of the four. Remove $t$ unprotected vertices from **each of the four types**. We have absorbed $\theta$ on the second shore so crossing bits give red edges.

After external uses let the available sizes before this operation be $x_0,x_1$ on the first shore and $y_0,y_1$ on the second. The two totals must be equal, say to $m$. The number of red edges takes exactly the values from

$$
|x_0-y_0| \quad\text{to}\quad m-|x_0-y_1|
$$

in steps of two. Indeed the number of $0$ to $0$ pairs ranges from $\max(0,x_0-y_1)$ to $\min(x_0,y_0)$, determining the other three counts. Subtracting $t$ everywhere preserves the lower endpoint and decreases the upper one by $2t$. This adds $[0,2t]_2$ to the smaller spectrum.

Some population now consists only of protected vertices. Call its shore the first shore for this calculation, and let its size be $d$. For each opposite type $j$, with size $a_j$ and $p_j$ protected vertices, process it once. Let $f$ be the current number of unprotected vertices of the **other** first-shore type. Remove

$$u_j=\min(f,\max(0,a_j-p_j-d))$$

unprotected vertices of type $j$ and the same number of the other first-shore type. At most $d$ pairs from $j$ can go to the small type. There must therefore be at least $u_j$ pairs going to the other one. The two populations can be permuted among their ordinary vertices to remove these pairs. This gives a fixed offset equal to the cost of the removed pairs.

If $f$ falls to zero, both first-shore types have size $O(s)$. Otherwise both opposite types have size at most $p_j+d$ after the two steps. In either case the preserved imbalance of at most $s$ implies that the whole block has size $O(s)$.

### 7.3 Combining the operations

If the parity or balance required of an ordinary block fails before a deletion, it still fails afterward. The fixed external choices are therefore feasible on both graphs or on neither. Where feasible, each offset and interval above is independent of the external choices. Even intervals add by adding their endpoints. This proves (1) with $|V(H)|=O(s)=O(c+1)$.

For lifting, read the external choices of the supplied matching of $H$. Split the requested even increment among the recorded intervals. Restore populations in reverse order, using the indicated mixed-pair counts or the two-by-two table. Keep the actual saved special edges of $H$ and repair any missing ordinary pairs as in Section 5.2. Every step uses polynomial time. If duplicate edges of the same color were collapsed, restore any saved index.


## 8. One decision instance

Let $h=|V(H)|/2$ and $f=r-\alpha$. The even increment in (1) must lie in

$$
[\max(0,f-h),\ \min(2L,f)].
$$

Round the lower endpoint up and the upper down to even integers $u,v$. An empty range means rejection. Otherwise add $(v-u)/2$ disjoint squares to $H$, each with two opposite red edges and two opposite blue edges. Ask for $f-u$ red edges. Each square contributes zero or two, independently, and $v-u\le h$. The graph still has $O(c+1)$ vertices. A positive answer lifts via (1). In the solved alternative one may return a fixed two-vertex yes or no instance and keep any required witness.

For the bipartite claim, start with the given two shores. Each operation preserves a bipartition, even when the two blocks have opposite orientations. Forced deletions and bulk deletions in a bipartite block remove equal numbers on its two shores. All newly added squares are bipartite. For general graphs distinct edges of the same color between a given pair have already been merged. The resulting graph uses at most two edges per pair, and none are parallel if the original graph was simple.

**Limits.** The [Lean statement for the previous theorem](Robust/Theorem.lean) concerns the short-repair search and the preceding degree-sum bound. The kernel proof here, in particular the uniformity over external assignments, needs its own review. The reduction is polynomial in the size of the original input. It makes no promise that a small graph will be reduced in practice.


## 9. A linear reduction in the reverse direction

We show that the dependence on $c$ has a direct interpretation. On one side, the kernel gives a smaller graph of order $O(c+1)$. On the other, the following construction embeds **any** instance with an ordinary perfect matching and order $h$ into an instance of defect exactly $3h$. In the bipartite version use one shore for both parameters. This is an equivalence up to constant factors in the size parameter and polynomial overhead. It proves no lower bound on running time or on kernel size.

Take any $m\ge3$. The new order, or new shore size, will be $3h+2m$. The new graph has minimum degree and vertex connectivity $m$. It is simple and every edge occurs in a perfect matching. Its **even** red counts are exactly twice the input spectrum. This strengthens the earlier [subdivision construction](robust.md#10-how-far-can-the-degree-threshold-be-relaxed), which uses two additional vertices per edge.

### 9.1 Doubling with three vertices per original vertex

Collapse identical color copies. For each original vertex $v$ create two ports $v_0,v_1$ and a center $z_v$. Add $z_vv_0$ in red and $z_vv_1$ in blue. For each original edge $uv$ of color bit $b$, add a **blue** link $u_bv_b$. Call the resulting graph $F$.

Each center uses exactly one port. The other port must use a link, so the chosen links project to a perfect matching of the original graph and conversely. A red input edge leaves its two centers using the red internal edges. A blue input edge leaves them using the blue internal edges. Hence $\mathcal A(F)=2\mathcal A(G)$. The potential bits of $v_0,v_1,z_v$ are $0,1,1$. Every edge has color equal to the sum of its endpoint potentials modulo two, and the sum of all potentials is even. In the bipartite case put both ports on the shore of $v$ and its center on the opposite shore.

### 9.2 Keeping all edges allowed

Give all new vertices potential zero. In general graphs add two independent sets $S,T$ of size $m$, a complete blue block between them, and every edge from $F$ to $T$ in the color of its endpoint potential in $F$. From a distinguished vertex of $S$ add a gate edge to every vertex of $F$ in the opposite color. These gates are the only violations of the potential rule and at most one can be used. An even count therefore excludes every gate. Then $S$ consumes $T$, so $F$ is matched internally.

In bipartite graphs add sets $U,V$ on the left and $X,Y$ on the right of size $m$ each. Use complete blue blocks $U$ to $X$, $V$ to $Y$ and $V$ to $X$. Join every left vertex of $F$ to $X$ and every right vertex to $V$, using its potential as the color. Add **one red edge** between a distinguished row of $U$ and a distinguished column of $Y$. This is the only gate. Without the gate $U$ consumes $X$ and $Y$ consumes $V$, forcing an internal matching of $F$. With the gate, one arbitrary vertex of $V$ and one arbitrary vertex of $X$ can be released.

In either construction, opening the gate permits two vertices of $F$ to be paired to the outside, on opposite shores when required. Fix a perfect matching of $F$. To use a prescribed edge from $F$ to the new vertices, release its endpoint and that endpoint's mate. To use an edge inside $F$ outside the fixed matching, release the two former mates of its endpoints and use that edge. Complete the new blocks arbitrarily. Each ordinary blue block edge can be used with no gate, except for the $V$ to $X$ block in the bipartite case. Any edge of that block can be used directly with the gate. This proves the assertion about allowed edges, including the case of empty $F$.

The minimum degree is $m$. In the general construction the graph contains a spanning complete bipartite graph between $T$ and its complement. In the bipartite construction fewer than $m$ deletions leave the four nonempty sets $U,X,V,Y$ connected in this order, and every remaining vertex of $F$ is attached to them. Both vertex connectivities equal $m$. Two ordinary vertices of $S$ in the general case or a nongate row of $U$ and a nongate column of $Y$ in the bipartite case are nonadjacent and have degree sum $2m$. The defect is exactly $3h$.

### 9.3 A round trip

Start from a bipartite square with opposite red edges. Its spectrum is $\{0,2\}$. Use $m=64$. The graph now has 268 vertices, 134 per shore, with minimum degree 64 and defect 6. In the [round-trip test](verify_linear.py) it reduces to 40 vertices, with zero offset and no additional interval. The exact spectrum of the smaller graph is

$$
\{0,1,3,4,5,7\}.
$$

In particular one and three red edges are possible while two are impossible. The two even counts recover the original square. This illustrates why the exceptional part needs to preserve more information than the minimum, maximum and parity.

## 10. Reproduction and scope

From `research/`, use Python 3.10 or newer with NetworkX 3.x and assertions enabled.

~~~sh
python3 -B degree_kernel.py ../cases/square.json
python3 -B degree_kernel.py ../cases/square.json --solve
python3 -B verify_kernel.py
python3 -B verify_linear.py
~~~

The default command outputs one equivalent instance. The `--solve` option uses exponential subset enumeration on the core. The `--recover` option takes a JSON file with a `matching` array of edge indices in the decision instance. The [implementation](degree_kernel.py) keeps the relabeling and the deletion choices for lifting. The [reverse construction](linear_padding.py) uses the linear three-vertex gadget.

The code may try verified XOR labels directly, which also works in small blocks. A small type with all ordinary pairs already present needs no missing-edge repairs. It can be kept. In the case of several components a bipartition found by the code can flip some components. Assuming a perfect matching, each component is balanced. If the original defect was $c$ and the component shore sizes are $m_i$, then $m_i+m_j\ge m-c$ for distinct components. Each vertex in component $i$ has degree at least $m_i-c$ by using a nonedge to another component. Thus the defect increases to at most $3c$ under such flips. Connected graphs only allow a global flip.

There is one further saving for special classes. The total number of second-shore vertices not on ordinary edges is

$$
\sum_i(|B_i|-|A_i|)+\#\{\text{edges from }P\text{ to first shores}\}.
$$

Bound the last term by the number of vertices in $P$ with a first-shore neighbor, and call the resulting bound $z\le s$. When placing the next special request, at most $z-2$ second-shore positions are already occupied. Therefore a saved matching of $\max(0,z-1)$ edges is sufficient per class. When $z<2$ all special edges can be discarded. The implementation uses this test in both the cleanup and restriction steps.


### 10.1 Finite checks

Use `--full` on [verify_kernel.py](verify_kernel.py) and [verify_linear.py](verify_linear.py) for the full ranges. Our internal run used Python 3.13.17, NetworkX 3.6.1 and the fixed seeds in the source. The following numbers describe that run. Some objects are counted once per case, so repeated graphs or costs can contribute multiple times.

| Check | Observed result |
| --- | --- |
| Direct enumeration | 42,354 input graphs with 149,061 attainable counts in total, including 4,096 colored four-vertex multigraphs and every coloring of the complete graph on six vertices. The direct bit-mask oracle agreed on 264,650 target decisions, including out-of-range targets. |
| Graph reduction | 1,166 inputs produced a strictly smaller core before adding optional squares. Many small inputs are retained in full. The structured cases include two-block graphs and competition for exceptional partners. A further 450 shaped samples with no perfect matching were skipped in the test of the promised input. |
| Realizing missing edges | The witness checks executed 3,879 swaps, including repeated lifts. Every returned matching was checked on original edge indices. |
| Uniformity | 977,780 vectors of external uses tested on 30,000 population tables. For the 158,456 feasible vectors the direct counts comprised 1,809,377 values in total. The identities agreed also for infeasible vectors. |
| Partner sets | The check enumerated 427,652 possible left subsets over 5,000 auxiliary graphs. The same 244,350 were feasible before and after restriction. |
| Unit changes | The full interval branch on 12 graphs of orders 88 and 176 gave exactly the known 150 input-cost pairs. Separate small-graph tests of the near-end search recovered all 581 costs over 200 graphs. |
| Reverse map | Of 1,385 inputs, 174 had no ordinary perfect matching. All 1,211 embeddings preserved the even spectrum, had the predicted degree, connectivity and defect, and covered all 97,752 edges by perfect matchings. |

These are internal checks of finite instances. They do not establish the theorem.

### 10.2 Formal checks

With Lean 4.37.0 on the path use

~~~sh
python3 -B verify_kernel_lean.py
python3 -B verify_kernel_lean.py --full
~~~

[Kernel.lean](Kernel.lean) imports only `Init`. The [driver](verify_kernel_lean.py) checks 22 named results. The full option also requires `leanchecker`, `leanchecker-paranoid`, `leanexport`, `lean4lean` and `nanoda_bin`. The four internal replays passed, with only `propext`, `Classical.choice` and `Quot.sound` in the axiom reports.

- `representative` proves that one right set suffices for every matchable left subset, assuming a matching whose left support cannot be strictly extended. A maximum-cardinality matching has this property.
- `xorBoard` and `xorClique` derive the vertex-bit representation from square equations and common neighbors.
- `cliqueAll` and `boardCut` prove the population rules on within-type and mixed edge counts or two-by-two tables, with uniformity over every possible use of protected vertices. They bound the new populations in terms of the protected counts and imbalance.
- `seq`, `combine`, `uniform` and `clip` handle composition, independent blocks, the union over external assignments and the final range restriction. `fill` and `twoIntervals` check the numerical coverage argument.

This is a formalization of selected steps. It leaves the full graph construction, the transfers and exchanges on ordinary blocks, the reverse map, complexity analysis, and executable code to the paper proof and additional review.
