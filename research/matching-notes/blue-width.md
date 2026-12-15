# Exact Matching with few red edges and bounded width of the blue graph

*Research draft for review. No priority claim is intended.* See the [algorithm guide, §§3.1–3.2](algorithm-guide.md) for implementations, tests and limitations.

Suppose the blue edges form a path and all other pairs are red. The whole graph has treewidth $n-1$. The blue graph has treewidth one. The distinction matters because the red edges can join vertices arbitrarily far apart in a decomposition of the blue graph.

Let $G=(V,E_B\cup E_R)$ be an undirected graph with blue and red edges. A **target matching** is a perfect matching containing exactly $k$ red edges. Write $P$ for the input bit length, $n=|V|$, and $G_B=(V,E_B)$ for the simple spanning graph of blue adjacencies, including isolated vertices.

**Theorem 1.** For $t=\operatorname{tw}(G_B)$, deciding existence and returning one target matching on yes-instances take deterministic bit time

$$
2^{O((k+1)(t+\log(k+2)))}(P+2)^{O(1)}.
$$

**Theorem 2.** For $r=\operatorname{rw}(G_B)$, using binary cut-rank, the same tasks take deterministic bit time

$$
2^{O((k+1)^2\,2^{O(r)})}(P+2)^{O(1)}.
$$

Neither algorithm requires a decomposition as input or assumes a blue perfect matching exists. The red graph is unrestricted. A blue clique has rank-width at most one and unbounded treewidth as its size grows. Either theorem can also be applied after interchanging colors and replacing $k$ by $n/2-k$.

For comparison, [El Maalouly, *Exact Matching: Algorithms and Related Problems*, p. 2](https://arxiv.org/pdf/2203.13899#page=2) discusses bounded treewidth of the whole graph. Enumerating $k$ red edges and testing the remaining blue graph gives an exponent depending on $k$. See also [El Maalouly, Steiner and Wulf, *Exact Matching: Correct Parity and FPT Parameterized by Independence Number*, p. 16](https://arxiv.org/pdf/2207.09797#page=16). The bounds here use **joint parameters**. They give neither an FPT bound in $k$ alone nor a polynomial bound for unrestricted $k$ at fixed blue width.

**Proof strategy.** A red edge occupies two blue vertices. We arrange for parts of the blue decomposition containing no occupied vertices to have unique best completions once their interfaces are fixed. This gives a short description of each best matching. A signed Pfaffian sum checks many proposed descriptions together, with a deterministic bound on cancellation from incorrect ones. Section 7 reduces the rank-width case to the treewidth case by preserving feasibility under small vertex deletions.

## 1. From blue edges to a shallow tree

Discard loops and keep one original representative per color per vertex pair. Opposite colors on the same pair remain separate choices. Reject odd $n$, out-of-range $k$, and $n>2|E|$ so the explicit vertex count is polynomial in $P$. Handle the empty graph directly and use ordinary maximum matching on $G_B$ for $k=0$. Henceforth $1\le k\le n/2$. Fix orders on vertices and blue edges.

Use one **item** for each blue edge, supported on its endpoints, and one **marker** for each vertex, supported on that vertex alone. There are $N=n+|E_B|$ items. Selecting a red edge will select both endpoint markers. A disjoint set of red edges extends to a target matching exactly when its size is $k$ and blue items together with precisely those markers cover each vertex once.

Build an ordered full binary tree with one leaf per item. For a node $a$, let $L_a$ be its leaves, $V_a$ their union of supports, and $D_a$ the vertices occurring in items on both sides of the cut $L_a,\overline{L_a}$. We need

$$
w=\max_a |D_a|=O(t+1),\qquad H=\text{height}=O(\log^2(N+2)).
$$

First use the [treewidth approximation of Bodlaender et al.](https://arxiv.org/abs/1304.6321) with successive guesses $h=1,2,\ldots$. By $h=\max(1,t)$ it returns a tree decomposition of width at most $5h+4$, in total time $2^{O(t+1)}(P+2)^{O(1)}$. Attach each item as a leaf at a bag containing its support. Root the tree, prune branches without items, suppress unary nodes and combine each list of children by binary merges. Any vertex crossing a new cut occurs in the bag at the merge, by connectedness of the bags containing that vertex. This bounds the initial width by $O(t+1)$.

Designate a child with the most leaves as heavy at each internal node. Along each maximal heavy path list its light subtrees in order, followed by its terminal leaf. Combine this list by a balanced ordered binary tree and recurse inside the original light subtrees. Each new interval of the list is an original subtree, possibly minus one descendant subtree. Its boundary lies in the union of at most two **original** boundaries, even inside recursive calls. The width therefore at most doubles. Each light step halves the leaf count or better, and each balanced list costs $O(\log(N+2))$ levels. This proves the height bound.

## 2. Boundary states and signs

A state $S_a\subseteq D_a$ specifies the vertices covered exactly once below $a$, namely

$$
U_a(S_a)=(V_a\setminus D_a)\cup S_a.
$$

All other vertices must be uncovered there. A selected leaf contributes its support, an unselected leaf the empty set. At a node $a$ with left and right children $b,c$, require a disjoint union

$$
U_a(S_a)=U_b(S_b)\mathbin{\dot\cup}U_c(S_c).
$$

The root state is empty. Every complete legal choice determines all its states uniquely.

Emit the vertices of each selected item in increasing order and concatenate the lists in leaf order. The sign of sorting this list is the product of the merge signs

$$
\epsilon_a=(-1)^{|\{(i,j)\in U_b(S_b)\times U_c(S_c)\mid i>j\}|}.
$$

Indeed, once each child list is sorted, the remaining inversions at this merge are exactly the displayed pairs.

A **region** is a full subtree rooted at $a$, optionally with a descendant subtree rooted at $z$ removed. Prescribe the top state and, if present, the state of the hole $z$. Forbid all selected markers **inside** the region. Treat the hole as supplying $U_z(S_z)$ in sorted order, without any feasibility test inside it. The region sign uses only its own merges. For $z=a$ the empty region is feasible precisely for equal states and has sign $+1$.

## 3. Simultaneously breaking ties in all regions

Encode each state by its boundary mask in vertex order padded to $w$ bits with zeros. At an internal node $a$ concatenate the two child masks into an integer $d_a(S_b,S_c)<2^{2w}$. Give the merge local score $q_a d_a(S_b,S_c)$ for a nonnegative integer $q_a$. A region scores the sum over its own merges.

**Lemma 3.** In $2^{O(w)}(N+2)^{O(1)}$ bit time we can choose the $q_a$ so every feasible region with prescribed states has a unique maximum-score choice. The same bound holds for the numerical values of all scores.

**Proof.** Work bottom up. A leaf with prescribed coverage has at most one legal choice, and the empty region has no choices to make. For every other entry at $a$, fix a feasible child state pair. At most one child contains the hole, with its location already determined. The child optima are unique by induction. Together they give a line in the as yet unknown $q_a$,

$$
B(S_b,S_c)+q_a d_a(S_b,S_c),
$$

where $B$ is the sum of the child optima for this entry. Distinct pairs have distinct slopes. At $a$ there are $O(N2^{2w})$ entries over hole locations and endpoint states. Each has at most $2^{2w}$ lines. Forbid every nonnegative integer intersection within any entry. There are $O(N2^{6w})$ forbidden integers, so the first available integer is at most this large. Pairwise integer comparisons find it. Store the winning score, sign and bit vector of selected blue edges for every feasible entry. Summing at most $N$ local scores and storing masks of at most $N$ bits gives the stated bounds. $\square$

For a complete legal choice, each set bit of a child mask equals the number of selected items below that child containing the corresponding vertex. Distribute the coefficient of the bit in $q_a d_a$ to **every** such candidate item. Sum these charges over all merges. Give each blue edge its item score and each red edge the sum of its two marker scores. The resulting edge scores $c_e$ are nonnegative, and their sum over any perfect matching equals the full tree score. Even $C=\sum_{e\in E} c_e$ is bounded by $2^{O(w)}(P+2)^{O(1)}$. Region tables continue to use local merge scores because distributed charges can originate outside the region.

## 4. Describing a matching without enumerating red edge tuples

For the proof, order the selected red edges into slots $1,\ldots,k$. Each slot has two roles, its lower and higher endpoint. The $s=2k$ roles occupy distinct marker leaves. Take their paths to the root and suppress all nodes with only one occupied child, including an initial unary chain. The remaining ordered full binary tree $T$ has the roles as leaves and $s-1$ branch nodes.

Enumerate descriptions containing only the following data.

* The ordered shape of $T$ and a permutation of its leaf roles.
* The depth in the item tree of each branch, with the root of the item tree at depth zero.
* The state of each branch and its two immediate children in the item tree, and the state of each role leaf.

The number of descriptions is at most

$$
A=4^s s!\,(H+1)^{s-1}2^{w(4s-3)}.
$$

Here $4^s$ bounds the Catalan count and there are $3(s-1)+s$ masks. No item tree node identifiers are guessed.

The branches and selected marker leaves stand alone. Above the highest branch, take the region from the item tree root with that branch as its hole. For each edge of $T$, take the region starting at the corresponding immediate child of its upper branch, with its lower endpoint as the hole. These $2s-1$ possibly empty regions and the standalone nodes partition the item tree. Their endpoint states are recorded or fixed by the root. Every globally highest-scoring target matching uses the unique table optimum in each region. Otherwise replace the region with a better choice. Its prescribed states keep all other merge scores unchanged, and the selected markers stay fixed.

### Checks that depend on one red edge at a time

Fix a description. For a candidate edge in a given slot, the two roles know their own marker leaves. A node of $T$ is represented by its leftmost descendant role, allowing a leaf to represent itself. The following operations use only that slot's edge and the description, except for explicitly recorded integer equalities.

1. Each role checks, on its own path, the existence of each declared ancestral branch at the given depth, strict depth increase, and the direction of the next step toward the role. For each branch, record the difference between the ancestor identifier obtained by each other descendant role and the one obtained by its representative. Require these differences to vanish.
2. The representative checks its branch's three masks, including zero padding, checks the merge and supplies its sign. Each role checks its own selected marker state. For each region, the representative of the hole locates both ends on its own path. The top is the item root or the node one level below the preceding branch. Check both masks at their actual locations and look up the region. Supply its sign and its blue edge set. A failed local check gives zero weight. These computations use the local path even when different slots disagree.
3. Number blue edges starting at zero and write $b(F)=\sum_{e\in F}2^{\operatorname{id}(e)}$. Require the sum of the regional codes to equal the code of the blue edges of the actual perfect matching.
4. Multiply the branch and region signs by the permutation sign from leaf role order to slot order, lower endpoint first within each slot. Denote the result by $\sigma$.

**Lemma 4.** For any fixed target matching and fixed ordering of its red edges, at most one description passes all checks and integer equalities. If it passes, $\sigma$ equals the Pfaffian sign of the matching. Every highest-scoring target matching has a passing description for each ordering.

**Proof.** When the ancestor identifiers agree, the two groups below each branch take opposite steps at the same actual node. That node is their least common ancestor. Recursing into the two disjoint children proves that all declared branches, and exactly those branches, occur. The regions are now disjoint. Thus their blue codes add without carries, and the code equality forces exactly the actual blue edge set. Before checking ancestor agreement one cannot assume disjointness.

Gluing the regions at the prescribed states yields a legal cover with those edges and markers. Its states are uniquely determined. This forces every mask, in addition to the already determined shape, depths and leaf order. Existence at maximum score follows from the replacement argument.

The merge signs sort the item sequence. Moving a blue pair past any other block has even sign. Reordering the remaining singletons into the ordered red pairs contributes exactly the role permutation sign. All pairs now have increasing internal order and the order of pairs is immaterial. This is the Pfaffian sign. $\square$

## 5. Bounding the total contribution of false congruences

Write the required integer differences as $\delta_0,\ldots,\delta_{m-1}$, including the regional blue code sum minus the actual blue code. Pad with zeros to $m=s^2+1$, since each of $s-1$ branches uses fewer than $s$ comparisons. Use item tree node identifiers from $0$ to $2N-2$. Even on inconsistent descriptions, each absolute difference is at most $2N+2s\,2^{|E_B|}$. Set

$$
D=2^{N+10}(N+k+2)^3,\qquad
Z=\sum_{j=0}^{m-1}D^j\delta_j,\qquad
B=(m+1)\lceil\log_2 D\rceil+2.
$$

Every difference has magnitude below $D/2$. Reducing modulo $D$ and dividing successively shows that $Z=0$ exactly when all differences vanish, including for signed differences. We have $|Z|<2^B$ and $B$ is polynomial in $P$. The algorithm never uses the unreduced integer $Z$ as a polynomial degree.

For each description the computation separates as

$$
Z=Z_0+\sum_{i=1}^k z_i(e_i)+\sum_{e\in F} z_B(e),
\qquad
\sigma=\sigma_0\prod_{i=1}^k\eta_i(e_i),
$$

where $F$ is the actual blue set. Charge each side of an identifier comparison with its own sign to the slot supplying it. Charge each regional code to its representative and each actual blue edge its negative code, all at their respective powers of $D$. Description constants go in $Z_0$. The role permutation gives $\sigma_0$. Each $\eta_i$ is the product of the local signs or zero on local rejection, in which case its exponent may be set to zero. This computes the needed data by scanning edges independently for each slot.

Use the first $Q=2AB+1$ distinct primes. For each prime $p$, count a locally accepted description only when $Z\equiv0\pmod p$, weighting it by the true Pfaffian sign times $\sigma$. All coefficients are exact integers. Only exponents will be reduced modulo $p$.

**Fix one maximum-score target matching and one ordering of its red edges.** Its unique correct description contributes $+1$ at every prime. Each other locally accepted description has nonzero $Z$ and passes at most $B$ primes, since their product divides $|Z|$. Its total absolute contribution is at most $B$. Hence the signed sum is at least $Q-AB>0$. With $L$ maximum-score target matchings the total possible negative contribution at this score is at most $Lk!AB$, against $Lk!Q$ correct contributions. This is why the prime count can be fixed independently of $L$. A single arbitrarily chosen prime need not avoid cancellation.

## 6. Computing the signed sums and recovering a witness

For one description and one prime build a skew-symmetric matrix in vertex order with zero diagonal. Add each edge's term to its upper triangular entry, summing parallel contributions. With $[z]_p$ the residue in $\{0,\ldots,p-1\}$, the terms are

$$
\begin{aligned}
e\in E_B &: \quad X^{c_e}Y^{[z_B(e)]_p},\\
e\in E_R &: \quad X^{c_e}\sum_{i=1}^k u_i\,\eta_i(e)Y^{[z_i(e)]_p}.
\end{aligned}
$$

Multiply the Pfaffian by $\sigma_0Y^{[Z_0]_p}$. Extract $[u_1\cdots u_k]$, sum the coefficients of all $Y$ degrees divisible by $p$, and keep the resulting array indexed by $X$ degree. By the signed perfect matching expansion, each target matching occurs once per assignment of its red edges bijectively to slots. The exponent of $X$ is its actual score regardless of the description. The $Y$ filter implements the congruence above.

Sum the arrays over descriptions and primes. Accept if any coefficient is nonzero. In a no-instance there is no matching term surviving slot extraction. In a yes-instance the maximum attained score has a strictly positive coefficient by Section 5. The algorithm need not know this score in advance. Lower coefficients need not count matchings.

### Bit complexity

The first $Q$ primes are found by sieving up to $O((Q+2)^2)$. Indeed, for positive integers $h$,

$$
4^h/(2h+1)\le \binom{2h}{h}\le (2h)^{\pi(2h)}.
$$

The lower bound uses the largest binomial coefficient. For the upper bound each prime $\ell$ has exponent at most $\lfloor\log_\ell(2h)\rfloor$, by subtracting factorial valuations one prime power at a time. The inequality gives the claimed sieve bound, or one may double the sieve limit until enough primes appear.

To extract the slots, sum over $I\subseteq\{1,\ldots,k\}$ with sign $(-1)^{k-|I|}$, setting $u_i=T$ for $i\in I$ and zero otherwise. Inclusion-exclusion forces every slot to appear. Extracting $[T^k]$ forces each to appear once. This leaves trivariate interpolation with respective degree bounds in $X,Y,T$ of

$$
C,\qquad (n/2+1)(p-1),\qquad n/2.
$$

Evaluate on integer grids from zero through each bound. Matrix entries have bit lengths polynomial in $C,p,P+2$ by the exponent bounds. For a numerical Pfaffian, bring a nonzero off-diagonal pair to the front by a simultaneous row and column permutation, recording its sign. For a block matrix with leading skew pair $J$ and upper right block $R$, multiply by $\operatorname{Pf}(J)$ and recurse on $S+R^\top J^{-1}R$, the Schur complement of $J$, where $S$ denotes the trailing block. This follows by block triangular congruence of determinant one. A nonempty zero remainder gives zero and the empty Pfaffian is one. Each reduced Schur entry is a ratio of minors of the original permuted matrix by the bordered determinant formula. The factorial bound on determinants therefore gives polynomial bit lengths throughout rational elimination. Univariate Lagrange interpolation in succession also has polynomial bit cost, since each basis numerator and denominator is a product of at most the degree many linear factors or integer differences of grid points. Summing the arrays adds only logarithmic bit overhead in their number.

Including all $2^k$ substitutions, table construction, the sieve and the description loops, the bit time is $2^{O(k+w)}\operatorname{poly}(P+2,A)$. Since $H=O(\log^2(N+2))$, the factor $(H+1)^{O(k)}$ is absorbed using $x^a e^{-x}\le(a/e)^a$ for $x=\ln(P+2)$ and $a=O(k)$. Substitution of $A$ and $w$ gives Theorem 1.

For a witness, try deleting each edge once, keeping a deletion whenever the decision remains positive. An edge once required remains required under further deletions. The remaining inclusion-minimal yes-instance is a target matching, since any edge outside one such matching could be deleted. Restore original edge identifiers. Blue treewidth cannot increase under these deletions. This costs only a polynomial factor.

## 7. Reducing blue rank-width to blue treewidth

We now prove Theorem 2. The reduction preserves the existence of a blue completion for each specified set of at most $2k$ occupied vertices. Multiplicities of completions may change.

### A simultaneous bound on changes across cuts

Find a maximum cardinality blue matching $M$ and let $U$ be its uncovered vertices. Reject if $|U|>2k$. For any $T\subseteq V$ with $|T|\le2k$ admitting a perfect matching of $G_B-T$, choose such a matching $M'$ minimizing $|M\triangle M'|$. The difference has no cycle, since we could switch a cycle back to $M$. Its nonempty paths have endpoint set $T\triangle U$, so there are at most $2k$ paths.

Fix any cut $A,\bar A$ and any class $I\subseteq A$ of vertices with identical neighbors in $\bar A$. Orient one difference path from one end to the other and consider only edges between $I$ and $\bar A$.

* Two $M'$ edges crossing in the same direction would allow a blue edge from the first tail to the second head, by equality of outside neighborhoods.
* Three $M$ edges crossing in the same direction would allow a blue edge from the first head to the third tail. The segment between these vertices excludes the first and third edges and contains the middle $M$ edge.

In either case the replaced segment starts and ends with $M'$ edges and has length at least three. Pair its endpoints by the shortcut and its internal vertices along $M$. This preserves the covered set and strictly shortens the difference, a contradiction. Hence per path there are at most two such $M'$ edges and four such $M$ edges. For **every subset** $F$ of the edges from $I$ to $\bar A$,

$$
\big|\,|M'\cap F|-|M\cap F|\,\big|\le 12k=:D_*.
$$

The same $M'$ works simultaneously for every cut, class and subset. A violation anywhere would contradict its original minimality.

### Integer equations on the rank decomposition

A rank decomposition is a subcubic tree with vertex leaves and cut width given by the binary rank of the blue adjacency matrix across each tree edge. Rank-width is the minimum maximum cut width. Using [Fomin and Korhonen, *Fast FPT-Approximation of Branchwidth*, Theorem 1.1](https://fedorvf.github.io/articles/2024/2024c.pdf#page=2), try guesses from one upward. By $\max(1,r)$ we obtain width $\rho\le2\max(1,r)$ in $2^{2^{O(r+1)}}(P+2)^{O(1)}$ time. This fits Theorem 2. Handle constant sizes directly, suppress degree-two nodes and root by subdividing an edge.

For each subtree $a$ with leaf set $A_a$, partition its vertices by identical external blue neighborhoods. There are at most $q=2^\rho$ distinct rows since the binary row space has dimension at most $\rho$. Each child class maps to a single parent class $\phi(I)$ by restricting outside coordinates. Between sibling classes all possible blue edges exist or none do, by the row equality on both sides.

Use nonnegative integer counts. Let $x_{a,I}$ count vertices in class $I$ matched outside $A_a$, with root counts fixed to zero. For children $b,c$ of $a$, let $y_{b,I}$ count those sent outside $A_a$, and similarly for $c$. Let $z_{a,I,J}$ count edges between sibling classes, fixed to zero for missing adjacencies. Impose

$$
\begin{aligned}
x_{b,I}&=y_{b,I}+\sum_J z_{a,I,J},\\
x_{c,J}&=y_{c,J}+\sum_I z_{a,I,J},\\
x_{a,K}&=\sum_{I:\phi(I)=K}y_{b,I}+\sum_{J:\phi(J)=K}y_{c,J}.
\end{aligned}
$$

At each leaf $v$ impose $x_v+\sum_{e\in E_R,\,v\in e} r_e=1$ for binary red edge choices $r_e$. For a fixed occupied set use $x_v=\mathbf1[v\notin T]$ instead. These conditions suffice as well as being necessary. Pass actual unmatched vertices up from the leaves. Within each class allocate disjoint groups of the sizes given by $z$, pair corresponding sibling groups arbitrarily by complete adjacency, and pass the remaining $y$ vertices up in their parent classes. Zero root counts finish the construction.

Compute the counts $m_i$ of $M$ for each variable. They satisfy all internal equations even when $M$ leaves vertices exposed. Restrict each count to

$$
[L_i,U_i]=[\max(0,m_i-D_*),m_i+D_*]
$$

except for fixed counts and leaf counts, which retain zero and $[0,1]$ respectively. Each variable counts a subset of crossing edges of one class at one cut, so the simultaneous bound preserves some completion for every feasible $T$. Each interval has length at most $2D_*$.

### Realizing the equations by a matching graph

Write the child equations as $y+\sum z-x=0$ and the parent equation as $x-\sum y=0$. After substituting fixed counts, each $z$ occurs twice positively and each $x,y$ once positively and once negatively, counting the leaf equation. Write each variable as $L_i+s_i$, with $0\le s_i\le c_i=U_i-L_i$. Replace negative occurrences by contributions $c_i-s_i$ and positive ones by $s_i$. A row originally having right side $b_0$ now requires

$$
b=b_0-\sum_{i\text{ positive}}L_i+\sum_{i\text{ negative}}U_i
$$

units. Each internal demand lies between zero and its total incident capacity by substituting the counts of $M$. Each leaf demands exactly one unit.

Make $b$ distinct slot vertices per row. Keep each original red edge between its two leaf slots. All further edges are blue.

* For two positive occurrences make $c_i$ pairs of auxiliary vertices, each pair joined internally. Connect the first vertex of each pair to every slot of the first row and the second to every slot of the second row. Exactly $s_i$ pairs can be sent out to both rows, with all others matched internally.
* For opposite signs make $c_i$ auxiliary vertices, each adjacent to every slot of either row. Sending $s_i$ to the positive row forces $c_i-s_i$ to the negative row.

Any perfect matching determines the counts by these rules, adding back the lower bounds. Conversely any feasible integer assignment with its chosen red edges can be realized by allocating auxiliary vertices as specified and bijecting their contributions to available slots in each row. In particular, occupying a leaf slot by a red edge forces $x_v=0$. The number of selected red edges is unchanged.

At each node make a bag containing its row slots and all auxiliary vertices for variables occurring in those rows. There are $O(q)$ rows and $O(q^2)$ variable occurrences at each node. The capacity bound gives $O(q^2(D_*+1))$ vertices per bag. Slots and auxiliaries for $y,z$ occur in one bag each. Auxiliaries for $x$ occur in two adjacent bags. Every blue edge is covered, so these bags establish blue treewidth $O((k+1)2^{O(r)})$. Even counting all possible edges within each bag gives total encoding size $2^{O(r+1)}(k+1)^{O(1)}(P+2)^{O(1)}$.

Apply Theorem 1 to this graph with unchanged target $k$. Perform witness recovery **on the constructed graph**, since deleting original blue edges need not preserve rank-width. Return the selected original red edges and reconstruct the original blue completion from the counts, or find it by ordinary matching after deleting their endpoints. Substituting the width and size bounds proves Theorem 2. $\square$
