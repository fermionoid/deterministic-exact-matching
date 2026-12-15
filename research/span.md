# Bipartite Exact Matching by the span or number of attainable totals

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[Illustrated PDF](output/pdf/span.pdf) · [TeX](span.tex) · [Main algorithm](span_matching.py) · [Assignment and flow](span_flow.py) · [Weight compression](few_totals.py) · [Tests](test_span.py) · [Verification](verify_span.py)

## 1. Result

Give every edge of a bipartite multigraph a binary-encoded integer weight, possibly negative. Write $\mathcal A$ for the **distinct total weights** of its perfect matchings and $N$ for input length. When a matching exists put

$$D=\max\mathcal A-\min\mathcal A,\qquad s=|\mathcal A|.$$

**Theorem.** There are deterministic algorithms to list $\mathcal A$ and recover one perfect matching per value with the following fixed-parameter tractable (FPT) bounds. The polynomial degree is independent of the parameter.

* $f(D)\operatorname{poly}(N)$.
* $g(s)\operatorname{poly}(N)$, without knowing $s$ or $\mathcal A$ in advance. Even for two attainable totals, the difference can have arbitrarily many bits.

The parameter functions are computable but grow rapidly. Directly enumerating $D$ edges generally takes $N^{O(D)}$ time and would not give the first bound. Use weights 1 and 0 for red and blue. The span $D$ can be much larger than the requested count $k$ or its excess $k-\min\mathcal A$ above the minimum. We have no FPT bound here in either of these quantities alone. For background on targets near an extremum, see [the algorithm for the $\ell$-th smallest matching of El Maalouly et al.](https://arxiv.org/pdf/2506.22619#page=8).

**Proof plan.** Two optimizations concentrate all weight changes in at most $D$ choices between levels. Each choice can still have many candidate edges. Sections 3–8 use vertex-disjoint paths and low-dimensional linear dependence to bound the number of candidates per choice in terms of the parameter. The argument works over a rational function field. The algorithm for the first bound needs only matching and flow computations. Section 9 reduces the second bound to the first.

## 2. Levels from two assignment duals

Reject unequal side sizes or a graph with no perfect matching. Let each side have $n$ vertices. Take optimal integral assignment duals $(a_i,b_j)$ and $(a'_i,b'_j)$ for minimization with weights $w$ and $-w$ respectively. For every edge $e=ij$,

$$c_e=w_e-a_i-b_j\ge0,\quad c'_e=-w_e-a'_i-b'_j\ge0.$$

Set row heights $h_i=-a_i-a'_i$ and column heights $g_j=b_j+b'_j$. Each edge drops by $h_i-g_j=c_e+c'_e\ge0$. Every perfect matching $M$ satisfies

$$\sum_{e\in M}(h_i-g_j)=D,\qquad
\sum_{e\in M}c_e=w(M)-\min\mathcal A.$$

Edges within a level have both slacks zero. Call edges with a strict drop crossing edges. Each matching uses at most $D$ of them.

For any height $x$ occurring in the input, edges crossing its threshold satisfy $g_j<x\le h_i$. Every matching has exactly

$$b(x)=|\{i:h_i\ge x\}|-|\{j:g_j\ge x\}|.$$

such edges. The sum of $b(x)$ over the occurring heights is at most $D$, since each integer drop is at least the number of distinct thresholds crossed. Discard edges dropping more than $D$ or crossing a zero-demand threshold. The upper endpoint height of each remaining crossing edge is a positive-demand threshold. Its lower height immediately precedes some positive-demand threshold in the ordered list of heights. Thus there are at most $D^2(D+1)$ types $(h_i,g_j,c_e)$. Sorting actual heights avoids scanning the integers between binary weights.

Enumerate multisets of types consistent with every $b(x)$. Give each occurrence its own index, called a slot. There are $q\le D$ slots. Each slot initially allows all edges of its type. Choose independently even for slots of the same type, leaving the final matching test to exclude repetitions. The type multiset already determines the total weight. Fix one such list of slots. We show how to find a completable choice or prove there is none in $F(q)\operatorname{poly}(N)$ time.

## 3. Completion inside a level

At each height take a maximum matching using only same-level edges. Contract each matched pair to a vertex, retaining unmatched vertices. Direct the other same-level edges from rows to columns and ignore loops. Take the disjoint union of these digraphs as $B$. Unmatched rows are fixed inputs and unmatched columns are fixed outputs.

A selected crossing edge from high row $u$ to lower column $v$ adds output $u$ to the upper level and input $v$ to the lower, using contracted vertices in both cases. Denote a level's input and output lists by $U,V$. Skip the type multiset if their sizes differ anywhere. Fixed inputs and fixed outputs each total at most $q$ in a feasible choice, since the base matching at each level is maximum and no actual completion can use more internal edges. Reject a pattern exceeding that bound.

**Equivalence.** In each level we must be able to link every input to every output by vertex-disjoint paths with free pairing, allowing length zero. Repeated vertices on the same input or output list are forbidden. A crossing edge using an unmatched row or column directly is handled by a length-zero path. Take the symmetric difference of a completion and the base, dropping alternating cycles, to get the linkage. Conversely flip along the paths and complete with untouched base edges.

Give each arc of $B$ an independent variable and write $A$ for the adjacency matrix. Over the rational function field put

$$K=(I-A)^{-1}.$$

The expansion at zero enumerates all walks. The rank of $K[X,Y]$ is the maximum number of vertex-disjoint paths from $X$ to $Y$. For the lower bound keep just disjoint simple paths and set their variables to one and all others to zero. The corresponding submatrix is a permutation matrix. For the upper bound take a minimum vertex cut and factor walks at their first visit to the cut. This factors the matrix through the cut set. Apply Menger's theorem. Repeated vertices give repeated rows or columns.

Thus a tuple of crossing edges is completable precisely when the product over levels of $\det K[U,V]$ is nonzero. Empty determinants are one. Throughout the proof indices refer to **list positions**, even when the same vertex occurs several times.

## 4. Separating walks that meet specified vertices

Let $Z$ initially contain all fixed inputs and outputs. Let $R$ be the walk matrix after deleting $Z$, padded by zero rows and columns at $Z$. Block inversion gives

$$K=Q+R,\qquad Q=K[:,Z]\,K[Z,Z]^{-1}\,K[Z,:].\tag{1}$$

Setting arc variables to zero makes $K[Z,Z]$ the identity, so the inverse exists. Write $z=|Z|$. The rank of $Q$ is at most $z$. For each crossing edge $e$ define the endpoint vectors

$$x_e=K[Z,\operatorname{tail}(e)],\qquad
y_e=K[\operatorname{head}(e),Z].$$

using the latter as a row vector. To test membership in the span of other vectors of the same kind, compare ranks before and after adding the vector. Section 3 shows that two ordinary maximum flows suffice.

Expand $\det(Q+R)$ in each level over partial permutations. Select some pairs of rows and columns supplied by $R$, each row and column used at most once, then use the remaining minor of $Q$. Since all fixed endpoints lie in $Z$, a nonzero $R$ entry must connect the head at some slot $i$ to the tail at another slot $j$. Write $i\to j$ and collect these pairs across levels in $L$. Each slot has indegree and outdegree at most one. Height decreases strictly along the slots, so $L$ consists of disjoint directed paths, counting isolated slots as singleton paths.

Call each such ordered sequence of slots a chain. Its ends are the first tail and the last head, including for a singleton. Let $Q_L$ be the product of the remaining $Q$ minors after deleting the rows and columns used by $L$. A term in the expansion is

$$\pm Q_L\prod_{i\to j\in L}R[\operatorname{head}(e_i),\operatorname{tail}(e_j)].\tag{2}$$

**Dependence on the ends.** Hold the choices on all other chains fixed and assume $Q_L$ is currently nonzero. As the chosen chain varies, $Q_L$ is a constant times a product of two linear functionals. One acts only on $x_e$ of the first edge, the other only on $y_e$ of the last. All intermediate rows and columns have been removed. The two remaining ends are at strictly different heights, each entering just one row or column of a single determinant. Equation (1) gives linearity in the endpoint vectors.

## 5. Internally disjoint realizations of one chain

For a chain $P=(i_1,\ldots,i_\ell)$, a realization chooses one candidate edge per slot and links consecutive edges by paths in $B-Z$. When $\ell\ge2$, its interior runs from the first head through the last tail, including these vertices but excluding the first tail and last head. To maximize the number of internally vertex-disjoint realizations, retain the arcs of $B-Z$ at intermediate levels and add candidate crossing edges at intermediate slots. Use a unit vertex flow from the set of first heads to the set of last tails. The two end edges may be chosen freely. Intermediate levels are distinct, so each flow path uses all intermediate slots in order.

Given $m$ internally disjoint realizations, number them. For each internal link $i_j\to i_{j+1}$ form the matrix

$$R_j[a,b]=R[\operatorname{head}(e_{i_j}^{a}),\operatorname{tail}(e_{i_{j+1}}^{b})].$$

Every submatrix $R_j[I,I]$ is nonsingular. The realizations with those indices provide disjoint paths, a stronger property than a nonzero diagonal.

If fewer than $m$ realizations can be packed, a cut of fewer than $m$ internal vertices exists. Add it to $Z$. The chain can never again be realized under the current domains, since later steps only enlarge $Z$ or shrink domains. A singleton chain has no internal link and simply chooses an edge.

## 6. Rank tests for unknown linear functionals

The positive integers $m,H$ depend only on $q,z$. Section 7 specifies them. The algorithm does not know the linear functionals from Section 4. It aims to preserve the following property.

**Retention property.** At each end of a chain, apply between one and $H$ linear tests to the corresponding $x$ or $y$, asking for all results to be nonzero. If one realization passes all tests, there must be a recorded group of $m$ internally disjoint realizations **each** passing every test. For a singleton use $m=H=1$.

Skip a chain if no realization exists even on its full current domains. For a nonsingleton whose full-domain maximum is below $m$, add the cut from Section 5 and restart. Otherwise run the search below.

### 6.1 Local search

For each unknown test at each end maintain a space, initially zero. Each space is spanned by previously selected endpoint vectors. It is intended to lie in the kernel of its test. Use ordinary rank comparisons to exclude candidates lying in any of the spaces at that end. A singleton requires both ends of the same edge to be eligible.

* If either end has no eligible candidate, terminate that local node. Do the same for a singleton without an edge eligible at both ends.
* If $m$ internally disjoint realizations can be found, record the group. Branch separately on each realization, each end and each space at that end, adding the corresponding vector to that space. Each addition increases dimension by one, so the depth is at most $2Hz$. Skip branches whose enlarged space contains every candidate at that end.
* The remaining case is a nonsingleton with eligible candidates at both ends but flow below $m$. Pause local search and use the global branching in Section 6.2.

If local search finishes completely the retention property holds. Fix actual functionals with a witness and trace from the root. If every member of the recorded group passes, we are done. Otherwise take a failing endpoint and follow the branch adding its vector to the kernel space of a failed test. The maintained spaces stay in their true kernels and the original witness is never excluded. The bounded depth forces eventual success for an entire recorded group.

### 6.2 Global branching

The small cut of Section 5 now intercepts all realizations with both ends eligible after exclusions. But there is no guarantee that a real solution passes the currently hypothesized tests. Cover **all** candidate tuples by the following subproblems.

1. For each space at either end, make a subproblem restricting the relevant slot to candidates whose vector lies in that space. Skip an empty branch. Since eligible vectors still exist at that end, its candidate rank at this slot strictly decreases.
2. Make one further subproblem restricting both ends to eligible candidates and adding the cut to $Z$. Even an empty cut eliminates this entire chain after the restrictions.

Restart all chains in each subproblem. Earlier records may be discarded. The changes affect the decomposition in the proof and the candidate domains only. **Always test final completion on the original same-level graph.** Vertices of $Z$ have not been permanently deleted there.

### 6.3 Termination

The number of ordered slot sequences depends only on $q$. Global branch 2 permanently eliminates a previously realizable chain, as does adding a full-domain cut. With $T(q)$ an upper bound on the number of sequences, starting at $z\le2q$ we need at most $T(q)$ increases bounded by $z\mapsto z+m(q,z)$. This gives a computable parameter bound on $z$.

Between eliminations, $Z$ stays fixed. The sum of candidate ranks at both ends of all slots is at most $2qz$. Global branch 1 strictly decreases it. The global branching factor is at most $2H+1$, the local factor at most $2mH$. No node creates one child per input edge. Each step uses ordinary flow and rank tests, giving a parameter function times a fixed-degree polynomial in input length.

Once every chain has been processed completely, collect at each slot all edges recorded there. Call this its retained set. Test the **full Cartesian product** of retained sets. Different slots of one chain may use edges from different realizations. Use an ordinary same-level matching test on each tuple. We next prove sufficiency.

## 7. Choosing a nonzero expansion term

If $q=0$ ordinary matching suffices. Assume $q>0$ and work at a leaf with all local searches completed. Put

$$B=z+2q,\qquad a_0=1,\qquad a_{j+1}=1+B a_j^q.$$

There are at most $p=\lfloor q/2\rfloor$ nonsingleton chains in a decomposition, so use $m=a_p,H=m^q$. When there can be only one nonsingleton chain, $H=1$ suffices. If $m>2n$, no nonsingleton can pack $m$ internally disjoint realizations. Use the full-domain cut directly without building a huge search tree.

Assume a real solution exists within the current domains. Some tuple and some $L$ then give a nonzero (2). Among **all candidate tuples and all pairing sets** giving a nonzero (2), maximize $|L|$. This choice is only for the existence proof. The full determinant of the maximizing tuple itself may vanish.

Process all singleton chains of $L$ first, then order its nonsingletons arbitrarily as $P_1,\ldots,P_b$. Let $\ell_i$ count slots in $P_i$ and set $m_i=a_{b-i+1}$. Thus

$$m_i>B\prod_{j>i}m_j^{\ell_j}.\tag{3}$$

Choose one retained edge for each singleton and a group of $m_i$ recorded internally disjoint realizations for each $P_i$, such that $Q_L\ne0$ for every combination choosing one **whole realization** per chain.

Proceed by induction over chains. Unprocessed chains keep the choices of the maximizing term. For the current chain, fix any combination on the earlier chains. Section 4 gives one linear test at each end. By induction the original endpoints of the current chain pass these tests. Over all earlier combinations there are at most $m^q$ tests per end. When processing singletons there is just one combination. The retention property in Section 6 meets all tests simultaneously. Keep the needed number from the group. This proves the induction.

For $I\subseteq L$ let $F_I$ denote the product of the remaining **full $K$ minors** after deleting rows and columns used by $I$. Every combination just chosen satisfies

$$F_L=Q_L\ne0.\tag{4}$$

Indeed each whole realization has nonzero internal $R$ links. Expand $F_L$ again by $Q+R$. Any nonzero term involving an additional $R$ link would, after multiplication by the original links, yield a larger nonzero pairing set. This contradicts maximality over the full domains.

## 8. Why splitting and recombining realizations works

**One restoration step.** Suppose links of some earlier chains are in $I$ and the current chain is $P_i$. Fix everything outside $P_i$. Assume $F_I$ vanishes whenever its slots choose edges **independently** from the $m_i$ realizations. Write $L_i$ for all internal links of this chain. We prove that at most $B$ whole realizations make $F_{I\cup L_i}$ nonzero.

Call the indices that make it nonzero good and write $J$ for their set. If $J$ is nonempty, every intermediate level has a nonzero determinant $d_j$ after deleting the chain's one row and one column there. This determinant is independent of the current realization index. At the first and last levels the determinants are nonzero for any good index at their respective ends. All other levels are already nonzero.

At an intermediate level restore that row and column, using good index $a$ for the previous head and $b$ for the next tail. Make a matrix $T_j[a,b]$ of restored determinants. Move the restored row and column to the end and use the remaining square block $C$ as the pivot. Then

$$T_j[a,b]=d_j\big(K[v_a,u_b]-K[v_a,V_0]C^{-1}K[U_0,u_b]\big),$$

where $C=K[U_0,V_0]$ and the second term vanishes for an empty block. Fixed ordering signs are immaterial. The rank of the difference between $T_j$ and $d_j R_j[J,J]$ is therefore at most

$$B_j=|Z\cap\{\text{vertices of this layer}\}|+\dim C,$$

where $\dim C$ is the order of the square matrix. The intermediate levels are distinct and the original input lists total at most $2q$ entries across all levels. Hence $\sum_j B_j\le B$.

Start with all good indices and propagate reachable indices to the next slot through nonzero entries of each $T_j$. If the current reachable set is $J'$, then $T_j[J',J']$ has rank at least $|J'|-B_j$ because the corresponding same-index submatrix of $R_j$ is nonsingular. At least that many columns are nonzero, so the loss per step is at most $B_j$. If $|J|>B$, propagation reaches the end, making all restored determinants nonzero, contrary to identical vanishing of $F_I$. This proves the step.

**Completion.** Suppose no real solution exists in the Cartesian product. Fix the singletons from Section 7. Then $F_\varnothing$ vanishes for all independent choices at other slots. Process $P_i$ in order, having fixed one whole realization for each earlier chain and added its internal links to $I$. For any slotwise choice on later chains, at most $B$ current whole realizations make $F_{I\cup L_i}$ nonzero. By (3), even the union of these exceptions over all later choices misses at least one current realization. Fix it so that $F_{I\cup L_i}$ vanishes for all later choices and continue.

At the end every chain uses a whole realization and $F_L=0$, contradicting (4). With no nonsingleton chain, (4) already gives a real solution. This proves the first time bound.

## 9. From few totals to small span

### 9.1 Polynomially many integer samples

Fix a reference matching $M_0$. Contract its edges, orient from row to column and use as arc weight the original weight minus the reference weight of the row. Keep only arcs inside strongly connected components, since no other arc can occur in a matching. In each component choose a root, a path $P_v$ from it to $v$ and a path $R_v$ back. For each arc $e=uv$, decompose the closed walks

$$P_u e R_v,\qquad P_v R_v$$

into simple cycles. Each cycle gives a single flip $M_C$ from $M_0$. Its gain belongs to $\mathcal A-w(M_0)$. List the distinct nonzero gains from these samples in $b=(b_1,\ldots,b_t)$, with $t\le s-1$.

For each arc $e$ record an integer row $B_e$ counting the multiplicity of each gain in the first decomposition minus that in the second. Set it to zero on unused arcs between components. Every perfect matching $M$ satisfies

$$w(M)-w(M_0)=\sum_{e\in M} B_e b.\tag{5}$$

There is a stronger identity on incidence vectors. Let $v(M)$ be the incidence vector of $M$ minus that of $M_0$. Before grouping by gain, replace each cycle gain by $v(M_C)$, **including zero-gain cycles**. The difference of arc counts in the decompositions is $P_u+e-P_v$. Summing over the arcs of a matching cancels the path terms vertex by vertex. In each row the nonreference coordinates uniquely determine the reference coordinate of the difference. Thus the underlying relation is integral at the incidence-vector level. Zero-gain samples matter for this proof, although numerical evaluation can omit them.

### 9.2 Which assignments respect these identities?

Put $A=\mathcal A-w(M_0)$. Consider functions $\phi:A\to\mathbb Q$ with $\phi(0)=0$ preserving three-term equalities

$$u+v+w=x+y+z
\quad\Longrightarrow\quad
\phi(u)+\phi(v)+\phi(w)=\phi(x)+\phi(y)+\phi(z).$$

Each row of this system has absolute coefficient sum at most six. Its solution space contains the identity map and is spanned over the rationals by integer vectors with coordinate magnitudes at most $6^s$. Choose a nonsingular pivot minor, set one free coordinate in turn to its determinant and the others to zero, and apply Cramer's rule and Hadamard's inequality.

By [Yamaguchi, Ogawa and Takemura, Theorem 2.1](https://www.keisu.t.u-tokyo.ac.jp/data/2013/METR13-05.pdf#page=5), two perfect matching decompositions of a common bipartite edge multiset can be connected by replacing at most three matchings at each step. Each step in the complete bipartite theorem preserves edge multiplicities, so it works for subgraphs. For parallel copies temporarily forget the indices, reassign existing copies by multiplicity at each step, then correct any remaining index differences by exchanging copies between two matchings. One or two vertices per side are immediate.

Thus every $\phi$ respects integer relations on matching incidence vectors. Use copies of the reference matching to balance the two sides after moving negative terms across. Each replacement preserves the total sum of weights, padding to three terms with zeros if needed. The vector identity in Section 9.1 gives

$$\phi(w(M)-w(M_0))=\sum_{e\in M}B_e\,\phi(b).\tag{6}$$

Now zero-gain samples truly contribute zero. Therefore there are assignments to the samples, each with bounded span over all matchings, that together span the original sample vector $b$.

### 9.3 No advance knowledge of $s$

For $t=0$, equation (5) gives a constant value. Otherwise increase an integer $H$ starting at one. At each $H$ enumerate all integer $v\in[-H,H]^t$ and use $B_e v$ as edge weights. Compute the span by ordinary minimum and maximum matchings. If it is at most $2H$, keep $v$ whenever it adds a linearly independent direction. Reconsider smaller vectors rejected earlier for excessive span as $H$ grows.

Stop once $b$ lies in the rational span of the kept vectors. Equation (6) guarantees termination by $H=6^s$. We need not recognize whether a trial vector comes from a true $\phi$. Small span and joint spanning of $b$ suffice. Equation (5) then recovers the original weight from the new objectives.

Combine at most $t$ retained objectives into one integer weight in base $2H+1$. Each objective ranges over an interval of length at most $2H$. Even for negative digits, subtracting two encodings and reducing successively modulo the base proves that equal encodings imply equal coordinates. The encoded span is at most $(2H+1)^t-1$. Apply the first algorithm for one matching per encoded value, then reevaluate with the original weights to list $\mathcal A$. All enumeration bounds depend only on $s$, and the original weights need only polynomial bit operations. This proves the second time bound.

## 10. Implementation and checks

Use Python 3.10 or newer with the standard library in this directory.

~~~sh
python3 -B -m unittest test_span
python3 -B verify_span.py
~~~

For the full enumerations, run these families separately. Use `--start` and `--stop` for a half-open index range.

~~~sh
python3 -B verify_span.py --family masks
python3 -B verify_span.py --family binary
python3 -B verify_span.py --family signed
python3 -B verify_span.py --family huge
python3 -B verify_span.py --family flow
python3 -B verify_span.py --family structures
python3 -B verify_span.py --family conditioned
~~~

* All 262,144 three-by-three boards with each position empty, blue, red or both, all 65,536 complete four-by-four red and blue boards, 3,000 signed-weight graphs and 600 large-integer instances were checked against an independent recurrence over used column subsets. Every witness was checked. The four families cover 331,280 graphs and 950,401 witnesses indexed by graph and total. The 600 large-integer instances also exercised the second algorithm.
* Vertex-deletion enumeration checked maximum flows on 2,000 small digraphs. Another 35 targeted queries exercised multiple internally disjoint realizations, rank-reducing branches, internal cuts and recombination. Small boards alone rarely exercise these cases. We also checked 100 choices of entrance and exit on a directed chain. With a fixed input at the left end and a fixed output at the right, an additional input $i$ and output $j$ can be linked disjointly exactly for $i>j$. Sticking to a single realization index always gives $i=j$, illustrating why the recombination in Section 6 matters.
* A further check fixes three crossing slots, one directly from the top to the bottom level and two through the same intermediate level. Once the direct edge is chosen, independent reachability suffices to test completion. All 512 instances agreed, with 199 feasible and 313 infeasible. They triggered 1,024 rank-reducing branches.
* The code keeps all candidates on a singleton chain with at most $2|Z|$ choices. The local search allocates spaces for previously unused tests only as needed. Neither shortcut affects the parameter bound.

Here is an example with a very large weight gap, using zero-based original edge indices.

~~~python
from few_totals import spectrum
from span_matching import SpanMatcher

edges = [(i, i, 0) for i in range(4)]
edges += [(0, 1, 10**50), (1, 0, 2), (2, 3, 2), (3, 2, -100)]
print(sorted(spectrum(4, edges)))
print(SpanMatcher(4, edges).find(-98))
~~~

There are four distinct totals. The first algorithm enumerates occurring heights without scanning long integer gaps. The second first encodes the instance to small span. Both are research implementations with potentially enormous parameter functions. Finite tests do not cover all configurations of many chains or replace the proofs of Sections 6–9.
