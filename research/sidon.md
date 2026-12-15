# Avoiding Sidon sets and three forbidden values in bipartite perfect matchings

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[Sidon algorithm](sidon.py) · [Entry point](forbidden.py) · [Tests](test_sidon.py) · [Base proof](mod3.md) · [Three-term reduction](forbidden.md)

Let $\Gamma$ be an abelian group, let each edge of a bipartite multigraph have a group label and let $B\subseteq\Gamma$ be finite. We ask whether a perfect matching $M$ has $w(M)\notin B$. We use the terminology and two graph lemmas from the [modulo-three proof](mod3.md).

**Theorem 1.** If $B$ is a Sidon set, the problem has a deterministic polynomial-time algorithm using addition, negation and equality tests in the group. Here Sidon means $a+b=c+d$ in $B$ requires equality of the unordered multisets $\{a,b\}=\{c,d\}$. Repetitions are allowed. The size of $B$ can grow.

**Theorem 2.** For $|B|\le3$ there is a deterministic polynomial-time reduction to instances with three forbidden values in a group of order 4 or 5. In particular, a cyclic group whose order is divisible by neither 4 nor 5 admits a deterministic polynomial-time algorithm for up to three forbidden residues. The code implements the cyclic version.

**Follow-up.** The [modulo-five classification](five.md) treats order five. At order four the possibilities are [cyclic](mod4.md) and [Klein](klein.md). Together these drafts give a proposed algorithm for three forbidden values in any fixed finite abelian group.

## 1. A local lemma

For the structural argument assume **every matching sum lies in $B$**. Let $h:B\to\mathbb Z$ respect two-term equalities, meaning $h(a)+h(b)=h(c)+h(d)$ whenever $a+b=c+d$ in the group. Write $f(M)=h(w(M))$.

Take two triples $A,C$ with repetition allowed, equal group sums and different sums under $h$. Suppose the following hold for every such pair of triples.

1. For each $a\in A,b\in C$, only $x=0$ has both $a+x,b+x$ in $B$.
2. For $a\in A,b,c\in C$ we have $b+c-a\notin B$. The same holds with the triples interchanged.

**Lemma.** On a brace with at least four vertices per side, $f$ is real affine in the matching incidence vector.

**Proof.** Begin with the induction in [Section 2 of the base proof](mod3.md). Two-term equalities give the rectangle identity for independent parts and constant increments on parallel edges. For the latter, take two matchings using the same edge and switch to another copy in one or the other. The two resulting pairs have identical total edge multiplicities.

If $f$ fails to be affine, there is an odd subdivision of $K_{3,3}$ with the exterior perfectly matched. Its six permutations split by parity into two triples of labels as above. The deletion and affine gluing steps for braces are independent of labels. On $K_{3,3}$ the unique independent affine relation is equality of the two triple sums. When lifting through a tight-cut contraction, each used cut edge occurs in at least one permutation of each parity. Condition 1 forces the translation from changing the other side's completion to be zero. The original lifting proof using at most three even arms therefore applies.

Now use the directed core in [Section 3 of the base proof](mod3.md). Avoiding one core path, or two in distinct rows and columns, still permits permutations of both parities. Condition 1 makes each corresponding removable cycle have weight zero. In the same way a connector joined to a prefix and suffix gives a replacement path of the original weight $L_{kl}$.

Suppose an entry changes row and a subsequent exit changes column. Take a closest such pair. The replacement path has weight $L_{kj}+L_{il}-L_{ij}$. Let $a$ be the label of the permutation using both $(k,l),(i,j)$, let $c$ be the label after exchanging these entries and let $b$ be the other permutation label using $(k,l)$ without $(i,j)$. Then $b,c$ are in one triple and $a$ in the other. Replacing the path in the last permutation gives $b+c-a$, contradicting Condition 2. Expansion therefore rules out internal core vertices. If an exterior vertex remains, the same two-source, two-sink splicing gives equal diagonal sums on a $2\times2$ submatrix. Two permutations of opposite parity then have the same label. The two-term equality condition gives equal $h$ sums on the two remaining pairs, another contradiction.

## 2. One star suffices for a Sidon set

For a Sidon set, every $h$ respects two-term equalities. The two offending triples cannot share an element, since canceling it would force the other pairs to coincide. Condition 1 follows from uniqueness of the representation of a nonzero ordered difference. Condition 2 follows because $a+(b+c-a)=b+c$ in $B$ would force $a$ to equal $b$ or $c$.

Choose one attained value $b_0$. For each other attained $b$, take its indicator as $h$. By the lemma and the [shortest-path reduction in Section 4 of the base proof](mod3.md), each indicator is a sum of 0/1 edge weights. Their sum on any matching is at most one. Thus a matching uses at most one edge marked 1 across all these systems, and no usable edge can be marked in two systems.

Any two disjoint edges of a brace extend together. Hence all marked edges are pairwise intersecting and in a bipartite graph lie in one star. Subtract $b-b_0$ from each edge marked by the indicator of $b$. All matching labels now agree. Integrating on the digraph obtained by contracting a reference matching gives a representation by sums of vertex potentials on all edges outside that star.

This is the structure needed for Theorem 1. With just one attained label, use the constant case directly.

## 3. Bounding the boundary tables

Call $S$ **translatable into $B$** if $S+x\subseteq B$ for some $x$. For nonempty $S$, try translating a fixed element to each $b\in B$. This takes at most $|B|$ trials. Failure persists under translation, passage to a superset and addition of a nonempty set.

In each connected matching-covered part, mark a row $r$ and compute an entry for each neighbor $v$,

$$S_v=\{w(M\setminus\{rv\}):rv\in M\}.$$

The subroutine returns all entries exactly if they can each be translated into $B$, or reports that some entry cannot be. If all entries fit, one can relabel each $rv$ independently by a suitable translation so that all matching sums belong to $B$. In a large brace, deleting $r$ and some vertex $z$ must then leave consistent vertex potentials. We need not know the translations. Enumerate $z$ and test the potential equations. Once potentials are found, prescribe the edge $rv$ and the edge at $z$ as needed. The potentials give the remaining sum and every disjoint pair of edges extends together. Failure to find potentials violates a necessary condition. For at most three vertices per side use enumeration.

Split and combine as in [Section 5 of the base proof](mod3.md). On contracting one side, add the internal entry to the corresponding cut-edge label. If the possible labels of a single endpoint pair cannot be translated into $B$, fix a matching using that pair. Every label choice is possible and failure can be reported. The marked edge's own weight is omitted from its table entry. If it crosses the cut, recover it by the actual port used. When an inner entry fails, a compatible external completion translates that entire entry into the parent. At the top restore the marked-edge weights, combine component sumsets and check for a value outside $B$.

Each stored translatable set has size at most $|B|$. Stop forming a sumset as soon as this bound is exceeded. The recursion tree has linearly many nodes, so time is polynomial even for variable $|B|$. Recover a witness by fixing an edge in one row at a time.

## 4. Which small groups remain for three forbidden values?

The [two-value algorithm](mod3.md) handles at most two elements. Suppose $B$ has three elements and is not Sidon. Cancel common terms from a nontrivial two-term equality. With only three elements, one side must have a repeated term. There are two possibilities.

* An arithmetic progression $a,a+d,a+2d$. If $d$ has order greater than six or infinite order, the heights $0,1,2$ preserve three-term sums without wraparound.
* Two elements differing by an element $u$ of order two. In $\Gamma/\langle u\rangle$ there are just two images. If their difference has order greater than three or infinite order, assign heights 0 and 1 and pull them back. Again three-term relations are preserved.

With a nonconstant height use [Section 3 of the three-term reduction](forbidden.md). Each leaf has at most two forbidden values. Otherwise the subgroup $H$ generated by differences has order at most six and can be enumerated. If every sum is forbidden, its image in $\Gamma/H$ must be the prescribed coset. Check this by directed cycle potentials. If it holds, after contracting a reference matching use root-path potentials to move the arc labels into $H$. The new sums are exactly the differences from the reference matching. The [closed-walk construction in Section 2](forbidden.md) also works. At order three the forbidden values fill the coset. Every abelian group of order six is cyclic and is treated below. This leaves orders four and five.

## 5. Two cases at order six

For three forbidden residues generating all of $\mathbb Z/6\mathbb Z$ by their differences, either there are two images modulo 3 or the residues are three consecutive values cyclically. If all three images occur, choosing one lift for each gives eight possibilities. Two are cosets of the order-three subgroup and the remaining six are consecutive triples.

**Two images.** If every entry can be translated into the forbidden set, then modulo 3 there must be vertex potentials after deleting the marked vertex and a star center. Once found, fix the marked edge and the star edge when needed. All completions agree modulo 3, so modulo 6 the possibilities are a sampled value and that value plus 3. Testing constancy on completions gives the exact set. The graph after deletion need not be a brace. Report failure if no potentials exist or a computed entry does not fit.

**Three consecutive values.** Translate to $B=\{0,1,2\}$ and take ordinary representatives as heights. Two-term sums lie in $[0,4]$, so the two-term condition holds. The only offending triples are $0,0,0$ and $2,2,2$. Only zero translation keeps both 0 and 2 in $B$, and both $2+2-0$ and $0+0-2$ equal 4 modulo 6. The lemma of Section 1 supplies an affine height on a large brace.

Choose an actual entry value $s_v$ for each $v$ and reset the weight of $rv$ to $-s_v$. If all entries fit, there are unknown shifts $x_v$ with $S_v+x_v\subseteq\{0,1,2\}$. The ordinary height after applying these shifts is affine. Subtract the representative of $s_v+x_v$ in $\{0,1,2\}$ according to the selected $rv$. This remains affine. Its values lie in $[-2,2]$ and are the unique signed representatives of the reset sums. The range within each entry has width at most two.

Encode the samples in $[-2,2]$ using the [closed-walk differences](forbidden.md). A sampled 3 certifies failure. Otherwise the resulting integer auxiliary totals are unconditionally congruent to the reset sums and equal the affine function whenever all entries fit. Fix each $rv$ and minimize and maximize the auxiliary weight. A width above two certifies failure. At width two, every matching above the minimum uses a positive-slack edge in an optimal dual. Force one such edge at a time and minimize again to detect the middle value. Reduce the exact values modulo 6, add back $s_v$ and check translatability.

Both procedures change only the brace leaves of Section 3. The recursive combination is identical. This proves Theorem 2.

## 6. Checks

Run `python3 -B -m unittest -v test_sidon.py test_forbidden.py` in this directory. Independent enumeration checks decisions, conditional tables and selected constructions. Cases include parallel edges, negative labels, random sparse graphs, both order-six cases, odd subdivisions, Sidon sets modulo 7, 13 and 31, and order-six subgroups embedded in larger cyclic groups.

These results alone do not give arbitrary exact red counts. Encoding a single target in a large modulus generally leaves a large forbidden complement with many repeated two-term sums.
