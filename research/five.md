# Three exceptions for avoiding three residues modulo five

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[Thin-edge lemma for functions](thin.md) · [Classification checker](verify_five.py) · [Decision and construction](forbidden.py) · [Conditional tables](sidon.py) · [Tests](test_five.py)

**Theorem.** On a bipartite multigraph, one can deterministically decide in polynomial time whether a perfect matching avoids three given forbidden residues modulo 5, and construct a witness. Together with the [three-value reduction](sidon.md), this leaves only subgroups of order four for at most three forbidden values in arbitrary abelian groups. See the drafts for [cyclic order four](mod4.md) and the [Klein four-group](klein.md).

Every three-element set modulo 5 is a three-term arithmetic progression. Multiplication by a unit and translation reduce it to $B=\{0,1,2\}$. To translate all matching weights, add the same constant to every edge of one row. The question is whether **either of the two remaining residues** can be attained. A single prescribed residue would require avoiding four values.

## 1. Structural classification

Assume all perfect matching residues lie in $B$ and take the ordinary integer representative $f(M)\in\{0,1,2\}$. Two-term sums range from 0 to 4, so $f$ is [compatible with two-term relations](thin.md). Three-term sums can agree modulo 5 while differing as integers.

**Classification.** If $G$ is a simple brace and $f$ is non-affine, the support and matching function are equivalent to one of the following three examples, allowing row and column permutations, transposition and global replacement by $2-f$. Indices start at zero, and stars denote absent edges. The matrices give representative edge labels modulo 5.

$$
H_3=\begin{pmatrix}
2&0&0\\
0&2&0\\
0&0&2
\end{pmatrix},\qquad
H_4=\begin{pmatrix}
0&3&2&4\\
3&*&2&0\\
4&0&*&0\\
0&0&0&*
\end{pmatrix}.
$$

For $H_5$, use row and column indices modulo 5, support $j=i-1,i,i+1$ and labels

$$w_{ij}=2[i=0]-[j=i+1]\pmod5.$$

The three examples have 6, 11 and 13 perfect matchings. The frequencies of $0,1,2$ are $(2,1,3),(4,3,4),(5,5,3)$ respectively. In each case there are two triples of matchings with the same total edge multiplicities whose $f$ sums differ by 5. The checker finds the relations directly. In $H_5$ every edge occurs in matchings of all three residues, which complicates an argument by edge deletion alone.

**Proof.** On a simple brace with at most two vertices per side every function is affine. With three per side the brace is $K_{3,3}$. Its only independent affine relation equates the sum of the three even permutations with the sum of the three odd ones. If violated, the two $f$ totals must be 0 and 5 or 1 and 6. Applying $2-f$ and permuting rows or columns gives one triple with three 2s, the other with two 0s and one 1. Move the permutation of value 1 to the identity to obtain $H_3$.

Induct on the number of vertices plus edges. The [thin-edge lemma for functions](thin.md) permits deleting an edge $e$, contracting up to two three-vertex tight shores and merging parallel copies to obtain a smaller non-affine brace. Each contracted shore has two internal edges. The chosen external edge determines a unique internal completion, so adding that completion's label to the external edge represents the projected function. The projection retains labels modulo 5 with values in $B$. By induction, selecting representatives of parallel classes gives one of the listed examples.

The finite enumeration below shows that only listed examples can arise by reversing the reduction. Two facts justify using standard labels.

1. On a matching-covered bipartite graph, two modulo-five labelings with identical sums on every perfect matching differ by a sum of vertex potentials whose total is zero. Contract a reference matching and integrate the difference along root paths, since every directed cycle has difference zero. See [Section 4 of the base proof](mod3.md).
2. The two internal edges of a three-vertex shore can be made zero. For majority vertices $a,b$ and center $s$, add potentials $w(sb),w(sa),-w(sa)-w(sb)$ at $a,b,s$ respectively. Their total is zero, and external edges acquire the appropriate other internal label. This changes the deleted edge $e$ as well, so try all five labels for it. A potential $p$ on a contracted vertex lifts to $p$ on both majority vertices and $-p$ on the center. The two internal labels stay zero and the total potential is still $p$.

The standard representatives may therefore be used consistently on both graphs. To apply $2-f$, negate all labels in the large graph and add 2 on any one row. The operation respects restriction to the deletion face.

## 2. The complete finite enumeration

[verify_five.py](verify_five.py) uses integer arithmetic and the Python standard library.

1. Split at most one old row vertex and at most one old column vertex. A split replaces a vertex by two copies on its side and a center on the opposite side with two zero edges to the copies. Each center is an endpoint of $e$. Choose any legal old endpoint for an unsplit end. With no split simply add a missing edge. This covers all inverse operations of the lemma.
2. An old position $(i,j)$ gives a Cartesian product of row and column copies of size 1, 2 or 4. Each position is absent or has an edge of label $w_{ij}+d$. At least one edge must have $d=0$ as the chosen representative. Discard a shift $d$ when some old matching $P$ using that edge has $f(P)+d\notin B\pmod5$, since changing that copy alone would leave $B$. Take the full Cartesian product of remaining choices across positions.
3. Check the brace expansion inequalities on row subsets and the minimum degrees on both sides. Set $e$ temporarily to zero and enumerate all perfect matchings. Reject if one avoiding $e$ has sum outside $B$. For each matching using $e$ with current sum $s$, intersect the possible labels of $e$ with $\{-s,1-s,2-s\}\pmod5$. Each surviving label gives one valid expansion.
4. For each valid expansion enumerate row and column permutations, transposition and $2-f$. Compare the entire matching function. Frequencies alone cannot certify equivalence. The matching list determines the support because every edge is usable.

The checked column counts choices of split positions, representative labels and new-edge positions after the brace test but before choosing the new label. The accepted column counts every valid new label. Counts are before quotienting by isomorphisms.

| Starting graph | New side size | Checked | Accepted | Equivalent to |
| --- | ---: | ---: | ---: | --- |
|$H_3$|3|0|0| |
|$H_3$|4|324|24|$H_4$|
|$H_3$|5|18,525|12|$H_5$|
|$H_4$|4|3|0| |
|$H_4$|5|612|0| |
|$H_4$|6|22,218|0| |
|$H_5$|5|10|0| |
|$H_5$|6|520|0| |
|$H_5$|7|8,635|0| |

The lemma forces every larger non-affine example through one of these expansions. No other type survives, completing the induction. This proof includes a finite computation on exactly the sizes in the table. For multigraphs first choose any parallel representatives. Changing copies has a constant increment for a two-term compatible function, so the affine conclusion above five rows also holds for multigraphs.

## 3. Algorithm

Use the [boundary-table recursion](sidon.md) at tight cuts. Enumerate directly in braces with at most five vertices per side. In a larger brace assume each entry translates separately into $B$. Assign these translations to the marked edges. By the classification the ordinary height is affine.

The translations need not be known. Choose a sample $s_v$ per entry and reset the marked edge to $-s_v$. Under a correct translation, subtracting the sample height in that entry leaves the unique signed representative in $[-2,2]$ modulo 5. These differences are still affine and each entry has width at most two. Obtain integer auxiliary weights by [closed-walk differences](forbidden.md), then compute the minimum, maximum and possible middle value in each entry as for [three consecutive residues modulo six](sidon.md). Excess width certifies a nontranslatable entry. Otherwise reducing the recovered extrema and middle values modulo 5 and restoring the sample offsets gives the exact original labels. Test the tables for translatability at the end.

This decides avoidance of any three residues modulo five and recovers witnesses. For larger moduli first apply the [three-value reduction](sidon.md) to the difference subgroup or a smaller forbidden set. The program implements the cyclic case.

## 4. Checks

~~~bash
python3 -B verify_five.py
python3 -B -m unittest -v test_five.py test_sidon.py test_forbidden.py
~~~

The first command checks the classification. The second compares decisions, table entries and constructions to a separate matching enumerator. The cases include all three exceptions, subdivisions crossing tight cuts, bipartite multigraphs, order-five subgroups embedded by scaling in larger moduli and different consecutive triples.
