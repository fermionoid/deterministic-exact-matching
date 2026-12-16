# Putting the original Exact Matching polynomial in a high response degree

**Research draft, awaiting independent review.** This is a reduction for the [shifted coefficient test](response.md) on [Chao Xu's problem](https://chaoxu.prof/pages/open-problems.html). It explains why recovering the first surviving degree on arbitrary graphs remains difficult. Developed with Codex for @fermionoid.

[Construction and witness maps](response_lift.py) · [Checks](test_response_lift.py)

## 1. Statement

Let $G$ be an ordered graph on $N=2h$ vertices. Allow indexed parallel edges but no loops. Write $P_{G,r}$ for the signed multilinear polynomial of perfect matchings with exactly $r$ red edges. For every even $k\ge4$ there is an explicit graph $G'$ on $(2k-1)N$ vertices with the following properties.

1. The red count is unchanged. Witnesses map in both directions. Simplicity and bipartiteness are preserved when present.
2. In $P_{G',r}(1+zX)$ **every degree below $h$ vanishes**, simultaneously for all targets. At degree $h$ we get

$$
[z^h]P_{G',r}(1+zX)=(k/2-1)^N P_{G,r}\big((L_e(X))_e\big),
$$

where each $L_e$ is a signed sum of $k^2$ private variables, with coefficients $\pm1$. In particular this degree is nonzero exactly when the original target is feasible.
3. When $G$ is connected with at least two vertices, the vertex connectivity of $G'$ is $k-2$. If $k\ge6$ and every edge of $G$ is used by some matching at the target, the same holds in $G'$.

For fixed $k$, the first possible degree is linear in the new graph order. With $k$ growing polynomially, connectivity can be made large. There is a tradeoff between these two measures. The statement concerns the centre of all ones with the specified order. It does not obstruct other centres, recognizing the construction or using the graph directly.

## 2. The graph

In place of each vertex $v$ put $k$ ports and $k-1$ guards. Each guard $i$ is adjacent by blue edges to all ports except $i,i+1$, with indices starting at one. For every old edge $e=uv$, join all ports of $u$ to all ports of $v$ with one copy of the old colour per pair. Order the clusters by old vertex, with all ports in order and then all guards in order inside each cluster.

Every perfect matching must use all guards and therefore leaves exactly one port in each cluster for an external edge. These edges project to a perfect matching of $G$ with exactly the same red count. Conversely, for each cluster one may choose the first port for external use. Match guard $i$ to port $i+2$ for $1\le i\le k-2$ and the last guard to port two. This gives a lift, independently in each cluster. Bipartite input lifts by assigning all ports to their old vertex shore and all guards to the other shore.

Deleting fewer than $k-2$ vertices leaves a port at each original vertex. All surviving ports are connected because the old graph is connected and every old edge gives a complete rectangle. Every surviving guard has a remaining neighbor. Isolating a guard by deleting its neighbors gives equality.

For the assertion about target-allowed edges one can expose any desired port, by the nonzero minors proved below. To include a prescribed internal edge, choose an exposed port other than its endpoint and include that edge. The remaining bipartite square has $k-2$ rows and minimum degree at least $k-4\ge (k-2)/2$. This ensures a perfect matching. Indeed small row sets have enough neighbors by the degree condition and a deficient larger row set would leave a column with too few neighbors. An external edge can be included by lifting a target matching containing its projection with its two specified ports.

## 3. The complementary minors

Let $A$ be the $(k-1)$ by $k$ guard-port incidence matrix. Write $A_{\widehat j}$ for the square matrix after omitting column $j$. The kernel equation $Ax=0$ says

$$
x_i+x_{i+1}=\sum_j x_j
$$

for all adjacent pairs. Summing just the disjoint pairs gives $\sum_j x_j=0$ since $k/2>1$. The kernel is the line spanned by the alternating vector $(1,-1,\ldots,1,-1)$. Hence the cofactors $(-1)^{j-1}\det A_{\widehat j}$ are a common multiple of this vector. All the determinants $\det A_{\widehat j}$ coincide.

On deleting the last port, $A_{\widehat k}=J-D$ where $J$ is the all-ones matrix and $D$ is upper bidiagonal with ones on its diagonal and upper diagonal. The rank-one determinant identity gives

$$
\det(J-D)=(-1)^{k-1}\left(1-\mathbf 1^\top D^{-1}\mathbf 1\right)=k/2-1 .
$$

The last equality follows by solving backwards for the alternating ones and zeros of $D^{-1}\mathbf 1$.

## 4. Exact polynomial substitution

Let $A_v(z)$ be the internal matrix at cluster $v$ with each allowed entry replaced by $1+zX_f$. Define

$$
g_{v,i}(z)=(-1)^{i-1}\det A_v(z)_{\widehat i}.
$$

For a fixed projected matching, move its one externally used port to the front of each cluster, contributing the indicated position sign. Permuting the entire remaining $2k-2$ positions of each cluster past the other exposed ports has even parity. The internal Pfaffian contributes the determinant sign $(-1)^{(k-1)(k-2)/2}$ per cluster. The product of these constants is one for even $N$. The remaining exposed ports are in the original vertex order. This proves the substitution

$$
P_{G',r}(1+zX)=P_{G,r}\big((W_e(z))_e\big),
$$

$$
W_{uv}(z)=\sum_{i,j}g_{u,i}(z)g_{v,j}(z)(1+zX_{uv,ij}).
$$

Use the physical edge index in $X_{uv,ij}$ when there are multiple copies. At zero each vector $g_v$ is $k/2-1$ times the alternating vector. Its sum vanishes. Therefore the part of $W_e$ without an external variable is the product of two sums both divisible by $z$. Its constant and linear coefficients vanish, including all first-order internal perturbations. The remaining part gives

$$
W_e(z)=z(k/2-1)^2 L_e(X)+O(z^2),\qquad
L_e(X)=\sum_{i,j}(-1)^{i+j}X_{e,ij}.
$$

Homogeneity of degree $h$ now proves the claim. Distinct edges have disjoint sets of new variables. Setting only the first pair in each rectangle to a variable and every other perturbation, including all internal ones, to zero recovers the old polynomial times $(k/2-1)^N z^h$ **exactly**, with no higher terms.

## 5. Implications and limits

On a connected simple graph where every edge occurs in a target matching, $P_{G,r}$ is irreducible over the rationals. A factorization of a multilinear polynomial must use disjoint variable sets, by additivity of individual degrees in a polynomial ring over a domain. Any two incident edges assigned to different factors could then occur together in a product monomial, which is impossible. The line graph is connected, forcing all variables into the same factor. The one-edge case is immediate.

The substituted polynomial is still irreducible. Extend each nonzero $L_e$ to an invertible linear coordinate change on its own block. Adding unused variables does not create a factorization. Thus **a bound on the irreducible degrees in the initial part cannot follow from high connectivity alone**. For example one can start from all-blue complete graphs of arbitrary even order. This observation does not exclude a structured determinant or Pfaffian factor of large degree, as allowed in [Theorem 1](response.md#1-what-is-being-tested).

The identity in degree $h$ applies without the connectivity or edge-usage hypotheses. For an arbitrary input it transfers the whole target polynomial. Proving that the shifted polynomial has a nonzero part of degree $h$ in these lifts would require deciding precisely the original feasibility question. No hardness claim beyond this equivalence is intended.

## 6. Finite checks

From this directory use CPython 3.13.17 with assertions enabled.

~~~sh
python3 -B test_response_lift.py minor 4
python3 -B test_response_lift.py minor 6
python3 -B test_response_lift.py minor 8
python3 -B test_response_lift.py check 1 0 6
python3 -B test_response_lift.py check 2 0 4
python3 -B test_response_lift.py check 2 0 6
python3 -B test_response_lift.py check 2 1 6
python3 -B test_response_lift.py check 2 2 6
python3 -B test_response_lift.py check 2 3 6
python3 -B test_response_lift.py check 3 0 6
python3 -B test_response_lift.py check 3 1 6
~~~

Direct permutation sums gave every indicated guard minor equal to 1, 2 and 3 for $k=4,6,8$, respectively. The eight graph checks include a multigraph, a graph with no perfect matching and nonbipartite graphs. There were 34 witness round trips, 25 target-layer comparisons with seeded perturbations modulo 1009, and 50 additional checks using the last specialization of §4. The largest lift tested had 66 vertices. These finite tests do not certify the proof.
