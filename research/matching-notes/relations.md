# Reproducing two matching relations and keeping three weights in linear size

The [twelve-vertex example](https://github.com/fermionoid/deterministic-exact-matching/blob/c7d1e2e7f23a1e1a047b08f6b3491aee748b83ce/research/finite-types.md#7-why-four-term-relations-do-not-suffice-in-general-graphs) and [two-hub family](https://github.com/fermionoid/deterministic-exact-matching/blob/c7d1e2e7f23a1e1a047b08f6b3491aee748b83ce/research/unbounded.md) already occur in @fermionoid's notes. This comparison supplies an explicit change of numbering, the red/blue construction below, and a deletion example. It makes no priority claim. In particular, the two-hub relation and the unbounded degree conclusion are shared with that draft.

## 1. The same quintic in two numberings

Let $m_i$ be our matching columns in the order of edge masks printed below. The least significant bit uses the first edge, with indices starting at zero.

```text
edges   (0,4) (0,6) (0,11) (1,2) (1,3) (1,5) (2,9) (2,11) (3,6)
        (3,8) (4,6) (4,7) (5,7) (5,10) (7,9) (8,9) (8,10) (10,11)
masks   168201 82337 43154 133730 43276 26124 70740 67940
```

Send vertices $0,\dots,11$ to $(0,7,2,5,10,9,11,4,8,3,6,1)$. The eight columns go to the matching indices $(5,4,6,7,3,2,1,0)$ of *Finite types*, Section 7. In our order the relation is

$$m_0+m_2+m_5+2m_7=m_1+m_3+2m_4+m_6.$$

These are the two sides of the repository relation with sides exchanged. The columns $m_1,\ldots,m_7$ have rank seven modulo two, hence over the rationals. The displayed primitive relation has coefficient one at $m_0$, so every integral relation is a multiple of it. It generates the toric ideal since the difference of two positive powers factors through the difference of their bases after removing any common monomial. The enumeration below separately checks all fibers through degree five.

## 2. A simultaneous degree, size and color constraint

Use $k\ge4$, indices $0,\ldots,k-1$ cyclically, a cycle on $x_i$, leaves $z_i$ adjacent to $x_i$ and hubs $p,q$ each adjacent to every $z_i$. Write $M_{ij}$ for the matching using $pz_i,qz_j$. These two choices force every other leaf edge and leave exactly $x_i,x_j$ to be matched, so the choices are precisely the ordered neighbor pairs. Put $A_i=M_{i+1,i}$ and $B_i=M_{i,i+1}$. The unique primitive relation is

$$\sum_i \chi_{A_i}=\sum_i\chi_{B_i}.$$

Indeed the cycle edge equations force opposite coefficients for $A_i,B_i$, and the $pz_i$ equations force the same coefficient for all $A_i$. Both sides use each leaf edge $k-2$ times and each other edge once. This is the same relation as [*One cycle, two hubs*, Section 1](../unbounded.md). For context, see [Mori, Motomura, Ohsugi and Tsuchiya, Conjectures 1.5 and 1.6](https://arxiv.org/pdf/2501.19209#page=2).

The following choice realizes the three weights and the degree-$k$ relation **simultaneously** on a simple red/blue graph of maximum degree three with $6k+2\lfloor k/2\rfloor-6$ vertices. Set $t=\lfloor k/2\rfloor$, $D=t-1$ and

$$w(pz_i)=\lfloor i/2\rfloor,\qquad w(qz_i)=t-\lceil i/2\rceil,\qquad w(x_{k-1}x_0)=D.$$

Other weights vanish. For $i<k-1$ the $A_i$ have weight $D+1$ and the $B_i$ weight $D$. At the wrap the weights are $D$ and $D+k-1$ respectively.

* Replace each hub by a path on $2k-1$ vertices numbered **one through** $2k-1$. Vertex $2i+1$ attaches to $z_i$ by a blue edge. The even positions have no exits. Exactly one odd position must use its exit, and then the internal completion is unique.
* On the $p$ path color $(2j-1,2j)$ red for even $j$. On the $q$ path color $(2j,2j+1)$ red for odd $j$, where $1\le j<k$. At exit $i$ the former type is used for $j\le i$, the latter for $j>i$. Their red counts give the two hub weights above.
* Replace the wrap edge by a path of $2D-1$ edges with odd positions red. Its two states charge $D$ or zero. Color all remaining edges blue.

The new graph has $2k$ perfect matchings. Every new edge indicator is an affine function of the old indicators, by summing over exits selecting that edge or taking the complement of the wrap indicator. The old indicators can also be read back. Thus the relation lattice is preserved and subtracting $D$ from every weight gives exactly $\{0,1,k-1\}$. This variant avoids using a separate long weight path for every hub edge.

## 3. A one-edge deletion can hide a large gap

Start again with the weighted two-hub graph. Add $pq$ of weight $D$ and all $px_i,qx_i$ with the corresponding $z_i$ weights. Call the result $G$ and remove the wrap edge $e=x_{k-1}x_0$ to form $H$.

The only new matchings use $pq$ or assign both hubs to the same pair $\{x_i,z_i\}$. Indeed using a hub at $x_i$ forces the second hub to cover $z_i$. Each new matching has a private edge, so the old relation is still the only one. The two columns containing $e$ disappear in $H$. The remaining columns are independent. The rank drops by one, so the face $x_e=0$ is a facet of the perfect matching polytope of $G$.

Both graphs are 3-connected and bicritical. Deleting any two vertices leaves either a universal hub or a connected path or cycle with leaves. For a perfect matching after deleting ordinary vertices from different pairs, send the two partners to the hubs. For one deleted pair use $pq$. For one deleted hub and one ordinary vertex, use the other hub at the remaining partner. Deleting both hubs leaves the leaf edges. In each case complete the other pairs by their leaf edges.

All complete matching weights in $H$ lie in $\{D,D+1\}$, and both occur. But completing the two endpoints with $e$ gives a bijection to the two removed matchings. Therefore

$$\{w(M):M\text{ perfect in }H-\{x_0,x_{k-1}\}\}=\{0,k-1\}.$$

This prevents bounding the span after those two deletions by the previous span alone.

## 4. Reproduction

Run `python3.11 -B research/matching-notes/check_relations.py` from the repository root. This is our own enumeration with a numbering check added after reading the existing notes. It uses deterministic enumeration, including all multisets of up to five columns in the first graph. For $4\le k\le16$ it checks four families (core, red/blue, augmented, wrap removed) and every vertex-pair deletion in the last two. The run gives 52 graphs, 1,560 perfect matchings and 6,734 vertex-pair deletions. The five fiber counts for the first graph are 8, 36, 120, 330 and 791. These checks cover only the displayed sizes.
