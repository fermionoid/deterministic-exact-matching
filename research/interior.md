# Cancellation at an interior red count

[Generator](interior.py) · [Checks](verify_interior.py) · [Tests](test_interior.py)

> **Research draft awaiting independent review.** The original question comes from [Chao Xu, Problem 1](https://chaoxu.prof/pages/open-problems.html). We study fixed determinant tests as in [the Birkhoff graph draft](birkhoff.md). General deterministic Exact Matching remains open.

## A twelve-row example

Number rows and columns from zero. Color every edge of a complete bipartite graph blue (B) or red (R).

~~~text
BBRRRRRRBBRR
BRBRRRRRBBRR
RRRRRRRRBBRR
RBRBRRRRBBRR
RRBBRRRRBBRR
RRRRBBRRBBRR
RRRRBRBRBBRR
RRRRRRRRBBRR
RRRRRBRBBBRR
RRRRRRBBBBRR
BBBBBBBBRRBB
RRRRRRRRRRBB
~~~

Every red count from 0 through 12 is attainable. There are 1,408 perfect matchings with exactly one red edge. Put $x^{ij}y^{ij^2}z^{[ij\ {\rm red}]}$ at position $(i,j)$. The coefficients of $z^0$ and $z^1$ in the determinant both vanish identically. The coefficient of $z^2$ contains $+x^{352}y^{2588}$.

The explanation uses two squares of blue edges. Read rows $(0,1,3,4)$ against columns $(0,1,2,3)$, then rows $(5,6,8,9)$ against columns $(4,5,6,7)$. In local indices both squares have exactly the two blue permutations $(0,2,1,3)$ and $(1,0,3,2)$. Their quotient is a 4-cycle. The two exponent pairs are equal inside each square, giving $(17,43)$ in the first and $(159,937)$ in the second. At least one square stays intact in every target matching. Flip the first intact square. This pairs the terms into 704 opposite pairs.

## A general construction

Fix $1\le r<n$ and put $m=\min(r,n-r)$. Call the color required $m$ times red for the proof, reversing both colors if $r>n/2$. Choose $1\le d\le m$, set $q=m-d$ and suppose

$$h=(d+1)k,\qquad n=2s+q+h+t,\qquad 1\le s\le h,\qquad 0\le t<h.$$

Choose $d+1$ disjoint $k$-square blocks $C_i$ using disjoint row sets and disjoint column sets. Within each choose two permutations differing by one even cycle, with equal products of fixed blue factors in every test. Call their union $P_i$. Each $P_i$ has exactly two perfect matchings. All other positions in a block are red.

Split the remaining rows into a head $A$ of size $s+q$ and a tail $B$ of size $s+t$. The remaining columns have sizes $s$ and $s+q+t$ respectively. Use the following table. The last $t+1$ tail rows are distinguished.

| Rows | Head columns | Core columns | Tail columns |
| --- | --- | --- | --- |
| Head | Blue | Red | Red |
| Core $i$ | Blue | Blue on $P_i$ only | Red |
| First $s-1$ tail rows | Red | Blue | Blue |
| Last $t+1$ tail rows | Red | Red | Blue |

Every row and column sees at least $s$ edges of each color. In particular each core column sees its own blue edge and the first $s-1$ tail rows.

**Every matching with $q$ through $q+d$ red edges cancels.** Let $u$ be the number of core rows using a head column and let $v$ be the number of core rows using red edges. At least $q+u$ head rows have to use red. Thus a matching with $q+j$ reds has $u+v\le j$. At most $j$ blocks fail to use their own blue unions throughout. When $j\le d$ the first intact block is well defined. Flipping it preserves the set of intact blocks, reverses the sign and keeps all products fixed. The involution proves cancellation simultaneously in every field.

**Rank check.** In the matrix of blue factors alone, the head columns have rank at most $s$. Outside them, head rows are zero. Each core block has determinant zero and rank at most $k-1$. Adding the tail rows costs at most $s+t$ more. The total rank is at most $n-q-d-1$. Hence even a minor obtained by removing $b$ rows and $b$ columns has zero determinant coefficients at degrees $j$ with $j+b\le q+d$ when red entries carry $z$. Indeed a term of degree $j$ in the column expansion uses $n-b-j$ blue columns. This calculation uses the fixed factors on the surviving edges.

**All counts from $q$ to $n$ occur.** A minimum matching uses $s$ head pairs, $q$ extra head rows sent to tail columns, the blue cores and $s+t$ blue tail pairs. Leave the $q$ extra rows fixed for now. A swap means exchanging the columns of two chosen pairs.

1. Swap $s$ head pairs with $s$ tail pairs, using the first $s-1$ tail rows and one distinguished row. The remaining $t$ distinguished tail pairs and the $d+1$ core groups can be paired across groups, leaving at most one unused pair. Each swap adds two reds. Taking arbitrary subsets gives every even increment through the largest possible even increment.
2. For odd increments first swap one head pair with one core pair, adding one red. Swap the remaining $s-1$ head pairs with the first $s-1$ tail pairs. The remaining $t+1$ distinguished pairs and $h-1$ core pairs can again be paired across groups with at most one unused. All swaps after the first add two. This gives every odd increment except possibly $n-q$.

In each grouping of $h+t$ objects no part exceeds $\lceil(h+t)/2\rceil$ since $t<h$ and $k\le h/2$. Pairing from the two largest parts preserves this condition after deleting the pair. For the all-red matching, send all head rows to the tail, $s$ tail rows to the head, and shift each core to the next cyclically. The remaining $t$ distinguished rows take $t$ of the shifted destinations, sending the displaced core rows to the remaining tail columns.

## What this rules out

Let $R_i$ count distinct **joint** products on all blue permutations of the $i$-th square before coloring. For every fixed $d$ and large $n$, take $s=k=\lfloor(n-q)/(d+3)\rfloor$ and $t=n-q-(d+3)k$. Then $s$ is linear in $n$. If all $R_i$ are below $2^k e^{\eta\sqrt k}$, Theorem B of the [quantitative draft](birkhoff-quant.md) gives the required pairs on every block. The [additive estimate](beyond-two.md) strengthens this threshold to $(2+2^{-256})^k$. For $r>n/2$ use the original red factors instead.

Thus correctness at the given interior target requires at least one block with that many products. When every test has only polynomially many products per block this gives $\Omega_d(n/\log n)$ tests. The construction also makes the $d+1$ attainable coefficients nearest the chosen end vanish simultaneously for the **same** weights. A test that recomputes its factors from the whole input, or when asked about a different target, need not keep the same weights. The distance from the nearer end is $d$. This does not yield a lower bound on general algorithms.

Run these commands from this directory with Python 3.10 or later.

~~~sh
python3 -B interior.py
python3 -B -m unittest test_interior
python3 -B verify_interior.py
~~~

The last command checks the degree and interval claims in 139 parameter choices with two-row blocks. On four weighted instances it counts all matchings by subsets, enumerates the protected terms to check their partners and uses a separate signed cofactor recursion to compute the determinant coefficients over the integers. The larger examples have 13 rows and 12,672 target matchings each.
