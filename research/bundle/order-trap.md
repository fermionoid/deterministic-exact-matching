# When distinct exponent labels leave an exact layer invisible

**Research draft for independent review.** This tests a tempting extrapolation of [the shifted test](response.md) for [Chao Xu's problem](https://chaoxu.prof/pages/open-problems.html). A single ordering can fail at every parameter value even with distinct labels and several moments of the edge index. The positive theorem in the earlier note required a factorization hypothesis. Its conclusion under that hypothesis is unchanged. Developed with Codex for @fermionoid.

[Construction](order_trap.py) · [Arithmetic in Lean](../OrderTrap.lean) · [Single and joint repairs](minrepair.md) · [A separate reduction for arbitrary inputs](fullrank.md)

## 1. The tests that fail

The reference code is [revision ad3e6b4](https://github.com/fermionoid/deterministic-exact-matching/tree/ad3e6b49b73aa3729f4703bd2b92d082c2f7bda4/research/bundle). We used the label construction in that revision when designing the examples. These are internal adversarial checks, with no claim of blind review.

Use one-based vertex numbers, zero-based distinct edge IDs and rows before columns. On a bipartite input consider the matrix whose allowed entries are

$$
Y^{w_e}\left(1+zT^{a_e}\right),\qquad
a_e=Drc+\gamma_1 i+\gamma_2 i^2+\gamma_3 i^3 ,
$$

on an edge of ID $i$ from row $r$ to column of global label $c$. The red bit is $w_e$. Positions not allowed in the graph are zero. A zero determinant as a polynomial in all three variables implies that **every** red coefficient vanishes under every scalar specialization. The same is true for the signed Pfaffian up to a common sign. Negative integer exponents, if used, can be interpreted in Laurent polynomials.

* A graph with 286 vertices defeats all such tests with $\gamma_3=0$.
* A larger graph defeats the full cubic family on the same graph and ordering, for arbitrary choices of the four integer coefficients in the exponent. In particular this covers all four settings of [the label code](response.py) with the degree argument from zero through three.

Both have interior targets and every edge belongs to some matching at the chosen target. The edge IDs are part of the examples. This is not a lower bound against arbitrary reassignment of IDs, changing the centre, taking several independent perturbation directions or higher moments.

## 2. A 286-vertex example

Work with 143 vertices per shore. The first 81 rows are active. The special columns below have global labels greater than 143. Write

$$
x_h=144+h,\qquad y_g=184+9g,\qquad 0\le h,g<9 .
$$

Each base $a$ denotes a packet of four columns $a+d$ for $d=0,10,20,30$. These 72 special columns are distinct. Row $r=1+h+9g$ sees exactly the two special packets with bases $x_h,y_g$, and all these edges are blue. Every row is also adjacent to all 71 remaining columns, called free. In increasing order of free columns, colour the first 35 red on active rows only.

For slot $j=0,1,2,3$ take the group numbers $p_j$ from $(0,0,1,1)$ and $q_j$ from $(0,1,1,0)$. In row $(h,g)$ set $u=2(2h+p_j)$ and $v=1+80(2g+q_j)$. Give the two edges at slot $j$ the respective IDs $u+2v$ and $2u+v$. The first is even and the second odd. The pair of group numbers determines the slot, and the separated digit ranges recover the group indices in each case. There are no collisions. Assign the remaining IDs to free edges in row-major order.

**Feasibility.** Each special column has nine active neighbors and a row covers eight such columns. Any nonempty set of $s$ special columns has at least $\lceil 9s/8\rceil\ge s+1$ neighbors. Thus all special columns can be matched even after excluding one active row. One prescribed special edge can also be used by deleting its row and column before this Hall test. Exactly nine active rows remain for the free part, giving every red count from zero to nine. At target four, any one free edge can be prescribed by reserving its row and column first and filling the two categories of free columns. Thus every edge occurs at the target.

**A vector in the right kernel.** For a special column in a packet with base $a$, let $b$ be its group value $u$ or $v$. Associate the vector

$$
p(a,b)=(a^2-327a,-b,-3b^2).
$$

Let $L$ take its dot product with $(D,\gamma_1,\gamma_2)$. On the four positions of an $x$ packet assign the signs $+,-,+,-$ and on a $y$ packet use their negatives. Give a column with sign $\eta$ the kernel entry $\eta T^{-L(p)}$. Set the other entries to zero.

The unperturbed terms in each row cancel within each group. For the terms containing $z$, pair corresponding slots in the two packets. Their exponents after applying the vector agree since

$$
r(y_g-x_h)=(y_g^2-327y_g)-(x_h^2-327x_h),
$$

$$
(2u+v)-(u+2v)=u-v,\qquad
(2u+v)^2-(u+2v)^2=3(u^2-v^2).
$$

The signs in each such pair are opposite. The kernel identity holds over the Laurent polynomial ring independently of the free rectangle. It implies a zero determinant polynomial, including specializations at zero when exponents are nonnegative.

## 3. The cubic construction

Put $Q=2^{18}$ and $n=9Q$ per shore. Group the bits of $0\le x < Q$ into nine consecutive pairs. Write $d_j(x)$ for the contribution of pair $j$ to the integer $x$, including its place value. Write $h_i=2^i$ for a single bit.

Each $x$ has two special columns, of global labels $n+1+x$ and $n+1+Q+x$. To form an active row choose $0\le j<9$ and a number $B$ whose pair $j$ consists of two zero bits. Use row

$$
r=1+jQ+B .
$$

Connect it to both special columns of the four numbers obtained by filling in the two cleared bits in all four ways. All eight edges are blue. Different faces use distinct rows. As before, give every row all the remaining columns. Among these $7Q$ free columns colour the first half red on the active rows only.

**A matching that the tests miss.** There are $9Q/4$ active rows. To saturate every special column explicitly, write $u$ for the sum of the nine base-four digits of its group $x$ modulo four. Match the first special column to the face with pair $j=u$ cleared, the second to the face with $j=u+4$ cleared. Each of these rows receives one column, since a digit sum modulo four and the other digits determine the missing digit. The remaining $Q/4$ active rows can realize any count from zero to $Q/4$. Use target $Q/8=32768$. The same nine-versus-eight neighbor proof as in §2 shows that every edge occurs at this target.

### Distinct integer IDs

For the first column in a group $x$ at a row from pair $j$, take $i=2j$. For the second take $i=2j+1$. At an end with bit $i$ zero the edge ID is $37x+18h_i$. At an end with bit $i$ one the edge ID is $37x-18h_i$. Each ID is between zero and $37Q-1$. The residues $18\cdot2^i$ and $19\cdot2^i$ modulo 37 for $0\le i<18$ are all different. Hence an ID determines the bit, its side, the group and then the active row. There are more than enough free edge positions to fill the unused IDs.

### Four potential differences

Set

$$
g(x)=\sum_j(1+jQ)d_j(x)+\sum_{j<l}d_j(x)d_l(x),\qquad
c(x)=\sum_{i:\ \text{bit }i\text{ set in }x} h_i^3 .
$$

Give both columns of $x$ the same potential vector

$$
p(x)=\big(g(x),x,37x^2,37^2 x^3-18\cdot19 c(x)\big).
$$

Use signs $(-1)^{\mathrm{popcount}(x)}$ and its negative. Again the entries of the kernel vector are these signs times $T^{-L(p(x))}$, now with $L$ the dot product with $(D,\gamma_1,\gamma_2,\gamma_3)$.

The constant terms cancel between the two columns of each group. Within one face, pair the first columns across the flip of bit $2j$ and the second columns across the flip of bit $2j+1$. Let $x$ denote the end with bit $i$ zero, $h=h_i$, and $x+h$ its mate. The row $r$ is unchanged. The geometric exponent changes by $rh$, exactly $g(x+h)-g(x)$ because the other eight digits are fixed.

The two edge IDs are $37x+18h$ and $37x+19h$. Their first, second and third power differences are precisely the last three coordinate differences of $p$. In particular the cubic difference is

$$
37^2\big((x+h)^3-x^3\big)-18\cdot19 h^3.
$$

Each pair therefore has equal shifted exponent and opposite sign. This proves the formal kernel identity for every stated test. [OrderTrap.lean](../OrderTrap.lean) checks the three power identities for general consecutive coefficients, the geometric identity, the four-group cancellation and the distinctness of the 36 residues. It does not formalize the whole graph proof.

### Changing many entries can be necessary

Take $g$ copies of the active rows and special columns with disjoint index ranges. Use one common free rectangle. More precisely take $gn$ rows, $2gQ$ special columns and $7gQ$ free columns. Translate each copy's row labels, column labels and special edge IDs by respective constants, using disjoint ID intervals of length $37Q$. The remaining IDs go to the free rectangle. A constant translation of IDs only mixes the first three powers and a constant. Translating row labels by $R$ adds $Rh_i$ to each paired geometric difference, accounted for by adding $Rx$ to the geometric potential. Translating all column labels in a copy adds a common term in each row.

The $g$ kernel vectors have disjoint column supports. Changing fewer than $g$ matrix entries leaves at least one of these vectors untouched, even for changes depending on the red variable. The same argument works for fixing fewer than $g$ matched edges and testing the complementary minor. At most one private special column set per fixed edge is affected. Removing rows does not affect the remaining kernel identities. The Hall and target arguments extend to $gQ/8$ red edges. This is a limitation of fixed-order tests, not of graph-dependent reorderings or of every deterministic list.

## 4. Checks

Run with CPython 3.13.17 and assertions enabled, from this directory.

~~~sh
python3 -B order_trap.py packet
python3 -B order_trap.py cube
for i in 0 1 2 3
do
    python3 -B order_trap.py point "$i" 0
done
for i in 0 1 2
do
    python3 -B order_trap.py point "$i" 3961
done
~~~

On the 286-vertex graph the program reconstructed actual matchings for all ten counts and checked exact paired exponent identities. At $T=2,z=1$ modulo 1,000,003 the unshuffled settings 0, 1 and 2 missed all ten target coefficients. Setting 3 found all ten. Shuffling the IDs with seed 3961 let settings 1 and 2 find all ten as well, while setting zero still missed them. The [edit experiment](minrepair.md) leaves the order unchanged.

The cubic graph has 4,718,592 vertices. The program checked all 4,718,592 special incidences in 589,824 rows, including ID uniqueness, both cancellation rules and the assignment of all 524,288 special columns to distinct rows. It used a formula for the free rectangle. It did not allocate the 4,329,331,752,960 edges of the full graph or compute its full determinant. The polynomial identity follows from the row-wise proof.
