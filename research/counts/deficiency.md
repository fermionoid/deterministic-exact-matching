# Deficiency of independent twin classes at a fixed parity

Let $G$ be an undirected simple graph. Form $H(y)$ by adjoining $y_j$
independent vertices with neighborhood $N_j\subseteq V(G)$ for each
$j=1,\ldots,q$. No two new vertices are adjacent, even across classes.
Neighborhoods may overlap, coincide or be empty. Write
$D(H)=|V(H)|-2\nu(H)$ for the number left uncovered by a maximum matching.

Fix $p\in\{0,1\}^q$. For $a\in\{-1,0,1\}^q$ put
$X_a=\bigcup_{a_j=1}N_j$. Construct $G_a$ from $G-X_a$ by adjoining, for
each $a_j=0$, a clique $C_j$ adjacent to $N_j\setminus X_a$. There are no
edges between the cliques. Choose its size from $|N_j|+1,|N_j|+2$ to have
parity $p_j$. In particular the clique exists even if $y_j=0$.

**Claim.** For every nonnegative integer vector $y\equiv p\pmod 2$,

$$
D(H(y))=\max_{a\in\{-1,0,1\}^q}
\left(a\cdot y-|X_a|+D(G_a)\right).
$$

The right hand side defines a convex piecewise-linear extension on each
parity class, including zero coordinates. No convexity across different
parities is asserted.

## Proof

Use the [Tutte–Berge formula](https://www.cs.mcgill.ca/~ytamit/files/proof-tutte-berge.pdf#page=1)
$D(H)=\max_S(o(H-S)-|S|)$, where $o$ counts odd components.

Two normalizations of maximizing deletion sets will be useful.

1. In $H(y)$ each class can be deleted entirely or left entirely. If some
   copies remain, restore all deleted copies of that class. When a neighbor
   survives, this affects the parity of just one component. Otherwise the
   copies return as isolated vertices. In either case the objective cannot
   fall.
2. In $G_a$ we may delete only original vertices. If a clique survives
   partially, restoring the missing vertices changes at most one parity.
   If the whole clique was deleted, restoring it can merge at most $|N_j|$
   components, losing at most that many odd components. The decrease in
   deletion cost is $|C_j|>|N_j|$. Restoring the cliques one at a time
   proves the assertion.

**Upper bound.** Take a normalized optimum for $H(y)$ and let $Z$ be its
deleted original vertices. Give sign $-1$ to every deleted class and to
every class of size zero. Among the remaining classes give sign $+1$ to
those with $N_j\subseteq Z$ and zero to all others. Then $X_a\subseteq Z$.
A positive-sign class contributes $y_j$ isolated vertices. Each zero-sign
class has surviving neighbors, so replacing its copies by the model clique
preserves connectivity among original vertices and preserves component
parity. Thus the objective equals

$$
a\cdot y-|X_a|+o(G_a-(Z\setminus X_a))-|Z\setminus X_a|,
$$

which is at most the proposed maximum.

**Lower bound.** Fix any $a$. Take an optimum deletion $S$ in $G_a$ that
uses only originals. In $H(y)$ delete $S\cup X_a$ and the negative-sign
classes. The positive-sign classes give $y_j$ isolated vertices each.
For zero-sign classes, replace each surviving model clique by the prescribed
independent copies. A nonempty class with a surviving neighbor preserves
connectivity and parity. A class without a surviving neighbor contributes
$y_j$ odd components in place of $p_j$, so it loses none. If $y_j=0$,
removing its even clique may split a component. Its remaining pieces have
the same total parity as before, hence the odd count cannot fall. This
argument applies successively even with overlapping neighborhoods.
The objective is therefore at least $a\cdot y-|X_a|+D(G_a)$, as required.

**Size of the model clique matters.** A single vertex of odd parity would
fail when three isolated originals have one type adjacent to all three
and $y_1=3$. The true graph is $K_{3,3}$ with deficiency zero. A one-vertex
model for $a_1=0$ is a star of deficiency two. The chosen size prevents a
model clique from becoming an artificially cheap vertex cut.

## Finite check by a separate recurrence

Run `python3 verify_deficiency.py` for all labeled simple base graphs and
all ordered neighborhoods with $0\le q\le3$ and $|V(G)|+q\le5$, and all
counts independently in $\{0,\ldots,5\}$. These are 57,050 cases. The
`--extended` option raises the combined bound to six, covering 1,760,986
cases including the default ones. Both runs gave equality throughout.
The checker expands both graphs and branches directly on leaving one
vertex uncovered or pairing it with a neighbor. It uses neither odd cuts
nor the twin normalizations to compute either matching number.
