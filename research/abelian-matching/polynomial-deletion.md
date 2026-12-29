# A polynomial deletion bound for directed cycle packing gains

**Proof proposal by [@syoummer](https://github.com/syoummer), developed with Codex.** This addresses the second question in [Bodine and Kerger, §1.4, p. 11][question]. It also gives a quantitative version of the [directed deletion statement in this repository](../strict-delta/directed-deletion.md). The external inputs below are taken as stated. In particular, the long directed grid preprint is a substantive dependency.

## 1. Statement and proof plan

Let $D$ be a finite directed multigraph, loops allowed, with arc labels in an abelian group $G$ of order at most $m$, where $m\ge2$. Gains add, counting multiplicity. Let $\Sigma(D)$ be the set of gains of vertex-disjoint collections of directed simple cycles. It contains zero by the empty collection.

**Proposed theorem.** There is a set $X$ of $O(m^{1286807})$ vertices such that $\Sigma(D-X)$ is a subgroup of $G$. In particular, when $\Sigma(D)\ne G$, the subgroup is proper, by monotonicity under deletion. The exponent is deliberately crude.

For a bipartite graph, fix any perfect matching, subtract each row's matching label from all its edges, then contract the matching and direct edges from rows to columns. Cycle packings give exactly the differences from the reference total. Thus fixing a polynomial number of reference edges makes the remaining spectrum a coset. In prime order, a missing total makes this coset a singleton. This is an existence argument. It gives no running-time bound for finding the pins.

We use the localization and exterior-linkage strategy of [Bodine–Kerger, §§7.2–7.3 and Appendices C–D][bk]. We change three parts.

1. Growing a segment on both ends gives a **single** switching under which every small pair of endpoint sets has a zero-gain connection. We only need one gain per pair.
2. Three disjoint segments can use different internal switchings. Their exterior characters produce compatible potentials on the overlaps.
3. Charging by the square of the actual spectrum size pays for splitting into strong components.

We use [Bodine–Kerger, Theorem 7.1][cut] in the following form. In a digraph labelled by an abelian group of order $d$, consider systems of at most $d-1$ vertex-disjoint directed paths from $A$ to $B$ with free pairing, together with any number of disjoint cycles, all components mutually disjoint. If the gains miss a value, deleting at most $2(d-2)$ vertices puts the gain of every surviving $A$-to-$B$ **walk** in the kernel of a single nontrivial character. Terminals may be deleted. We write characters additively with values in $\mathbb R/\mathbb Z$.

## 2. Growing the segment at both ends

Use the [well-linked structures of Campos, Ibiapina, Lopes, Nogueira and Sau, Definitions 3.15 and 3.19][clusters]. In each cluster the $w$ inputs and $w$ outputs are disjoint. Any equally sized subsets can be joined within the cluster by vertex-disjoint directed paths, with free pairing. Clusters are disjoint. Consecutive clusters are joined by $w$ disjoint paths from all outputs to all next inputs. Different joins are disjoint, meeting clusters only at the specified ends.

**Segment lemma.** In a linear segment of width $w$ over a group of order $q$, let $1\le k<w$. A length of $4qk+3$ **clusters** suffices for one switching that simultaneously permits a linkage of total gain zero between every equal-size pair of outer terminal sets of size $1$ through $k$. The linkage may depend on both sets. We may allow disjoint auxiliary cycles.

Choose a full linkage in each cluster. Concatenating gives $w$ disjoint tracks. Number all interfaces by these tracks and switch the labels by $g_{uv}\mapsto g_{uv}+\pi_u-\pi_v$ to make track arcs zero. This is possible since the segment is linear. Start with a central cluster and extend by one cluster on each side per step. At fixed size $t$, let $F_{I,Y}$ be the set of gains obtained by composing the single-cluster linkages, using track joins, from input indices $I$ to output indices $Y$ of the current interval.

Straight extensions give $F_{I,Y}\subseteq F'_{I,Y}$. At either new end there is also a linkage between any desired two $t$-sets. Thus any new cell contains a translate of a largest old cell, by putting fixed linkages on its two sides. In particular

$$
\min_{I,Y}|F'_{I,Y}| \ \ge\ \max_{I,Y}|F_{I,Y}|.
$$

If some cell grows at step $j$, the maximum just after $j$ exceeds the minimum just before $j$. By the next step the minimum has caught up to that maximum. Counting odd and even steps separately gives at most $2q$ changing steps for this $t$. Of $2qk+1$ steps, some step changes **no** cell for **any** $t\le k$. At this step all sizes within a fixed $t$ agree, and the cells are nonempty.

In the new right cluster put an auxiliary arc $i\to j$ for every path from track $i$ to a different track $j$ internally avoiding all tracks, weighted by its gain $a$. The auxiliary digraph is strongly connected. Follow a path from any track input to any track output and record successive changes of track. For $i\in Y$, $j\notin Y$, use the detour on the right and extend straight on the left. At the unchanged step the inclusion is an equality by cardinality,

$$
F_{I,Y}+a=F_{I,Y-i+j}.
$$

As in [BK, Appendix D][appendix], this identity can be reversed algebraically with shift $-a$. Along a two-edge route through an empty intermediate track, move into it first. If the track is occupied, move out of it first. In both cases the shifts add and the intermediate occupancy is restored. Induction gives the identity along any simple route. These operations compose equalities of sets.

Take a spanning tree of the underlying auxiliary graph and integrate its signed shifts to values $p_i$. Moving from $i$ to $j$ has shift $p_j-p_i$ for every permitted occupancy and every input set. Write $p(Y)=\sum_{i\in Y}p_i$. Moving the elements of $I\setminus Y$ to $Y\setminus I$ gives

$$
F_{I,Y}=F_{I,I}+p(Y)-p(I).
$$

The diagonal contains zero. Extend the resulting linkage straight across unused clusters, then switch by the same $p_i$ at the outer input and output of track $i$. This proves the lemma. The table is used only in the existence proof.

## 3. A located ring of clusters

For a pairwise vertex-intersecting family $\mathcal B$ of strongly connected subgraphs, its order is the minimum size of a vertex set meeting every member. For $|Z|$ less than the order let $C(Z)$ be the unique strong component of $D-Z$ containing all members disjoint from $Z$. Set

$$
N=12m,\quad w=3N,\quad L=4m(2m-1)+3,\quad
\ell=24m^2(L+2)+2.
$$

We require a cycle of $\,\ell\,$ well-linked clusters of width $w$ such that for every $|Z|<N$ each cluster has an input in $C(Z)$. All its vertices within a cluster can be required to lie on some input-to-output path there.

Here are the quantitative details of the [BK localization argument][appendix]. Use the good path in [Campos et al., Theorem 1.2, full version][grid1] and close it by [Theorem 1.3, full version][grid2]. With their integer thresholds $w'=w'_2(w,\ell)$ and $\ell'=\ell'_2(w,\ell)$ put

$$
S=N(1+t_P(w',\ell')),\qquad
w'=O(w^{29}\ell^{30}),\qquad \ell'=O(w^{23}\ell^{24}),\qquad
t_P(w',\ell')=O((w')^{4512}(\ell')^{5164}).
$$

An intersecting family of order at least $S$ suffices. To see this, start with singleton parts, maintaining strong connectivity of each part. For some $|Z|<N$, remove the parts meeting $Z$ from the quotient. If a remaining strong component has at least two parts and its union misses $C(Z)$, merge its parts and record $Z$ as witness. Repeat until no such operation exists. Any family member meeting a merged part meets its recorded witness, since a member missing that witness lies in the corresponding $C(Z)$. A transversal of the final images therefore lifts at cost at most $N$ per part. The images are still strong and pairwise intersecting.

A directed tree decomposition of width $b$ gives a transversal of size at most $b+1$ for such a family. Across each tree edge, members missing its guard stay on one side by normality. Pairwise intersection makes that side common to them. Orient the tree edge toward it, choosing arbitrarily if none survive. At a sink the bag and incident guards hit every member. Hence the quotient has directed treewidth at least $t_P$. Ignore loops and duplicate arcs for this application only. The two cited theorems give the ring in the quotient.

Lift joining paths using actual arcs between parts, connecting inside strong parts. Use their actual endpoints as terminals. Each demanded linkage in a cluster lifts separately since its paths visit disjoint sets of parts. Trim clusters to the union of their input-to-output paths.

For the location property, remove the parts meeting $Z$, where $z=|Z|<N$. Suppose all surviving inputs of a cluster belong to singleton strong components of the remaining quotient. In a topological ordering of the condensation choose $z+1$ early and $z+1$ late surviving inputs, possible since $w-z\ge2(z+1)$. Before removal, route from the late set once around the ring back to the early set. Prescribe the last outputs using the final join, and use free pairings at the clusters. The paths are disjoint up to the final return. A returning endpoint may have been visited by another path in the starting cluster, but that endpoint survives. Thus each deleted part can spoil at most one route. A surviving late-to-early walk contradicts the ordering. A surviving input therefore lies in a nonsingleton strong component. Its union meets $C(Z)$ by termination of merging and lies entirely in it by strong connectivity. This includes the lifted input.

## 4. Three exterior potentials

Suppose that the family has order at least $S$ and the cycle gains in **each** member generate the ambient group of order $2\le q\le m$. We prove that all gains are attainable. Suppose instead that $\rho$ is missing.

Take $24m^2$ disjoint intervals of the located ring. Each contains a buffer cluster, a middle segment $R_i$ of $L$ clusters with their internal joins, and a second buffer cluster. Include the two adjacent joins in the interval. With $k=2q-1$, switch each middle segment by §2. These switchings extend to **one** switching on $D$, since the middle vertex sets are disjoint. All closed-walk gains are unchanged.

Let $A_i$ be the outputs and $B_i$ the inputs of $R_i$. Form $E_i$ from $D-V(R_i)$ by restoring the two joins adjacent to $R_i$, including their terminal vertices in $A_i,B_i$, and only the arcs of the joins at those terminals. The outputs are sources and the inputs sinks in $E_i$. The only shared vertices with $R_i$ are the terminals.

An exterior linkage with cycles of total gain $\rho$ using between one and $2q-1$ paths could be closed through $R_i$ by the segment lemma, taking its actual terminal sets. Every used vertex would then have indegree and outdegree one, a contradiction. To include the zero-path case, append a coordinate in $\mathbb Z/2$ and double each arc leaving $A_i$, once with each extra bit. Set all other extra bits to zero. The auxiliary instance misses $(\rho,1)$, since cycles alone cannot visit sources.

The cut theorem gives $X_i$ of size at most $b=4q-4$ and a nontrivial character killing all surviving exterior walks from $A_i$ to $B_i$. There are $w>b$ disjoint ways around the rest of the ring from $A_i$ to $B_i$ by full-width linkages. One survives, and it admits both bit lifts. Hence the extra bit lies in the kernel and we have a nontrivial character $\chi_i$ of the original group.

### Choosing the three intervals

There are at most $q-1$ nontrivial characters. At least $24m$ intervals share some $\chi$. Among these draw a conflict if one deletion set meets any vertex of the other's interval. Each set causes at most $b$ outgoing conflicts, so every induced undirected subgraph has average degree at most $2b$. Repeatedly choosing a low-degree vertex and discarding its closed neighborhood gives three pairwise nonconflicting intervals since $24m>2(2b+1)$. Number them $1,2,3$ in cyclic order, and let $X=X_1\cup X_2\cup X_3$. Then $|X|\le3b<N$. A deletion set may still hit its **own** terminals.

In $E_i-X_i$ let $U_i$ be the vertices on surviving $A_i$-to-$B_i$ walks. For $u\in U_i$ define $\phi_i(u)$ as $\chi$ of the gain of any surviving prefix to $u$. A common suffix proves well-definedness. Every walk in this exterior between vertices in $U_i$ has character equal to the endpoint potential difference, by adjoining a prefix and suffix. The potential vanishes at its own surviving terminals in $U_i$.

For $i\ne j$, **every** vertex of $R_j$ is in $U_i$. Go from $A_i$ to an input of the first buffer of interval $j$, and from an output of the second buffer to $B_i$. In each stretch one of $w$ disjoint routes survives. The whole interval $j$ avoids $X_i$. In its two buffers one can connect the chosen routes to a through path visiting any specified vertex of $R_j$, by trimming and the singleton linkage property. A walk suffices.

### Gluing on the overlaps

All internal arcs of $R_j$ therefore have character equal to their $\phi_i$ differences, and every internal cycle has zero character. The one-path case of §2 forces **all** terminals of $R_j$ to have the same $\phi_i$ value, even if an auxiliary packing was used. Subtract this value on $R_j$ to obtain $\psi_j$. It is independent of the choice of $i\ne j$ since every vertex is reachable from some input within $R_j$. In particular all terminal values of $\psi_j$ are zero.

For each gap, choose one path $P_j$ from $A_j$ to $B_{j+1}$ around that gap avoiding **all** of $X$, using $w>|X|$. Subscripts are cyclic. Let $d_j$ be the character of its gain. In exterior $i$ concatenate the three gap paths using internal paths through the other two middle segments. Those segments avoid $X_i$ and their internal paths between terminals have zero character. The resulting surviving walk from $A_i$ to $B_i$ gives

$$d_1+d_2+d_3=0.$$

Choose constants $c_{j+1}-c_j=d_j$ and define $\Phi=c_j+\psi_j$ on $R_j$. Following the chosen gap paths from $A_i$ to each of the other two segments gives $\phi_i=\Phi-c_i$ there. No value of $\phi_i$ on the interior of $R_i$ is needed.

A middle input lies in $C(X)$ by location. This component contains a member avoiding $X$ and hence a cycle of nonzero character. From that input go to the cycle and back. With or without inserting the cycle, one of the resulting closed walks has nonzero character. Cut that walk at every visit to the three middle vertex sets. Each piece has its two endpoints in at most two middle segments. Use the third exterior $E_i-X_i$. Both endpoints belong to $U_i$ and the piece stays in that exterior, even if it is a single extra arc. Its character is the difference of $\Phi$ at its endpoints. Summing gives zero, a contradiction.

## 5. Paying for deletion by spectrum size

Fix $m$ and the same $S$ throughout. Induct on $s=|\Sigma(D)|$ with budget $Ss^2$. If the spectrum is a subgroup, stop. Otherwise $s\ge2$. If some deletion of at most $2S$ vertices strictly shrinks it, take that deletion and recurse, since $2+(s-1)^2\le s^2$. Henceforth every such deletion preserves the entire spectrum.

Write $\Sigma=\Sigma(D)$, $H=\{g:\Sigma+g=\Sigma\}$ and $h=|H|$. Suppose for some $|Z|<S$ two strong components of $D-Z$ each contain a cycle with gain outside $H$. Divide the components into two groups each with such a cycle. Their spectra $A,B$ contain zero and satisfy $A+B=\Sigma$, since cycles stay within components. By [Kneser's theorem][kneser],

$$
a=|A+H|\ge2h,\qquad b'=|B+H|\ge2h,\qquad a+b'\le s+h.
$$

Thus $s\ge3h$, both spectra are smaller, and maximizing the sum of squares at an endpoint gives

$$
|A|^2+|B|^2\le(s-h)^2+4h^2=s^2-h(2s-5h)\le s^2-1.
$$

Pay for $Z$ and the two inductions. The sum of the resulting subgroups is a subgroup.

In the remaining case, for every $|Z|<S$ a unique strong component $D_Z$ contains all cycles with gains outside $H$ in $D-Z$. Existence follows from preservation of $\Sigma$ and $0\in\Sigma\ne H$. Any two such components meet, since deleting the union of their two indexing sets still leaves a cycle outside $H$. The resulting family has order at least $S$ since $D_Z$ avoids $Z$. Moreover $D_Z=C(Z)$.

Project to $G/H$ and take as ambient group $G_*$ the subgroup generated by the image of $\Sigma$. The image is proper in $G_*$, since otherwise $\Sigma$ would be the full preimage of a subgroup. In particular $|G_*|\ge2$. Each family member's cycle gains generate $G_*$ by preservation and uniqueness. To put **arc** labels in $G_*$, discard arcs between original strong components and switch in each by root-to-vertex path gains. Comparing two such paths after appending a common return path shows that every switched arc gain belongs to $G_*$. The preceding family and all packing gains survive. Section 4 now gives the entire group $G_*$, a contradiction.

Finally $\ell=O(m^4)$, $w'=O(m^{149})$ and $\ell'=O(m^{119})$, so the exponent for $Sm^2$ is $4512\cdot149+5164\cdot119+3=1286807$.

## 6. Review boundaries

Check particularly the simultaneous step for all input sets in §2, the location argument with surviving return endpoints, and the domains of the three potentials in §4. [Finite checks](checks.md) exercise the segment argument on a restricted model. The [directed grid preprint][grid1] records a qualification about human review on p. 1. We use only its first two stages and have not independently rederived them. The theorem here remains a proposal.

[question]: https://hexagonmath.org/pdf/2612.04119v2#page=11
[bk]: https://hexagonmath.org/2612.04119v2
[cut]: https://hexagonmath.org/pdf/2612.04119v2#page=27
[appendix]: https://hexagonmath.org/pdf/2612.04119v2#page=69
[clusters]: https://arxiv.org/pdf/2611.34710v1#page=41
[grid1]: https://arxiv.org/pdf/2611.34710v1#page=93
[grid2]: https://arxiv.org/pdf/2611.34710v1#page=98
[kneser]: https://www.sfu.ca/~mdevos/notes/comb_numb/notes6.pdf#page=1
