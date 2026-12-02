---
title: "An algebraic approach to symmetric extended formulations"
numbering:
  headings: false
---

```{include} ../_generated/provenance/algebraic-symmetric-extended-formulations.md
```

:::{note}
This entry formalizes results of the paper *An algebraic approach to symmetric extended
formulations* by Gábor Braun and Sebastian Pokutta [@braun2012algebraic], with the conference
version [@braun2012symmetric]: the description of the orbits of the inequalities of a small
symmetric extension (Theorem 6.1), the quadratic lower bound for symmetric extensions
(Theorem 6.2), its applications to the permutahedron, the cardinality indicating polytope, the
spanning tree polytope and the Birkhoff polytope (Corollaries 6.5 to 6.8), and the polytope of
Section 4 with its symmetric extension of linear size (Theorem 4.1, Lemmas 4.2 and 4.3 and
Corollary 4.4), and the semidefinite version of the lower bound through affine combinations
(Theorem 7.3). The framework of the
paper, with symmetric extensions, invariant sections and the lower bound for symmetric extensions
through affine combinations of the vertices (Definitions 2.1 to 2.4, Lemma 2.5 and Theorem 5.1),
is part of the entry [Extended formulations: the core](../extended-formulations-core/index.md),
and the theorem on subgroups of small index (Lemma 2.8) is proved in the entry
[Subgroups of small index in the symmetric and alternating groups](../small-index-subgroups/index.md).
Numbers refer to the arXiv version.
:::

:::{admonition} Errata
:class: warning

**Lemma 2.8.** The lemma quotes the theorem of Dixon and Mortimer on subgroups $G$ of the
alternating group $A_n$ with $|A_n : G| \lt \binom{n}{k}$, $k \le n/2$, with two alternatives:
(1) $G$ contains $A([n] \setminus W)$ for an invariant set $W$ with $|W| \lt k$, or (2)
$|A_n : G| = \frac{1}{2}\binom{n}{n/2}$, $n$ is even, $G$ contains $A_{n/2} \times A_{n/2}$,
"and $k = n/2$". The last condition is not part of the theorem, and with it the lemma is false:
for $n = 10$ and $k = 4$, the even permutations that preserve a partition of the ten points into
two sets of five form a transitive group of index $126 \lt \binom{10}{4} = 210$, so (1) fails,
and (2) fails because $k \ne 5$. The paper uses the lemma only for $k \lt n/4$, where
alternative (2) cannot occur, so nothing else is affected. The entry on subgroups of small
index proves the lemma for $4k \le n$ and $n \ge 10$, with alternative (1) only.

**Proof of Theorem 4.1.** The translate $Q_n = \mathbb{A}_n - \frac{1}{2} e$ is described by
$|x_i| \le \frac{1}{2}$ and the equation $\sum_i |x_i| = \frac{n-1}{2}$. It is the inequality
$\sum_i |x_i| \le \frac{n-1}{2}$: the centre of the cube lies in $\mathbb{A}_n$. The lifted
polytope $L_n$, with the equation $\sum_i (y_i + z_i) = \frac{n-1}{2}$, is correct as printed,
and its projection is the set with the inequality.

**Theorem 6.1.** The theorem has no condition on $n$, but its proof applies Lemma 2.8, which
needs $n \ge 10$, and the theorem fails for small $n$. The group $A_5$ acts transitively on its
six Sylow $5$-subgroups, hence on the coordinates of $\mathbb{R}^6$, and the simplex spanned by
the unit vectors is an $A_5$-polytope and a symmetric extension of itself. It has
$6 \lt \frac{5 \cdot 4}{2}$ facets, and they form one orbit of size $6$, not of size $5$ or $1$.
In the same way subgroups of index $15$ in $A_7$ and in $A_8$ give counterexamples for $n = 7$
and $n = 8$. The theorem is formalized for $n \ge 10$, and so are Theorem 6.2 and its
corollaries, whose proofs depend on it; for these and $n \lt 10$ the entry makes no claim.
In the proof, the set $W_j$ is invariant under the stabilizer of the facet $j$, not under $A_n$.

**Corollary 6.7.** The corollary states the bound $n(n-1)/2$ for the spanning tree polytope,
with the faces $F_j = \{x : \sum_{e \in E(S_j)} x_e = |S_j| - 1\}$ for $S_j = [j]$ and
$j \in [n-1]$. For $j = 1$ there is no edge inside $S_1$, the equation reads $0 = 0$, and $F_1$
is the whole polytope. So $\zeta_1 v \in F_1$, and the conditions of Theorem 6.2 hold only for
$j = 2, \dots, n-1$. The proof gives the bound $n(n-2)/2$, and this is what is formalized
([](#cor-algebraic-symmetric-extended-formulations-spanning-tree)). The entry makes no claim on
the bound $n(n-1)/2$.

**The choice of $\zeta_j$ after Remark 6.4.** The paper names the transposition
$\zeta_j = (j\ j{+}1)$ as a canonical choice in the applications of Theorem 6.2. A transposition
is odd, and the theorem needs $\zeta_j \in A_n$. For $n \ge 5$ one can take the product of
$(j\ j{+}1)$ with a transposition of two further points that both lie in $[j-1]$ or both lie
outside $[j+1]$; such a permutation is even and still satisfies
$\zeta_j^{-1}([j]) = [j-1] \cup \{j+1\}$. The proofs of the corollaries only use this property
([](#prop-algebraic-symmetric-extended-formulations-choices)).
:::

An extended formulation of a polytope $P$ is symmetric if the symmetries of $P$ lift to the
extension. Yannakakis [@yannakakis1991expressing] showed that symmetric formulations of the
matching polytope and of the traveling salesman polytope have exponential size, long before
general lower bounds were known, and Kaibel, Pashkovich and Theis [@kaibel2012symmetry] showed
that symmetry can force formulations to be much larger. Braun and Pokutta recast the arguments
behind these results in terms of group actions. Two statements carry them: a lower bound through
affine combinations of the vertices whose coefficients sum to a nonnegative number over every
orbit of a stabilizer (Theorem 5.1), and a lower bound of order $n^2$ for polytopes with a chain
of faces that the symmetry breaks in a controlled way (Theorem 6.2). The first is proved in the
core; this entry is about the second.

## Symmetric extensions

The notions are those of the core. A group $G$ acts by affine maps on the space of the set $P$.
A *symmetric extension* of $P$ for $G$ consists of a polyhedron $Q$, given by finitely many
inequalities in an affine subspace, with an affine map $p$ such that $p(Q) = P$, an action of
$G$ by affine maps on the space of $Q$ and an action of $G$ on the inequalities, such that the
elements of $G$ permute the inequalities on $Q$ and $p$ is compatible with the two actions
([](../extended-formulations-core/index.md#def-extended-formulations-core-symmetric-extension)).
Its size is the number of inequalities. In the paper the inequalities are the facets of $Q$, and
$G$ acts on them because it maps $Q$ to itself.

Throughout, $G$ is the alternating group $A_n$ of the points $1, \dots, n$.

## A polytope with a small symmetric extension

Symmetry does not always cost anything. The paper's example is a polytope from the theory of
cutting planes.

```{prf:definition} The polytope $\mathbb{A}_n$
:label: def-algebraic-symmetric-extended-formulations-polytope-a
:nonumber:

$$
\mathbb{A}_n = \Bigl\{ x \in [0, 1]^n : \sum_{i \in S} x_i + \sum_{i \notin S} (1 - x_i) \ge
\tfrac{1}{2} \text{ for all } S \subseteq \{1, \dots, n\} \Bigr\} .
$$
```

The $2^n$ inequalities cut off the vertices of the cube. With $x_i' = x_i - \frac{1}{2}$ they say
$\sum_i |x_i'| \le \frac{n-1}{2}$.

```{prf:theorem} A symmetric extension of $\mathbb{A}_n$
:label: thm-algebraic-symmetric-extended-formulations-polytope-a-symmetric
:enumerator: 4.1

For every group that acts on the $n$ coordinates, the polytope $\mathbb{A}_n$ has a symmetric
extension with $3n$ inequalities.
```

The extension is the set $L_n$ of the pairs $(y, z)$ of vectors with

$$
y_i \ge 0, \qquad z_i \ge 0, \qquad y_i + z_i \le \tfrac{1}{2} \quad (i = 1, \dots, n), \qquad
\sum_{i=1}^{n} (y_i + z_i) = \frac{n-1}{2},
$$

with the map $(y, z) \mapsto y - z + \frac{1}{2} e$. A point of $L_n$ is mapped into
$\mathbb{A}_n$ because $|y_i - z_i| \le y_i + z_i$. Conversely, for $x \in \mathbb{A}_n$ choose
numbers $t_i$ between $|x_i'|$ and $\frac{1}{2}$ with sum $\frac{n-1}{2}$, which is possible as
$\sum_i |x_i'| \le \frac{n-1}{2} \le \frac{n}{2}$, and let $y_i = (t_i + x_i')/2$ and
$z_i = (t_i - x_i')/2$. The group permutes the coordinates of $y$ and of $z$ and the three
families of inequalities.

For the lower bound the paper quotes a lemma of Goemans [@goemans2015smallest]. Here it is a
statement on matrices.

```{prf:lemma} The logarithmic bound
:label: lem-algebraic-symmetric-extended-formulations-log-bound
:nonumber:

A matrix of LP rank at most $r$ has at most $2^r$ columns with pairwise different zero patterns.
```

In an LP factorization $M = TU + \mu \mathbb{1}^\top$ with $r$ terms the entry $M_{ij}$ vanishes
exactly if $\mu_i = 0$ and $T_{ik} = 0$ for all $k$ with $U_{kj} \gt 0$. So the zero pattern of
the column $j$ is determined by the set of the indices $k$ with $U_{kj} \gt 0$, one of $2^r$
sets.

```{prf:lemma} The number of vertices
:label: lem-algebraic-symmetric-extended-formulations-vertex-count
:enumerator: 4.2

Let a set $K$ have an extension with $r$ inequalities, and let $h_i$ be affine functions that
are nonnegative on $K$. Then at most $2^r$ points of $K$ have pairwise different sets of tight
inequalities $h_i(x) = 0$. In particular a polytope with an extension with $r$ inequalities has
at most $2^r$ vertices.
```

The LP rank of the slack matrix of the points with respect to the functions $h_i$ is at most
$r$ ([](../extended-formulations-core/index.md#thm-extended-formulations-core-slack-lower-bound-lp)).
Two different vertices of a polytope lie on different sets of facets. Both lemmas are general
facts about the LP rank and are proved in the core
([](../extended-formulations-core/index.md#thm-extended-formulations-core-logarithmic-bound) and
[](../extended-formulations-core/index.md#cor-extended-formulations-core-vertex-count)).

```{prf:corollary} The extension complexity of $\mathbb{A}_n$
:label: cor-algebraic-symmetric-extended-formulations-polytope-a-bounds
:enumerator: 4.4

The extension complexity of $\mathbb{A}_n$ is at most $3n$, and every extension of
$\mathbb{A}_n$ with $r$ inequalities has $n 2^{n-1} \le 2^r$, that is,
$r \ge n - 1 + \log_2 n$.
```

The $n 2^{n-1}$ vectors with one coordinate $\frac{1}{2}$ and the other coordinates $0$ or $1$
lie in $\mathbb{A}_n$, and two of them differ in the set of the tight inequalities among
$x_i \ge 0$ and $x_i \le 1$. So the symmetric and the general extension complexity of
$\mathbb{A}_n$ are both of order $n$ (Lemma 4.3 and Corollary 4.4 of the paper).

## Orbits of the inequalities

```{prf:theorem} Orbits of the inequalities
:label: thm-algebraic-symmetric-extended-formulations-orbits
:enumerator: 6.1

Let $n \ge 10$, and let $A_n$ act on a set with fewer than $n(n-1)/2$ elements, such as the set
of the inequalities of a symmetric extension of this size. Then the stabilizer of every element
is $A_n$ or the stabilizer of one of the points $1, \dots, n$. Hence every orbit is a single
element or a copy of the $n$ points, and has $1$ or $n$ elements.
```

The stabilizer of an element $T$ has index at most the number of elements, which is less than
$\binom{n}{2}$. By the theorem on subgroups of small index for $k = 2$ there is a set $W$ with
at most one point that the stabilizer maps to itself, such that the stabilizer contains all even
permutations fixing $W$ pointwise. For $W = \emptyset$ the stabilizer is $A_n$. For $W = \{i\}$
it fixes $i$ and contains all even permutations that fix $i$, so it is the stabilizer of $i$.

## The quadratic lower bound

For $1 \le j \lt n$, the first $j$ points are $1, \dots, j$.

```{prf:definition} Segment orbits
:label: def-algebraic-symmetric-extended-formulations-segment-orbits
:nonumber:

A subgroup $H$ of $A_n$ has the segment orbits for $j$ if its orbits on the points are
$\{1, \dots, j\}$ and $\{j+1, \dots, n\}$.
```

```{prf:definition} Exchanges
:label: def-algebraic-symmetric-extended-formulations-exchange
:nonumber:

An even permutation $\zeta$ is an exchange for $j$ if
$\zeta^{-1}(\{1, \dots, j\}) = \{1, \dots, j-1\} \cup \{j+1\}$.
```

```{prf:theorem} The quadratic lower bound
:label: thm-algebraic-symmetric-extended-formulations-quadratic
:enumerator: 6.2

Let $n \ge 10$, let $A_n$ act by affine maps on the space of a set $P$, and let
$J \subseteq \{1, \dots, n-1\}$ have $k$ elements. For every $j \in J$ let $H_j$ be a subgroup of
$A_n$ with the segment orbits for $j$, and let there be

1. a face $F_j$ of $P$ that is invariant under $H_j$, and
2. an exchange $\zeta_j$ for $j$ and a point $v_j$ that lies in all the faces $F_i$, $i \in J$,
   such that $\zeta_j v_j \notin F_j$.

Then every symmetric extension of $P$ for $A_n$ has at least $nk/2$ inequalities.
```

In the formal statement a face is a convex subset $F$ of $P$ that is extreme: if a point of $F$
lies in the interior of a segment with ends in $P$, both ends lie in $F$. The faces of a
polytope have this property.

The proof follows the paper. Let $v$ be the average of the points $v_j$. It lies in all the
faces, and $\zeta_j v \notin F_j$ for all $j$, because $\zeta_j v$ is the average of the points
$\zeta_j v_i$ of $P$ and $F_j$ is extreme. Take a point $w$ of the extension $Q$ over $v$.
Write $x[H]$ for the average of the points $h x$, $h \in H$, and consider

$$
w_{\varepsilon, j} = (1 + \varepsilon)\, w[H_j] - \varepsilon\, (\zeta_j w)[H_j], \qquad
v_{\varepsilon, j} = (1 + \varepsilon)\, v[H_j] - \varepsilon\, (\zeta_j v)[H_j] .
$$

The point $v[H_j]$ lies in $F_j$ and $(\zeta_j v)[H_j]$ does not, so $v_{\varepsilon, j}$, which
lies beyond $v[H_j]$ on the line through the two points, is not in $P$. As $w_{\varepsilon, j}$
is mapped to $v_{\varepsilon, j}$, it is not in $Q$ and violates an inequality $T$. For small
$\varepsilon$ this is only possible if $T$ is tight at $w[H_j]$ and not tight at
$(\zeta_j w)[H_j]$, which means

$$
h T \text{ is tight at } w \text{ for all } h \in H_j, \qquad
\zeta_j^{-1} h T \text{ is not tight at } w \text{ for some } h \in H_j .
$$

Now suppose that there are fewer than $n(n-1)/2$ inequalities; otherwise there is nothing to
prove. By Theorem 6.1 the orbit of $T$ is a point or a copy of the $n$ points, and the first is
impossible, as then $T$ would be tight and not tight at $w$. In a copy $T_1, \dots, T_n$ of the
points let $Z$ be the set of the indices $i$ with $T_i$ tight at $w$. The two conditions say
that $Z$ contains the orbit of $H_j$ through the index of $T$, and that it does not contain the
image of this orbit under $\zeta_j^{-1}$. So either

$$
\{1, \dots, j\} \subseteq Z \text{ and } j + 1 \notin Z, \qquad \text{or} \qquad
\{j+1, \dots, n\} \subseteq Z \text{ and } j \notin Z .
$$

For a given set $Z$ each of the two cases holds for at most one $j$. So every orbit of size $n$
serves at most two elements of $J$, there are at least $k/2$ such orbits, and at least $nk/2$
inequalities.

In applications the faces are given by valid inequalities.

```{prf:theorem} The quadratic lower bound for faces given by inequalities
:label: thm-algebraic-symmetric-extended-formulations-quadratic-faces
:nonumber:

Let $n \ge 10$, $J$ and the subgroups $H_j$ be as in Theorem 6.2. For every $j \in J$ let $f_j$
be an affine function with $f_j \ge 0$ on $P$ such that $H_j$ maps the set
$\{x \in P : f_j(x) = 0\}$ to itself, let $\zeta_j$ be an exchange for $j$, and let $v_j \in P$
be a point with $f_i(v_j) = 0$ for all $i \in J$ and $f_j(\zeta_j v_j) \ne 0$. Then every
symmetric extension of $P$ for $A_n$ has at least $nk/2$ inequalities.
```

The zeros in $P$ of an affine function that is nonnegative on $P$ form a convex extreme subset.

```{prf:definition} Segment groups
:label: def-algebraic-symmetric-extended-formulations-segment-group
:nonumber:

The segment group for $j$ consists of the even permutations that map $\{1, \dots, j\}$ to
itself.
```

```{prf:proposition} Subgroups and exchanges exist
:label: prop-algebraic-symmetric-extended-formulations-choices
:nonumber:

Let $n \ge 5$. The segment group for $j$ has the segment orbits for $j$, and for $1 \le j \lt n$
there is an exchange for $j$.
```

Two points $i \ne i'$ on the same side of $j$ are exchanged by the transposition $(i\ i')$, and
the transposition $(j\ j{+}1)$ maps $\{1, \dots, j\}$ to $\{1, \dots, j-1\} \cup \{j+1\}$. Both
are odd. Outside any two points there are at least three further points, two of which lie on the
same side of $j$, and multiplying by their transposition gives an even permutation with the same
property.

## The permutahedron

```{prf:definition} Vertices of the permutahedron
:label: def-algebraic-symmetric-extended-formulations-perm-vertex
:nonumber:

For a permutation $\sigma$ of the points, $x^\sigma \in \mathbb{R}^n$ is the vector with the
coordinates $x^\sigma_i = \sigma(i)$.
```

```{prf:definition} The permutahedron
:label: def-algebraic-symmetric-extended-formulations-permutahedron
:nonumber:

The permutahedron $P_{\mathrm{perm}}(n)$ is the convex hull of the vectors $x^\sigma$, the
vectors that arise from $(1, 2, \dots, n)$ by permuting the coordinates.
```

The alternating group acts on $\mathbb{R}^n$ by permuting the coordinates, and it maps the
permutahedron to itself.

```{prf:corollary} The permutahedron
:label: cor-algebraic-symmetric-extended-formulations-permutahedron
:enumerator: 6.5

For $n \ge 10$, every symmetric extension of the permutahedron $P_{\mathrm{perm}}(n)$ for $A_n$
has at least $n(n-1)/2$ inequalities.
```

Take $J = \{1, \dots, n-1\}$, the segment groups, arbitrary exchanges $\zeta_j$, the functions

$$
f_j(x) = \sum_{i=1}^{j} x_i - \frac{j(j+1)}{2}
$$

and $v_j = (1, 2, \dots, n)$ for all $j$. The sum of $j$ coordinates of a vertex is a sum of $j$
different positive integers, so $f_j \ge 0$ on the permutahedron. The function $f_j$ is invariant
under the segment group for $j$, it vanishes at $(1, 2, \dots, n)$, and

$$
f_j\bigl(\zeta_j (1, 2, \dots, n)\bigr) = \sum_{i \in \zeta_j^{-1}(\{1, \dots, j\})} i
 - \frac{j(j+1)}{2} = 1 .
$$

The bound is of the right order: the Birkhoff polytope is a symmetric extension of the
permutahedron with $n^2$ inequalities. The bound is due to Pashkovich [@pashkovich2014tight];
without symmetry the permutahedron has an extension with $O(n \log n)$ inequalities.

## The cardinality indicating polytope

```{prf:definition} Vertices of the cardinality indicating polytope
:label: def-algebraic-symmetric-extended-formulations-card-vertex
:nonumber:

For a set $S \subseteq \{1, \dots, n\}$, the vertex of $S$ is the vector
$(\chi_S, e_{|S|}) \in \mathbb{R}^n \times \mathbb{R}^{n+1}$, where $\chi_S$ is the indicator
vector of $S$ and $e_0, \dots, e_n$ are the unit vectors of $\mathbb{R}^{n+1}$.
```

```{prf:definition} The cardinality indicating polytope
:label: def-algebraic-symmetric-extended-formulations-card-polytope
:nonumber:

The cardinality indicating polytope $P_{\mathrm{card}}(n)$ is the convex hull of the vectors
$(x, e_{|x|})$ for $x \in \{0, 1\}^n$, where $|x|$ is the number of ones of $x$.
```

```{prf:definition} The action on the cardinality indicating polytope
:label: def-algebraic-symmetric-extended-formulations-card-action
:nonumber:

The alternating group acts on $\mathbb{R}^n \times \mathbb{R}^{n+1}$ by permuting the first $n$
coordinates; the last $n + 1$ coordinates are fixed.
```

```{prf:corollary} The cardinality indicating polytope
:label: cor-algebraic-symmetric-extended-formulations-cardinality
:enumerator: 6.6

For $n \ge 10$, every symmetric extension of the cardinality indicating polytope
$P_{\mathrm{card}}(n)$ for $A_n$ has at least $n(n-1)/2$ inequalities.
```

A vector with $k$ ones has at most $\min(k, j)$ ones among its first $j$ coordinates, so

$$
f_j(x, z) = \sum_{m=0}^{n} \min(m, j)\, z_m - \sum_{i=1}^{j} x_i
$$

is nonnegative on the polytope, and it is invariant under the segment group for $j$. Let $v_j$
be the vertex of the set $\{1, \dots, j\}$. Then $f_i(v_j) = \min(j, i) - \min(i, j) = 0$ for all
$i$. An exchange $\zeta_j$ maps $v_j$ to the vertex of a set with $j$ elements, of which
$j - 1$ are among the first $j$ points, so $f_j(\zeta_j v_j) = j - (j - 1) = 1$. Here the points
$v_j$ depend on $j$, and the proof of Theorem 6.2 uses their average.

## The spanning tree polytope

The spanning tree polytope $P_{\mathrm{STP}}(K_n)$ is the convex hull of the incidence vectors of
the spanning trees of the complete graph on the points $1, \dots, n$. The formal statement uses
the [spanning tree polytope of the core](../extended-formulations-core/index.md#def-extended-formulations-core-spanning-tree-polytope),
whose vectors are indexed by the unordered pairs of points, and the action of the core on these
vectors, restricted to the alternating group. The entry
[Symmetric formulations of the spanning-tree polytope](../spanning-tree-symmetric-ef/index.md)
has lower bounds for the same polytope and the full symmetric group.

```{prf:definition} The action on the pairs of points
:label: def-algebraic-symmetric-extended-formulations-tree-action
:nonumber:

The alternating group acts on the vectors indexed by the unordered pairs of points through its
action on the points: $(g x)_{\{a, b\}} = x_{\{g^{-1} a,\, g^{-1} b\}}$.
```

```{prf:corollary} The spanning tree polytope
:label: cor-algebraic-symmetric-extended-formulations-spanning-tree
:enumerator: 6.7

For $n \ge 10$, every symmetric extension of the spanning tree polytope
$P_{\mathrm{STP}}(K_n)$ for $A_n$ has at least $n(n-2)/2$ inequalities.
```

A spanning tree has at most $j - 1$ edges inside the first $j$ points, so

$$
f_j(x) = (j - 1) - \sum_{e \subseteq \{1, \dots, j\}} x_e
$$

is nonnegative on the polytope, and it is invariant under the segment group for $j$. Let $v$ be
the incidence vector of the path $1, 2, \dots, n$. It has $j - 1$ edges inside the first $j$
points, so $f_j(v) = 0$ for all $j$. Now let $j \ge 2$ and let $\zeta_j$ be an exchange. In the
path $\zeta_j(1), \zeta_j(2), \dots, \zeta_j(n)$ the point $\zeta_j(j+1)$ is one of the first $j$
points, and its neighbours $\zeta_j(j)$ and $\zeta_j(j+2)$ are not. So the edges of this path
inside the first $j$ points form a forest on the $j - 1$ other points, there are at most $j - 2$
of them, and $f_j(\zeta_j v) \ge 1$. The bound follows from Theorem 6.2 with
$J = \{2, \dots, n-1\}$. For $j = 1$ the function $f_1$ is zero; see the errata.

## The Birkhoff polytope

```{prf:definition} Permutation matrices
:label: def-algebraic-symmetric-extended-formulations-perm-matrix
:nonumber:

The permutation matrix of a permutation $\sigma$ has the entry $1$ in row $r$ and column
$\sigma(r)$ for every $r$, and the entry $0$ elsewhere.
```

```{prf:definition} The Birkhoff polytope
:label: def-algebraic-symmetric-extended-formulations-birkhoff
:nonumber:

The Birkhoff polytope $P_{\mathrm{birk}}(n)$ is the convex hull of the $n \times n$
permutation matrices.
```

```{prf:definition} The action on the columns
:label: def-algebraic-symmetric-extended-formulations-col-action
:nonumber:

The alternating group acts on the $n \times n$ matrices by permuting the columns:
$(g x)_{r, c} = x_{r, g^{-1} c}$.
```

```{prf:corollary} The Birkhoff polytope
:label: cor-algebraic-symmetric-extended-formulations-birkhoff
:enumerator: 6.8

For $n \ge 10$, every symmetric extension of the Birkhoff polytope $P_{\mathrm{birk}}(n)$ for
$A_n$, acting on the columns, has at least $n(n-1)/2$ inequalities.
```

Take $f_j(x) = \sum_{i=1}^{j} x_{j+1, i}$, the sum of the first $j$ entries of row $j + 1$, and
let $v$ be the identity matrix for all $j$. The functions are nonnegative on the polytope and
vanish at $v$, and $f_j$ is invariant under the segment group for $j$, which permutes the first
$j$ columns among themselves. The matrix $\zeta_j v$ has its one of row $j + 1$ in column
$\zeta_j(j + 1)$, which is one of the first $j$ columns because
$j + 1 \in \zeta_j^{-1}(\{1, \dots, j\})$. So $f_j(\zeta_j v) = 1$. The Birkhoff polytope has $n^2$
facets, so up to a constant factor it is its own smallest symmetric extension.

## The semidefinite version

The lower bound of the core for symmetric extensions (Theorem 5.1 of the paper) considers affine
combinations $\sum_v c_v v$ of the vertices of $P$ and asks that the coefficients sum to a
nonnegative number over the blocks of certain partitions. The paper closes with an analogue for
semidefinite extensions, in which sums of matrices have to be positive semidefinite.

```{prf:theorem} The semidefinite version of the lower bound through affine combinations
:label: thm-algebraic-symmetric-extended-formulations-sdp-certificate
:enumerator: 7.3

Let a set $P$ have a PSD extension: a spectrahedron
$Q = \{x \in L : G(x) \succeq 0\}$, for an affine subspace $L$ and an affine map $G$ into the
symmetric matrices, with an affine map $p$ such that $p(Q) = P$. Let $s_v \in Q$ be finitely
many points, over the points $v = p(s_v)$ of $P$, let $c_v$ be real numbers with
$\sum_v c_v = 1$, and let the points be divided into blocks such that

$$
\sum_{v \in F} c_v\, G(s_v) \succeq 0 \qquad \text{for every block } F .
$$

Then $\sum_v c_v v \in P$.
```

As the coefficients sum to one, $x = \sum_v c_v s_v$ lies in $L$, and
$G(x) = \sum_v c_v G(s_v)$ is the sum of the positive semidefinite matrices of the blocks. So
$x \in Q$ and $p(x) = \sum_v c_v v \in P$.

:::{note}
**Differences from the paper.** The paper works with polytopes and counts facets. Here a
symmetric extension is a polyhedron given by inequalities, with an action of the group on the
inequalities as part of the data, and the size is the number of inequalities; an extension by a
polytope with the action on its facets is a special case. Theorem 6.1 is stated for every action
of $A_n$ on a small set, and says in addition that the stabilizer is $A_n$ or the stabilizer of
a point, which is what "a copy of the $n$ points" means. In Theorem 6.2 the faces are convex
extreme subsets, the points $v_j$ need not be vertices, and the set $P$ need not be a polytope.
The points are numbered from $0$ in the formal statements, so the first $j$ points are
$0, \dots, j-1$, an exchange for $j$ satisfies
$\zeta^{-1}(\{0, \dots, j-1\}) = \{0, \dots, j-2\} \cup \{j\}$, and the vertex $x^\sigma$ has the
coordinates $\sigma(i) + 1$. Corollary 6.6 of the paper places the cardinality indicating
polytope in $\mathbb{R}^n$; it lies in $\mathbb{R}^n \times \mathbb{R}^{n+1}$, and the row with
the first $j$ entries in Corollary 6.8 is row $j + 1$, which has the index $j$ here. The
condition $n \ge 10$ is explained in the errata. Theorem 7.3 is stated in the paper for
symmetric SDP extensions (Definition 7.2), with blocks that refine the orbit partitions of the
stabilizers of the facets. Its proof uses neither the group nor this form of the blocks, so the
formal statement has an arbitrary PSD extension and an arbitrary partition; Lemma 7.1 on
invariant Frobenius products is not needed. In the paper the spectrahedron consists of the
positive semidefinite matrices in an affine subspace, the case in which $G$ is the identity.
:::

## Coverage

This entry covers Section 4 of the paper (Theorem 4.1, Lemmas 4.2 and 4.3 and Corollary 4.4),
Theorems 6.1 and 6.2 and Corollaries 6.5 to 6.8, for $n \ge 10$ and with the bound
$n(n-2)/2$ in Corollary 6.7, and Theorem 7.3. The
framework of Section 2 and Theorem 5.1 are in the core: symmetric extensions (Definitions 2.1
and 2.2), equivariant sections (Definition 2.4 and Lemma 2.5, the second part), the bound on
the index of a stabilizer (Lemma 2.6 and Observation 2.7), and the lower bound through affine
combinations of the vertices (Theorem 5.1). Lemma 2.8 is the entry on subgroups of small index.
Not yet covered are the lower bound for the matching polytope (Theorem 5.3), the version of
Theorem 6.2 for matroids (Corollary 6.10), the description of $\mathbb{A}_n$ as the convex hull
of the vectors with one coordinate $\frac{1}{2}$, and weakly symmetric extensions
(Proposition 2.10).

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/AlgebraicSymmetricEF/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/algebraic-symmetric-extended-formulations.md
```
