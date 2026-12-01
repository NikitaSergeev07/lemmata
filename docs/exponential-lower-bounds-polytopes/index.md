---
title: "Exponential lower bounds for polytopes in combinatorial optimization"
numbering:
  headings: false
---

```{include} ../_generated/provenance/exponential-lower-bounds-polytopes.md
```

:::{note}
This entry formalizes results of the paper *Exponential Lower Bounds for Polytopes in
Combinatorial Optimization* by Samuel Fiorini, Serge Massar, Sebastian Pokutta, Hans Raj Tiwary
and Ronald de Wolf [@fiorini2015exponential]: the rectangle covering bound for the matrix $M$
(Theorem 1), the exponential lower bounds on the extension complexity of the correlation polytope
and of the cut polytope (Theorems 5 and 7 with Lemma 6), the lower bound for stable set
polytopes (Lemmas 8 and 9 and Theorem 10), and the semidefinite side: PSD factorizations of
entrywise squares (Theorem 16), semidefinite extensions of polytopes with a 0/1 slack matrix
(Corollary 17) and the separation of the nonnegative rank from the PSD rank (Corollary 19).
Numbers refer to the arXiv version. Theorem 1 is proved by the argument of Kaibel and Weltge
[@kaibel2015short], which gives the constant $3/2$.
:::

A polytope with many facets can be the projection of a polyhedron with few. Such a polyhedron is
an extension of the polytope, and the least number of inequalities of an extension is the
extension complexity $\operatorname{xc}$ of the polytope. It measures how large a linear program
for the polytope must be. @yannakakis1991expressing proved that every symmetric extension of the
traveling salesman polytope has exponential size and asked whether asymmetric extensions can be
smaller. The paper shows that they cannot: the extension complexity of the cut polytope, of
stable set polytopes and of the traveling salesman polytope grows exponentially in a power of
the number of vertices of the graph.

The argument rests on a single matrix $M$. It is a slack matrix of the correlation polytope, so
by the factorization theorem of Yannakakis its nonnegative rank is a lower bound on the extension
complexity. The nonnegative rank is in turn at least the number of rectangles needed to cover
the support of the matrix, and for $M$ this number is exponential. The same matrix has small PSD
rank, which separates linear from semidefinite formulations. The notions used here, among them
the nonnegative rank $\operatorname{rank}_+$, the PSD rank $\operatorname{rank}_{\mathrm{psd}}$,
rectangle covers, extensions and the semidefinite extension complexity
$\operatorname{xc}_{\mathrm{SDP}}$, are defined in the entry
[Extended formulations: the core](../extended-formulations-core/index.md), which also proves the
factorization theorem and the rectangle covering bound. They are Theorems 3, 4 and 13 of the
paper.

## A matrix with a large rectangle covering bound

Fix a set of $n$ elements, say $[n] = \{1, \dots, n\}$. A subset $a \subseteq [n]$ stands for its
indicator vector in $\{0, 1\}^n$, so that $a^\top b = |a \cap b|$ for two subsets $a$ and $b$.

```{prf:definition} The matrix $M$
:label: def-exponential-lower-bounds-polytopes-matrix
:nonumber:

The rows and the columns of the matrix $M = M(n)$ are indexed by the subsets of $[n]$, and

$$
M_{ab} = (1 - |a \cap b|)^2 = (1 - a^\top b)^2 .
$$
```

The entry $M_{ab}$ is $1$ if $a$ and $b$ are disjoint and $0$ if they share exactly one element.
So a rectangle $A \times B$ inside the support of $M$ contains no pair of sets with exactly one
common element. The $3^n$ pairs of disjoint sets all lie in the support, and the next lemma
bounds how many of them a single rectangle can contain.

```{prf:lemma} Sets of disjoint pairs
:label: lem-exponential-lower-bounds-polytopes-disjoint-pairs
:nonumber:

Let $R$ be a set of pairs $(a, b)$ of disjoint subsets of $[n]$ such that $|a \cap b'| \neq 1$
for all $(a, b)$ and $(a', b')$ in $R$. Then $|R| \le 2^n$.
```

This is the heart of the proof of @kaibel2015short [Theorem 1], by induction on $n$. Let $R_1$
consist of the pairs $(a, b) \in R$ with $n \notin b$ such that $n \in a$ or
$(a \cup \{n\}, b) \notin R$, and define $R_2$ in the same way with the roles of $a$ and $b$
exchanged. Removing the element $n$ from both sets of a pair is injective on $R_1$ and on $R_2$,
and the images satisfy the hypothesis for $[n - 1]$, so $|R_1| + |R_2| \le 2 \cdot 2^{n-1}$. Every
pair of $R$ lies in $R_1$ or in $R_2$: this is clear if $n \in a \cup b$, and otherwise
$(a \cup \{n\}, b)$ and $(a, b \cup \{n\})$ cannot both lie in $R$, because
$(a \cup \{n\}) \cap (b \cup \{n\}) = \{n\}$.

```{prf:theorem} Rectangle covers of the support of $M$
:label: thm-exponential-lower-bounds-polytopes-rectangle-cover
:enumerator: 1

Every cover of the support of $M(n)$ by rectangles inside the support has at least $(3/2)^n$
rectangles.
```

The pairs of disjoint sets in a rectangle inside the support satisfy the hypothesis of the lemma,
so there are at most $2^n$ of them. The weighted covering bound of the core, with weight one on
the $3^n$ pairs of disjoint sets, gives $3^n \le r \cdot 2^n$ for a cover by $r$ rectangles. The
paper states the bound as $2^{\Omega(n)}$ and derives it from a result of Razborov on the
distributional complexity of disjointness, following @dewolf2003nondeterministic.

```{prf:corollary} The nonnegative rank of $M$
:label: cor-exponential-lower-bounds-polytopes-nonneg-rank
:nonumber:

$\operatorname{rank}_+(M(n)) \ge (3/2)^n$.
```

This is the rectangle covering bound, Theorem 4 of the paper: the supports of the rank-one terms
of a nonnegative factorization form a rectangle cover of the support of the matrix.

## The correlation polytope

```{prf:definition} The matrices $b b^\top$
:label: def-exponential-lower-bounds-polytopes-cor-point
:nonumber:

For $b \subseteq [n]$, the matrix $b b^\top \in \mathbb{R}^{n \times n}$ has the entry $1$ at
$(i, j)$ if $i$ and $j$ both lie in $b$, and $0$ otherwise.
```

```{prf:definition} The correlation polytope
:label: def-exponential-lower-bounds-polytopes-cor
:nonumber:

The correlation polytope is the convex hull of these $2^n$ matrices,

$$
\operatorname{COR}(n) = \operatorname{conv}\{b b^\top : b \in \{0, 1\}^n\}
  \subseteq \mathbb{R}^{n \times n} .
$$
```

```{prf:definition} The relaxation of the correlation polytope
:label: def-exponential-lower-bounds-polytopes-cor-relaxation
:nonumber:

The polyhedron $Q(n)$ consists of the matrices $x \in \mathbb{R}^{n \times n}$ with

$$
\langle 2 \operatorname{diag}(a) - a a^\top, x \rangle
  = 2 \sum_{i \in a} x_{ii} - \sum_{i, j \in a} x_{ij} \le 1
  \qquad \text{for all } a \subseteq [n] .
$$
```

```{prf:lemma} The slack of a vertex
:label: lem-exponential-lower-bounds-polytopes-slack
:enumerator: 6

For all $a, b \subseteq [n]$, the slack of the vertex $b b^\top$ in the inequality of $a$ is

$$
1 - \langle 2 \operatorname{diag}(a) - a a^\top, b b^\top \rangle = M_{ab} .
$$

In particular $\operatorname{COR}(n) \subseteq Q(n)$.
```

Indeed $\langle \operatorname{diag}(a), b b^\top \rangle = |a \cap b|$ and
$\langle a a^\top, b b^\top \rangle = |a \cap b|^2$, and $M_{ab} \ge 0$. So $M$ is the slack
matrix of the vertices of the correlation polytope with respect to $2^n$ valid inequalities.

```{prf:theorem} The correlation polytope
:label: thm-exponential-lower-bounds-polytopes-cor
:enumerator: 7

For every $n \ge 1$,

$$
(3/2)^n \le \operatorname{xc}(\operatorname{COR}(n)) \le 2^n .
$$
```

The lower bound combines the corollary with the factorization theorem in the form the core calls
the lower bound from a slack matrix: for finitely many points, two of them distinct, and affine
functions that are nonnegative at these points, the nonnegative rank of the slack matrix is at
most the extension complexity of the convex hull. The inequalities need not describe the
polytope. The upper bound holds because the polytope has $2^n$ vertices. For $n = 0$ the
polytope is a single point and its extension complexity is $0$.

## The cut polytope

```{prf:definition} Cut vectors
:label: def-exponential-lower-bounds-polytopes-cut-vector
:nonumber:

Let $V$ be the vertex set of a complete graph; its edges are the unordered pairs of distinct
vertices. The cut vector $\chi^{\delta(X)}$ of a set $X \subseteq V$ is the function on the edges
that is $1$ on the edges with exactly one end in $X$ and $0$ on all others.
```

```{prf:definition} The cut polytope
:label: def-exponential-lower-bounds-polytopes-cut
:nonumber:

The cut polytope $\operatorname{CUT}(V)$ is the convex hull of the cut vectors of all
$X \subseteq V$. For $|V| = n$ it is written $\operatorname{CUT}(n)$.
```

```{prf:theorem} Cut and correlation polytopes
:label: thm-exponential-lower-bounds-polytopes-cut-correlation
:enumerator: 5

Let the complete graph have the vertices $0, 1, \dots, n$. There are linear maps $f$ from the
space of $\operatorname{CUT}(n + 1)$ to $\mathbb{R}^{n \times n}$ and $g$ in the other direction
with $g \circ f = \mathrm{id}$ and

$$
f(\operatorname{CUT}(n + 1)) = \operatorname{COR}(n), \qquad
g(\operatorname{COR}(n)) = \operatorname{CUT}(n + 1) .
$$
```

This is the theorem of @desimone1990cut, by the covariance map

$$
f(x)_{ii} = x_{0i}, \qquad f(x)_{ij} = \tfrac{1}{2}\,(x_{0i} + x_{0j} - x_{ij}) \quad (i \neq j),
$$

with $g(y)_{0i} = y_{ii}$ and $g(y)_{ij} = y_{ii} + y_{jj} - y_{ij} - y_{ji}$. A cut does not
change when $X$ is replaced by its complement, so let $b$ be the side of the cut that does not
contain the vertex $0$. Then $x_{0i} = b_i$ and $x_{ij} = b_i + b_j - 2 b_i b_j$, so $f$ maps the
cut vector to $b b^\top$, and $g$ maps $b b^\top$ back.

```{prf:proposition} Cut polytopes of smaller graphs
:label: prop-exponential-lower-bounds-polytopes-cut-mono
:nonumber:

If $V$ embeds into $W$, then
$\operatorname{xc}(\operatorname{CUT}(V)) \le \operatorname{xc}(\operatorname{CUT}(W))$.
```

Restricting a function on the edges of $W$ to the edges inside $V$ maps the cut vector of
$Y \subseteq W$ to the cut vector of $Y \cap V$. So $\operatorname{CUT}(V)$ is a linear image of
$\operatorname{CUT}(W)$, and the extension complexity does not increase under affine maps.

```{prf:theorem} The cut polytope
:label: thm-exponential-lower-bounds-polytopes-cut
:enumerator: 7

For every $n$,
$\operatorname{xc}(\operatorname{CUT}(n + 1)) = \operatorname{xc}(\operatorname{COR}(n))$, and for
every $n \ge 2$,

$$
\operatorname{xc}(\operatorname{CUT}(n)) \ge (3/2)^{n-1} .
$$
```

The paper states the two halves of Theorem 7 as one chain,
$\operatorname{xc}(\operatorname{CUT}(n + 1)) = \operatorname{xc}(\operatorname{COR}(n)) \ge 2^{Cn}$
for a constant $C > 0$; here $C = \log_2(3/2)$, the constant of @kaibel2015short.

## Stable set polytopes

```{prf:definition} The stable set polytope
:label: def-exponential-lower-bounds-polytopes-stab
:nonumber:

A stable set of a graph $G = (V, E)$ is a set of pairwise nonadjacent vertices. The stable set
polytope $\operatorname{STAB}(G) \subseteq \mathbb{R}^V$ is the convex hull of the characteristic
vectors $\chi^S$ of the stable sets $S$ of $G$.
```

The lower bound for the correlation polytope is carried over to other polytopes by two
monotonicity properties, which the paper states for polytopes as the two parts of Lemma 9.

```{prf:lemma} Faces and projections
:label: lem-exponential-lower-bounds-polytopes-face-extension
:enumerator: 9

Let $P$ be a set in a real vector space, $g$ an affine function and $\pi$ an affine map. Then

$$
\operatorname{xc}\bigl(\pi(P \cap \{x : g(x) = 0\})\bigr) \le \operatorname{xc}(P) .
$$
```

If $g$ is nonnegative on $P$, the set $P \cap \{g = 0\}$ is a face of $P$, so the lemma says that
a polytope with a face that projects onto $P'$ has at least the extension complexity of $P'$.
Both steps are rules of the core: intersecting with an affine subspace and applying an affine
map do not increase the extension complexity.

```{prf:proposition} Induced subgraphs
:label: prop-exponential-lower-bounds-polytopes-stab-mono
:nonumber:

If $G$ is an induced subgraph of $H$, then
$\operatorname{xc}(\operatorname{STAB}(G)) \le \operatorname{xc}(\operatorname{STAB}(H))$.
```

Restricting a function on the vertices of $H$ to the vertices of $G$ maps the characteristic
vector of a stable set $T$ of $H$ to that of $T \cap V(G)$, which is stable in $G$, and every
stable set of $G$ is stable in $H$.

The graph $H_n$ of the paper describes a vector $b \in \{0, 1\}^n$ redundantly. It has two
vertices $(i, 0)$ and $(i, 1)$ for every $i \in [n]$, where $(i, s)$ stands for the statement
$b_i = s$, and four vertices $(ij, s, s')$ with $s, s' \in \{0, 1\}$ for every pair $i \lt j$,
which stand for the statements $b_i = s$ and $b_j = s'$. Two vertices are adjacent if they are
different statements about the same index or about the same pair, or if one is a statement about
an index $i$ and the other a statement about a pair containing $i$ that assigns a different value
to $b_i$. So the vertices of an index form a clique of size two, the vertices of a pair form a
clique of size four, and each vertex of a pair has two further neighbors. The graph has
$2n + 4 \binom{n}{2} = 2n^2$ vertices.

```{prf:lemma} A face of the stable set polytope
:label: lem-exponential-lower-bounds-polytopes-stab-face
:enumerator: 8

For every $n$ there are a graph $H_n$ with $2n^2$ vertices, an affine function $g$ that is
nonnegative on $\operatorname{STAB}(H_n)$ and a linear map $\pi$ with

$$
\pi\bigl(\operatorname{STAB}(H_n) \cap \{x : g(x) = 0\}\bigr) = \operatorname{COR}(n) .
$$
```

A stable set contains at most one vertex of every clique. Let $g(x) = \sum_C (1 - x(C))$, where
$C$ runs over the $n + \binom{n}{2}$ cliques of the indices and of the pairs and $x(C)$ is the sum
of the coordinates of $C$. Then $g \ge 0$ on the stable set polytope, and by the rule of the core
for faces of a convex hull, the face $F = \{g = 0\}$ is the convex hull of the characteristic
vectors of the stable sets with exactly one vertex in every clique. Such a set $S$ chooses a
value $b_i$ for every $i$. For a pair $i \lt j$ it contains one vertex $(ij, s, s')$, and this
vertex is not adjacent to the chosen vertices $(i, b_i)$ and $(j, b_j)$, so $s = b_i$ and
$s' = b_j$. Conversely, the set of all statements that are true for a given $b$ is stable and
has one vertex in every clique. The map $\pi$ reads off the coordinates of the vertices $(i, 1)$
and $(ij, 1, 1)$,

$$
\pi(x)_{ii} = x_{(i, 1)}, \qquad \pi(x)_{ij} = \pi(x)_{ji} = x_{(ij, 1, 1)} \quad (i \lt j),
$$

so it maps $\chi^S$ to $b b^\top$, and $\pi(F) = \operatorname{COR}(n)$.

```{prf:theorem} Stable set polytopes
:label: thm-exponential-lower-bounds-polytopes-stab
:enumerator: 10

For every $n \ge 2$ there is a graph $G_n$ with $n$ vertices such that

$$
\operatorname{xc}(\operatorname{STAB}(G_n)) \ge (3/2)^{\lfloor \sqrt{n/2} \rfloor} .
$$
```

Let $p = \lfloor \sqrt{n/2} \rfloor$, the largest integer with $2p^2 \le n$, and let $G_n$ consist
of a copy of $H_p$ and $n - 2p^2$ isolated vertices. Then $H_p$ is an induced subgraph of $G_n$,
and the two lemmas and Theorem 7 give
$\operatorname{xc}(\operatorname{STAB}(G_n)) \ge \operatorname{xc}(\operatorname{STAB}(H_p)) \ge
\operatorname{xc}(\operatorname{COR}(p)) \ge (3/2)^p$. The paper states the bound as
$2^{\Omega(\sqrt{n})}$.

## Semidefinite factorizations

A PSD factorization of a matrix $M$ consists of positive semidefinite matrices $T_i$ and $U_j$ of
size $r$ with $M_{ij} = \operatorname{tr}(T_i U_j)$, and the PSD rank is the least such $r$.

```{prf:theorem} Entrywise squares
:label: thm-exponential-lower-bounds-polytopes-psd-square
:enumerator: 16

Let $M$ and $N$ be real matrices with $M_{ij} = N_{ij}^2$ for all $i$ and $j$. If
$N_{ij} = t_i^\top u_j$ for vectors $t_i, u_j \in \mathbb{R}^r$, then
$\operatorname{rank}_{\mathrm{psd}}(M) \le r$.
```

The matrices $T_i = t_i t_i^\top$ and $U_j = u_j u_j^\top$ are positive semidefinite, and
$\operatorname{tr}(T_i U_j) = (t_i^\top u_j)^2$. Rows and columns may be indexed by arbitrary
sets.

```{prf:theorem} Entrywise squares of a matrix of low rank
:label: thm-exponential-lower-bounds-polytopes-psd-square-rank
:enumerator: 16

Let $M$ and $N$ be real matrices with finitely many columns and $M_{ij} = N_{ij}^2$ for all $i$
and $j$. Then $\operatorname{rank}_{\mathrm{psd}}(M) \le \operatorname{rank}(N)$.
```

A matrix of rank $r$ is a product of two matrices with $r$ columns and $r$ rows. The paper states
Theorem 16 for one-way quantum protocols that compute $M$ in expectation, and its proof
constructs this PSD factorization.

```{prf:corollary} The PSD rank of $M$
:label: cor-exponential-lower-bounds-polytopes-psd-rank
:enumerator: 19

$\operatorname{rank}_{\mathrm{psd}}(M(n)) \le n + 1$, while
$\operatorname{rank}_+(M(n)) \ge (3/2)^n$.
```

Here $N_{ab} = 1 - a^\top b$ is the product of the vectors $(1, -a)$ and $(1, b)$ of length
$n + 1$. The lower bound is the corollary above.

```{prf:corollary} Polytopes with a 0/1 slack matrix
:label: cor-exponential-lower-bounds-polytopes-zero-one
:enumerator: 17

Let $P = \operatorname{conv}\{v_j\} = \{x : h_i(x) \ge 0 \text{ for all } i\}$ for points $v_j$
and affine functions $h_i$ on a finite-dimensional space, and suppose that every slack
$h_i(v_j)$ is $0$ or $1$. Then $\operatorname{xc}_{\mathrm{SDP}}(P) \le \dim(P) + 1$.
```

A 0/1 matrix is its own entrywise square. With a base point $v_0$ among the $v_j$, the slack is
$h_i(v_j) = h_i(v_0) + \ell_i(v_j - v_0)$ for the linear part $\ell_i$ of $h_i$, and the
differences $v_j - v_0$ span a space of dimension $\dim(P)$. So the slack matrix has a
factorization of size $\dim(P) + 1$, and its PSD rank is at most $\dim(P) + 1$ by Theorem 16. By
the semidefinite form of the factorization theorem, Theorem 13 of the paper, the SDP rank of the
slack matrix, which is at most its PSD rank, is the semidefinite extension complexity. The paper
states the bound $\dim(P) + 2$ and remarks that $\dim(P) + 1$ holds as well.

```{prf:proposition} Between the correlation polytope and its relaxation
:label: prop-exponential-lower-bounds-polytopes-sandwich
:nonumber:

Every set $K$ with $\operatorname{COR}(n) \subseteq K \subseteq Q(n)$ has
$\operatorname{xc}(K) \ge (3/2)^n - 1$, and some such set has
$\operatorname{xc}_{\mathrm{SDP}}(K) \le n + 1$.
```

This is the observation in the concluding remarks of the paper. By the factorization theorem for
pairs, the least extension complexity of a set between $\operatorname{COR}(n)$ and $Q(n)$ is the
LP rank of the slack matrix $M$, which is at least $\operatorname{rank}_+(M) - 1$, and the least
semidefinite extension complexity is the SDP rank of $M$, which is at most its PSD rank. The
loss of one cannot be avoided: for $n = 1$ the half-line $Q(1) = (-\infty, 1]$ contains
$\operatorname{COR}(1) = [0, 1]$ and is described by one inequality, fewer than $3/2$.

:::{note}
**Differences from the paper.**
- Theorem 1 and Theorem 7 are proved with the explicit base $3/2$ of @kaibel2015short in place
  of $2^{\Omega(n)}$ and $2^{Cn}$, and Theorem 10 with the explicit bound
  $(3/2)^{\lfloor \sqrt{n/2} \rfloor}$ for all $n \ge 2$ in place of $2^{\Omega(\sqrt{n})}$.
- Lemma 9 is stated for arbitrary sets and affine slices; the set need not be a polytope and
  the slice need not be a face.
- Theorem 7 is stated for $n \ge 1$. For $n = 0$ the correlation polytope is a point, and its
  extension complexity is $0$, not at least $2^0$.
- Equations are free: a polyhedron is cut out of an affine subspace by inequalities, and the
  size of an extension is the number of its inequalities, as in the core.
- Corollary 17 is proved with the bound $\dim(P) + 1$ in place of $\dim(P) + 2$, for any
  description of the polytope by inequalities with 0/1 slacks.
- Theorem 16 and Corollary 19 are stated for the PSD rank, not for quantum protocols.
:::

## Coverage

This entry covers Theorem 1 with the base $3/2$, Theorem 5, Lemma 6, Theorem 7, Lemmas 8 and 9,
Theorem 10, Theorem 16 in terms of the PSD rank, Corollaries 17 and 19 and the observation of the
concluding remarks. Lemma 2 and Theorems 3, 4 and 13 are in the core. Not covered so far are the
traveling salesman polytope (Lemma 11 and Theorem 12) and one-way quantum protocols (Theorem 14,
Corollary 15 and Theorem 18).

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/XCLowerBounds/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/exponential-lower-bounds-polytopes.md
```
