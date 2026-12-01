---
title: "Extended formulations: the core"
numbering:
  headings: false
---

```{include} ../_generated/provenance/extended-formulations-core.md
```

An extended formulation describes a polytope as the projection of a polyhedron in a larger space.
The polyhedron may have far fewer inequalities than the polytope has facets, and lower bounds on
the number of inequalities limit what linear programs can express. This entry defines the objects
of the theory once, for the entries of the archive on extended formulations: nonnegative and LP
factorizations of a matrix and their ranks, polyhedra, LP formulations, extensions and the
extension complexity. It proves the facts that every argument in the area starts from. Entries
import these definitions instead of restating them.

The central result is the factorization theorem of @yannakakis1991expressing: the extension
complexity of a polytope is the nonnegative rank of its slack matrix. It is proved here in three
forms. The first is for matrices, as in the work of Braun, Pokutta and Zink [@braun2014affine] and
of Braun, Pokutta and Roy [@braun2015strong]. The second is for pairs of a polytope inside a
polyhedron, as in @pashkovich2012extended and in the work of Braun, Fiorini, Pokutta and Steurer
[@braun2015approximation]. The third is for polytopes, as in @fiorini2015exponential. All three
rest on Farkas' lemma, which is proved first, by the algebraic argument of @bartl2008short. Numbers
of results in the cited papers refer to their arXiv versions.

Three conventions hold throughout. Matrices have real entries, and their rows and columns are
indexed by arbitrary sets, which need not be finite. A polyhedron is cut out of an affine
subspace by finitely many inequalities; the equations of the subspace are free, and the size of
a formulation is its number of inequalities. Ranks and complexities take values in the natural
numbers with a top element $\infty$, which is the value when no factorization or extension
exists.

## Linear inequalities

```{prf:theorem} Farkas' lemma
:label: thm-extended-formulations-core-farkas
:nonumber:

Let $a_1, \dots, a_n$ and $c$ be linear functionals on a vector space over an ordered field. If
$c(x) \le 0$ for every $x$ with $a_i(x) \le 0$ for all $i$, then $c = \sum_i t_i a_i$ for some
$t_1, \dots, t_n \ge 0$.
```

The space may have any dimension, and no topology is involved. The proof is by induction on $n$.
If the condition already holds without $a_n$, the induction hypothesis applies. Otherwise some
$z$ has $a_i(z) \le 0$ for $i \lt n$ and $c(z) \gt 0$, hence $a_n(z) \gt 0$, and we may scale $z$
so that $a_n(z) = 1$. The functionals $a_i' = a_i - a_i(z)\, a_n$ and $c' = c - c(z)\, a_n$ vanish
at $z$ and satisfy the condition for $n - 1$ functionals, because $a_i'(x) = a_i(x - a_n(x) z)$.
So $c' = \sum_{i \lt n} t_i a_i'$, and the coefficient of $a_n$ in the resulting expression for
$c$ is $c(z) - \sum_{i \lt n} t_i a_i(z) \ge c(z) \gt 0$. The
[Frank–Wolfe core](../frank-wolfe-core/index.md) states the lemma in its other form, as the
separation of a point from a finitely generated cone in a finite-dimensional normed space.

```{prf:theorem} Farkas' lemma, affine form
:label: thm-extended-formulations-core-affine-farkas
:nonumber:

Let $s_1, \dots, s_n$ and $w$ be affine functions on a vector space over an ordered field. If the
polyhedron $\{x : s_i(x) \ge 0 \text{ for all } i\}$ is nonempty and $w \ge 0$ on it, then
$w = t_0 + \sum_i t_i s_i$ for some $t_0, t_1, \dots, t_n \ge 0$.
```

```{prf:theorem} Farkas' lemma, affine form with equations
:label: thm-extended-formulations-core-affine-farkas-on
:nonumber:

Let $L$ be an affine subspace. If the polyhedron $\{x \in L : s_i(x) \ge 0 \text{ for all } i\}$
is nonempty and $w \ge 0$ on it, then $w(x) = t_0 + \sum_i t_i s_i(x)$ for all $x \in L$, for some
$t_0, t_1, \dots, t_n \ge 0$.
```

For a point $x_0$ of the polyhedron, the functions $(y, r) \mapsto r\, s_i(x_0 + y/r)$ extend to
linear functionals on pairs of a direction $y$ of $L$ and a number $r$. The affine form is
Farkas' lemma for these functionals and the functional $(y, r) \mapsto r$. Nonemptiness is used
for the pairs with $r = 0$: these are directions along which the polyhedron is unbounded, and
$w$ cannot decrease along them.

```{prf:theorem} Infeasible systems
:label: thm-extended-formulations-core-infeasible
:nonumber:

The system $s_i(x) \ge 0$, $i = 1, \dots, n$, has no solution if and only if
$\sum_i t_i s_i = -1$ for some $t_1, \dots, t_n \ge 0$.
```

```{prf:theorem} Linear programming duality
:label: thm-extended-formulations-core-duality
:nonumber:

Let $s_1, \dots, s_n$ and $w$ be affine functions on a real vector space. If the polyhedron
$\{x : s_i(x) \ge 0 \text{ for all } i\}$ is nonempty and $w$ is bounded below on it, then there
are a point $x^\star$ of the polyhedron and $t_1, \dots, t_n \ge 0$ with

$$
w(x) = w(x^\star) + \sum_i t_i s_i(x) \qquad \text{for all } x .
$$
```

So $x^\star$ minimizes $w$ over the polyhedron, the multipliers $t$ are an optimal dual solution,
and $t_i s_i(x^\star) = 0$ for all $i$. For the proof let $\beta$ be the infimum of $w$ over the
polyhedron. The affine form gives $w - \beta = t_0 + \sum_i t_i s_i$, and $t_0 = 0$ because
$\beta$ is the infimum. If no point of the polyhedron had $t_i s_i(x) = 0$ for all $i$, a
certificate of infeasibility would bound $w - \beta$ away from $0$ on the polyhedron.

## Nonnegative rank and LP rank

```{prf:definition} Nonnegative factorization
:label: def-extended-formulations-core-nonneg-factorization
:nonumber:

A *nonnegative factorization* of a matrix $M$ consists of entrywise nonnegative matrices $T$ and
$U$ with $M = TU$, where the columns of $T$ and the rows of $U$ are indexed by a finite set. The
number of elements of this set is the *size* of the factorization.
```

```{prf:definition} LP factorization
:label: def-extended-formulations-core-lp-factorization
:nonumber:

An *LP factorization* of $M$ consists of entrywise nonnegative matrices $T$ and $U$ and a
nonnegative vector $\mu$ with $M = TU + \mu \mathbb{1}^\top$, that is,
$M_{ij} = \sum_k T_{ik} U_{kj} + \mu_i$. The shift $\mu$ does not count towards the size.
```

```{prf:definition} Nonnegative rank
:label: def-extended-formulations-core-nonneg-rank
:nonumber:

The *nonnegative rank* $\operatorname{rank}_+ M$ is the least size of a nonnegative factorization
of $M$.
```

```{prf:definition} LP rank
:label: def-extended-formulations-core-lp-rank
:nonumber:

The *LP rank* $\operatorname{rank}_{\mathrm{LP}} M$ is the least size of an LP factorization of
$M$.
```

Both ranks are $\infty$ for a matrix with a negative entry. The next two statements connect the
ranks, which are defined through factorizations indexed by $\{1, \dots, r\}$, with factorizations
indexed by any finite set.

```{prf:proposition} The nonnegative rank through factorizations
:label: prop-extended-formulations-core-nonneg-rank-spec
:nonumber:

$\operatorname{rank}_+ M \le r$ if and only if $M$ has a nonnegative factorization indexed by
$\{1, \dots, r\}$. A nonnegative factorization of $M$ indexed by a finite set $K$ gives
$\operatorname{rank}_+ M \le |K|$.
```

```{prf:proposition} The LP rank through factorizations
:label: prop-extended-formulations-core-lp-rank-spec
:nonumber:

$\operatorname{rank}_{\mathrm{LP}} M \le r$ if and only if $M$ has an LP factorization indexed by
$\{1, \dots, r\}$. An LP factorization of $M$ indexed by a finite set $K$ gives
$\operatorname{rank}_{\mathrm{LP}} M \le |K|$.
```

```{prf:proposition} LP rank and nonnegative rank
:label: prop-extended-formulations-core-lp-rank-bounds
:nonumber:

$\operatorname{rank}_{\mathrm{LP}} M \le \operatorname{rank}_+ M \le
\operatorname{rank}_{\mathrm{LP}} M + 1$.
```

A nonnegative factorization is an LP factorization without shift, and the shift
$\mu \mathbb{1}^\top$ is one more nonnegative factor.

```{prf:proposition} Submatrices
:label: prop-extended-formulations-core-submatrix
:nonumber:

Selecting rows and columns of $M$ increases neither $\operatorname{rank}_+$ nor
$\operatorname{rank}_{\mathrm{LP}}$. Rows and columns may be repeated.
```

```{prf:lemma} Absorbing the shift
:label: lem-extended-formulations-core-absorb
:nonumber:

Let $M = TU + \mu \mathbb{1}^\top$ be an LP factorization. Suppose that two rows $i_1$, $i_2$ of
$M$ have a zero entry each and that $M_{i_1 j} + M_{i_2 j} = c \gt 0$ for all $j$. Then

$$
M = T' U \qquad \text{with} \qquad T'_{ik} = T_{ik} + \mu_i\, \frac{T_{i_1 k} + T_{i_2 k}}{c}
$$

is a nonnegative factorization of the same size.
```

A row with a zero entry has $\mu_i = 0$. So the two rows add up to
$c\, \mathbb{1}^\top = (T_{i_1} + T_{i_2})\, U$, which writes the row of ones as a nonnegative
combination of the rows of $U$.

## LP formulations of a matrix

```{prf:definition} Polyhedron
:label: def-extended-formulations-core-polyhedron
:nonumber:

For an affine subspace $L$ of a real vector space and affine functions $s_k$, indexed by a set
$K$, the *polyhedron* of $L$ and $s$ is $\{x \in L : s_k(x) \ge 0 \text{ for all } k \in K\}$.
```

```{prf:definition} LP formulation of a matrix
:label: def-extended-formulations-core-lp-formulation
:nonumber:

An *LP formulation* of a matrix $M$ consists of a polyhedron, a point $p_j$ of the polyhedron for
every column $j$, and an affine function $w_i$ for every row $i$ that is nonnegative on the
polyhedron, such that $w_i(p_j) = M_{ij}$. Its *size* is the number of inequalities of the
polyhedron.
```

In the terms of Braun, Pokutta and Roy [@braun2015strong] the matrix is a nonnegativity problem
and the formulation is an LP proof of it: the polyhedron certifies that all entries are
nonnegative. For the slack matrix of an optimization problem, with solutions as columns and
instances as rows, this is the LP formulation of the problem in @braun2014affine.

```{prf:theorem} From a formulation to a factorization
:label: thm-extended-formulations-core-formulation-factorization
:nonumber:

Let $M$ have an LP formulation with polyhedron $\{x \in L : s_k(x) \ge 0,\ k \in K\}$, $K$
finite, and points $p_j$. Then $M = TU + \mu \mathbb{1}^\top$ is an LP factorization for
$U_{kj} = s_k(p_j)$ and some $T$ and $\mu$.
```

By the affine form of Farkas' lemma, $w_i = \mu_i + \sum_k T_{ik} s_k$ on $L$ with nonnegative
coefficients. Evaluating at $p_j$ gives the factorization.

```{prf:theorem} From a factorization to a formulation
:label: thm-extended-formulations-core-factorization-formulation
:nonumber:

Let $M = TU + \mu \mathbb{1}^\top$ be an LP factorization indexed by $K$. The nonnegative orthant
of $\mathbb{R}^K$, the columns of $U$ as points and the functions
$w_i(x) = \sum_k T_{ik} x_k + \mu_i$ form an LP formulation of $M$.
```

```{prf:theorem} Formulation complexity
:label: thm-extended-formulations-core-formulation-complexity
:nonumber:

$\operatorname{rank}_{\mathrm{LP}} M \le r$ if and only if $M$ has an LP formulation with $r$
inequalities in some $\mathbb{R}^d$.
```

This is the factorization theorem of @braun2014affine [Theorem 3.5] and of Braun, Pokutta and Roy
[@braun2015strong, Theorem 2.20]: the least size of an LP formulation is a property of the matrix,
its LP rank. The first direction holds for formulations in any real vector space.

## Extensions

```{prf:definition} Slack matrix
:label: def-extended-formulations-core-slack-matrix
:nonumber:

The *slack matrix* of points $v_j$ and affine functions $h_i$ has the entries $h_i(v_j)$. For
$h_i(x) = b_i - \langle a_i, x \rangle$ the entry is the slack of the point $v_j$ in the
inequality $\langle a_i, x \rangle \le b_i$.
```

```{prf:definition} Extension
:label: def-extended-formulations-core-extension
:nonumber:

An *extension* of a set $P$ is a polyhedron in a real vector space together with an affine map
$\pi$ whose image of the polyhedron is $P$. Its *size* is the number of inequalities of the
polyhedron.
```

```{prf:definition} Sets with an extension of size r
:label: def-extended-formulations-core-has-extension
:nonumber:

A set $P$ *has an extension of size $r$* if it has an extension with $r$ inequalities whose
polyhedron lies in some $\mathbb{R}^d$.
```

```{prf:definition} Extension complexity
:label: def-extended-formulations-core-xc
:nonumber:

The *extension complexity* $\operatorname{xc}(P)$ is the least $r$ such that $P$ has an extension
of size $r$.
```

```{prf:definition} Extension complexity of a pair
:label: def-extended-formulations-core-xc-pair
:nonumber:

For sets $P \subseteq Q$, the extension complexity $\operatorname{xc}(P, Q)$ of the pair is the
least $\operatorname{xc}(K)$ over all sets $K$ with $P \subseteq K \subseteq Q$.
```

```{prf:proposition} The extension complexity through extensions
:label: prop-extended-formulations-core-xc-spec
:nonumber:

$\operatorname{xc}(P) \le r$ if and only if $P$ has an extension of size $r$. An extension of $P$
whose polyhedron lies in a finite-dimensional space and has finitely many inequalities, indexed by
$K$, gives $\operatorname{xc}(P) \le |K|$.
```

```{prf:theorem} From an extension to a factorization
:label: thm-extended-formulations-core-extension-factorization
:nonumber:

Let the set $K$ have an extension with finitely many inequalities, indexed by a set $R$. If $K$
contains the points $v_j$ and the affine functions $h_i$ are nonnegative on $K$, then the slack
matrix $(h_i(v_j))$ has an LP factorization indexed by $R$.
```

Points of the polyhedron above the $v_j$ and the functions $h_i \circ \pi$ form an LP formulation
of the slack matrix.

```{prf:definition} The relaxation of a factorization
:label: def-extended-formulations-core-factor-relaxation
:nonumber:

For affine functions $h_i$, a matrix $T$ with columns indexed by a finite set $K$ and a vector
$\mu$, the *relaxation* is the set of all $x$ such that some $y \in \mathbb{R}^K$ with $y \ge 0$
satisfies $h_i(x) = \sum_k T_{ik} y_k + \mu_i$ for all $i$.
```

```{prf:theorem} From a factorization to an extension
:label: thm-extended-formulations-core-factorization-extension
:nonumber:

Let $(T, U, \mu)$ be an LP factorization, indexed by $K$, of the slack matrix of points $v_j$ and
affine functions $h_i$ in a finite-dimensional space. The relaxation of $h$, $T$ and $\mu$
contains all $v_j$, all $h_i$ are nonnegative on it, and it has an extension of size $|K|$.
```

For $h_i(x) = b_i - \langle a_i, x \rangle$ and $\mu = 0$ the relaxation is the projection of
$\{(x, y) : Ax + Ty = b,\ y \ge 0\}$, the extension in slack form of @yannakakis1991expressing.
The point $v_j$ lies in it with $y$ the $j$-th column of $U$.

```{prf:theorem} The factorization theorem for pairs
:label: thm-extended-formulations-core-sandwich
:nonumber:

For points $v_j$ and affine functions $h_i$ in a finite-dimensional real vector space, with
$P = \operatorname{conv}\{v_j\}$ and $Q = \{x : h_i(x) \ge 0 \text{ for all } i\}$,

$$
\operatorname{xc}(P, Q) = \operatorname{rank}_{\mathrm{LP}} \bigl(h_i(v_j)\bigr) .
$$
```

Neither family has to be finite. If some $h_i(v_j)$ is negative, then $P \not\subseteq Q$, and
both sides are $\infty$. With the bounds between the two ranks this is the theorem of
@pashkovich2012extended and of Braun, Fiorini, Pokutta and Steurer
[@braun2015approximation, Theorem 1]:
$\operatorname{rank}_+ S - 1 \le \operatorname{xc}(P, Q) \le \operatorname{rank}_+ S$ for the slack
matrix $S$ of the pair. The LP rank removes the ambiguity, as observed in @braun2014affine.

```{prf:theorem} The lower bound from a slack matrix, with the LP rank
:label: thm-extended-formulations-core-slack-lower-bound-lp
:nonumber:

If the set $K$ contains the points $v_j$ and the affine functions $h_i$ are nonnegative on $K$,
then $\operatorname{rank}_{\mathrm{LP}} \bigl(h_i(v_j)\bigr) \le \operatorname{xc}(K)$.
```

```{prf:theorem} The lower bound from a slack matrix
:label: thm-extended-formulations-core-slack-lower-bound
:nonumber:

Let $v_1, \dots, v_n$ be points, two of them distinct, and let the affine functions $h_i$ be
nonnegative at these points. Then

$$
\operatorname{rank}_+ \bigl(h_i(v_j)\bigr)
\le \operatorname{xc}(\operatorname{conv}\{v_1, \dots, v_n\}) .
$$
```

This is the form in which lower bounds are proved: the functions $h_i$ are any inequalities that
are valid for the polytope, and they need not describe it. To absorb the shift, take a linear
functional $u$ that is not constant on the points and add the two inequalities
$u \le \max_j u(v_j)$ and $u \ge \min_j u(v_j)$ to the family. Their rows in the slack matrix
have a zero entry each and add up to a positive constant, so the
[lemma on the shift](#lem-extended-formulations-core-absorb) applies.

```{prf:theorem} Yannakakis' theorem, with the LP rank
:label: thm-extended-formulations-core-yannakakis-lp
:nonumber:

If $P = \operatorname{conv}\{v_j\} = \{x : h_i(x) \ge 0 \text{ for all } i\}$ in a
finite-dimensional real vector space, then
$\operatorname{xc}(P) = \operatorname{rank}_{\mathrm{LP}} \bigl(h_i(v_j)\bigr)$.
```

```{prf:theorem} Yannakakis' theorem
:label: thm-extended-formulations-core-yannakakis
:nonumber:

Let $P = \operatorname{conv}\{v_1, \dots, v_n\} = \{x : h_i(x) \ge 0 \text{ for all } i\}$ in a
finite-dimensional real vector space, with two of the points distinct. Then

$$
\operatorname{xc}(P) = \operatorname{rank}_+ \bigl(h_i(v_j)\bigr) .
$$
```

This is the factorization theorem of @yannakakis1991expressing in the form of
@fiorini2015exponential [Theorem 3], for a polytope of dimension at least one and any of its
slack matrices. The polytope is given by both of its descriptions, so the equivalence of the two
descriptions of a polytope is not needed. For a single point the two sides can differ: its
extension complexity is $0$, and a slack matrix with a positive entry has nonnegative rank $1$.

## Rules for the extension complexity

```{prf:proposition} Affine images
:label: prop-extended-formulations-core-xc-image
:nonumber:

$\operatorname{xc}(g(P)) \le \operatorname{xc}(P)$ for every affine map $g$.
```

```{prf:proposition} Slices
:label: prop-extended-formulations-core-xc-slice
:nonumber:

$\operatorname{xc}(P \cap A) \le \operatorname{xc}(P)$ for every affine subspace $A$.
```

In particular a face of a polytope, the set where a valid inequality is tight, has at most the
extension complexity of the polytope. With the rule for affine images this is the monotonicity
used in the reductions between polytopes [@fiorini2015exponential, Lemma 9].

```{prf:proposition} Halfspaces
:label: prop-extended-formulations-core-xc-halfspace
:nonumber:

$\operatorname{xc}(P \cap \{x : g(x) \ge 0\}) \le \operatorname{xc}(P) + 1$ for every affine
function $g$.
```

```{prf:proposition} Products
:label: prop-extended-formulations-core-xc-product
:nonumber:

$\operatorname{xc}(P \times Q) \le \operatorname{xc}(P) + \operatorname{xc}(Q)$.
```

```{prf:proposition} Intersections
:label: prop-extended-formulations-core-xc-intersection
:nonumber:

$\operatorname{xc}(P \cap Q) \le \operatorname{xc}(P) + \operatorname{xc}(Q)$ for sets $P$ and
$Q$ in the same space.
```

The intersection is the image of the slice of $P \times Q$ by the diagonal.

```{prf:proposition} Polyhedra
:label: prop-extended-formulations-core-xc-polyhedron
:nonumber:

A polyhedron $\{x : h_i(x) \ge 0,\ i = 1, \dots, m\}$ in a finite-dimensional real vector space
has extension complexity at most $m$.
```

```{prf:proposition} Convex hulls
:label: prop-extended-formulations-core-xc-convex-hull
:nonumber:

$\operatorname{xc}(\operatorname{conv}\{v_1, \dots, v_n\}) \le n$: the convex hull is the image of
the simplex $\{\lambda \ge 0 : \sum_j \lambda_j = 1\}$.
```

```{prf:proposition} Faces of a convex hull
:label: prop-extended-formulations-core-convex-hull-face
:nonumber:

If the affine function $g$ is nonnegative at the points $v_j$, then

$$
\operatorname{conv}\{v_j\} \cap \{x : g(x) = 0\} = \operatorname{conv}\{v_j : g(v_j) = 0\} .
$$
```

So a face of a convex hull is the convex hull of the given points on it, whether or not they are
vertices.

## Entries that state these notions themselves

Several entries of the archive predate this core and define what they need:
[Nonnegative rank of the spanning-tree slack matrix](../spanning-tree-min-split/index.md) defines
nonnegative factorizations and the nonnegative rank, and
[LP hardness of approximation for polynomial-time solvable problems](../lp-hardness-in-p/index.md)
defines linear programs with given dual certificates. The affine form of Farkas' lemma above
shows that such certificates always exist.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/ExtendedFormulations/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/extended-formulations-core.md
```
