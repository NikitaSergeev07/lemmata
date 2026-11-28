---
title: Splitting the conditional gradient algorithm
numbering:
  headings: false
---

```{include} ../_generated/provenance/splitting-conditional-gradient.md
```

:::{note}
This entry formalizes results of the paper *Splitting the conditional gradient algorithm* by Zev
Woodstock and Sebastian Pokutta [@woodstock2023splitting]: the product-space reformulation behind
the split conditional gradient algorithm (Proposition 2.1, Fact 2.2, equation (1.6)), the penalties
measuring feasibility (Proposition 2.6, Corollary 2.7, Remark 2.8), the behaviour of the penalized
problems as the penalty parameter grows (Lemma 1.3, Lemma 2.10, Propositions 2.11, 2.14 and 2.15,
Corollary 2.12, Example 2.13), and the diameter bounds of Lemma 3.1; numbers refer to the arXiv
version.
:::

The problem is to minimize a smooth function $f$ over an intersection $\bigcap_{i \in I} C_i$ of
compact convex sets of a real Hilbert space $H$, when only a linear minimization oracle for each
individual set is available: neither projections nor an oracle for the intersection. The split
conditional gradient algorithm moves the problem to the product $H^m$, where the intersection
becomes the diagonal part of the product $\times_{i \in I} C_i$, keeps the product constraint, for
which an oracle is one call per set, and replaces the diagonal constraint by a penalty whose weight
grows over the iterations.

## The product space

Fix weights $\omega_i \gt 0$ with $\sum_{i \in I} \omega_i = 1$ and give $H^m$ the inner product
$\sum_{i \in I} \omega_i \langle x^i, y^i \rangle$. The block average $A$ maps the product to $H$,
and its adjoint repeats a point in every component.

```{prf:definition} Weights
:label: def-splitting-conditional-gradient-weights
:nonumber:

Weights are numbers $\omega_i \gt 0$, $i \in I$, with $\sum_{i \in I} \omega_i = 1$.
```

```{prf:definition} Block average
:label: def-splitting-conditional-gradient-average
:nonumber:

The block average of $x = (x^i)_{i \in I}$ is $Ax = \sum_{i \in I} \omega_i x^i$.
```

```{prf:definition} Weighted norm
:label: def-splitting-conditional-gradient-norm
:nonumber:

The squared norm of the product is $\|x\|^2 = \sum_{i \in I} \omega_i \|x^i\|^2$.
```

```{prf:definition} Diagonal subspace
:label: def-splitting-conditional-gradient-diagonal
:nonumber:

The diagonal subspace $D$ consists of the points $(z, \ldots, z)$ of the product.
```

```{prf:definition} Distance to the diagonal
:label: def-splitting-conditional-gradient-distance
:nonumber:

The squared distance from $x$ to $D$ is
$\operatorname{dist}_D^2(x) = \inf_{z \in H} \sum_{i \in I} \omega_i \|x^i - z\|^2$.
```

```{prf:proposition} Splitting with the diagonal
:label: prop-splitting-conditional-gradient-decomposition
:enumerator: 2.1

A point $(z, \ldots, z)$ lies in $D \cap \times_{i \in I} C_i$ if and only if
$z \in \bigcap_{i \in I} C_i$, and every point of $D \cap \times_{i \in I} C_i$ is of this form.
```

```{prf:observation} Oracles for the product
:label: obs-splitting-conditional-gradient-lmo
:enumerator: 2.2

If $v^i$ minimizes $\langle g^i, \cdot \rangle$ over $C_i$ for every $i$, then $v = (v^i)_{i \in I}$
minimizes $\sum_{i \in I} \omega_i \langle g^i, v^i \rangle$ over the product: one oracle call per
set is an oracle call for the product.
```

```{prf:lemma} The distance to the diagonal
:label: lem-splitting-conditional-gradient-distance
:nonumber:

For every $z \in H$,

$$
\sum_{i \in I} \omega_i \|x^i - z\|^2 = \|Ax - z\|^2 + \sum_{i \in I} \omega_i \|x^i - Ax\|^2 ,
$$

so $\operatorname{dist}_D^2(x) = \sum_{i \in I} \omega_i \|x^i - Ax\|^2$ (equation (1.6)), attained
at the projection $(Ax, \ldots, Ax)$ of $x$ onto $D$.
```

The cross term vanishes because $\sum_{i \in I} \omega_i (x^i - Ax) = 0$; this parallel-axis
identity is used throughout.

## Penalties

The algorithm keeps its iterates in the product and drives their distance to $D$ to zero. A weaker
requirement is that only the average is feasible, which is measured by a second penalty.

```{prf:definition} The penalty d
:label: def-splitting-conditional-gradient-penalty
:nonumber:

The penalty of $x$ is $d(x) = \sum_{i \in I} \omega_i \operatorname{dist}^2(Ax, C_i)$.
```

```{prf:proposition} When the average is feasible
:label: prop-splitting-conditional-gradient-zero
:enumerator: 2.6

For nonempty closed sets, $d(x) = 0$ if and only if $Ax \in \bigcap_{i \in I} C_i$, if and only if
the projection $(Ax, \ldots, Ax)$ of $x$ onto $D$ lies in $\times_{i \in I} C_i$.
```

```{prf:corollary} Comparing the penalties
:label: cor-splitting-conditional-gradient-bounds
:enumerator: 2.7

Let $x \in \times_{i \in I} C_i$ and let $p^i \in C_i$ be the projection of $Ax$ onto $C_i$, that
is, $\langle Ax - p^i, c - p^i \rangle \le 0$ for all $c \in C_i$. Then

$$
d(x) = \operatorname{dist}_D^2(x) - \|x - p\|^2
  + 2 \sum_{i \in I} \omega_i \langle x^i - p^i, Ax - p^i \rangle
$$

with a nonpositive last sum, so $0 \le d(x) \le \operatorname{dist}_D^2(x)$.
```

Componentwise,
$\|Ax - p^i\|^2 = \|x^i - Ax\|^2 - \|x^i - p^i\|^2 + 2\langle x^i - p^i, Ax - p^i \rangle$, and the
inner product is nonpositive because $x^i \in C_i$. So the average can be feasible long before the
iterates reach the diagonal.

```{prf:remark} The distance of the average to the intersection
:label: rem-splitting-conditional-gradient-order
:enumerator: 2.8

If the intersection is nonempty, then
$d(x) \le g(x) = \operatorname{dist}^2(Ax, \bigcap_{i \in I} C_i)$.
```

## From the Minkowski sum to the intersection

The algorithm runs Frank–Wolfe steps on the penalized function over the product, increasing the
penalty parameter between iterations.

```{prf:definition} Penalized function
:label: def-splitting-conditional-gradient-penalized
:nonumber:

For $\lambda \ge 0$, the penalized function is
$F_\lambda(x) = f(Ax) + \lambda \operatorname{dist}_D^2(x)/2$ on the product.
```

```{prf:definition} Minkowski combination
:label: def-splitting-conditional-gradient-minkowski
:nonumber:

The Minkowski combination $\sum_{i \in I} \omega_i C_i$ is the image of the product under $A$.
```

For $\lambda = 0$, minimizing $F_0$ over the product is minimizing $f$ over the Minkowski
combination; as $\lambda \to \infty$, the penalized problems approach the splitting problem.

```{prf:lemma} Regularization paths
:label: lem-splitting-conditional-gradient-path
:enumerator: 1.3

Let $\lambda \ge 0$ and $\Delta \gt 0$. If $x$ minimizes $f + \lambda h$ and $z$ minimizes
$f + (\lambda + \Delta) h$ over the same set, then $f(x) \le f(z)$ and $h(z) \le h(x)$.
```

```{prf:lemma} Monotonicity in the penalty parameter
:label: lem-splitting-conditional-gradient-monotone
:enumerator: 2.10

$F_\lambda = F_{\lambda + \Delta} - \Delta \operatorname{dist}_D^2/2$; in particular
$F_\lambda \le F_{\lambda + \Delta}$ for $\Delta \ge 0$.
```

```{prf:proposition} Sandwiching the penalized problem
:label: prop-splitting-conditional-gradient-sandwich
:enumerator: 2.11

Let $\lambda \ge 0$. For $y \in \bigcap_{i \in I} C_i$, the point $(y, \ldots, y)$ lies in the
product and $F_\lambda(y, \ldots, y) = f(y)$; for $x$ in the product, $Ax$ lies in the Minkowski
combination and $f(Ax) \le F_\lambda(x)$. Hence

$$
\inf_{\bigcap_{i \in I} C_i} f \;\ge\; \inf_{\times_{i \in I} C_i} F_\lambda
\;\ge\; \inf_{\sum_{i \in I} \omega_i C_i} f .
$$
```

```{prf:corollary} The penalized minimizers
:label: cor-splitting-conditional-gradient-minimizers
:enumerator: 2.12

Let $0 \lt \lambda_0 \lt \lambda_1 \lt \cdots$, let $x_t^\star$ minimize $F_{\lambda_t}$ over the
product, and let $z$ minimize $f \circ A$ over the product. Then

$$
f(Az) \le f(Ax_t^\star) \le f(Ax_{t+1}^\star) \le \inf_{\bigcap_{i \in I} C_i} f
\quad\text{and}\quad
\operatorname{dist}_D^2(x_{t+1}^\star) \le \operatorname{dist}_D^2(x_t^\star)
\le \operatorname{dist}_D^2(z) .
$$
```

Both chains follow from Lemma 1.3 with $h = \operatorname{dist}_D^2/2$, the first link of the second
one with $\lambda = 0$.

```{prf:example} The penalty parameters must grow
:label: ex-splitting-conditional-gradient-penalty
:enumerator: 2.13

Let $H = \mathbb{R}$, $f(x) = x^2/2$, $\omega = (1/2, 1/2)$, $C_1 = \{z\}$ and $C_2 = [-z-1, z+1]$
with $z \gt 0$. For every $\lambda \ge 0$, the unique minimizer of $F_\lambda$ over $C_1 \times C_2$
is $(z, (\lambda - 1) z/(1 + \lambda))$, whose average $\lambda z/(1 + \lambda)$ differs from the
solution $z$ of the splitting problem and tends to it as $\lambda \to \infty$.
```

On $C_1 \times C_2$, $F_\lambda(z, s) = ((z + s)^2 + \lambda (z - s)^2)/8$, which exceeds its value
at $s^\star = (\lambda - 1) z/(1 + \lambda)$ by $(1 + \lambda)(s - s^\star)^2/8$.

```{prf:proposition} Convergence of the penalized functions
:label: prop-splitting-conditional-gradient-limit
:enumerator: 2.14

Let $\lambda_t \to \infty$. Then $F_{\lambda_t}(x) = f(Ax)$ for $x \in D$, and
$F_{\lambda_t}(x) \to \infty$ for $x \notin D$. Moreover, along every sequence $x_t \to x$ with
$x \notin D$, the penalties $\lambda_t \operatorname{dist}_D^2(x_t)/2$ tend to $\infty$.
```

The first two statements are the pointwise convergence (i) of the penalized functions to $f \circ A$
plus the indicator of $D$; the third is the half of the epigraphical convergence (ii) that is not
given by constant sequences, and it holds in every Hilbert space because $\operatorname{dist}_D^2$
is continuous and positive off $D$.

```{prf:proposition} Convergence of the optimal values
:label: prop-splitting-conditional-gradient-values
:enumerator: 2.15

Let the sets be compact, let $f$ be continuous and let $\lambda_t \ge 0$ with
$\lambda_t \to \infty$. If $x_t^\star$ minimizes $F_{\lambda_t}$ over the product and $\hat x$
minimizes $f$ over the intersection, then $F_{\lambda_t}(x_t^\star) \to f(\hat x)$.
```

The values are at most $f(\hat x)$ by Proposition 2.11. If they stayed below a level
$a \lt f(\hat x)$ along a subsequence, compactness would give a limit point $\bar x$ of the
minimizers. The bound
$\lambda_t \operatorname{dist}_D^2(x_t^\star)/2 \le f(\hat x) - \min f \circ A$ puts $\bar x$ on the
diagonal, so $A\bar x$ is feasible, and continuity gives $f(A\bar x) \le a \lt f(\hat x)$, a
contradiction.

```{prf:lemma} Diameter bounds
:label: lem-splitting-conditional-gradient-diameter
:enumerator: 3.1

If the intersection is nonempty and $C_i$ has diameter at most $R_i$, then for all $x, y$ in the
product

$$
\operatorname{dist}_D^2(x) \le \sum_{i \in I} \omega_i R_i^2
\quad\text{and}\quad
\|x - y\|^2 \le \sum_{i \in I} \omega_i R_i^2 .
$$
```

For the first bound, apply the parallel-axis identity with a point $z$ of the intersection.

:::{note}
**Differences from the paper.**

- Points of the product are functions $I \to H$ with the weighted sums written out; the distance to
  the diagonal is defined as an infimum and computed by the parallel-axis identity, which also gives
  the projection onto $D$. The setting is a real inner product space; completeness is not needed.
- Lemma 1.3 is stated for $\lambda \ge 0$ (the paper takes $\lambda \gt 0$), which is what the last
  inequality of Corollary 2.12 uses. Corollary 2.12 assumes strictly increasing positive parameters:
  for equal consecutive parameters, two minimizers of the same function can have different values of
  $f \circ A$.
- In Corollary 2.7 the projections onto the sets are given by their variational inequality, and the
  projection onto the product is the componentwise one.
- Example 2.13 assumes $z \gt 0$: for $z = 0$ the average $\lambda z/(1+\lambda)$ equals $z$. The
  paper lists the components of the minimizer in the opposite order.
- Proposition 2.14 (iii), graphical convergence of subdifferentials by Attouch's theorem, is not
  formalized. The lower half of (ii) is stated in every inner product space.
- Proposition 2.15 assumes $f$ continuous, as the standing assumptions do; the paper's proof uses
  this. It does not need the penalty parameters to be monotone, only $\lambda_t \to \infty$.
:::

## Coverage

This entry covers Propositions 2.1, 2.6, 2.11, 2.14 (i) and the lower half of (ii), and 2.15, Fact
2.2, equation (1.6), Corollaries 2.7 and 2.12, Remark 2.8, Lemmas 1.3, 2.10 and 3.1, and Example
2.13. Not covered yet are the convergence analysis of the algorithm in Section 3 (Lemma 3.2, Theorem
3.3, Lemma 3.5, Theorem 3.6), Proposition 2.14 (iii), Remark 3.4 and the experiments.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/SplitCG/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/splitting-conditional-gradient.md
```
