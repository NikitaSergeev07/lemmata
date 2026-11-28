---
title: "Flexible block-iterative analysis for Frank–Wolfe"
numbering:
  headings: false
---

```{include} ../_generated/provenance/frank-wolfe-block-iterative.md
```

:::{note}
This entry formalizes results of the paper *Flexible block-iterative analysis for the Frank-Wolfe
algorithm* by Gábor Braun, Jannis Halbey, Sebastian Pokutta and Zev Woodstock [@braun2024flexible],
currently the tools of its analysis: partial Frank–Wolfe gaps (Lemma 1.1), the perspective of the
Huber loss with its recursion (Fact 1.2, Lemmas 1.2 and 1.3), and the examples showing that
componentwise step sizes need not converge (Examples 1.1 and 1.2); numbers refer to the arXiv
version.
:::

Many problems minimize a smooth function over a product $C_1 \times \cdots \times C_m$ of compact
convex sets, each with its own linear minimization oracle. Block-coordinate Frank–Wolfe (BCFW)
updates in each iteration only some of the blocks, so expensive oracles can be called rarely and the
others in parallel. The paper analyzes BCFW under the mild *block-iterative* assumption that every
block is activated at least once in every $K$ consecutive iterations, which covers cyclic, parallel
and many mixed activation schemes, and proves the rates $O(K/t)$ for convex and $O(\sqrt{K/t})$ for
the Frank–Wolfe gap of nonconvex objectives.

Throughout, the blocks live in real inner product spaces $E_i$, and the product is the Hilbert sum
$\bigoplus_i E_i$ with $\|x\|^2 = \sum_i \|x^i\|^2$.

## Block-coordinate Frank–Wolfe

```{prf:definition} Block-coordinate Frank–Wolfe
:label: def-frank-wolfe-block-iterative-bcfw
:nonumber:

Let $C = C_1 \times \cdots \times C_m$ and let $g$ be a gradient field. A *run of BCFW* (Algorithm
1) with active blocks $I_t$, oracle answers $v_t$ and step sizes $\gamma_t^i \in [0, 1]$ starts at
$x_0 \in C$, and in iteration $t$ each active block $i \in I_t$ moves towards a linear minimizer
$v_t^i \in \operatorname{argmin}_{w \in C_i} \langle g(x_t)^i, w\rangle$,
$x_{t+1}^i = x_t^i + \gamma_t^i (v_t^i - x_t^i)$, while the other blocks stay.
```

```{prf:definition} Partial Frank–Wolfe gaps
:label: def-frank-wolfe-block-iterative-gaps
:nonumber:

For a gradient $g$ at $x$, the *block gap* of block $i$ is
$G_i(x) = \sup_{w \in C_i} \langle g^i, x^i - w\rangle$, and the *partial Frank–Wolfe gap* of a set
$J$ of blocks is $G_J(x) = \sum_{i \in J} G_i(x)$. The Frank–Wolfe gap is $G_I(x)$.
```

The gaps are suprema over the blocks rather than values at oracle answers, so they make sense at
every point and for every block, also those the algorithm does not touch; the analysis needs them
there.

```{prf:lemma} Partial gaps
:label: lem-frank-wolfe-block-iterative-partial-gap
:enumerator: 1.1

Let the blocks be bounded, $f$ convex on $C$, and $g$ the gradient of $f$ at $z \in C$. Then
$G_J(z) \ge 0$, and $G_J(z) \ge f(z) - f(y)$ for every $y \in C$ that agrees with $z$ outside the
blocks $J$.
```

First-order convexity gives $f(z) - f(y) \le \langle g, z - y\rangle$, and the right-hand side only
sees the blocks in $J$, where each term is at most the block gap.

## Componentwise step sizes

Frank–Wolfe converges with exact line search. The componentwise analogue does not.

```{prf:example} Componentwise step sizes need not converge
:label: ex-frank-wolfe-block-iterative-componentwise
:enumerator: 1.1

Let $C_1 = C_2 = [-1, 1]$ and $f(x) = (x^1 + x^2)^2$, with gradient $(2(x^1 + x^2), 2(x^1 + x^2))$
and $L_f = 4$. There is a run of BCFW with full activation whose steps are componentwise exact line
searches, and also componentwise short steps
$\gamma_t^i = \min\{1, G_i(x_t)/(\beta_i \|x_t^i - v_t^i\|^2)\}$ with the blockwise constants
$\beta_i = 2$ (Example 1.2), but whose iterates are $((-1)^t, (-1)^t)$. So $f(x_t) = 4$ for all $t$,
while the minimum is $0$.
```

At $x_t = (\sigma, \sigma)$ both oracles answer $-\sigma$. Moving one block alone gives
$f = (2\sigma(1 - s))^2$, minimized at $s = 1$, and the blockwise short step is $8/8 = 1$; so both
blocks jump to $-\sigma$ at once. The analysis therefore uses the short step with the global
constant $L_f$, or an adaptive estimate of it.

## The Huber perspective

The progress of one iteration is measured by the perspective of the Huber loss, which interpolates
between the two regimes of the short step.

```{prf:definition} The Huber perspective
:label: def-frank-wolfe-block-iterative-huber
:nonumber:

For $b \gt 0$, $\rho(x, b) = |x| - b/2$ if $|x| \ge b$, and $\rho(x, b) = x^2/(2b)$ otherwise.
```

```{prf:proposition} Properties of the Huber perspective
:label: prop-frank-wolfe-block-iterative-huber
:enumerator: 1.2

For $b \gt 0$, $\rho(\cdot, b)$ is nonnegative, even and increasing in $|x|$, $\rho(x, \cdot)$ is
decreasing, and $\rho(x, b) \ge x - b/2$.
```

```{prf:proposition} Subadditivity
:label: prop-frank-wolfe-block-iterative-subadditive
:enumerator: 1.2

For $b_i \gt 0$, $\sum_i \rho(x_i, b_i) \ge \rho\big(\sum_i x_i, \sum_i b_i\big)$.
```

```{prf:lemma} A quadratic bound
:label: lem-frank-wolfe-block-iterative-max-quad
:enumerator: 1.2

For $x, c \ge 0$ and $b \gt 0$, $(x - c)^2/(2b) + c \ge \rho(x, b)$.
```

The quadratic in $c$ is minimized at $c = \max(x - b, 0)$, where it equals $\rho(x, b)$. Writing
each $\rho(|x_i|, b_i)$ in this form and using $\sum_i a_i^2/b_i \ge (\sum_i a_i)^2/\sum_i b_i$
gives the subadditivity; the paper derives it from joint convexity.

```{prf:lemma} The Huber recursion
:label: lem-frank-wolfe-block-iterative-recursion
:enumerator: 1.3

Let $h_t, a_t \ge 0$ and $b \gt 0$ with $h_t - h_{t+1} \ge \rho(h_t + a_t, b)$ for all $t$. Then
$(h_t)$ decreases, $h_1 \le b/2 - a_0$, and for $t \ge 2$

$$
h_t \le \frac{2b}{t - 1 + \frac{2b}{h_1} + \sum_{k=1}^{t-1}
  \Big(\frac{2a_k}{h_1} + \big(\frac{a_k}{h_1}\big)^2\Big)} .
$$
```

The tangent line gives $h_1 \le b/2 - a_0$. Since $h_k \le h_1 \le b/2$, the step from $k = 1$ on
forces $h_k + a_k \le b$, where $\rho$ is the quadratic $(h_k + a_k)^2/(2b)$. Then
$1/h_{k+1} - 1/h_k \ge (1 + 2a_k/h_1 + (a_k/h_1)^2)/(2b)$, and the reciprocals telescope. The extra
terms $a_k$ are the partial gaps of blocks activated more than once in a window; they only help.

:::{note}
**Differences from the paper.**
- The blocks are real inner product spaces, and the product is their Hilbert sum `PiLp 2`. The
  partial gaps are defined as suprema over the blocks; for compact blocks these equal the values at
  oracle answers used in the paper.
- Lemma 1.1 is stated for bounded blocks and a convex $f$ with gradient $g$ at $z$, and in the form
  "$G_J(z) \ge f(z) - f(y)$ for all $y$ agreeing with $z$ outside $J$", which is the paper's bound
  by the minimum without assuming it is attained.
- The joint convexity of $\rho$ from Fact 1.2 is not stated; subadditivity is proved directly.
- In Lemma 1.3 the case $h_1 = 0$ is included, with $2b/h_1$ read as $0$.
:::

## Coverage

This entry currently covers Lemma 1.1, Fact 1.2 without joint convexity, Lemmas 1.2 and 1.3 and
Examples 1.1 and 1.2. Not covered yet are the progress estimate of Lemma 1.4 and the convergence
results of Sections 2 and 3.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/BlockFW/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/frank-wolfe-block-iterative.md
```
