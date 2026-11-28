---
title: "Curvature-dependent lower bounds for Frank–Wolfe"
numbering:
  headings: false
---

```{include} ../_generated/provenance/frank-wolfe-curvature-lower-bounds.md
```

:::{note}
This entry formalizes results of the paper *Curvature-Dependent Lower Bounds for Frank-Wolfe* by
Jannis Halbey, Christophe Roux and Sebastian Pokutta [@halbey2026curvature], currently the setting
of its lower bounds: the linear minimization oracle of $\ell^p$-balls (Lemma 6), confinement to a
plane (Proposition 3), one step in closed form (Proposition 7 and Corollary 8), the slow
initialization (Lemma 11), the power transform (Proposition 15) and the objective of Theorem 5;
numbers refer to the arXiv version.
:::

Frank–Wolfe converges at the rate $O(1/T)$ for smooth convex objectives over compact convex sets.
Over $p$-uniformly convex sets with a strongly convex objective, or one with a Hölderian error
bound, it accelerates to $O(T^{-p/(p-1)})$; see [Frank–Wolfe over uniformly convex
sets](../frank-wolfe-uniformly-convex-sets/index.md). The paper shows that for every $p \ge 3$ this
rate is tight, on the simplest possible instance: projecting $e_1$ onto the unit $\ell^p$-ball. The
lower bound is not a worst case over high-dimensional instances but one fixed problem in the plane
and one explicit starting point, from which Frank–Wolfe with exact line search converges no faster
than $T^{-p/(p-1)}$.

## The model problem

```{prf:definition} The model problem
:label: def-frank-wolfe-curvature-lower-bounds-model
:nonumber:

For $p \ge 1$, the unit ball of the $\ell^p$ norm in $\mathbb{R}^{n+2}$ is
$B_p = \{x : \sum_i |x_i|^p \le 1\}$. The objective $f(x) = \|x - e_1\|^2$, with the Euclidean norm,
projects $e_1$ onto $B_p$.
```

```{prf:proposition} The model problem
:label: prop-frank-wolfe-curvature-lower-bounds-model
:nonumber:

The objective $f$ is $2$-smooth and $2$-strongly convex, and $e_1$ is its unique minimizer over
$B_p$.
```

The derivative of $f$ at $x$ is $2\langle x - e_1, \cdot\rangle$, and for $a + b = 1$ the identity
$\|aX + bY\|^2 = a\|X\|^2 + b\|Y\|^2 - ab\|X - Y\|^2$ is strong convexity with constant $2$.

```{prf:proposition} $\ell^p$-balls are uniformly convex
:label: prop-frank-wolfe-curvature-lower-bounds-uniformly-convex
:nonumber:

For $p \ge 2$, $B_p \subset \mathbb{R}^d$ is $(\alpha, p)$-uniformly convex for the Euclidean norm
with $\alpha = 2^{1-p}(d+1)^{1-p/2}/p$: for $x, y \in B_p$, $\eta \in [0, 1]$ and $\|z\| = 1$, the
point $\eta x + (1-\eta) y + \eta(1-\eta)\alpha\|x - y\|^p z$ lies in $B_p$.
```

Clarkson's inequality $|(a+b)/2|^p + |(a-b)/2|^p \le (|a|^p + |b|^p)/2$ bounds the midpoint gap of
$t \mapsto |t|^p$ from below by $2^{-p}|a - b|^p$. Splitting a convex combination through the
midpoint turns this into the gap $2^{1-p}\eta(1-\eta)|a - b|^p$, and summed over the coordinates the
combination $m$ has $\sum_i |m_i|^p \le 1 - \delta$. By Minkowski's inequality and
$(1 - \delta)^{1/p} \le 1 - \delta/p$, a step of length $\delta/p$ in a direction of Euclidean
length one stays in $B_p$. Jensen's inequality compares $\sum_i |a_i|^p$ with $\|a\|^p$.

## Frank–Wolfe with exact line search

```{prf:definition} Frank–Wolfe with exact line search (Algorithm 1)
:label: def-frank-wolfe-curvature-lower-bounds-els
:nonumber:

A run on the feasible set $C$ consists of iterates $x_t$, atoms $v_t \in C$ that minimize
$\langle \nabla f(x_t), \cdot\rangle$ over $C$, and step sizes $\gamma_t \in [0, 1]$ that minimize
$f(x_t + \gamma(v_t - x_t))$ over $\gamma \in [0, 1]$, with $x_0 \in C$ and
$x_{t+1} = x_t + \gamma_t(v_t - x_t)$. Ties may be broken arbitrarily.
```

```{prf:definition} The vertex of Lemma 6
:label: def-frank-wolfe-curvature-lower-bounds-lmo-vertex
:nonumber:

For $p > 1$, $q = p/(p-1)$ and $g \in \mathbb{R}^d$, the vertex $v(g)$ has the coordinates
$v(g)_i = -\operatorname{sign}(g_i)\,|g_i|^{q-1}/\|g\|_q^{q-1}$.
```

```{prf:lemma} The linear minimization oracle of $B_p$
:label: lem-frank-wolfe-curvature-lower-bounds-lmo
:enumerator: 6

For $p > 1$ and $g \neq 0$, the vertex $v(g)$ lies in $B_p$, attains
$\langle g, v(g)\rangle = -\|g\|_q$, and is the unique minimizer of $\langle g, \cdot\rangle$ over
$B_p$.
```

Hölder's inequality gives $\langle g, w\rangle \ge -\|g\|_q\|w\|_p \ge -\|g\|_q$ on $B_p$, and
$(q-1)p = q$ shows that $v(g)$ lies on the unit sphere of $\ell^p$ and attains the bound. The
midpoint of two minimizers is a minimizer. If they differed, strict convexity of $t \mapsto |t|^p$
would put the midpoint in the interior of $B_p$, where scaling it up decreases
$\langle g, \cdot\rangle$ further.

```{prf:proposition} Confinement
:label: prop-frank-wolfe-curvature-lower-bounds-confinement
:enumerator: 3

For $p > 1$, every run of Frank–Wolfe with exact line search for the model problem that starts in
the plane spanned by $e_1$ and $e_2$ stays in this plane.
```

Away from $e_1$, the atom is the vertex of Lemma 6 for the gradient $2(x_t - e_1)$, and it has the
support of the gradient. At $e_1$ the gradient vanishes and every point of $B_p$ is an atom, but
exact line search does not move.

```{prf:proposition} Short steps
:label: prop-frank-wolfe-curvature-lower-bounds-short-step
:nonumber:

For $x \neq v$ with $\langle \nabla f(x), x - v\rangle \ge 0$, the short step
$\min\{1, \langle \nabla f(x), x - v\rangle/(2\|x - v\|^2)\}$, with the smoothness constant $2$, is
the unique minimizer of $f$ on the segment from $x$ to $v$. So Frank–Wolfe with short steps and with
exact line search run identically for the model problem.
```

On the segment, $f$ is the quadratic $f(x) + s\langle \nabla f(x), v - x\rangle + s^2\|v - x\|^2$,
whose curvature is exactly the smoothness constant: the objective is isotropic.

## One step in the plane

In the plane, write $x = (1 - u)e_1 + we_2$ with $u > 0$, and let $q = p/(p-1)$,
$M = (u^q + |w|^q)^{1/q}$, $v_1 = u^{q-1}/M^{q-1}$,
$v_2 = -\operatorname{sign}(w)\,|w|^{q-1}/M^{q-1}$, $d_1 = v_1 - 1 + u$, $d_2 = v_2 - w$ and
$\gamma_\star = (M - u + u^2 + w^2)/(d_1^2 + d_2^2)$.

```{prf:proposition} One step in closed form
:label: prop-frank-wolfe-curvature-lower-bounds-one-step
:enumerator: 7

Let $p > 1$ and $u > 0$. The atom at $(1 - u)e_1 + we_2$ is $v_1e_1 + v_2e_2$,
$ud_1 - wd_2 = M - u + u^2 + w^2$, and $\gamma_\star > 0$. If $\gamma_\star \le 1$, every exact line
search step from this point has the step size $\gamma_\star$ and moves to $(1 - u')e_1 + w'e_2$ with
$u' = u - \gamma_\star d_1$ and $w' = w + \gamma_\star d_2$.
```

The gradient is $(-2u, 2w)$ with $\|\cdot\|_q = 2M$, so Lemma 6 gives the atom, and
$uv_1 - wv_2 = (u^q + |w|^q)/M^{q-1} = M$. The step size is the short step, which on the segment is
$(ud_1 - wd_2)/(d_1^2 + d_2^2)$.

```{prf:corollary} The ratio identity
:label: cor-frank-wolfe-curvature-lower-bounds-ratio
:enumerator: 8

For $p > 1$, $u > 0$ and $w \neq 0$, the number $P = |w|(1 - v_1) + u|v_2|$ is positive,
$u' = |d_2|P/(d_1^2 + d_2^2)$ and $|w'| = |d_1|P/(d_1^2 + d_2^2)$. In particular $w' \neq 0$ if
$d_1 \neq 0$, and $|w'|/u' = |d_1|/|d_2|$.
```

Write $w = s|w|$ with $s = \pm 1$. Then $v_1 \lt 1$, $v_2 = -s|v_2|$, $wd_1 + ud_2 = -sP$ and
$d_2 = -s|d_2|$, and the closed form of $\gamma_\star$ gives $u' = d_2(wd_1 + ud_2)/(d_1^2 + d_2^2)$
and $w' = d_1(wd_1 + ud_2)/(d_1^2 + d_2^2)$.

## The slow start

In the scaled variable $y = |w|/u^{1+\alpha}$ with $\alpha = (p-1)/p$, one step maps $y$ to
$\Phi(u, y) = F(y) + uG(y) + O(u^\kappa)$, where $F(y) = y^{-(q-1)} - y/p$ and $\kappa = 2\alpha$
(Lemma 9). The fixed point of $F$ is $C_p = (p/(p+1))^{1/q}$, and the fixed points of
$\Phi(u, \cdot)$ form a slow curve $y^*(u) = C_p + D_pu + O(u^\kappa)$ (Proposition 10). The paper
starts on its first-order approximation.

```{prf:definition} The slow initialization
:label: def-frank-wolfe-curvature-lower-bounds-slow-start
:nonumber:

For $u_0 > 0$, $x_0 = (1 - u_0)e_1 + (C_p + D_pu_0)\,u_0^{1+\alpha}e_2$ with
$C_p = (p/(p+1))^{1/q}$, $D_p = C_p(p-1)(3p+1)/(2p(p+1)^2)$ and $\alpha = (p-1)/p$.
```

```{prf:lemma} The slow start is feasible
:label: lem-frank-wolfe-curvature-lower-bounds-slow-start
:enumerator: 11

For $p > 1$ there is $u_{\mathrm{feas}} > 0$ such that $x_0$ lies in the interior of $B_p$ for all
$u_0 \in (0, u_{\mathrm{feas}}]$.
```

For $u_0 \le 1$, $(1 - u_0)^p \le 1 - u_0$, while the second coordinate contributes at most
$Ku_0^{2p-1}$ with $K = (|C_p| + |D_p|)^p$. This is less than $u_0$ once $Ku_0^{2p-2} \lt 1$.

## Hölderian error bounds

The lower bound transfers to objectives with a Hölderian error bound by a power transform.

```{prf:definition} The objective of Theorem 5
:label: def-frank-wolfe-curvature-lower-bounds-heb-objective
:nonumber:

For $\mu > 0$ and $\theta \in (0, 1/2]$,
$g(x) = \mu^{-1/\theta}\|x - e_1\|^{1/\theta} = \mu^{-1/\theta} f(x)^{1/(2\theta)}$.
```

```{prf:proposition} The power transform
:label: prop-frank-wolfe-curvature-lower-bounds-power
:enumerator: 15

For $\mu > 0$ and $\theta \in (0, 1/2]$, on every feasible set, a sequence is a run of Frank–Wolfe
with exact line search for $g$ if and only if it is one for $f$.
```

With $r = 1/(2\theta) \ge 1$, the derivative of $g$ is $\mu^{-1/\theta}rf^{r-1}$ times that of $f$.
This factor is positive away from $e_1$, where the derivative of $f$ vanishes, so both objectives
have the same atoms. Since $s \mapsto s^r$ increases on $[0, \infty)$, they have the same exact line
search steps.

```{prf:proposition} The objective of Theorem 5
:label: prop-frank-wolfe-curvature-lower-bounds-heb
:nonumber:

For $p \ge 1$, $\mu > 0$ and $\theta \in (0, 1/2]$, $g$ has the unique minimizer $e_1$ over $B_p$
and satisfies the $(\mu, \theta)$-Hölderian error bound, with equality:
$\|x - e_1\| = \mu(g(x) - g(e_1))^\theta$.
```

## The lower bounds

Theorem 4 states that for every $p \ge 3$, Frank–Wolfe with exact line search from the slow start
satisfies $f(x_T) - f(e_1) \sim ((p+1)/p)^2 (p/(4(p-1)))^{p/(p-1)} T^{-p/(p-1)}$, and Theorem 5
transfers this through the power transform to $g(x_T) - g(e_1) \sim c\, T^{-p/(2\theta(p-1))}$. The
proof tracks the slow curve: $\Phi(u, \cdot)$ contracts near $y^*(u)$ (Lemma 12; for $p = 3$ only at
the rate $1 - cu$), so $|y_t - y^*(u_t)| = O(u_t^\kappa)$ along the run (Proposition 13). The exact
decrease of the line search then gives $1 - r_{t+1}/r_t = 2C_p^2 r_t^\kappa(1 + o(1))$ for
$r_t = \|x_t - e_1\|$ (Proposition 14), and $h_t^{-\alpha}$ grows linearly in $t$.

:::{note}
**Differences from the paper.**
- The setting is $\mathbb{R}^{n+2}$ with the Euclidean norm, for every $n \ge 0$; the paper works in
  $\mathbb{R}^2$ after Proposition 3. Runs may break ties arbitrarily.
- The uniform convexity of $\ell^p$-balls, which the paper cites, is proved, with an explicit
  constant.
- Proposition 7 is stated for steps with $\gamma_\star \le 1$, the case the paper uses (Proposition
  13); the paper leaves the clipping of the step size to $[0, 1]$ implicit.
- Lemma 11 is stated for every $p > 1$, and Proposition 15 for every feasible set.
:::

## Coverage

This entry covers Lemma 6, Propositions 3, 7 and 15, Corollary 8, Lemma 11, the model problem, short
steps, the uniform convexity of $\ell^p$-balls and the objective of Theorem 5. Not covered yet are
the asymptotic analysis (Lemmas 9 and 12, Propositions 10, 13 and 14) and Theorems 4 and 5.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/FWCurvatureLB/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/frank-wolfe-curvature-lower-bounds.md
```
