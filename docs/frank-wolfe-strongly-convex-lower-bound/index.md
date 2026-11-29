---
title: Lower bounds for Frank–Wolfe on strongly convex sets
numbering:
  headings: false
---

```{include} ../_generated/provenance/frank-wolfe-strongly-convex-lower-bound.md
```

:::{note}
This entry formalizes results of the paper *Lower bounds for Frank–Wolfe on strongly convex sets* by
Jannis Halbey, Daniel Deza, Max Zimmer, Christophe Roux, Bartolomeo Stellato and Sebastian Pokutta
[@halbey2026lower]: the dynamics of Frank–Wolfe with exact line search on the projection onto the
Euclidean unit ball (Lemma 1, Propositions 2–5), the forward dynamics of residuals and contraction
factors (Definition 7, Lemmas 8 and 9); numbers refer to the arXiv version.
:::

On strongly convex sets, Frank–Wolfe converges at the rate $O(1/\sqrt{\varepsilon})$ uniformly, and
linearly if the optimum lies in the interior or the gradient stays away from zero. The paper shows
that the uniform rate cannot be improved, on the simplest possible instance: projecting a point $p$
of the unit sphere onto the Euclidean unit ball. Objective and set are smooth and strongly convex,
with matching constants, and yet Frank–Wolfe with exact line search can need
$\Omega(1/\sqrt{\varepsilon})$ iterations.

## The model problem

Let $H$ be a real inner product space, $p \in H$ with $\|p\| = 1$, and minimize $f(x) = \|x - p\|^2$
over $B = \{x : \|x\| \le 1\}$. Runs are Frank–Wolfe runs with exact line search, the setting of the
[curvature entry](../frank-wolfe-curvature-lower-bounds/index.md); on this quadratic objective exact
line search and short steps coincide.

```{prf:definition} The model problem
:label: def-frank-wolfe-strongly-convex-lower-bound-objective
:nonumber:

The objective is $f(x) = \|x - p\|^2$, minimized over the unit ball.
```

```{prf:definition} The oracle of the ball
:label: def-frank-wolfe-strongly-convex-lower-bound-lmo
:nonumber:

For $x \ne p$, the oracle vertex is $v(x) = -(x - p)/\|x - p\|$.
```

```{prf:lemma} The oracle of the ball
:label: lem-frank-wolfe-strongly-convex-lower-bound-lmo
:nonumber:

For $x \ne p$, $v(x)$ is the unique minimizer of $\langle x - p, \cdot \rangle$ over the unit ball.
```

```{prf:lemma} Invariant subspace
:label: lem-frank-wolfe-strongly-convex-lower-bound-subspace
:enumerator: 1

The iterates of every Frank–Wolfe run on the model problem, with any step sizes, lie in the span of
$p$ and $x_0$ until they reach $p$.
```

```{prf:proposition} Two-step termination
:label: prop-frank-wolfe-strongly-convex-lower-bound-two-step
:enumerator: 2

From every starting point $x_0 \ne p$ in the ball, the step sizes $\gamma_0 = r_0/(r_0 + 1)$ and
$\gamma_1 = 1$ reach $p$ in two iterations.
```

The first step lands on $p/(1 + r_0)$, collinear with $p$, where the oracle returns $p$ itself. So
any lower bound on this problem needs a step-size rule.

## One step with exact line search

Write $r = \|x_t - p\|$ for the residual and $\theta = \langle x_t - p, p \rangle / r \in [-1, 1]$
for the cosine of the angle at $p$.

```{prf:lemma} One exact step
:label: lem-frank-wolfe-strongly-convex-lower-bound-step
:nonumber:

For $x_t \ne p$, let $D = (1 + r)^2 + 2(1 + r)\theta + 1$. Then $D \gt 0$, the step size is
$\gamma_t = r(1 + r + \theta)/D$, and

$$
\|x_{t+1} - p\|^2 = \frac{r^2 (1 - \theta^2)}{D}, \qquad
\langle x_{t+1} - p, p \rangle = -\frac{1 + r}{r} \|x_{t+1} - p\|^2 .
$$
```

Along the direction $d = v(x_t) - x_t$, the objective is the quadratic
$r^2 - 2\gamma r(1 + r + \theta) + \gamma^2 D$ with $D = \|d\|^2 \ge r^2$. Its minimizer lies in
$(0, 1]$ because $(2 + r)(1 + \theta) \ge 0$, and exact line search must take it, because the
quadratic exceeds its minimum by $D(\gamma - \gamma^\star)^2$.

```{prf:proposition} The upper bound
:label: prop-frank-wolfe-strongly-convex-lower-bound-upper
:enumerator: 3

Along every run, $r_{t+1} \le r_t/(1 + r_t)$, hence
$f(x_t) - f(p) = r_t^2 \le (r_0/(1 + t r_0))^2 = 1/(t + 1/r_0)^2$.
```

By Cauchy–Schwarz, $\frac{1 + r_t}{r_t} r_{t+1}^2 = |\langle x_{t+1} - p, p \rangle| \le r_{t+1}$.
This is the uniform rate $O(1/\sqrt{\varepsilon})$ of Garber and Hazan on this instance.

## The forward dynamics

Eliminating the angle, the residual $r_t$ and the contraction factor $s_t = r_{t+1}/r_t$ determine
the next contraction factor.

```{prf:definition} Forward dynamics
:label: def-frank-wolfe-strongly-convex-lower-bound-forward
:enumerator: 7

The forward dynamics are
$F(r, s) = \left(rs, \sqrt{\frac{1 - (1+r)^2 s^2}{2 - 2s - (2+r) r s^2}}\right)$.
```

```{prf:definition} The domain M
:label: def-frank-wolfe-strongly-convex-lower-bound-domain
:nonumber:

$M$ consists of the pairs with $0 \lt r \le 1$, $0 \le s \le 1/(1 + r)$, or with $1 \lt r \le 2$,
$0 \le s \le \sqrt{(2 - r)/4}$.
```

```{prf:proposition} Forward dynamics
:label: prop-frank-wolfe-strongly-convex-lower-bound-forward
:enumerator: 4

Along every run, if $x_t$ and $x_{t+1}$ differ from $p$, then $F(r_t, s_t) = (r_{t+1}, s_{t+1})$.
```

The step from $x_t$ gives $\theta_{t+1} = -(1 + r_t) s_t$. Inserting it into the closed form of the
step from $x_{t+1}$, with $r_{t+1} = r_t s_t$, turns $1 - \theta_{t+1}^2$ into
$1 - (1 + r_t)^2 s_t^2$ and $D$ into $2 - 2s_t - (2 + r_t) r_t s_t^2$.

```{prf:proposition} Jump characterization
:label: prop-frank-wolfe-strongly-convex-lower-bound-jump
:enumerator: 5

If $s_{t+1} \lt 1/2$, then $s_t \gt 1/(1 + r_t)^2$; if moreover $r_t \lt \sqrt 2 - 1$, then
$s_t \gt s_{t+1}$.
```

So fast progress comes in jumps that need a slow step before them, which motivates the search for
trajectories with increasing contraction factors.

```{prf:lemma} The forward dynamics preserve M
:label: lem-frank-wolfe-strongly-convex-lower-bound-well-defined
:enumerator: 8

On $M$ the radicand of $F$ is nonnegative with a positive denominator, and $F$ maps the points of
$M$ with $s \gt 0$ into $M$.
```

The denominator decreases in $s$ to $r^2/(1 + r)^2$ at $s = 1/(1 + r)$, and the bound
$s_+ \le 1/(1 + r_+)$ is the perfect square
$(2 - 2s - (2+r)rs^2) - (1 + rs)^2 (1 - (1+r)^2 s^2) = (1 - (1+r)s(1+rs))^2$.

```{prf:lemma} Reconstruction
:label: lem-frank-wolfe-strongly-convex-lower-bound-reconstruction
:enumerator: 9

In a space with orthonormal $p, q$, every $(r, s) \in M$ is realized: there is $x$ in the ball with
$\|x - p\| = r$ such that every run from $x$ has $\|x_1 - p\| = sr$.
```

Take $\theta = -s^2(1+r) - \sqrt{(1 - s^2)(1 - s^2(1+r)^2)}$, a root of $s^2 D = 1 - \theta^2$, and
$x = p + r(\theta p + \sqrt{1 - \theta^2}\, q)$. Then $\theta \ge -1$ by the inequality of
arithmetic and geometric means twice, and $\theta \le -r/2$, that is, $x$ lies in the ball. If
$s^2(1 + r) \lt r/2$, this follows from the identity
$(1 - s^2)(1 - s^2(1+r)^2) - (r/2 - s^2(1+r))^2 = 1 - r^2/4 - s^2(2 + r)$, which is nonnegative on
$M$.

:::{admonition} Errata
:class: warning

Lemma 8 claims that $F$ maps $M$ to $M$, and its proof states $r_+ = rs \gt 0$. For $s = 0$, where
the iterate has reached $p$, $F(r, 0) = (0, 1/\sqrt 2)$ is not in $M$. The statement holds for the
points with $s \gt 0$, which is what is formalized; the lower bound only uses such points.
:::

:::{note}
**Differences from the paper.**

- The setting is a real inner product space; Lemma 9 needs an orthonormal pair $p, q$, that is,
  dimension at least two. Runs are the Frank–Wolfe runs with exact line search of the curvature
  entry, with any oracle answers; the oracle of the ball is unique away from $p$.
- Lemma 1 is stated for runs with any step sizes until $p$ is reached, where the paper stops the
  algorithm.
- Proposition 3 is stated as $r_{t+1} \le r_t/(1 + r_t)$ together with the bound
  $r_t \le r_0/(1 + t r_0)$, which also holds once the run has reached $p$; Proposition 4 is stated
  as $F(r_t, s_t) = (r_{t+1}, s_{t+1})$.
- Lemma 9 is stated for every run from the reconstructed point.
:::

## Coverage

This entry covers Lemma 1, Propositions 2–5, Definition 7 and Lemmas 8 and 9, together with the
closed form of one exact step. Not covered yet are the backward dynamics and the lower bound
(Definition 10, Lemmas 11–15, Theorem 6, Corollaries 16 and 17), the monotonicity threshold, the
grid and bisection searches, and the experiments.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/FWStrongConvexLB/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/frank-wolfe-strongly-convex-lower-bound.md
```
