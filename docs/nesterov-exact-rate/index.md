---
title: The exact worst-case asymptotic rate of Nesterov acceleration
numbering:
  headings: false
---

```{include} ../_generated/provenance/nesterov-exact-rate.md
```

The worst strongly convex quadratic can miss the worst rate of standard
Nesterov acceleration. The iterates on a nonquadratic objective can rotate toward
the minimizer and shrink more slowly, indefinitely on **one fixed function**. This
entry formalizes the exact squared-distance theorem and the common-circle reduction
of @pokutta2026exact, not every corollary or computational example in that paper.

## What is being measured?

Let $f:\mathbb R^d\to\mathbb R$ be differentiable and $1$-strongly convex with
$\kappa$-Lipschitz gradient, where $d\ge1$ and $\kappa\ge1$. Write $x_\star$ for its
minimizer. With $x_{-1}=x_0\ne x_\star$, run

$$
\beta=\frac{\sqrt\kappa-1}{\sqrt\kappa+1},\qquad
y_t=x_t+\beta(x_t-x_{t-1}),\qquad
x_{t+1}=y_t-\kappa^{-1}\nabla f(y_t).
$$

An instance $a$ specifies the dimension, objective and initial point. Set
$R_t(a)=\|x_t-x_\star\|^2/\|x_0-x_\star\|^2$. The two orders are

$$
\rho_{\rm fix}(\kappa)=\sup_a\limsup_{t\to\infty} R_t(a)^{1/t},\qquad
\rho_{\rm hor}(\kappa)=\limsup_{t\to\infty}\left(\sup_a R_t(a)\right)^{1/t}.
$$

The second can choose a different instance for each horizon. Neither measures
runtime or a finite-iteration error ratio.

## A disk problem with all cycle inequalities

```{prf:definition} The disk optimum
:label: def-nesterov-exact-rate-disk
:nonumber:

Write $s=\sqrt\kappa$, $\alpha=1-1/s$, and $D_s=\{z: |z|^2\le\alpha\}$.
For a finite closed walk $\gamma=(i_0,\ldots,i_m=i_0)$ of nonnegative iteration
indices with $m\ge1$, put

$$
C_\gamma(z)=-\operatorname{Re}\!\left[(\bar z-\alpha)^2
\sum_{j=0}^{m-1} z^{i_j+2}(\bar z^{i_j}-\bar z^{i_{j+1}})\right].
$$

The value $q_\star(s)$ is the supremum of $J(\mu)=\int |z|^2\,d\mu$ over
probability measures on $D_s$ satisfying $\int C_\gamma\,d\mu\ge0$ for every
$\gamma$. The value is defined independently of either worst-case rate.
At $s=1$ we use the same polynomial costs on $D_1=\{0\}$, so $q_\star(1)=0$.
```

On a circle with $0<q<1$, set $z=\sqrt q\,e^{i\theta}$ and
$d_s(z)=-(s^2-1)(z-\alpha)^2/z^2$. For a probability measure $\nu$ on
$[0,\pi]$, let $\bar c_{ij}(\nu)$ be the average of
$\operatorname{Re}[\overline{d_s(z)}z^i(\bar z^i-\bar z^j)]$ under $\nu$.
The angular feasibility test at $q$ asks for one such $\nu$ and one scalar
$\varphi_0$ with
$-\bar c_{t0}(\nu)\le(1-q^t)\varphi_0\le\bar c_{0t}(\nu)$ for every $t\ge1$.

```{prf:proposition} Common-circle reduction
:label: prop-nesterov-exact-rate-circle
:enumerator: 3.2

For $s>1$ the disk maximum exists, and every maximizer is supported on
$|z|^2=q_\star(s)$. For each $0<q<1$, feasibility on the disk restricted
to $|z|^2=q$ is equivalent to angular interpolation feasibility at $q$, with
all lags imposed. The disk value is therefore the largest such angular factor
and satisfies $(1-1/s)^2\le q_\star(s)\le1-1/s$.
```

```{prf:proof} of [](#prop-nesterov-exact-rate-circle)
:nonumber:

The feasible measures form a nonempty weakly compact set. The quadratic atom
$\delta_\alpha$ gives a positive objective for $s>1$. Shifting every index of
a cycle by one multiplies its cost by $|z|^2$. Thus weighting by $|z|^2/J(\mu)$
preserves feasibility when $J(\mu)>0$. The objective increases by
$\operatorname{Var}_\mu(|z|^2)/J(\mu)$, forcing the squared radius to be constant
on the support of every optimizer. On each nonzero circle, lifting angles to
complex modes and folding the lower half by conjugation identify the cycle
constraints up to a positive factor. The all-cycle and all-lag formulations
are equivalent.
```

For a concrete two-atom illustration, mix the quadratic atom with the
paper's optimal mode at $\kappa=10$. The same-radius option instead uses the
optimal mode and its conjugate. Different angles do not make the radial
variance positive if their radii agree.

```{anywidget} ./widgets/nag.mjs
:css: ./widgets/nag.css
{"demo":"tilt","mass":30,"step":0,"sameCircle":false}
```

## The disk value is the true worst-case rate

```{prf:theorem} Exact asymptotic rate
:label: thm-nesterov-exact-rate-main
:enumerator: 4.1

For every $\kappa>1$, the two factors satisfy
$\rho_{\rm fix}(\kappa)=\rho_{\rm hor}(\kappa)=q_\star(\sqrt\kappa)$.
One fixed finite-dimensional instance with the standard initialization
has persistent factor $q_\star(\sqrt\kappa)$. The bracket is
$(1-1/\sqrt\kappa)^2\le q_\star(\sqrt\kappa)\le1-1/\sqrt\kappa$.
The Lean statement also covers the degenerate case $\kappa=1$: both rates
and the disk value are zero.
```

```{prf:corollary} The limit at condition number one
:label: cor-nesterov-exact-rate-one
:nonumber:

The factor $q_\star(\sqrt\kappa)$ tends to zero as $\kappa\downarrow1$.
```

```{prf:corollary} The limit at large condition number
:label: cor-nesterov-exact-rate-infinity
:nonumber:

The factor $q_\star(\sqrt\kappa)$ tends to one as $\kappa\to\infty$.
```

```{prf:proposition} Uniform estimate at each strict factor
:label: prop-nesterov-exact-rate-strict
:nonumber:

For $\kappa>1$ and $q_\star(\sqrt\kappa)<q<1$, there is a finite $C\ge1$,
depending only on $\kappa$ and $q$, such that $R_t(a)\le Cq^t$ for every
instance $a$ and time $t\ge0$. It is not an estimate at $q=q_\star$.
```

```{prf:proof} of [](#thm-nesterov-exact-rate-main), [](#cor-nesterov-exact-rate-one), [](#cor-nesterov-exact-rate-infinity) and [](#prop-nesterov-exact-rate-strict)
:nonumber:

Above the quadratic factor, an analytic limiting separator forces an optimal
angular measure to have finite support. Its modes give interpolation data for
one objective on an infinite trajectory. A decaying scalar coordinate makes
the prescribed tail compatible with the standard start. If the angular
optimum equals the quadratic factor, a scalar quadratic suffices.

At a strictly larger trial factor, a finite combination of cycle constraints
separates all angles uniformly. Every trajectory in the class satisfies the
corresponding interpolation inequalities. The rescaled recurrence and finite
induction give the uniform bound; taking roots and letting the trial factor
approach the optimum proves the upper bound for both rate orders. The bracket
implies the two endpoint limits. At $\kappa=1$ one step reaches the minimizer.
```

The Lean proof of the upper bound uses a proved Fourier estimate and finite
induction rather than importing a strict-IQC theorem. Its scalar initialization
coordinate decays faster than the prescribed modes; the paper presents a
coordinate that becomes zero after two steps.

## See the one- and two-mode examples

In the paper's examples, one planar spiral suffices at $\kappa=10$, while the
optimal angular measure at $\kappa=100$ needs two distinct angles. The widget
shows the two orthogonal planes separately. Scrub the tail step and remove the
common contraction to see each rotation. The normalized tail starts at $x_1$;
the display does not reconstruct the objective or its cold-start prefix.

```{anywidget} ./widgets/nag.mjs
:css: ./widgets/nag.css
{"demo":"spirals","kappa":10,"step":26,"rescaled":false}
```

The rounded values illustrate the paper's separately certified examples:
$q_{10}\approx0.5644233$ and $q_{100}\approx0.8598998$. The JavaScript is not
part of the formal verification. The physical tail weights at $\kappa=100$
are converted from the paper's transformed-gradient weights, not read as
iterate energies directly.

## Lean entry point

`Lemmata.NesterovExactRate.Statement` defines the run, the two rate orders and
both optimization problems independently of the proofs. The statements used by
`Lemmata.NesterovExactRate.Main` are collected here for comparison with the prose.

```{literalinclude} ../../lean/Lemmata/NesterovExactRate/Statement.lean
:language: lean
:start-after: -- DOCS_BEGIN_STATEMENT
:end-before: -- DOCS_END_STATEMENT
```

```{literalinclude} ../../lean/Lemmata/NesterovExactRate/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/nesterov-exact-rate.md
```
