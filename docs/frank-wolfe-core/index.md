---
title: "Frank–Wolfe: the core"
numbering:
  headings: false
---

```{include} ../_generated/provenance/frank-wolfe-core.md
```

This entry defines the objects of the Frank–Wolfe algorithm once, for all Frank–Wolfe entries of
the archive: the linear minimization oracle, the Frank–Wolfe step and its iterates, the usual
step-size rules, the Frank–Wolfe gap and the standard assumptions. It also proves the basic facts
that every analysis of the method starts from. Entries import these definitions instead of
restating them. [Frank–Wolfe beyond 1/t under local dual sharpness](../frank-wolfe-local-dual-sharpness/index.md)
is the first entry built on it.

The results are classical [@frank1956algorithm; @levitin1966constrained; @jaggi2013revisiting];
@braun2025conditional is a detailed introduction. The setting is a real normed space, so that
the definitions also cover non-Euclidean norms, and derivatives are continuous linear
functionals. A second, equivalent set of definitions uses inner products and gradients for
Hilbert spaces; the two are related through the Riesz isometry.

## The algorithm

```{prf:definition} Linear minimization oracle
:label: def-frank-wolfe-core-lmo
:nonumber:

Let $C$ be a subset of a real normed space $E$. A *linear minimization oracle* for $C$ is a rule
$\mathrm{lmo}$ that returns, for every continuous linear functional $g$, a point
$\mathrm{lmo}(g) \in \operatorname{argmin}_{y \in C} g(y)$. When there are several minimizers,
the rule selects one of them; any rule is allowed, but it is fixed.
```

```{prf:definition} The Frank–Wolfe algorithm
:label: def-frank-wolfe-core-fw
:nonumber:

For an objective $f$ with derivative $f'$ and a start $x_0 \in C$, Frank–Wolfe takes the atom
$v_t = \mathrm{lmo}(f'(x_t))$ and moves toward it, $x_{t+1} = x_t + \gamma_t (v_t - x_t)$. The step
size is $\gamma_t = \ell/(t + \ell)$ (*open loop*, classically $\ell = 2$), or the *short step*
$\gamma_t = \min\{f'(x_t)(x_t - v_t)/(L\|v_t - x_t\|^2), 1\}$ (and $0$ if $v_t = x_t$), or
*exact line search*, a fixed rule choosing a minimizer of $f$ on the segment.
```

```{prf:definition} Frank–Wolfe gap
:label: def-frank-wolfe-core-gap
:nonumber:

The *Frank–Wolfe gap* of $f$ at $x$ is $\max_{v \in C} f'(x)(x - v)$.
```

```{prf:definition} Smoothness
:label: def-frank-wolfe-core-smooth
:nonumber:

$f$ is *$L$-smooth* if it is differentiable and its derivative is $L$-Lipschitz in the operator
norm: $\|f'(x) - f'(y)\| \le L \|x - y\|$.
```

```{prf:definition} Standing assumptions
:label: def-frank-wolfe-core-setting
:nonumber:

$C$ is compact and convex with linear minimization oracle $\mathrm{lmo}$, and $f$ is convex and
$L$-smooth with $L > 0$.
```

```{prf:definition} Uniformly convex sets
:label: def-frank-wolfe-core-uc
:nonumber:

For $\alpha > 0$ and $q \ge 2$, the set $C$ is *$(\alpha, q)$-uniformly convex* if
$\lambda x + (1-\lambda) y + \lambda (1-\lambda)\, \alpha \|x - y\|^q z \in C$ for all
$x, y \in C$, $\lambda \in [0, 1]$ and unit vectors $z$.
```

In a Hilbert space the oracle may instead answer gradient vectors, and the step uses $\nabla f$;
these are the objects of `HilbertDefs.lean`.

```{prf:definition} The Frank–Wolfe algorithm in a Hilbert space
:label: def-frank-wolfe-core-hilbert-fw
:nonumber:

With an oracle $\mathrm{lmo}$ on vectors, $x_{t+1} = x_t + \gamma_t (\mathrm{lmo}(\nabla f(x_t)) - x_t)$.
It is the algorithm above for the oracle $g \mapsto \mathrm{lmo}(\nabla_g)$, where $\nabla_g$ is
the vector representing $g$.
```

## Basic results

```{prf:lemma} The gap inequalities
:label: lem-frank-wolfe-core-gaps
:nonumber:

Let $C$ be compact, $f$ convex and differentiable, $x^\star$ a minimizer of $f$ on $C$ and
$x \in C$. Then
$f(x) - f(x^\star) \le f'(x)(x - x^\star) \le \max_{v \in C} f'(x)(x - v)$:
the primal gap is at most the dual gap, which is at most the Frank–Wolfe gap.
```

```{prf:lemma} The descent lemma
:label: lem-frank-wolfe-core-descent
:nonumber:

If $f$ is $L$-smooth, then $f(y) \le f(x) + f'(x)(y - x) + \tfrac{L}{2}\|y - x\|^2$ for all
$x, y$.
```

```{prf:lemma} Primal progress
:label: lem-frank-wolfe-core-progress
:nonumber:

If $f$ is $L$-smooth, a step of length $\gamma$ from $x$ toward $v$ satisfies
$f(x + \gamma (v - x)) \le f(x) - \gamma f'(x)(x - v) + \gamma^2 \tfrac{L}{2} \|v - x\|^2$.
```

```{prf:lemma} Co-coercivity
:label: lem-frank-wolfe-core-cocoercive
:nonumber:

For a convex $L$-smooth $f$ with $L \gt 0$,
$\|f'(y) - f'(x)\|^2 \le 2L \bigl(f(y) - f(x) - f'(x)(y - x)\bigr)$ for all $x, y$.
```

```{prf:theorem} $O(1/t)$ convergence
:label: thm-frank-wolfe-core-rate
:nonumber:

Under the standing assumptions, with the open-loop rule $\gamma_t = 2/(t+2)$, short steps or
exact line search, $f(x_t) - f(x^\star) \le 2LD^2/(t+2)$ for every $t \ge 1$, where $D$ is the
diameter of $C$.
```

The proof combines the two lemmas. One step toward the atom gives
$h_{t+1} \le (1-\gamma) h_t + \gamma^2 L D^2/2$ for the primal gap $h_t$, by the gap
inequalities and the progress lemma. Short steps and exact line search do at least as well as
$\gamma = 2/(t+2)$, and the recursion with that step gives $2LD^2/(t+2)$.

```{prf:theorem} $O(1/t)$ convergence in a Hilbert space
:label: thm-frank-wolfe-core-rate-hilbert
:nonumber:

The same bound for the algorithm in the language of gradients. It follows from the previous
theorem through the Riesz isometry, since the two algorithms produce the same iterates.
```

The rate rests on one recursion for real sequences. The entries on open-loop step sizes reuse it
with other parameters.

```{prf:lemma} The open-loop recursion
:label: lem-frank-wolfe-core-open-loop-recursion
:nonumber:

Let $h_{t+1} \le \bigl(1 - \frac{a}{t + \ell}\bigr) h_t + \frac{B}{(t + \ell)^2}$ for all
$t \ge S$, with $1 \lt a \le S + \ell$, and let $h_S \le M/(S + \ell)$ for some $M \ge 0$ with
$B \le (a - 1) M$. Then $h_t \le M/(t + \ell)$ for all $t \ge S$.
```

With the step sizes $\eta_t = \ell/(t + \ell)$, a recursion
$h_{t+1} \le (1 - \eta_t) h_t + \eta_t^2 K/2$ is the case $a = \ell$ and $B = \ell^2 K/2$. For
$\ell = 2$ and $M = 2K$ this is the bound $2K/(t+2)$ of the theorem. The induction step is the
inequality $B(s + 1) \le M((a - 1)s + a)$ for $s = t + \ell$.

```{prf:lemma} Restarts and contractions
:label: lem-frank-wolfe-core-restart-product
:nonumber:

Let $a_t$, $B_t$ and $c_t \ge 0$ be real numbers and $S$ an index. Suppose that for every
$t \ge S$ either $a_{t+1} \le B_t$ or $a_{t+1} \le c_t a_t$. Then for every $t \ge S$, either
$a_t \le a_S \prod_{i=S}^{t-1} c_i$, or there is $R$ with $S \lt R \le t$ and
$a_t \le B_{R-1} \prod_{i=R}^{t-1} c_i$.
```

Rates of open-loop step sizes under growth conditions use this with the primal gap or the best
duality gap as $a_t$: a step below a threshold restarts the bound at $B_t$, and every other step
contracts. The bound is the value after the last restart times the contractions since.

## Runs, error bounds and strong convexity

Many analyses follow a single run of the algorithm, whatever the oracle answers, and assume
properties of the objective only on the feasible region. Faster rates for structured problems
add a growth condition, typically a Hölderian error bound or strong convexity. The core provides
these objects as well.

```{prf:definition} Frank–Wolfe run
:label: def-frank-wolfe-core-run
:nonumber:

A *Frank–Wolfe run* on $C$ for the derivative $f'$ consists of iterates $x_t$, atoms $v_t$ and
step sizes $\gamma_t$ with $x_0 \in C$, $v_t \in \operatorname{argmin}_{y \in C} f'(x_t)(y)$,
$\gamma_t \in [0, 1]$ and $x_{t+1} = x_t + \gamma_t (v_t - x_t)$. Ties may be broken differently in
every iteration, and the step sizes are arbitrary.
```

```{prf:definition} Smoothness over a set
:label: def-frank-wolfe-core-smooth-on
:nonumber:

$f$ is *$L$-smooth over $C$* if $f(y) \le f(x) + f'(x)(y - x) + \tfrac{L}{2}\|y - x\|^2$ for all
$x, y \in C$.
```

```{prf:definition} Hölderian error bound
:label: def-frank-wolfe-core-heb
:nonumber:

Let $X^\star$ be the set of minimizers of $f$ over $C$. The function $f$ satisfies a
*$(\mu, \theta)$-Hölderian error bound* on $C$, usually with $\mu > 0$ and $\theta \in [0, 1/2]$,
if $\operatorname{dist}(x, X^\star) \le \mu \, (f(x) - f(x^\star))^\theta$ for all $x \in C$ and
$x^\star \in X^\star$.
```

Strong convexity is Mathlib's `StrongConvexOn`: $f$ is *$\mu$-strongly convex on $C$* if $C$ is
convex and
$f(\lambda x + (1 - \lambda) y) \le \lambda f(x) + (1 - \lambda) f(y) - \lambda (1 - \lambda)
\tfrac{\mu}{2} \|x - y\|^2$ for all $x, y \in C$ and $\lambda \in [0, 1]$.

```{prf:lemma} Runs stay feasible
:label: lem-frank-wolfe-core-run-mem
:nonumber:

The iterates of a Frank–Wolfe run on a convex set $C$ stay in $C$.
```

```{prf:lemma} The iterates form a run
:label: lem-frank-wolfe-core-iterates-run
:nonumber:

For a linear minimization oracle and step sizes in $[0, 1]$, the iterates of the Frank–Wolfe
algorithm started in $C$ form a run, with atoms $v_t = \mathrm{lmo}(f'(x_t))$.
```

```{prf:lemma} Smoothness over every set
:label: lem-frank-wolfe-core-smooth-on
:nonumber:

An $L$-smooth function is $L$-smooth over every set.
```

```{prf:lemma} Primal progress of a run
:label: lem-frank-wolfe-core-run-progress
:nonumber:

In a Frank–Wolfe run on a convex set $C$ for a function that is $L$-smooth over $C$,
$f(x_{t+1}) \le f(x_t) - \gamma_t f'(x_t)(x_t - v_t) + \gamma_t^2 \tfrac{L}{2} \|v_t - x_t\|^2$.
```

```{prf:lemma} One step of a run
:label: lem-frank-wolfe-core-run-step
:nonumber:

Let $C$ be compact and convex, and let $f$ be convex over $C$, differentiable at the points of
$C$ and $L$-smooth over $C$, with a minimizer $x^\star$ over $C$. In every Frank–Wolfe run, with
the Frank–Wolfe gap $g_t = f'(x_t)(x_t - v_t)$,

$$
f(x_{t+1}) - f(x^\star) \le f(x_t) - f(x^\star) - \gamma_t g_t
+ \gamma_t^2 \tfrac{L}{2} \|v_t - x_t\|^2 ,
$$

$f(x_t) - f(x^\star) \le g_t$ and $\|v_t - x_t\| \le \operatorname{diam} C$.
```

Together these give $h_{t+1} \le (1 - \gamma_t) h_t + \gamma_t^2 L D^2/2$ for the primal gap
$h_t$, the recursion that the rates for the various step-size rules start from.

```{prf:lemma} Scaling from a Hölderian error bound
:label: lem-frank-wolfe-core-heb-scaling
:nonumber:

Let $C$ be compact, and let $f$ be convex over $C$, differentiable at the points of $C$ and
satisfy a $(\mu, \theta)$-Hölderian error bound. If $x \in C$ has primal gap
$h = f(x) - f(x^\star) > 0$, then a nearest minimizer $y$ satisfies
$h^{1 - \theta} \|x - y\| \le \mu \, f'(x)(x - y)$. In particular,
$h^{1 - \theta} \le \mu \|f'(x)\|$.
```

Convexity gives $h \le f'(x)(x - y)$, and the error bound gives $\|x - y\| \le \mu h^\theta$;
multiplying the two by $h^{1-\theta}$ and $\mu$ proves the claim.

```{prf:lemma} First-order strong convexity
:label: lem-frank-wolfe-core-strong-first-order
:nonumber:

If $f$ is $\mu$-strongly convex on $C$ and differentiable at $x \in C$, then
$f(x) + f'(x)(y - x) + \tfrac{\mu}{2} \|y - x\|^2 \le f(y)$ for all $y \in C$. For $\mu = 0$, this
is first-order convexity over $C$.
```

```{prf:lemma} Strong convexity gives an error bound
:label: lem-frank-wolfe-core-strong-heb
:nonumber:

If $f$ is $\mu$-strongly convex on $C$ with $\mu > 0$, then
$\tfrac{\mu}{2} \|x - x^\star\|^2 \le f(x) - f(x^\star)$ for every minimizer $x^\star$ and every
$x \in C$. So $f$ satisfies a $(\sqrt{2/\mu}, 1/2)$-Hölderian error bound on $C$.
```

Both follow from the definition of strong convexity by letting $\lambda \to 0$; neither needs
differentiability of $f$ elsewhere. The runs of
[Beyond short steps in Frank–Wolfe algorithms](../frank-wolfe-beyond-short-steps/index.md) and the
sharpness of
[Conditional gradient methods: AdaFW, LazyFW, LazyAFW, NEP-FW and BCG](../conditional-gradient-improvements/index.md)
are the runs and the Hölderian error bound defined here.

## Scaling inequalities

A scaling inequality bounds the Frank–Wolfe gap $\psi(x - v)$ of a minimizer $v$ of a linear
functional $\psi$ over $C$ from below by the norm of $\psi$. With $\psi = f'(x)$ it turns the
progress of a step into a contraction of the primal gap, so linear and accelerated rates start
from it. The error bound above gives one such inequality. The geometry of $C$ gives more.

```{prf:lemma} Scaling from a ball
:label: lem-frank-wolfe-core-ball-scaling
:nonumber:

If $C$ contains the ball of radius $r \ge 0$ around $c$ and $v$ minimizes $\psi$ over $C$, then
$r \|\psi\| \le \psi(c - v)$. If moreover $\psi(x - c) \ge 0$, then $r \|\psi\| \le \psi(x - v)$.
```

For $\psi = f'(x)$ and a minimizer $c$ of a convex $f$, the condition $\psi(x - c) \ge 0$ holds.
This is the scaling behind the linear rate when the minimizer lies in the interior of $C$.

```{prf:lemma} Scaling over a uniformly convex set
:label: lem-frank-wolfe-core-uc-scaling
:nonumber:

If $C$ is $(\alpha, q)$-uniformly convex and $v \in C$ minimizes $\psi$ over $C$, then
$\alpha \|\psi\| \|x - v\|^q \le \psi(x - v)$ for every $x \in C$.
```

Both proofs bound $\psi$ on unit vectors $z$. The points $c - r z$, respectively
$\theta v + (1 - \theta) x + \theta (1 - \theta) \alpha \|x - v\|^q z$, lie in $C$, where $\psi$ is
at least $\psi(v)$.

```{prf:lemma} Scaling at relatively interior minimizers
:label: lem-frank-wolfe-core-interior-heb-scaling
:nonumber:

Let $C$ be compact, and let $f$ be convex over $C$, differentiable at the points of $C$ and
satisfy a $(\mu, \theta)$-Hölderian error bound with $\mu \gt 0$ and $\theta \lt 1$. Suppose
that around every minimizer the ball of radius $\beta \gt 0$ of the affine hull of $C$ lies in
$C$. Then for every $x \in C$ and every minimizer $p$ of $f'(x)$ over $C$,

$$
\frac{\beta}{\mu} \bigl(f(x) - f(x^\star)\bigr)^{1 - \theta} \le f'(x)(x - p) .
$$
```

The proof combines the scaling from the error bound with a step of length $\beta$ from the
nearest minimizer $y$ in the direction $y - x$, which stays in $C$. For polytopes the
corresponding inequality uses the pyramidal width and is part of
[Conditional gradient methods: away-step, fully-corrective and pairwise Frank–Wolfe](../away-step-frank-wolfe/index.md).

## Uniformly convex sets

The uniformly convex sets of the lower bounds in the archive are built from balls by intersection
and scaling, and the papers state them as strongly convex sets. The rules and the identification
with strongly convex sets are stated once.

```{prf:lemma} Rules for uniformly convex sets
:label: lem-frank-wolfe-core-uc-rules
:nonumber:

The intersection of any family of $(\alpha, q)$-uniformly convex sets is $(\alpha, q)$-uniformly
convex, and if $C$ is $(\alpha, q)$-uniformly convex and $c \gt 0$, then $cC$ is
$(\alpha c^{1-q}, q)$-uniformly convex.
```

```{prf:lemma} Balls of inner product spaces
:label: lem-frank-wolfe-core-uc-ball
:nonumber:

In a real inner product space, the closed ball of radius $r \gt 0$ is $(1/(2r), 2)$-uniformly
convex.
```

With $m = \theta x + (1 - \theta) y$ and $a = \theta (1 - \theta) \|x - y\|^2$, the parallelogram
identity gives $\|m - c\|^2 = \theta \|x - c\|^2 + (1 - \theta) \|y - c\|^2 - a \le r^2 - a$, and
$\sqrt{r^2 - a} + a/(2r) \le r$.

```{prf:lemma} Strongly convex sets
:label: lem-frank-wolfe-core-uc-strongly-convex
:nonumber:

For $\alpha \ge 0$, a convex set $C$ is $(\alpha, 2)$-uniformly convex if and only if it contains the
closed ball of radius $\theta (1 - \theta) \alpha \|x - y\|^2$ around $\theta x + (1 - \theta) y$
for all $x, y \in C$ and $\theta \in [0, 1]$. These are the $2\alpha$-strongly convex sets of
@garber2015faster.
```

A point at distance $\rho \le R$ from the center is a convex combination of the two points at
distance $R$ on the line through it, which the definition puts into $C$.

## Runs with a step-size rule

The rates for short steps and for exact line search use one property of the step sizes: every
step makes at least the progress that the smoothness bound guarantees for each step size in
$[0, 1]$. A run with this property is a short-step run, whatever rule produced it. Lower bounds
need a fixed rule instead, and the usual one is exact line search.

```{prf:definition} Short-step run
:label: def-frank-wolfe-core-short-step-run
:nonumber:

A *short-step run* on $C$ for $f$ and the constant $L$ is a Frank–Wolfe run on $C$ for the
derivative of $f$ such that, for every $t$ and every $s \in [0, 1]$,

$$
f(x_{t+1}) \le f(x_t) - s f'(x_t)(x_t - v_t) + s^2 \tfrac{L}{2} \|v_t - x_t\|^2 .
$$
```

```{prf:definition} Run with exact line search
:label: def-frank-wolfe-core-els-run
:nonumber:

A *run with exact line search* on $C$ for $f$ is a Frank–Wolfe run on $C$ for the derivative of
$f$ whose step sizes minimize $f$ on the segments:
$f(x_t + \gamma_t (v_t - x_t)) \le f(x_t + s (v_t - x_t))$ for every $t$ and every $s \in [0, 1]$.
```

```{prf:lemma} Line search gives short-step runs
:label: lem-frank-wolfe-core-els-short-step
:nonumber:

If $C$ is convex and $f$ is $L$-smooth over $C$, then every run with exact line search on $C$ is
a short-step run.
```

```{prf:lemma} The short step gives short-step runs
:label: lem-frank-wolfe-core-short-step-run
:nonumber:

If $C$ is convex and $f$ is $L$-smooth over $C$ with $L > 0$, then every Frank–Wolfe run with the
step sizes $\gamma_t = \min\{f'(x_t)(x_t - v_t) / (L \|v_t - x_t\|^2), 1\}$ is a short-step run.
```

With $g = f'(x_t)(x_t - v_t)$ and $K = L \|v_t - x_t\|^2$, the smoothness bound along the segment
is the quadratic $s \mapsto f(x_t) - s g + s^2 K / 2$, and the short step $\min\{g/K, 1\}$ is its
minimizer over $s \le 1$. Line search does at least as well as every point of the segment, and
smoothness bounds the value at each of them.

## Polytopes

Many Frank–Wolfe variants work over a polytope $\operatorname{conv} V$ for a finite set $V$, and their
analysis needs a little polyhedral geometry. The core provides it in finite-dimensional real normed
spaces.

```{prf:definition} Finitely generated cone
:label: def-frank-wolfe-core-cone
:nonumber:

The cone generated by a finite set $G$ consists of the nonnegative combinations
$\sum_{g \in G} c_g g$, $c_g \ge 0$.
```

```{prf:definition} Exposed face
:label: def-frank-wolfe-core-face
:nonumber:

The exposed face of $\operatorname{conv} V$ for a functional $\psi$ has the vertices of $V$ that
maximize $\psi$.
```

```{prf:definition} Minimal face
:label: def-frank-wolfe-core-minface
:nonumber:

The minimal face of a point $y$ has the vertices of $V$ that lie in every exposed face whose
functional is maximized over $V$ at $y$.
```

```{prf:theorem} Farkas lemma
:label: thm-frank-wolfe-core-farkas
:nonumber:

A point outside the cone generated by a finite set $G$ is separated from it by a functional
$\psi$ with $\psi(g) \le 0$ for all $g \in G$ and $\psi(x) > 0$.
```

The proof shows that finitely generated cones are closed, by a conic Carathéodory argument, and
separates with the Hahn–Banach theorem.

```{prf:theorem} The minimal face of a point
:label: thm-frank-wolfe-core-minface
:nonumber:

For $y \in \operatorname{conv} V$, the minimal face of $y$ is an exposed face whose convex hull
contains $y$, and every vertex $v$ of it can be pushed away from: $(1 + \gamma) y - \gamma v \in
\operatorname{conv} V$ for some $\gamma > 0$.
```

The last property follows from the Farkas lemma applied to the cone generated by the directions
$w - y$, $w \in V$.

## Active sets

Away-step, pairwise and blended variants keep the iterate as a convex combination of an *active
set* of vertices and update the weights in every step. The core has this state and the three
updates of the weights, and the entries on these algorithms share them.

```{prf:definition} Weighted active set
:label: def-frank-wolfe-core-weighted-state
:nonumber:

A *weighted active set* of $x$ over $V$ consists of an active set $S \subseteq V$ and weights
$\lambda_w \ge 0$ that vanish outside $S$, with $\sum_{w \in S} \lambda_w = 1$ and
$x = \sum_{w \in S} \lambda_w w$.
```

```{prf:lemma} Between the Frank–Wolfe vertex and the away vertex
:label: lem-frank-wolfe-core-weighted-bounds
:nonumber:

Let $(x, S, \lambda)$ be a weighted active set over $V$. Then
$x \in \operatorname{conv} S \subseteq \operatorname{conv} V$, and every linear functional $g$
satisfies $g(v) \le g(x) \le g(a)$ for a Frank–Wolfe vertex $v$, a minimizer of $g$ over $V$, and
an away vertex $a$, a maximizer of $g$ over $S$.
```

So the strong Wolfe gap $g(a - v)$ is the sum of the away gap $g(a - x) \ge 0$ and the
Frank–Wolfe gap $g(x - v) \ge 0$.

```{prf:lemma} The Frank–Wolfe step on weights
:label: lem-frank-wolfe-core-weighted-fw-step
:nonumber:

From a weighted active set $(x, S, \lambda)$, the point $x - \gamma (x - w)$ with $w \in V$ and
$\gamma \in [0, 1]$ has the weights $(1 - \gamma) \lambda + \gamma \delta_w$ and the active set
$S \cup \{w\}$, or $\{w\}$ if $\gamma = 1$.
```

```{prf:lemma} The away step on weights
:label: lem-frank-wolfe-core-weighted-away-step
:nonumber:

From a weighted active set $(x, S, \lambda)$ and $a \in S$ with $\lambda_a \lt 1$, the point
$x - \gamma (a - x)$ with $\gamma \in [0, \lambda_a / (1 - \lambda_a)]$ has the weights
$(1 + \gamma) \lambda - \gamma \delta_a$ and the active set $S$, or $S \setminus \{a\}$ if
$\gamma = \lambda_a / (1 - \lambda_a)$.
```

```{prf:lemma} The pairwise step on weights
:label: lem-frank-wolfe-core-weighted-pairwise-step
:nonumber:

From a weighted active set $(x, S, \lambda)$ and $a, s \in S$, the point $x - \gamma (a - s)$ with
$\gamma \in [0, \lambda_a]$ has the weights $\lambda - \gamma \delta_a + \gamma \delta_s$ and the
active set $S$, or $S \setminus \{a\}$ if $\gamma = \lambda_a$ and $a \ne s$.
```

A step that removes a vertex from the active set is a *drop step*. It has no guaranteed
progress, but it needs an earlier step that added the vertex, so drop steps are at most half of
all steps.

```{prf:lemma} Drop-step accounting
:label: lem-frank-wolfe-core-drop-steps
:nonumber:

Let $h_t$ be real numbers, $c_t$ natural numbers and $q \ge 0$. Suppose that every step either
contracts, with $h_{t+1} \le q h_t$ and $c_{t+1} \le c_t + 1$, or drops, with $h_{t+1} \le h_t$
and $c_{t+1} + 1 \le c_t$. Then the first $t$ steps split into $k$ contracting steps and $b$ drop
steps with $c_t + b \le c_0 + k$, and $h_t \le q^k h_0$. If moreover $q \le 1$, $h_0 \ge 0$ and
$c_t \ge c_0$ for all $t$, then $h_t \le q^{\lceil t/2 \rceil} h_0$.
```

With $c_t = |S_t|$ and $h_t$ the primal gap, this is the counting argument behind the linear
rates of the away-step and blended pairwise algorithms.

## Lazy methods

A lazy method replaces linear minimization by a weaker oracle. It keeps an estimate $\phi_t$ of the
Frank–Wolfe gap and asks only for a point whose gap is at least $\phi_t / K$. A *positive* answer
is such a point. A *negative* answer certifies that no point has a gap above $\phi_t$, so that
$h_t \le \phi_t$ for the primal gap $h_t$, and the method halves $\phi$. With the size $c_t$ of the
active set as a counter, every step then has one of three outcomes, for constants $Q \gt 0$ and a
natural number $a$:

- a negative answer: $h_t \le \phi_t$, $h_{t+1} = h_t$, $c_{t+1} \le c_t$ and
  $\phi_{t+1} = \phi_t / 2$;
- a drop step: $h_{t+1} \le h_t$, $c_{t+1} + 1 \le c_t$ and $\phi_{t+1} = \phi_t$;
- a good step: $h_{t+1} \le h_t - 4 \phi_t^2 / Q$, $c_{t+1} \le c_t + a$ and
  $\phi_{t+1} = \phi_t$.

Below, $\lceil r \rceil$ denotes the least natural number that is at least $r$.

```{prf:theorem} Dual-bound accounting
:label: thm-frank-wolfe-core-dual-bound
:nonumber:

Let $h_t \ge 0$ and $\phi_t$ be real numbers and $c_t$ natural numbers with $c_t \ge c_0$ for all
$t$. Suppose $h_0 \le 2 \phi_0$ and $2 h_0 \le Q$, and every step has one of the three outcomes.
Then for every $\varepsilon \gt 0$, $h_t \le \varepsilon$ for all

$$
t \ge \lceil \log_2 (\phi_0 / \varepsilon) \rceil + (a + 1) \lceil Q / \varepsilon \rceil .
$$
```

The outcomes preserve $h_t \le 2 \phi_t$. So a good step decreases $h$ by at least $h_t^2 / Q$,
and after $k$ good steps $h \le Q / (k + 2)$. After $n$ negative answers
$h \le 2 \phi_0 / 2^n$. A drop step needs earlier good steps that added the vertices, so there are
at most $a$ times as many drop steps as good steps.

```{prf:theorem} Dual-bound accounting, linear rate
:label: thm-frank-wolfe-core-dual-bound-linear
:nonumber:

In the same setting, without the condition $2 h_0 \le Q$, suppose that every negative answer also
certifies $m h_t \le 2 \phi_t^2$ for a constant $m \gt 0$. Then for every $\varepsilon \gt 0$,
$h_t \le \varepsilon$ for all

$$
t \ge \lceil \log_2 (\phi_0 / \varepsilon) \rceil + 1
  + (a + 1) \lceil Q / (2 \phi_0) \rceil
  + (a + 1) \lceil (2 Q / m) \ln (h_0 / \varepsilon) \rceil .
$$
```

Before the first negative answer $\phi_t = \phi_0$, and a good step decreases $h$ by the constant
$4 \phi_0^2 / Q$; there are at most $Q / (2 \phi_0)$ such steps. After it $m h_t \le 8 \phi_t^2$,
so a good step contracts $h$ by the factor $1 - m / (2 Q)$. For a $\mu$-strongly convex objective
over a polytope with pyramidal width $\delta$ the certificate holds with $m = \mu \delta^2$.

These two statements carry the rates of lazy conditional gradients, lazy away-step Frank–Wolfe
and blended conditional gradients in
[Conditional gradient methods: AdaFW, LazyFW, LazyAFW, NEP-FW and BCG](../conditional-gradient-improvements/index.md)
and of the lazified algorithm in
[Blended pairwise conditional gradients: BPCG and LazyBPCG](../blended-pairwise-conditional-gradients/index.md).
Each of them only has to establish the three outcomes.

## Entries building on the core

The Frank–Wolfe entries of the archive import the core.

- **The oracle with a fixed step-size rule.**
  [Frank–Wolfe beyond 1/t under local dual sharpness](../frank-wolfe-local-dual-sharpness/index.md)
  uses the Hilbert-space objects, and its Proposition 2.2 is the theorem above. So do
  [The Frank–Wolfe algorithm: a short introduction](../frank-wolfe-introduction/index.md)
  and the first results of
  [Conditional gradient methods: smoothness, scaling and linear rates](../conditional-gradient-basics/index.md).
- **Runs.** Single runs with arbitrary step sizes are analyzed in
  [Beyond short steps in Frank–Wolfe algorithms](../frank-wolfe-beyond-short-steps/index.md),
  [Acceleration of Frank–Wolfe algorithms with open-loop step-sizes](../frank-wolfe-open-loop-acceleration/index.md),
  [Affine-invariant accelerated rates for Frank–Wolfe with open-loop step-sizes](../frank-wolfe-affine-invariant-open-loop/index.md),
  [Log-adaptive open-loop step-sizes for Frank–Wolfe](../frank-wolfe-log-adaptive-open-loop/index.md)
  and
  [Dual prices for Frank–Wolfe algorithms](../frank-wolfe-dual-prices/index.md).
  Short-step runs are the setting of
  [Conditional gradient methods: smoothness, scaling and linear rates](../conditional-gradient-basics/index.md),
  [The approximate Carathéodory problem via Frank–Wolfe](../frank-wolfe-approximate-caratheodory/index.md),
  [Frank–Wolfe over uniformly convex sets](../frank-wolfe-uniformly-convex-sets/index.md)
  and
  [Restarting Frank–Wolfe under Hölderian error bounds](../frank-wolfe-restarting/index.md).
  Runs with exact line search are the setting of
  [Curvature-dependent lower bounds for Frank–Wolfe](../frank-wolfe-curvature-lower-bounds/index.md)
  and
  [Lower bounds for Frank–Wolfe on strongly convex sets](../frank-wolfe-strongly-convex-lower-bound/index.md).
- **Polytopes and active sets.** The algorithms with active sets are in
  [Conditional gradient methods: away-step, fully-corrective and pairwise Frank–Wolfe](../away-step-frank-wolfe/index.md),
  [Blended pairwise conditional gradients: BPCG and LazyBPCG](../blended-pairwise-conditional-gradients/index.md),
  [Conditional gradient methods: AdaFW, LazyFW, LazyAFW, NEP-FW and BCG](../conditional-gradient-improvements/index.md),
  [Lazifying conditional gradient algorithms: LCG, LPCG and parameter-free LCG](../lazifying-conditional-gradients/index.md),
  [Linear convergence of Frank–Wolfe over product polytopes](../frank-wolfe-product-polytopes/index.md)
  and
  [Frank–Wolfe with simple steps for generalized self-concordant functions](../frank-wolfe-generalized-self-concordant/index.md).
  The states of
  [The pivoting framework: Frank–Wolfe with active set size control](../frank-wolfe-pivoting/index.md)
  are weighted active sets with at most $n + 1$ points in $\mathbb{R}^n$.
- **Oracles and uniformly convex sets.** The lower bounds for arbitrary methods with a linear
  minimization oracle in
  [Distributional lower bounds for randomized linear-oracle optimization](../distributional-linear-oracle-lower-bounds/index.md)
  and
  [Frank–Wolfe oracle complexity with prescribed set smoothness](../frank-wolfe-prescribed-smoothness/index.md)
  state their instances with the oracle, the uniformly convex sets, smoothness and minimizers
  defined here.
- **Smoothness and the basic recursions.** These are used by
  [Alternating linear minimization](../alternating-linear-minimization/index.md),
  [Flexible block-iterative analysis for Frank–Wolfe](../frank-wolfe-block-iterative/index.md),
  [Splitting the conditional gradient algorithm](../splitting-conditional-gradient/index.md)
  and
  [Frank–Wolfe oracle complexity with prescribed set smoothness](../frank-wolfe-prescribed-smoothness/index.md).

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/FrankWolfe/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/frank-wolfe-core.md
```
