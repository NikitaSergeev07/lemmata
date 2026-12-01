---
title: Distributional lower bounds for randomized linear-oracle optimization
---

```{include} ../_generated/provenance/distributional-linear-oracle-lower-bounds.md
```

This entry formalizes Theorems 2.7 and 2.9, their fixed-instance consequences, and Corollary 2.10
of @pokutta2026lower, together with the facts about the hard family behind them: Lemmas 2.2, 2.3
and 2.6 and Remark 2.4. The paper linked above contains the proofs. The two main bounds are
combined in one formal statement. Feasible sets, objective, minimizers and oracle are stated with
the notions of [Frank–Wolfe: the core](../frank-wolfe-core/index.md), as in the other lower bounds
for linear-oracle methods in the archive.

## Family and oracle

Fix a query budget $T\in\mathbb N_0$ and positive scales $L,\alpha$. Put

$$
\begin{gathered}
d=64(T+1),\qquad C=(d^2+d+2)^{-1/2},\\
w_k=C\sqrt{2k}\quad(1\le k\le d).
\end{gathered}
$$

For a permutation $\pi$ of $\{1,\ldots,d\}$ define the
family of @grimmer2026lower

$$
S_\pi=\left\{x\in\mathbb R^d:
\frac12\|x\|_2^2+\sum_{i=1}^d w_{\pi(i)}|x_i|\le C^2\right\}.
$$

```{prf:definition} The feasible sets
:label: def-distributional-linear-oracle-lower-bounds-sets
:nonumber:

The feasible set of the instance $\pi$ is $\widetilde S_\pi=\alpha^{-1}S_\pi$, a subset of
$\mathbb R^d$ with the Euclidean norm.
```

```{prf:lemma} Geometry of the feasible sets
:label: lem-distributional-linear-oracle-lower-bounds-sets
:nonumber:

Every $\widetilde S_\pi$ is compact, convex and $(\alpha/2, 2)$-uniformly convex
([](#def-frank-wolfe-core-uc)), and its diameter is $D=2C(2-\sqrt2)/\alpha$.
```

For convex sets, $(\alpha/2, 2)$-uniform convexity is $\alpha$-strong convexity in the convention
of the paper (Definition 2.1): the ball of radius $\frac\alpha2\theta(1-\theta)\|x-y\|_2^2$
centered at $\theta x+(1-\theta)y$ lies in the set for feasible $x,y$ and $0\le\theta\le1$
([](#lem-frank-wolfe-core-uc-strongly-convex)). Completing squares writes $S_\pi$ as an
intersection of closed unit balls, which is $(1/2, 2)$-uniformly convex by
[](#lem-frank-wolfe-core-uc-ball) and [](#lem-frank-wolfe-core-uc-rules), and scaling by
$\alpha^{-1}$ multiplies the modulus by $\alpha$. These are Lemma 2.2 and the first part of
Lemma 2.6 of the paper.

Choose $\rho\in(0,1)$ as the unique solution of

$$
\sum_{k=1}^d\left[\frac12\rho^2(w_d-w_k)^2+
\rho w_k(w_d-w_k)\right]=C^2,
$$

and set $M=\rho w_d/(1-\rho)$.

```{prf:definition} The objective
:label: def-distributional-linear-oracle-lower-bounds-objective
:nonumber:

The common known objective of all instances is
$\widetilde f(x)=\frac{L}{2}\|x-(M/\alpha)\mathbf 1\|_2^2=\frac{L}{2\alpha^2}\|\alpha x-M\mathbf 1\|_2^2$.
```

```{prf:lemma} The objective and its minimizers
:label: lem-distributional-linear-oracle-lower-bounds-optimum
:nonumber:

The objective $\widetilde f$ is $L$-smooth ([](#def-frank-wolfe-core-smooth)) and $L$-strongly
convex. Over $\widetilde S_\pi$ it has the unique minimizer $x^\star_\pi$ with coordinates
$\rho(w_d-w_{\pi(i)})/\alpha$, and the minimum value is the same for every permutation.
```

These are Lemma 2.3, Remark 2.4 and the second part of Lemma 2.6 of the paper.

```{prf:definition} The oracle
:label: def-distributional-linear-oracle-lower-bounds-oracle
:nonumber:

A paired query $(x,p)\in\mathbb R^d\times\mathbb R^d$ to the instance $\pi$ returns
$\widetilde f(x)$, $\nabla\widetilde f(x)$ and a point of $\widetilde S_\pi$ that minimizes
$\langle p,\cdot\rangle$ over $\widetilde S_\pi$; the direction $0$ is answered with $0$.
```

```{prf:lemma} The answers of the oracle
:label: lem-distributional-linear-oracle-lower-bounds-oracle
:nonumber:

The third answer is given by a linear minimization oracle of $\widetilde S_\pi$, the oracle of
[](#def-frank-wolfe-core-lmo) in the language of gradients, and the first two are the value and the
gradient of $\widetilde f$.
```

Write

$$
\begin{gathered}
D=\operatorname{diam}(\widetilde S_\pi)=\frac{2C(2-\sqrt2)}{\alpha},\\
c=\frac{3+2\sqrt2}{6144\cdot64^2},\qquad
b_T=\frac{cLD^2}{(T+1)^2}.
\end{gathered}
$$

Only the permutation is hidden. It is sampled once from the uniform prior,
independently of the method's seed $U$, whose law may be any probability measure
on a measurable space. Directions are unrestricted, with no span or convex-hull constraint on the
method. Queries, stopping decisions and outputs are measurable functions of the seed and
full query/answer history. Every returned output must be feasible on **every
instance and every seed**, not only almost surely.

Let $N_\pi(U)$ count paired calls up to the first return, with $N_\pi(U)=\infty$
on nontermination. Let $G_\pi(U)=\widetilde f(x)-\widetilde f(x^\star_\pi)$ be the gap of the
returned point $x$. The formal statements take any selection of minimizers in place of
$x^\star_\pi$, which is $x^\star_\pi$ by [](#lem-distributional-linear-oracle-lower-bounds-optimum).
The formal model makes the output total by assigning $0$ on nontermination;
this point is feasible in every set and does not change returned-output events.

## Distributional bounds

```{prf:theorem} Expected error and same-threshold probability
:label: thm-distributional-linear-oracle-lower-bounds-main

For any method in the model above with $N_\pi(u)\le T$ for every permutation
and every seed,

$$
\begin{gathered}
\mathbb E_{\Pi,U}G_\Pi(U)\ge b_T,\\
\mathbb P_{\Pi,U}\{G_\Pi(U)\ge b_T\}\ge\frac34.
\end{gathered}
$$

The permutation prior is fixed before the independent seed is drawn and is not
chosen in response to queries. These are Theorems 2.7 and 2.9 of the paper,
packaged together; the formal statement additionally includes $T=0$.
```

## Fixed-instance consequences

```{prf:corollary} Hard instances independent of the realized seed
:label: cor-distributional-linear-oracle-lower-bounds-fixed

Under the hypotheses of [](#thm-distributional-linear-oracle-lower-bounds-main),
there exist permutations $\pi_E$ and $\pi_P$ such that

$$
\begin{gathered}
\mathbb E_U G_{\pi_E}(U)\ge b_T,\\
\mathbb P_U\{G_{\pi_P}(U)\ge b_T\}\ge\frac34.
\end{gathered}
$$

The two witnesses may differ. Each may depend on the randomized method, but
neither depends on its realized seed. These are the fixed-instance conclusions
of Theorems 2.7 and 2.9.
```

## First-return stopping time

```{prf:corollary} Stopping-time tail
:label: cor-distributional-linear-oracle-lower-bounds-stopping

Consider a method with no imposed call cap, measurable at every finite horizon
and with every returned output feasible on every instance and seed. Suppose
$0\le\eta<3/4$ and, for each permutation $\pi$,

$$
\mathbb P_U\!\left\{\begin{array}{l}
N_\pi(U)<\infty\\
\text{and }G_\pi(U)\ge b_T
\end{array}\right\}\le\eta.
$$

Then some fixed permutation $\pi$ satisfies

$$
\mathbb P_U\{N_\pi(U)>T\}\ge\frac34-\eta.
$$

Nontermination belongs to the tail. This is Corollary 2.10 of the paper.
The Lean statement allows any real $\eta$; the range above is the meaningful
probability regime, not an additional formal proof assumption.
```

## Frank–Wolfe

The model contains Frank–Wolfe. The objective is known, so the method computes
$\nabla\widetilde f(x_t)$ itself and asks the paired query $(x_t,\nabla\widetilde f(x_t))$, one call
per iteration.

```{prf:corollary} Frank–Wolfe
:label: cor-distributional-linear-oracle-lower-bounds-frank-wolfe

Let $\Gamma_t(x,v)\in[0,1]$ be a step-size rule that is measurable in $(x,v)$ for every $t$, as
the open-loop rule $2/(t+2)$, short steps and exact line search for $\widetilde f$ are.
Frank–Wolfe started at $0$, with $v_t$ the answer of the linear minimization oracle of
$\widetilde S_\pi$ for $\nabla\widetilde f(x_t)$ and $x_{t+1}=x_t+\Gamma_t(x_t,v_t)(v_t-x_t)$,
makes a Frank–Wolfe run ([](#def-frank-wolfe-core-run)) on every instance, and some instance
$\pi$ has $\widetilde f(x_T)-\widetilde f(x^\star_\pi)\ge b_T$.
```

```{prf:proof} of [](#cor-distributional-linear-oracle-lower-bounds-frank-wolfe)
:nonumber:

The iterates are convex combinations of feasible points, so they are feasible. The method reads its
current iterate off the last query and answer, measurably, and stops after exactly $T$ calls; with
a one-point seed space the fixed-instance part of
[](#cor-distributional-linear-oracle-lower-bounds-fixed) gives the instance. The answer $v_t$
minimizes $\langle\nabla\widetilde f(x_t),\cdot\rangle=\widetilde f'(x_t)$ over
$\widetilde S_\pi$, so the iterates are a Frank–Wolfe run in the sense of the core.
```

This is the remark of the paper that ordinary Frank–Wolfe meets the requirements of the model.

## Scope

The dimension grows with $T$. Moreover, $\alpha D=2C(2-\sqrt2)$ couples
curvature and diameter in this family: these are not independently prescribed
geometric parameters. The statements do not assert an infinite-time obstruction
in a fixed dimension or a lower bound on practical running time. The construction
of @grimmer2026lower is reused; the contribution covered here is the fixed-prior result
for unrestricted randomized methods and its consequences, from @pokutta2026lower.
Related lower bounds for Frank–Wolfe on strongly convex sets are in
@halbey2026lower and @halbey2026curvature, formalized in
[Lower bounds for Frank–Wolfe on strongly convex sets](../frank-wolfe-strongly-convex-lower-bound/index.md)
and
[Curvature-dependent lower bounds for Frank–Wolfe](../frank-wolfe-curvature-lower-bounds/index.md);
for sets that are smooth rather than strongly convex, see
[Frank–Wolfe oracle complexity with prescribed set smoothness](../frank-wolfe-prescribed-smoothness/index.md).

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/DistributionalLowerBounds/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/distributional-linear-oracle-lower-bounds.md
```
