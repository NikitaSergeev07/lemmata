---
title: "The pivoting framework: Frank–Wolfe with active set size control"
numbering:
  headings: false
---

```{include} ../_generated/provenance/frank-wolfe-pivoting.md
```

:::{note}
This entry formalizes results of the paper *The pivoting framework: Frank-Wolfe algorithms with
active set size control* by Elias Wirth, Mathieu Besançon and Sebastian Pokutta
[@wirth2024pivoting]: the active set cleanup of the pivoting meta algorithm (Proposition 4.1,
corrected), the invariants of the pivoting meta algorithm (Theorem 4.2, corrected), the bound of the
active set size by the dimension (Theorem 5.1, Corollary 5.2), and the decomposition of pairwise
updates (Section 3.1), with counterexamples to the pivot weights printed in Algorithm 5 and to
Property 4 of Theorem 4.2; numbers refer to the arXiv version.
:::

Frank–Wolfe variants such as the away-step and the blended pairwise algorithm write each iterate as
a convex combination of vertices, and the active set of vertices with positive weight can grow with
every iteration. By Carathéodory's theorem, $n + 1$ vertices always suffice in $\mathbb{R}^n$. The
pivoting meta algorithm keeps the active set this small after every update of the underlying
algorithm, at the cost of one pivot step of the simplex method whenever a new vertex enters.

## Lifting and states

A point $s \in \mathbb{R}^n$ is lifted to $\tilde s = (s, 0, 1) \in \mathbb{R}^{n+2}$. The algorithm
maintains an invertible basis whose vertex columns are the lifted active vertices; the other
columns, with a positive entry in row $n+1$, keep the basis invertible.

```{prf:definition} Lift
:label: def-frank-wolfe-pivoting-lift
:nonumber:

The lift of $x \in \mathbb{R}^n$ is $\tilde x = (x, 0, 1) \in \mathbb{R}^{n+2}$.
```

```{prf:definition} State
:label: def-frank-wolfe-pivoting-state
:nonumber:

A matrix $M \in \mathbb{R}^{(n+2) \times (n+2)}$ and weights $\lambda \in \mathbb{R}^{n+2}$ form a
*state* for $x$ if $M$ is invertible, $M_{n+1,:} \ge 0$, $M_{n+2,:} \ge 1$, $\lambda \ge 0$,
$M\lambda = \tilde x$, and every vertex column, that is, every column with $M_{n+1,i} = 0$, has
$\lambda_i \gt 0$ and $M_{n+2,i} = 1$.
```

```{prf:definition} Active set
:label: def-frank-wolfe-pivoting-active
:nonumber:

The active set of a state consists of the points whose lifts are the vertex columns of $M$.
```

```{prf:proposition} States represent convex combinations
:label: prop-frank-wolfe-pivoting-representation
:nonumber:

In a state for $x$, the active points have positive weights summing to one, and $x$ is their convex
combination.
```

Row $n+1$ of $M\lambda = \tilde x$ is a vanishing sum of nonnegative terms, so only vertex columns
carry weight; the vertex columns are distinct lifts, so they correspond to the active points, and
rows $1, \ldots, n$ and $n+2$ of $M\lambda = \tilde x$ give the convex combination.

## The active set cleanup

After an update of the underlying algorithm, the new point is $y = \sum_{s \in T} \beta_s s$ with
weights $\beta$ positive exactly on a finite set $T$, which contains at most one point $v$ outside
the active set. Write $\mu$ for the weights $\beta$ of the points of the vertex columns of the basis
$N$, and zero on the other columns. If there is a new point $v$, let $Nr = -\tilde v$, let $k$ be a
ratio index, $r_k \lt 0$ with $-\mu_k/r_k \le -\mu_i/r_i$ whenever $r_i \lt 0$, and let
$\theta^\star = -\mu_k/r_k$.

```{prf:definition} Pivot weights
:label: def-frank-wolfe-pivoting-pivot
:nonumber:

The pivot weights are $\lambda_k = \beta_v + \theta^\star$ and
$\lambda_i = \mu_i + \theta^\star r_i$ for $i \ne k$. The new basis $Q$ is $N$ with column $k$
replaced by $\tilde v$.
```

```{prf:definition} Cleanup
:label: def-frank-wolfe-pivoting-cleanup
:nonumber:

Given a column $\ell$ with $Q_{n+1,\ell} \ne 0$, the cleanup adds column $\ell$ to every vertex
column of $Q$ with weight zero.
```

```{prf:proposition} The cleanup without a new point
:label: prop-frank-wolfe-pivoting-cleanup
:enumerator: 4.1

Let $(N, \lambda')$ be a state, and let the update use only active points. Then the weights $\mu$
and the cleaned-up basis form a state for $y$, whose active set is contained in $T$.
```

```{prf:proposition} The cleanup with a new point (corrected)
:label: prop-frank-wolfe-pivoting-pivot
:enumerator: 4.1

Let $(N, \lambda')$ be a state with active set $S$, and let the update add one new point $v$. Then
the pivot weights and the cleaned-up basis form a state for $y$. Its active set is contained in
$T \cup S$, and in $T$ if no active point was dropped, $S \subseteq T$.
```

```{prf:lemma} The pivot exists
:label: lem-frank-wolfe-pivoting-exists
:nonumber:

In a state, $Nr = -\tilde v$ has a solution, every solution has a negative entry, so a ratio index
exists, and every invertible basis has a column with nonzero row $n+1$.
```

In a state, $N\mu + \beta_v \tilde v = \tilde y$. The pivot weights satisfy
$\lambda[k \mapsto 0] - \lambda_k r = \mu - \beta_v r$, and the replacement $Q$ of column $k$ by
$\tilde v = -Nr$ has the kernel identity $Qc = N(c[k \mapsto 0] - c_k r)$, so
$Q\lambda = N\mu + \beta_v \tilde v = \tilde y$ and $Q$ is invertible because $r_k \ne 0$. The ratio
test makes the weights nonnegative. Row $n+2$ of $Nr = -\tilde v$ has nonnegative coefficients at
least one and value $-1$, so $r$ has a negative entry. The cleanup adds a column outside the merged
ones, which keeps the basis invertible and removes the zero-weight vertex columns.

:::{admonition} Errata
:class: warning

- Line 11 of Algorithm 5 sets the weight of the entering column to $\lambda_k = \theta^\star$, but
  it must be $\mu_{n+3} + \theta^\star = \beta_v + \theta^\star$, the coefficient of $\tilde v$
  after moving from $\mu$ along the direction $(r, 1)$ of the proof. With the printed weights,
  Property 6 of Proposition 4.1 fails (see the first example below).
- Property 4 of Theorem 4.2, $\mathcal{S}^{(t)} \subseteq \mathcal{T}^{(t)}$, fails. The induction
  in its proof needs Assumption 2 of Proposition 4.1 for
  $\mathcal{T}^{(t+1)} \setminus \mathcal{D}^{(t)}$, but the invariant only provides it for the old
  active set: when an update drops active vertices and adds a new one, as a pairwise update with
  $\eta = \alpha_{\mathbf{a}}$ of Algorithm 3 does, the pivot can return a dropped vertex to the
  active set (see the second example below). The other properties of Theorem 4.2 hold, and the new
  active set lies in $\mathcal{T}^{(t+1)} \cup \mathcal{S}^{(t)}$.
:::

```{prf:example} The printed pivot weights
:label: ex-frank-wolfe-pivoting-weights
:nonumber:

For $n = 1$, the initial basis at $x_0 = 0$ and the Frank–Wolfe update to $v = 1$ with step size
$1/2$, the ratio test gives $k = 2$ and $\theta^\star = 0$, and the printed weights
$\lambda = (1/2, 0, 0)$ give $Q\lambda = (0, 0, 1/2) \ne \tilde y = (1/2, 0, 1)$.
```

```{prf:example} The active set leaves the support
:label: ex-frank-wolfe-pivoting-support
:nonumber:

In the unit square, take the state with active set $\{(0,0), (1,1), (1,0)\}$ and weights
$(1/4, 1/4, 1/2)$ reached by Frank–Wolfe steps from $(0,0)$, and the pairwise update that moves all
weight from $(1,0)$ to $(0,1)$. Then $r = (-1, -1, 0, 1)$ and $\theta^\star = 1/4$, so the column of
$(1,0)$ receives the weight $1/4$, although $(1,0)$ is not in the support $T$ of the update.
```

## The pivoting meta algorithm

```{prf:definition} Initial basis
:label: def-frank-wolfe-pivoting-initial
:nonumber:

The initial basis at $x_0$ is $(\tilde x_0, D_n)$ with
$D_n = \begin{pmatrix} I_n & 0 \\ \mathbf{1}^\top & 1 \\ \mathbf{1}^\top & 1 \end{pmatrix}$.
```

```{prf:definition} Runs of the pivoting meta algorithm
:label: def-frank-wolfe-pivoting-run
:nonumber:

A run starts from the initial basis with weight one on $\tilde x_0$. In iteration $t$ the underlying
algorithm produces weights $\beta^{(t)}$, positive exactly on $T^{(t)}$, representing $x^{(t+1)}$,
and either uses only active points or adds one new point; the cleanup of Proposition 4.1 then
produces the next state.
```

```{prf:theorem} Properties of the pivoting meta algorithm (corrected)
:label: thm-frank-wolfe-pivoting-properties
:enumerator: 4.2

Along every run, $(M^{(t)}, \lambda^{(t)})$ is a state for $x^{(t)}$, the active set has at most
$n + 1$ points, and the active set after iteration $t$ lies in $T^{(t)}$ together with the active
set before it.
```

The initial basis is invertible: in $(\tilde x_0, D_n) c = 0$, the difference of the last two rows
gives $c_1 = 0$, the first $n$ rows the next $n$ entries, and row $n+1$ the last. An invertible
basis has a column with nonzero row $n+1$, so at most $n + 1$ columns are vertex columns.

## The size of the active set

```{prf:theorem} Active set size and dimension
:label: thm-frank-wolfe-pivoting-dimension
:enumerator: 5.1

In a state, the active points are affinely independent. Hence if they lie in a set $C^\star$, there
are at most $\dim C^\star + 1$ of them; in particular at most $\dim C + 1$ for the feasible region
$C$ (Corollary 5.2).
```

The lifts of the active points are distinct columns of an invertible matrix, hence linearly
independent, and a vanishing affine combination of the points lifts to a vanishing linear
combination of their lifts.

## Pairwise updates

```{prf:observation} Pairwise updates
:label: obs-frank-wolfe-pivoting-pairwise
:nonumber:

For $\eta \ne 1$, the pairwise update $x + \eta(v - a)$ is the away update
$y = x + \frac{\eta}{1 - \eta}(x - a)$ followed by the Frank–Wolfe update $y + \eta(v - y)$.
```

:::{note}
**Differences from the paper.**

- States are formalized through the columns of the basis: the weights live on the columns, and the
  active set and its weights are read off the vertex columns, instead of weight vectors indexed by
  all vertices of the feasible region. Nothing requires the points to be vertices.
- The cleanup is stated for given pivot data: a solution of $Nr = -\tilde v$ (the paper's
  $r = -N^{-1}\tilde v$), a ratio index and a merge column with their defining properties; their
  existence is a separate lemma. The two branches of Algorithm 5 are two statements.
- Proposition 4.1 is stated with the invariant of Theorem 4.2 as hypothesis instead of the
  Assumptions 1–3, which do not survive dropped vertices (see the errata).
- The convex-combination-agnostic properties, Theorems 3.2–3.4 and the second half of Theorem 4.2,
  are statements about proofs and are not formalized.
:::

## Coverage

This entry covers Proposition 4.1 (corrected), Theorem 4.2 (corrected), Theorem 5.1, Corollary 5.2,
and the decomposition of pairwise updates in Section 3.1. Not covered are the
convex-combination-agnostic properties (Theorems 3.2–3.4), the active set identification results
(Theorem 5.3, Corollary 5.4, Lemmas 9.1 and 9.2, Theorems 9.3 and 9.4), and the experiments.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/FWPivoting/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/frank-wolfe-pivoting.md
```
