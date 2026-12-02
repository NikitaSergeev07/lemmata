---
title: "Strong reductions for extended formulations"
numbering:
  headings: false
---

```{include} ../_generated/provenance/strong-reductions-extended-formulations.md
```

:::{note}
This entry formalizes results of the paper *Strong reductions for extended formulations* by
Gábor Braun, Sebastian Pokutta and Aurko Roy [@braun2015strong; @braun2018strong], with the
conference version [@braun2016strong]: the framework for fractional optimization problems, with
its factorization theorem and its reductions (Definitions 4.1 to 4.3 and 4.5 and Theorems 4.4
and 4.6). The framework for ordinary optimization problems, with nonnegativity problems, the
factorization theorem and reductions with distortion (Sections 2.2, 2.3 and 3), is part of the
entry [Extended formulations: the core](../extended-formulations-core/index.md). Numbers refer
to the arXiv version.
:::

:::{admonition} Errata
:class: warning

**Definition 4.2.** For a minimization problem the definition of an SDP formulation of a
fractional problem requires $w^n_{\mathcal{I}}(X) \le C(\mathcal{I})\, w^d_{\mathcal{I}}(X)$,
the same inequality as for a maximization problem. It is
$w^n_{\mathcal{I}}(X) \ge C(\mathcal{I})\, w^d_{\mathcal{I}}(X)$, as in Definition 4.1 for
linear programs. The two implications of the definition are also stated for all $X$ with
$\mathcal{A}(X) = b$; they are meant for the positive semidefinite $X$ with this property, the
feasible points of the program.
:::

A reduction between two optimization problems transfers lower bounds on the size of linear and
semidefinite programs if it is compatible with these programs. In the framework of Braun,
Pokutta and Zink [@braun2014affine] this means that instances and solutions are translated by
affine maps, which excludes many reductions from the theory of approximation. Braun, Pokutta and
Roy relax the condition in two ways.

The first is *distortion*. The slack of the first problem may be the slack of the second
multiplied by a matrix $M_1$, plus a matrix $M_2$, as long as $M_1$ and $M_2$ themselves have
small rank: they stand for extra computation that a linear or semidefinite program can carry out
(Theorem 3.2 of the paper). This theorem, for matrices and for optimization problems, is proved
in the core.

The second concerns *fractional* problems such as sparsest cut, whose objective is a quotient
$\operatorname{val}^n / \operatorname{val}^d$ of two functions that are each simple. The
quotients of the instances span a space of high dimension, so no small program can represent
them by affine functions, although small linear programs do solve such problems: they work with
the numerator and the denominator. The paper therefore lets a formulation represent numerator
and denominator separately and certify $\operatorname{val}^n \le C \operatorname{val}^d$ in
place of $\operatorname{val}^n / \operatorname{val}^d \le C$. This entry formalizes this
framework: the formulations, the slack matrix with two rows for every instance, the
factorization theorem and the reductions with distortion.

## Fractional optimization problems

A fractional optimization problem has instances $\mathcal{I}$, feasible solutions $s$, a
numerator $\operatorname{val}^n_{\mathcal{I}}(s)$ and a denominator
$\operatorname{val}^d_{\mathcal{I}}(s) \ge 0$, and the objective is their quotient. A sign
$\tau$ is $+1$ for a maximization problem and $-1$ for a minimization problem. As for ordinary
problems there are a completeness guarantee $C$ and a soundness guarantee $S$, and a formulation
has to certify the completeness guarantee on the instances whose optimum is bounded by the
soundness guarantee.

```{prf:definition} Sound instances
:label: def-strong-reductions-extended-formulations-sound
:nonumber:

An instance $\mathcal{I}$ satisfies the soundness guarantee $S$ if

$$
\tau \operatorname{val}^n_{\mathcal{I}}(s) \le
\tau\, S(\mathcal{I}) \operatorname{val}^d_{\mathcal{I}}(s) \qquad \text{for all } s .
$$
```

For a positive denominator this says that the quotients are at most $S(\mathcal{I})$ for a
maximization problem and at least $S(\mathcal{I})$ for a minimization problem. The form without
a quotient also covers solutions with denominator zero.

```{prf:definition} LP formulation of a fractional problem
:label: def-strong-reductions-extended-formulations-lp-formulation
:enumerator: 4.1

An LP formulation of a fractional problem with guarantees $C$, $S$ consists of a polyhedron, a
point $x^s$ of it for every solution $s$, and for every instance $\mathcal{I}$ that satisfies
the soundness guarantee two affine functions $w^n_{\mathcal{I}}$, $w^d_{\mathcal{I}}$ with

$$
w^n_{\mathcal{I}}(x^s) = \operatorname{val}^n_{\mathcal{I}}(s), \qquad
w^d_{\mathcal{I}}(x^s) = \operatorname{val}^d_{\mathcal{I}}(s) \qquad \text{for all } s,
$$

such that on the polyhedron

$$
w^d_{\mathcal{I}}(x) \ge 0 \qquad \text{and} \qquad
\tau\, w^n_{\mathcal{I}}(x) \le \tau\, C(\mathcal{I})\, w^d_{\mathcal{I}}(x) .
$$

Its size is the number of inequalities of the polyhedron.
```

```{prf:definition} SDP formulation of a fractional problem
:label: def-strong-reductions-extended-formulations-sdp-formulation
:enumerator: 4.2

An SDP formulation of a fractional problem is defined in the same way, with a spectrahedron in
place of the polyhedron. Its size is the size of the matrices of the spectrahedron.
```

```{prf:definition} LP formulation complexity of a fractional problem
:label: def-strong-reductions-extended-formulations-fc-lp
:enumerator: 4.1

$\operatorname{fc}_{\mathrm{LP}}(\mathcal{P}, C, S)$ is the least size of an LP formulation of
the fractional problem $\mathcal{P}$ with the guarantees $C$, $S$.
```

```{prf:definition} SDP formulation complexity of a fractional problem
:label: def-strong-reductions-extended-formulations-fc-sdp
:enumerator: 4.2

$\operatorname{fc}_{\mathrm{SDP}}(\mathcal{P}, C, S)$ is the least size of an SDP formulation
of the fractional problem $\mathcal{P}$ with the guarantees $C$, $S$.
```

```{prf:proposition} Formulations of every size
:label: prop-strong-reductions-extended-formulations-fc-spec
:nonumber:

$\operatorname{fc}_{\mathrm{LP}}(\mathcal{P}, C, S) \le r$ if and only if $\mathcal{P}$ has an
LP formulation with exactly $r$ inequalities in some $\mathbb{R}^d$, and
$\operatorname{fc}_{\mathrm{SDP}}(\mathcal{P}, C, S) \le r$ if and only if it has an SDP
formulation of size exactly $r$.
```

So a formulation can be padded to any larger size, and the complexity is $\infty$ exactly when
there is no formulation.

```{prf:definition} Slack matrix of a fractional problem
:label: def-strong-reductions-extended-formulations-slack
:enumerator: 4.3

The slack matrix of a fractional problem with guarantees $C$, $S$ has a column for every
solution $s$ and two rows for every instance $\mathcal{I}$ that satisfies the soundness
guarantee, with the entries

$$
\tau \bigl(C(\mathcal{I}) \operatorname{val}^d_{\mathcal{I}}(s) -
  \operatorname{val}^n_{\mathcal{I}}(s)\bigr) \qquad \text{and} \qquad
\operatorname{val}^d_{\mathcal{I}}(s) .
$$
```

```{prf:theorem} Factorization theorem for fractional problems
:label: thm-strong-reductions-extended-formulations-factorization
:enumerator: 4.4

For a fractional optimization problem $\mathcal{P}$ with guarantees $C$, $S$ and slack matrix
$M$,

$$
\operatorname{fc}_{\mathrm{LP}}(\mathcal{P}, C, S) = \operatorname{rank}_{\mathrm{LP}} M
\qquad \text{and} \qquad
\operatorname{fc}_{\mathrm{SDP}}(\mathcal{P}, C, S) = \operatorname{rank}_{\mathrm{SDP}} M .
$$
```

An LP formulation of the problem is an LP formulation of the matrix $M$ in the sense of the
core, that is, a proof of the nonnegativity of its rows: the row of the denominator is
represented by $w^d_{\mathcal{I}}$ and the other row by
$\tau\, (C(\mathcal{I})\, w^d_{\mathcal{I}} - w^n_{\mathcal{I}})$, and both are nonnegative on
the polyhedron. Conversely, from affine functions $u$, $v$ for the two rows one recovers
$w^d_{\mathcal{I}} = v$ and $w^n_{\mathcal{I}} = C(\mathcal{I})\, v - \tau^{-1} u$. The theorem
of the core that the LP rank of a matrix is the least size of such a formulation finishes the
proof; in the paper this is the factorization theorem for nonnegativity problems
(Theorem 2.20).

```{prf:definition} Stacked matrices
:label: def-strong-reductions-extended-formulations-stack
:nonumber:

For two matrices $N$, $D$ with the same rows and columns,
$\bigl[\begin{smallmatrix} N \\ D \end{smallmatrix}\bigr]$ is the matrix with two rows for
every row index, the row of $N$ and the row of $D$.
```

```{prf:theorem} Reductions between fractional problems
:label: thm-strong-reductions-extended-formulations-reduction
:enumerator: 4.6

Let $\mathcal{P}_1$ and $\mathcal{P}_2$ be fractional optimization problems with guarantees
$C_1, S_1$ and $C_2, S_2$ and signs $\tau_1$, $\tau_2$. Let $\mathcal{I} \mapsto \mathcal{I}^*$
and $s \mapsto s^*$ map the instances and the solutions of $\mathcal{P}_1$ to those of
$\mathcal{P}_2$, such that instances that satisfy $S_1$ are mapped to instances that satisfy
$S_2$, and let $M_1^{(n)}$, $M_1^{(d)}$, $M_2^{(n)}$, $M_2^{(d)}$ be matrices with rows indexed
by the instances and columns by the solutions of $\mathcal{P}_1$ such that for all instances
$\mathcal{I}$ that satisfy $S_1$ and all $s$

$$
\begin{aligned}
\tau_1 \bigl[C_1(\mathcal{I}) \operatorname{val}^d_{\mathcal{I}}(s) -
  \operatorname{val}^n_{\mathcal{I}}(s)\bigr]
&= \tau_2 \bigl[C_2(\mathcal{I}^*) \operatorname{val}^d_{\mathcal{I}^*}(s^*) -
  \operatorname{val}^n_{\mathcal{I}^*}(s^*)\bigr]\, M_1^{(n)}(\mathcal{I}, s) \\
&\quad + M_2^{(n)}(\mathcal{I}, s), \\
\operatorname{val}^d_{\mathcal{I}}(s)
&= \operatorname{val}^d_{\mathcal{I}^*}(s^*)\, M_1^{(d)}(\mathcal{I}, s)
  + M_2^{(d)}(\mathcal{I}, s) .
\end{aligned}
$$

Then, with
$M_1 = \bigl[\begin{smallmatrix} M_1^{(n)} \\ M_1^{(d)} \end{smallmatrix}\bigr]$ and
$M_2 = \bigl[\begin{smallmatrix} M_2^{(n)} \\ M_2^{(d)} \end{smallmatrix}\bigr]$,

$$
\begin{aligned}
\operatorname{fc}_{\mathrm{LP}}(\mathcal{P}_1, C_1, S_1) &\le
\operatorname{rank}_{\mathrm{LP}} M_2 + \operatorname{rank}_{\mathrm{LP}} M_1 +
\operatorname{rank}_+ M_1 \cdot \operatorname{fc}_{\mathrm{LP}}(\mathcal{P}_2, C_2, S_2), \\
\operatorname{fc}_{\mathrm{SDP}}(\mathcal{P}_1, C_1, S_1) &\le
\operatorname{rank}_{\mathrm{SDP}} M_2 + \operatorname{rank}_{\mathrm{SDP}} M_1 +
\operatorname{rank}_{\mathrm{psd}} M_1 \cdot
\operatorname{fc}_{\mathrm{SDP}}(\mathcal{P}_2, C_2, S_2) .
\end{aligned}
$$
```

The two conditions say that the slack matrix of $\mathcal{P}_1$ is the entrywise product of a
submatrix of the slack matrix of $\mathcal{P}_2$, with rows and columns selected by the two
maps, with $M_1$, plus $M_2$. The theorem on reductions with distortion for matrices in the core
gives the bound for the ranks, and the factorization theorem turns it into the statement. The
proof of the paper is the same, with the theorem on reductions between nonnegativity problems
(Theorem 2.22).

```{prf:proposition} Constant denominators
:label: prop-strong-reductions-extended-formulations-unit
:nonumber:

A fractional problem with $\operatorname{val}^d = 1$ has the LP and SDP formulation
complexities of the optimization problem with the objective $\operatorname{val}^n$ and the same
guarantees.
```

The paper remarks this after introducing fractional problems. For the proof, the slack matrix of
the fractional problem consists of the slack matrix of the optimization problem and of rows of
ones. A row of ones is the shift of an LP factorization and does not count towards the LP
rank, and in the same way for the SDP rank.

:::{note}
**Differences from the paper.**
- Soundness of an instance is the inequality
  $\tau \operatorname{val}^n \le \tau\, S \operatorname{val}^d$ for all solutions, without a
  quotient. For positive denominators this is the condition of the paper.
- Polyhedra and spectrahedra are given as in the core: an affine subspace with finitely many
  affine inequalities, or with an affine map into the symmetric matrices that has to be positive
  semidefinite. Equations are free.
- In Theorem 4.6 the matrices of the reduction need not be nonnegative; if they are not, their
  ranks are infinite and the bound is trivial. The rows of the stacked matrices are indexed by
  all instances, and the two conditions are required for the instances that satisfy the first
  soundness guarantee.
:::

## Coverage

This entry covers Section 4 of the paper: Definitions 4.1 to 4.3, Theorem 4.4, Definition 4.5
and Theorem 4.6. The framework for ordinary optimization problems is in the core: nonnegativity
problems and their proofs are the LP and SDP formulations of a matrix there (Definitions 2.14 to
2.18 and Theorem 2.20), reductions between them are the reductions with distortion for matrices
(Definition 2.21 and Theorem 2.22), and Definitions 2.23 to 2.25 and Theorems 2.26 and 3.2 are
the formulations of optimization problems, the factorization theorem and the reductions with
distortion. Not covered so far are the applications: matching on 3-regular graphs (Section 5),
sparsest cut and balanced separator (Section 6), the SDP hardness of MaxCUT (Section 7), the
Lasserre integrality gap for independent set (Section 8), the reductions from unique games
(Section 9) and the uniform linear program for graphs of bounded treewidth (Section 10). The
hardness results that the applications start from (Theorems 2.29 to 2.31) are not formalized.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/StrongReductions/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/strong-reductions-extended-formulations.md
```
