---
title: "Average case polyhedral complexity of the maximum stable set problem"
numbering:
  headings: false
---

```{include} ../_generated/provenance/average-case-stable-set.md
```

:::{note}
This entry formalizes results of the paper *Average case polyhedral complexity of the maximum
stable set problem* by Gábor Braun, Samuel Fiorini and Sebastian Pokutta [@braun2016average]:
so far the reduction behind the lower bounds in the non-uniform model (Lemma 4.2), which bounds
the formulation complexity of the stable set problem of every graph that contains a subdivided
clique as an induced subgraph, together with the stability number of this subdivision and the
upper bound by the number of stable sets that is used in Theorem 4.6. The probabilistic
statements of the paper are not formalized yet. The entry builds on
[Extended formulations: the core](../extended-formulations-core/index.md). Numbers refer to
the arXiv version.
:::

:::{admonition} Errata
:class: warning

**Proof of Lemma 4.2.** The stable set $S(b)$ is described as alternating along the two halves
of every path $P_{ij}$, "with one exception: if both $i, j \in b$ then we drop either $u_{ij}$
or $v_{ij}$". For $i, j \in b$ the alternation selects neither of the two middle vertices, since
they are at odd distance $\ell + 1$ from their ends, and there is nothing to drop; there are
$\ell$ inner vertices of the path in $S(b)$. Both middle vertices are selected when neither $i$
nor $j$ is in $b$, and this is the case in which one of them has to be dropped, as in the first
row of Figure 3 of the paper. The counting formulas of the proof are those of the corrected
description, and this is what is formalized.
:::

The paper studies how many inequalities a linear program needs for random instances of the
maximum stable set problem, in two models. In the *uniform* model one linear program has to
work for a whole family of graphs, which enter only through the objective function. In the
*non-uniform* model the graph $G$ is fixed and the linear program may depend on it; the
objective functions are those of the induced subgraphs of $G$. The lower bounds in the
non-uniform model for the random graph $G(n, p)$ have two parts: a subdivision of a clique
$K_t$ occurs in $G(n, p)$ as an induced subgraph with high probability, and a graph with such
an induced subgraph has formulation complexity at least $(3/2)^t - 2$. This entry contains the
second part.

## The stable set problem of a graph

The stable set problem of a graph $G$ in the non-uniform model (Definition 2.10) has the stable
sets of $G$ as feasible solutions and one objective function $f_H(S) = |S \cap V(H)|$ for
every induced subgraph $H$ of $G$, with the guarantee $f_H^* = \alpha(H)$. This is the
[independent set problem](../extended-formulations-core/index.md#def-extended-formulations-core-fc-independent-set)
of the core with factor $\rho = 1$, and $\operatorname{fc}(\mathrm{STAB}(G))$ denotes its
formulation complexity. By the
[factorization theorem for problems](../extended-formulations-core/index.md#thm-extended-formulations-core-problem-factorization)
it is the LP rank of the slack matrix, with the entries $\alpha(H) - |S \cap V(H)|$.

```{prf:proposition} Few stable sets
:label: prop-average-case-stable-set-few-stable-sets
:nonumber:

The formulation complexity of the stable set problem of a finite graph is at most the number of
its stable sets.
```

The slack matrix has one column for every stable set. In the proof of Theorem 4.6 this is the
step from a bound on the stability number of $G(n, p)$ to an upper bound on the formulation
complexity.

## The gadget

```{prf:definition} The vertices of the gadget
:label: def-average-case-stable-set-gadget-vertex
:nonumber:

For natural numbers $t$ and $\ell$, the gadget has the vertices $1, \dots, t$ of the complete
graph $K_t$ and, for every ordered pair $(i, j)$ of different vertices, $\ell + 1$ further
vertices $w_{ij}^1, \dots, w_{ij}^{\ell + 1}$.
```

```{prf:definition} The gadget
:label: def-average-case-stable-set-gadget
:nonumber:

The *gadget* $K_t^\sim$ is the graph on these vertices in which $i$ is adjacent to
$w_{ij}^1$, the vertex $w_{ij}^s$ is adjacent to $w_{ij}^{s+1}$, and $w_{ij}^{\ell + 1}$ is
adjacent to $w_{ji}^{\ell + 1}$. It is the subdivision of $K_t$ in which every edge $ij$ is
replaced by a path $P_{ij}$ with $2 \ell + 3$ edges; the vertices $u_{ij} = w_{ij}^{\ell+1}$ and
$v_{ij} = w_{ji}^{\ell + 1}$ are the two middle vertices of the path.
```

Dividing every path into the half that starts at $i$ and the half that starts at $j$ avoids
choosing a direction for the edges of $K_t$.

```{prf:proposition} The size of the gadget
:label: prop-average-case-stable-set-gadget-card
:nonumber:

The gadget has $t + (\ell + 1)\, t (t - 1)$ vertices.
```

```{prf:proposition} The stability number of the gadget
:label: prop-average-case-stable-set-gadget-stability
:nonumber:

For even $\ell$ and $t \ge 1$,
$\alpha(K_t^\sim) = 1 + (\ell + 1) \binom{t}{2}$.
```

This is equation (10) of the paper for $T = K_t$. On a path $P_{ij}$ a stable set has at most
$\ell + 1$ inner vertices, and at most $\ell$ if it contains both $i$ and $j$: the $2 \ell + 2$
inner vertices form $\ell + 1$ adjacent pairs, and without the neighbours of $i$ and $j$ the
remaining $2 \ell$ form $\ell$ adjacent pairs. So a stable set with $x$ vertices of $K_t$ has
at most $x + (\ell + 1) \binom{t}{2} - \binom{x}{2} \le 1 + (\ell + 1) \binom{t}{2}$ vertices.

## The lower bound

```{prf:lemma} A gadget gives a lower bound
:label: lem-average-case-stable-set-gadget-lower-bound
:enumerator: 4.2

Let $\ell$ be even. If a graph $G$ contains $K_t^\sim$ as an induced subgraph, then

$$
\operatorname{fc}(\mathrm{STAB}(G)) \ge \Bigl(\frac{3}{2}\Bigr)^{t} - 2 .
$$
```

For $b \subseteq [t]$ let $S(b)$ be the stable set of the gadget that contains $b$; on a half
path that starts at $i \in b$ the vertices $w_{ij}^s$ with $s$ even; and on a half path that
starts at $i \notin b$ those with $s$ odd, except that of the two middle vertices of a path with
both ends outside $b$ only one is taken. For $a \subseteq [t]$ consider two induced subgraphs:
the gadget of the vertices of $a$, and the matching formed by the middle vertices of its paths.
Their stability numbers are $1 + (\ell + 1) \binom{|a|}{2}$, for $a \ne \emptyset$, and
$\binom{|a|}{2}$, and $S(b)$ has $|a \cap b| + (\ell + 1) \binom{|a|}{2} - \binom{|a \cap b|}{2}$
vertices in the first and $\binom{|a|}{2} - \binom{|a \cap b|}{2}$ in the second. So the sum of
the two rows of the slack matrix for $a$ has the entry

$$
1 - |a \cap b| + 2 \binom{|a \cap b|}{2} = (1 - |a \cap b|)^2
$$

in the column of $S(b)$: the matrix of unique disjointness, without the row of the empty set.

Now let the slack matrix have an LP factorization with $r$ terms. Every pair $(a, b)$ of
disjoint sets with $a \ne \emptyset$ has the entry $1$, so one of the $r$ terms, or the shift,
is positive at the two rows of $a$ and the column of $S(b)$. The pairs with the same term form
a set of pairs of disjoint sets in which no $a$ meets a $b$ in exactly one element, so there are
at most $2^t$ of them by the
[lemma on sets of disjoint pairs](../extended-formulations-core/index.md#lem-extended-formulations-core-disjoint-pairs)
of the core. There are $3^t - 2^t$ such pairs, hence $(r + 1)\, 2^t \ge 3^t - 2^t$.

:::{note}
**Differences from the paper.** The stable set problem is the independent set problem of the
core for the factor one; its instances are sets of vertices, which stand for the induced
subgraphs. An induced subgraph isomorphic to the gadget is an embedding of graphs, an injective
map that preserves adjacency and non-adjacency. The lemma needs no finiteness of $G$. The bound
is stated as: every natural number below $(3/2)^t - 2$ is below the formulation complexity. The
paper passes through the nonnegative rank of the matrix of unique disjointness with one row
removed; here the counting argument of Kaibel and Weltge is applied directly to an LP
factorization of the slack matrix, which gives the same bound. Statements with stability numbers
are proved in doubled form, with $t (t - 1)$ in place of $\binom{t}{2}$.
:::

## Coverage

This entry covers Lemma 4.2, equation (10) for the complete graph, and the step from the number
of stable sets to the formulation complexity in the proof of Theorem 4.6. The framework of
Section 2 (Definitions 2.1, 2.3 and 2.6, Lemma 2.5, Theorem 2.7 and Theorem 2.12) is in the
core. Not covered so far are the uniform model (Main Theorem 3.1, Lemma 3.2 and Corollary 3.3,
which rest on Theorem 2.13), the average degree of the gadgets (Lemma 4.1), the existence of
gadgets in random graphs (Lemma 4.3), the lower bounds for $G(n, p)$ (Main Theorem 4.4 and
Corollary 4.5) and the probabilistic part of Theorem 4.6.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/AverageCaseSTAB/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/average-case-stable-set.md
```
