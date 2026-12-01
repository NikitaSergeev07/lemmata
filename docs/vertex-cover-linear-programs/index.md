---
title: "No small linear program approximates vertex cover within a factor 2 − ε"
numbering:
  headings: false
---

```{include} ../_generated/provenance/vertex-cover-linear-programs.md
```

:::{note}
This entry formalizes results of the paper *No small linear program approximates vertex cover
within a factor $2 - \epsilon$* by Abbas Bazzi, Samuel Fiorini, Sebastian Pokutta and Ola
Svensson [@bazzi2019small]: the reduction theorem for linear programming relaxations
(Theorem 4.4) and the reductions from the one-free-bit constraint satisfaction problem to vertex
cover and to independent set on the host graph, which prove Main Theorem 4.10 from the hardness
of the constraint satisfaction problem (Theorem 4.8). Numbers refer to the arXiv version.
:::

The standard linear programming relaxation of vertex cover, with a variable for every vertex and
a constraint for every edge, approximates the minimum cost of a vertex cover within a factor
$2$. The paper shows that no linear program of polynomial size does better, whatever its
variables and constraints are: for infinitely many $n$ there is a graph on $n$ vertices such
that every linear program of size $n^{o(\log n / \log \log n)}$ for vertex cover on this graph
has integrality gap $2 - o(1)$, and for independent set no such linear program achieves a
constant factor.

The proof has two steps. The first shows that the one-free-bit constraint satisfaction problem,
whose predicates have exactly two accepting configurations, cannot be approximated by small
linear programs. It combines the Sherali–Adams integrality gaps for unique games of Charikar,
Makarychev and Makarychev [@charikar2009integrality], the one-free-bit test of Bansal and Khot
[@bansal2009optimal], and the theorem of Chan, Lee, Raghavendra and Steurer that Sherali–Adams
relaxations are optimal among linear programs for constraint satisfaction problems
[@chan2016approximate]. This step is not formalized here. The second step is a reduction
from the constraint satisfaction problem to vertex cover and to independent set on one graph, in
the framework of Braun, Pokutta and Zink [@braun2014affine]. This entry formalizes the second
step on top of the entry
[Extended formulations: the core](../extended-formulations-core/index.md), where formulation
complexity and reductions between optimization problems are defined.

## Linear programming relaxations

An optimization problem consists of a set of feasible solutions and a set of instances, each of
which assigns a value or a cost to every feasible solution (Definition 4.1). A linear
programming relaxation is a system of linear inequalities together with a point for every
feasible solution and an affine function for every instance that takes the values of the
instance at these points (Definition 4.2). Its size is the number of inequalities, and it
achieves

- the approximation factor $\rho \ge 1$ for a minimization problem if
  $\mathrm{OPT}(\mathcal{I}) \le \rho\, \mathrm{LP}(\mathcal{I})$ for all instances,
- the approximation factor $\rho \ge 1$ for a maximization problem if
  $\mathrm{LP}(\mathcal{I}) \le \rho\, \mathrm{OPT}(\mathcal{I})$ for all instances, and
- completeness $c$ and soundness $s$ for a maximization problem if
  $\mathrm{LP}(\mathcal{I}) \le c$ for all instances with $\mathrm{OPT}(\mathcal{I}) \le s$,

where $\mathrm{LP}(\mathcal{I})$ is the optimum of the affine function of the instance over the
solutions of the system. The least size of such a relaxation is the formulation complexity
$\operatorname{fc}_+(\Pi, \rho)$ or $\operatorname{fc}_+(\Pi, c, s)$. In the
[core](../extended-formulations-core/index.md#def-extended-formulations-core-fc-lp) these are
formulation complexities with a completeness guarantee, the bound required of the linear
program, and a soundness guarantee, which selects the instances for which it is required.

```{prf:theorem} Reduction to a minimization problem
:label: thm-vertex-cover-linear-programs-reduction
:enumerator: 4.4

Let $\Pi_1$ be a maximization problem and $\Pi_2$ a minimization problem, and let every instance
$\mathcal{I}_1$ and every solution $S_1$ of $\Pi_1$ be mapped to an instance $\mathcal{I}_2$ and
a solution $S_2$ of $\Pi_2$ with

$$
\operatorname{Val}_{\mathcal{I}_1}(S_1)
  = \mu - \zeta_{\mathcal{I}_1} \operatorname{Cost}_{\mathcal{I}_2}(S_2),
\qquad
\mathrm{OPT}(\mathcal{I}_1) = \mu - \zeta_{\mathcal{I}_1} \mathrm{OPT}(\mathcal{I}_2),
$$

where $\zeta_{\mathcal{I}_1} \ge 0$ and $\mu$ does not depend on the instance. Then for
$c, s < \mu$

$$
\operatorname{fc}_+(\Pi_1, c, s)
  \le \operatorname{fc}_+ \Bigl( \Pi_2, \frac{\mu - s}{\mu - c} \Bigr) .
$$
```

The same system of inequalities serves both problems: the point of $S_1$ is the point of $S_2$,
and the affine function of $\mathcal{I}_1$ is $\mu - \zeta_{\mathcal{I}_1}$ times the one of
$\mathcal{I}_2$. In the formalization the theorem is a case of the
[reduction with a rescaled and shifted slack](../extended-formulations-core/index.md#thm-extended-formulations-core-map-reduction)
of the core, and the second identity is needed only as the inequality
$\zeta_{\mathcal{I}_1} \mathrm{OPT}(\mathcal{I}_2) \ge \mu - s$ for the instances
$\mathcal{I}_1$ with optimum at most $s$.

```{prf:theorem} Reduction to a maximization problem
:label: thm-vertex-cover-linear-programs-reduction-max
:nonumber:

Let $\Pi_1$ and $\Pi_2$ be maximization problems, and let every instance and every solution of
$\Pi_1$ be mapped to an instance and a solution of $\Pi_2$ with

$$
\operatorname{Val}_{\mathcal{I}_1}(S_1)
  = \zeta_{\mathcal{I}_1} \operatorname{Val}_{\mathcal{I}_2}(S_2) - \mu,
\qquad
\mathrm{OPT}(\mathcal{I}_1) = \zeta_{\mathcal{I}_1} \mathrm{OPT}(\mathcal{I}_2) - \mu,
$$

where $\zeta_{\mathcal{I}_1} \ge 0$. Then for $\mu + c \ge 0$ and $\mu + s > 0$

$$
\operatorname{fc}_+(\Pi_1, c, s)
  \le \operatorname{fc}_+ \Bigl( \Pi_2, \frac{\mu + c}{\mu + s} \Bigr) .
$$
```

This is the form for reductions between maximization problems that the paper mentions after
Theorem 4.4.

## Vertex cover and independent set

```{prf:definition} Vertex covers
:label: def-vertex-cover-linear-programs-vertex-cover
:nonumber:

A vertex cover of a graph $G$ is a set of vertices that contains an endpoint of every edge.
```

```{prf:definition} Independent sets
:label: def-vertex-cover-linear-programs-independent-set
:nonumber:

An independent set of a graph $G$ is a set of vertices that contains no edge.
```

Both problems are considered on a fixed graph $G = (V, E)$, with one instance for every induced
subgraph $H$, which is given by its set $W = V(H)$ of vertices.

```{prf:definition} The optimum of a vertex cover instance
:label: def-vertex-cover-linear-programs-vertex-cover-opt
:enumerator: 4.5

For a set $W$ of vertices, the cost of a vertex cover $U$ of $G$ is $|U \cap W|$, and
$\mathrm{OPT}(W)$ is the infimum of the costs of the vertex covers of $G$.
```

```{prf:definition} The vertex cover problem
:label: def-vertex-cover-linear-programs-fc-vertex-cover
:enumerator: 4.5

The problem $\mathrm{VertexCover}(G)$ has the vertex covers of $G$ as feasible solutions and an
instance for every set $W$ of vertices, with the cost $|U \cap W|$. Its formulation complexity
$\operatorname{fc}_+(\mathrm{VertexCover}(G), \rho)$ is the least size of a linear programming
relaxation with $\mathrm{LP}(W) \ge \mathrm{OPT}(W) / \rho$ for all $W$.
```

```{prf:definition} The optimum of an independent set instance
:label: def-vertex-cover-linear-programs-independent-set-opt
:enumerator: 4.6

For a set $W$ of vertices, the value of an independent set $I$ of $G$ is $|I \cap W|$, and
$\mathrm{OPT}(W)$ is the supremum of the values of the independent sets of $G$.
```

```{prf:definition} The independent set problem
:label: def-vertex-cover-linear-programs-fc-independent-set
:enumerator: 4.6

The problem $\mathrm{IndependentSet}(G)$ has the independent sets of $G$ as feasible solutions
and an instance for every set $W$ of vertices, with the value $|I \cap W|$. Its formulation
complexity $\operatorname{fc}_+(\mathrm{IndependentSet}(G), \rho)$ is the least size of a linear
programming relaxation with $\mathrm{LP}(W) \le \rho\, \mathrm{OPT}(W)$ for all $W$.
```

The instances have costs $0$ and $1$ on the vertices, which makes the lower bounds stronger. A
vertex cover of $G$ meets $W$ in a vertex cover of the induced subgraph, and every vertex cover
of the induced subgraph extends to one of $G$, so $\mathrm{OPT}(W)$ is the vertex cover number
of the induced subgraph; similarly for independent sets.

```{prf:proposition} The optima are attained
:label: prop-vertex-cover-linear-programs-optimum
:nonumber:

Let $G$ be a graph on finitely many vertices and $W$ a set of vertices. Then some vertex cover
$U$ has $|U \cap W|$ equal to the optimum of the vertex cover instance, and no vertex cover has
less; and some independent set $I$ has $|I \cap W|$ equal to the optimum of the independent set
instance, and no independent set has more.
```

```{prf:proposition} Larger factors are easier
:label: prop-vertex-cover-linear-programs-monotone
:nonumber:

Let $G$ be a graph on finitely many vertices and $\rho \le \rho'$. Then
$\operatorname{fc}_+(\mathrm{IndependentSet}(G), \rho')
  \le \operatorname{fc}_+(\mathrm{IndependentSet}(G), \rho)$,
and if $\rho > 0$ also
$\operatorname{fc}_+(\mathrm{VertexCover}(G), \rho')
  \le \operatorname{fc}_+(\mathrm{VertexCover}(G), \rho)$.
```

## One-free-bit constraint satisfaction problems

```{prf:definition} One-free-bit predicates
:label: def-vertex-cover-linear-programs-one-free-bit
:enumerator: 2.1

A one-free-bit predicate of arity $k$ on the Boolean variables $x_1, \dots, x_n$ consists of a
set $S$ of $k$ variables and two different assignments
$\alpha_1, \alpha_2 \in \{0, 1\}^S$, its accepting configurations.
```

```{prf:definition} Satisfied predicates
:label: def-vertex-cover-linear-programs-satisfies
:enumerator: 2.1

An assignment $x \in \{0, 1\}^n$ satisfies the predicate if its restriction to $S$ is
$\alpha_1$ or $\alpha_2$.
```

```{prf:definition} The value of an assignment
:label: def-vertex-cover-linear-programs-csp-value
:enumerator: 4.7

For a set $\mathcal{P}$ of predicates and an assignment $x$, the value
$\operatorname{Val}_{\mathcal{P}}(x)$ is the fraction of the predicates of $\mathcal{P}$ that
$x$ satisfies.
```

```{prf:definition} The one-free-bit constraint satisfaction problem
:label: def-vertex-cover-linear-programs-fc-one-free-bit
:enumerator: 4.7

The problem $\text{1F-CSP}(n, k)$ has the assignments $x \in \{0, 1\}^n$ as feasible solutions
and an instance for every nonempty set $\mathcal{P}$ of one-free-bit predicates of arity $k$,
with the value $\operatorname{Val}_{\mathcal{P}}(x)$. Its formulation complexity
$\operatorname{fc}_+(\text{1F-CSP}(n, k), c, s)$ is the least size of a linear programming
relaxation with $\mathrm{LP}(\mathcal{P}) \le c$ for all $\mathcal{P}$ with
$\mathrm{OPT}(\mathcal{P}) \le s$.
```

Theorem 4.8 of the paper states that for every $\varepsilon > 0$ there is an arity $k$ with
$\operatorname{fc}_+(\text{1F-CSP}(n, k), 1 - \varepsilon, \varepsilon)
  \ge n^{\Omega(\log n / \log \log n)}$
for infinitely many $n$. It is the result of the first step of the proof and is not part of
this entry.

## The host graph

The host graph is a universal version of the graph of Feige, Goldwasser, Lovász, Safra and
Szegedy [@feige1996interactive]: it encodes all predicates at once.

```{prf:definition} The vertices of the host graph
:label: def-vertex-cover-linear-programs-host-vertex
:enumerator: 4.9

The vertices of the host graph $G^*(n, k)$ are the pairs $(P, \alpha)$ of a one-free-bit
predicate $P$ of arity $k$ on $n$ variables and one of its two accepting configurations
$\alpha$.
```

```{prf:definition} The host graph
:label: def-vertex-cover-linear-programs-host-graph
:enumerator: 4.9

Two vertices $(P_1, \alpha_1)$ and $(P_2, \alpha_2)$ of $G^*(n, k)$ are adjacent if the
configurations are incompatible: $\alpha_1(i) \ne \alpha_2(i)$ for a common variable $x_i$ of
the two predicates.
```

```{prf:proposition} The size of the host graph
:label: prop-vertex-cover-linear-programs-host-card
:nonumber:

The host graph $G^*(n, k)$ has $2 \binom{n}{k} \binom{2^k}{2}$ vertices.
```

For a fixed arity this is a polynomial in $n$. For an assignment $x$ let $I(x)$ be the set of
the vertices $(P, \alpha)$ such that $x$ extends $\alpha$, and $U(x)$ its complement. Two
configurations that $x$ extends are compatible, so $I(x)$ is an independent set and $U(x)$ is a
vertex cover. Conversely, the configurations in an independent set $I$ are pairwise compatible,
so some assignment $x$ extends all of them: $I \subseteq I(x)$, and the complementary vertex
cover contains $U(x)$. Hence the vertex covers $U(x)$ and the independent sets $I(x)$ attain the
optima of all instances.

For a set $\mathcal{P}$ of $m$ predicates let $W(\mathcal{P})$ be the set of the $2m$ vertices
$(P, \alpha)$ with $P \in \mathcal{P}$. If $x$ satisfies $P$, it extends exactly one of the two
accepting configurations, and otherwise none. Therefore

$$
\operatorname{Val}_{\mathcal{P}}(x)
  = \frac{1}{m}\, |I(x) \cap W(\mathcal{P})|
  = 2 - \frac{1}{m}\, |U(x) \cap W(\mathcal{P})| .
$$

## From constraint satisfaction to vertex cover and independent set

```{prf:theorem} From constraint satisfaction to vertex cover
:label: thm-vertex-cover-linear-programs-vertex-cover
:enumerator: 4.10

For all $n$ and $k$ and all $c, s < 2$,

$$
\operatorname{fc}_+(\text{1F-CSP}(n, k), c, s)
  \le \operatorname{fc}_+ \Bigl( \mathrm{VertexCover}(G^*(n, k)), \frac{2 - s}{2 - c} \Bigr) .
$$
```

This is the reduction to a minimization problem with the maps
$\mathcal{P} \mapsto W(\mathcal{P})$ and $x \mapsto U(x)$, the shift $\mu = 2$ and the factor
$\zeta_{\mathcal{P}} = 1/m$.

```{prf:theorem} From constraint satisfaction to independent set
:label: thm-vertex-cover-linear-programs-independent-set
:enumerator: 4.10

For all $n$ and $k$ and all $c \ge 0$ and $s > 0$,

$$
\operatorname{fc}_+(\text{1F-CSP}(n, k), c, s)
  \le \operatorname{fc}_+ \Bigl( \mathrm{IndependentSet}(G^*(n, k)), \frac{c}{s} \Bigr) .
$$
```

This is the reduction to a maximization problem with the maps
$\mathcal{P} \mapsto W(\mathcal{P})$ and $x \mapsto I(x)$ and the shift $\mu = 0$.

```{prf:corollary} Hardness from the hardness of constraint satisfaction
:label: cor-vertex-cover-linear-programs-hardness
:enumerator: 4.10

For all $n$ and $k$ and $0 \le \varepsilon < 2/3$,

$$
\operatorname{fc}_+ \bigl( \mathrm{VertexCover}(G^*(n, k)), 2 - 3 \varepsilon \bigr)
  \ge \operatorname{fc}_+(\text{1F-CSP}(n, k), 1 - \varepsilon, \varepsilon),
$$

and for $0 < \varepsilon \le 1/2$,

$$
\operatorname{fc}_+ \bigl( \mathrm{IndependentSet}(G^*(n, k)), 1/(2 \varepsilon) \bigr)
  \ge \operatorname{fc}_+(\text{1F-CSP}(n, k), 1 - \varepsilon, \varepsilon) .
$$
```

For $c = 1 - \varepsilon$ and $s = \varepsilon$ the factors of the two theorems are
$(2 - \varepsilon)/(1 + \varepsilon) \ge 2 - 3 \varepsilon$ and
$(1 - \varepsilon)/\varepsilon \ge 1/(2 \varepsilon)$. Together with Theorem 4.8 and the size of
the host graph, the corollary gives Main Theorem 4.10 of the paper: for every $\varepsilon > 0$
and infinitely many $N$ there is a graph $G$ on $N$ vertices with
$\operatorname{fc}_+(\mathrm{VertexCover}(G), 2 - \varepsilon)$ and
$\operatorname{fc}_+(\mathrm{IndependentSet}(G), 1/\varepsilon)$ at least
$N^{\Omega(\log N / \log \log N)}$.

:::{note}
**Differences from the paper.**
- Theorem 4.8, and with it Main Theorem 4.10 as an unconditional statement, rests on results
  that are not formalized: the integrality gaps of Charikar, Makarychev and Makarychev, the
  soundness of the test of Bansal and Khot, and the theorem of Chan, Lee, Raghavendra and
  Steurer. The entry proves the inequalities between the formulation complexities, which hold
  for all $n$, $k$, $c$ and $s$.
- Theorem 4.4 is stated with a lower bound on the costs in place of the optimum of the
  minimization problem and needs exactness only as an inequality for the instances with
  optimum at most $s$. The form for two maximization problems is stated as a theorem.
- The instances of vertex cover and independent set are given by sets of vertices instead of
  induced subgraphs, and the optimum is taken over the vertex covers and independent sets of
  the whole graph, as in Problems 4.5 and 4.6.
- An accepting configuration of a predicate with the set $S$ of variables is an assignment of
  all variables that is $0$ outside $S$, and a predicate is the pair of $S$ and the set of its
  two accepting configurations. The instances of the constraint satisfaction problem are the
  nonempty sets of predicates.
- The paper writes $\rho_2 = (2 - \varepsilon)/(2 - (1 - \varepsilon)) \ge 2 - 3 \varepsilon$
  for vertex cover and $\rho_2 = (1 - \varepsilon)/\varepsilon \ge 1/(2 \varepsilon)$ for
  independent set; the corollary passes to the smaller factors by monotonicity.
:::

## Coverage

- **Covered.** Theorem 4.4 and its form for maximization problems; Problems 4.5, 4.6 and 4.7
  and Definition 2.1; the host graph of Definition 4.9 with its number of vertices; the
  reductions in the proof of Main Theorem 4.10.
- **In the core.** Definitions 4.1 to 4.3, linear programming relaxations and reductions, are
  the formulation complexity and the reductions of
  [Extended formulations: the core](../extended-formulations-core/index.md).
- **Not covered.** Section 3, the Sherali–Adams integrality gap for the one-free-bit constraint
  satisfaction problem, with Lemmas 2.2, 2.3, 3.4 and 3.5 and Corollary 3.7; Theorem 4.8;
  Theorem 1.1 and Main Theorem 4.10 as unconditional statements; Section 5, the upper bound for
  independent set; Section 6, vertex cover in hypergraphs; Corollary 7.1.

## The formal statements at a glance

```{include} ../_generated/verification/vertex-cover-linear-programs.md
```
