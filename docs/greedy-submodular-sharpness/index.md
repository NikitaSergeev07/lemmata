---
title: "Greedy adapts to sharpness"
numbering:
  headings: false
---

```{include} ../_generated/provenance/greedy-submodular-sharpness.md
```

:::{note}
This entry formalizes results of the paper *On the Unreasonable Effectiveness of the Greedy
Algorithm: Greedy Adapts to Sharpness* by Alfredo Torrico, Mohit Singh and Sebastian Pokutta
[@torrico2020greedy]: the guarantees of the greedy algorithm under monotonic and submodular
sharpness (Theorems 1 and 3), the classical guarantee (Corollary 1), and the basic facts about
sharpness (Lemmas 1 and 2); numbers refer to the arXiv version.
:::

Maximizing a monotone submodular set function subject to a cardinality constraint is NP-hard, and
the greedy algorithm, which adds an element of largest marginal value $k$ times, guarantees the
factor $1 - 1/e$, which is best possible in the worst case. In practice greedy does much better. The
paper explains this with *sharpness*, the discrete analogue of the Hölderian error bounds of
continuous optimization: near an optimal solution the function still gains a lot. Greedy adapts to
sharpness without knowing its parameters, and the guarantee improves from $1 - 1/e$ to
$1 - (1 - \theta/c)^{1/\theta}$, which tends to $1 - e^{-1/c}$ as $\theta \to 0$ and equals $1/c$
for $\theta = 1$.

## The problem and the greedy algorithm

```{prf:definition} Submodular functions
:label: def-greedy-submodular-sharpness-submodular
:nonumber:

For a set function $f$ on the finite subsets of a type, the *marginal value* of $e$ at $S$ is
$f_S(e) = f(S + e) - f(S)$. The function $f$ is *submodular* if $f_B(e) \le f_A(e)$ for all
$A \subseteq B$ and $e \notin B$, and *monotone* if $f(A) \le f(B)$ for $A \subseteq B$.
```

```{prf:definition} Optimal solutions
:label: def-greedy-submodular-sharpness-optimal
:nonumber:

For a finite ground set $V$ and $k \ge 1$, a set $S^\star \subseteq V$ with $|S^\star| \le k$ is an
*optimal solution* of $\max\{f(S) : S \subseteq V, |S| \le k\}$ if $f(S) \le f(S^\star)$ for all
feasible $S$.
```

```{prf:definition} The greedy algorithm
:label: def-greedy-submodular-sharpness-greedy
:nonumber:

A *run of the greedy algorithm* (Algorithm 1) consists of sets $S_0 = \emptyset$ and
$S_{i+1} = S_i + e_i$ for $i \lt k$, where $e_i \in V \setminus S_i$ has the largest marginal value
$f_{S_i}(e_i)$ among the elements of $V \setminus S_i$. The output is $S^g = S_k$.
```

## Sharpness

Monotonic sharpness measures the distance of $S$ from $S^\star$ by $|S^\star \setminus S|$ and asks
for a large total marginal value of the missing elements.

```{prf:definition} Monotonic sharpness
:label: def-greedy-submodular-sharpness-monotonic
:enumerator: 1

Let $c \ge 1$ and $\theta \in (0, 1]$. The function $f$ is *$(c, \theta)$-monotonic sharp* with
respect to an optimal solution $S^\star$ if for all $S \subseteq V$ with $|S| \le k$

$$
\sum_{e \in S^\star \setminus S} f_S(e)
  \ge \Big(\frac{|S^\star \setminus S|}{kc}\Big)^{1/\theta} f(S^\star) .
$$
```

Submodular sharpness measures the distance by the gap $f(S^\star) - f(S)$ and asks for a single
element with a large marginal value, a Polyak–Łojasiewicz inequality in the $\ell_\infty$-norm.

```{prf:definition} Submodular sharpness
:label: def-greedy-submodular-sharpness-submodular-sharp
:enumerator: 3

Let $c \ge 1$ and $\theta \in (0, 1]$. The function $f$ is *$(c, \theta)$-submodular sharp* with
respect to $S^\star$ if every $S \subseteq V$ with $|S| \le k$ and $f(S) \lt f(S^\star)$ has an
element $e \in S^\star \setminus S$ with

$$
f_S(e) \ge \frac{1}{kc}\,\big(f(S^\star) - f(S)\big)^{1-\theta} f(S^\star)^\theta .
$$
```

```{prf:lemma} Basic facts on submodular sharpness
:label: lem-greedy-submodular-sharpness-facts
:enumerator: 2

Let $f$ be monotone and submodular with $f(\emptyset) \ge 0$, and $S^\star$ an optimal solution.
Every $S$ with $|S| \le k$ and $f(S) \lt f(S^\star)$ has an element $e \in S^\star \setminus S$ with
$f_S(e) \ge (f(S^\star) - f(S))/k$, the inequality of submodular sharpness for $c = 1$ and
$\theta = 0$. Moreover, $(c, \theta)$-monotonic sharpness implies $(c, \theta)$-submodular
sharpness.
```

By submodularity and monotonicity,

$$
\Sigma = \sum_{e \in S^\star \setminus S} f_S(e) \ge f(S \cup S^\star) - f(S) \ge f(S^\star) - f(S),
$$

and some element has at least the average marginal value $\Sigma/|S^\star \setminus S|$. For the
first part, $|S^\star \setminus S| \le k$. For the second, monotonic sharpness gives
$|S^\star \setminus S| \le kc\,(\Sigma/f(S^\star))^\theta$, so the average is at least
$\Sigma^{1-\theta} f(S^\star)^\theta/(kc)$.

```{prf:lemma} Monotonicity in the parameters
:label: lem-greedy-submodular-sharpness-parameters
:nonumber:

If $f$ is $(c, \theta)$-monotonic sharp, or $(c, \theta)$-submodular sharp, then it is so for all
$(c', \theta')$ with $c' \ge c$ and $0 \lt \theta' \le \theta$.
```

Both right-hand sides are powers of numbers in $[0, 1]$, namely $|S^\star \setminus S|/(kc)$ and
$(f(S^\star) - f(S))/f(S^\star)$, which decrease as the exponent grows, divided by $c$. So the best
guarantee comes from the smallest $c$ and the largest $\theta$ (Lemmas 1 and 2 of the paper).

## The guarantees

```{prf:theorem} Greedy under submodular sharpness
:label: thm-greedy-submodular-sharpness-submodular
:enumerator: 3

Let $f$ be monotone with $f(\emptyset) \ge 0$, $k \ge 1$, $c \ge 1$, $\theta \in (0, 1]$, and let
$f$ be $(c, \theta)$-submodular sharp with respect to $S^\star \subseteq V$. Then every run of the
greedy algorithm returns a set with

$$
f(S^g) \ge \Big(1 - \Big(1 - \frac{\theta}{c}\Big)^{1/\theta}\Big) f(S^\star) .
$$
```

The greedy step gains at least the marginal value of the element given by sharpness, so
$a_i = f(S_i)$ satisfies $a_{i+1} \ge h(a_i) = a_i + (a - a_i)^{1-\theta} a^\theta/(kc)$ while
$a_i \lt a = f(S^\star)$. The comparison sequence
$b_i = a\big(1 - (1 - \theta i/(ck))^{1/\theta}\big)$ satisfies $h(b_i) \ge b_{i+1}$ by Bernoulli's
inequality for the exponent $1/\theta \ge 1$; this is the convexity of
$x \mapsto (1 - \theta x/(kc))^{1/\theta}$. The map $h$ increases up to
$a\big(1 - ((1-\theta)/(kc))^{1/\theta}\big)$, by Bernoulli's inequality for the exponent
$1 - \theta \le 1$, and all $b_i$ with $i \le k$ lie below this point. So $a_i \ge b_i$ implies
$a_{i+1} \ge h(a_i) \ge h(b_i) \ge b_{i+1}$ when $a_i$ lies below the point; otherwise
$a_{i+1} \ge a_i \ge b_{i+1}$ directly. At $i = k$ this is the guarantee.

```{prf:theorem} Greedy under monotonic sharpness
:label: thm-greedy-submodular-sharpness-monotonic
:enumerator: 1

Let $f$ be monotone and submodular with $f(\emptyset) \ge 0$, $k \ge 1$, $c \ge 1$,
$\theta \in (0, 1]$, and let $f$ be $(c, \theta)$-monotonic sharp with respect to an optimal
solution $S^\star$. Then every run of the greedy algorithm returns a set with
$f(S^g) \ge \big(1 - (1 - \theta/c)^{1/\theta}\big) f(S^\star)$.
```

By Lemma 2, $f$ is $(c, \theta)$-submodular sharp, and Theorem 3 applies.

```{prf:corollary} The classical guarantee
:label: cor-greedy-submodular-sharpness-classic
:enumerator: 1

Let $f$ be monotone and submodular with $f(\emptyset) \ge 0$, $k \ge 1$, and $S^\star$ an optimal
solution. Every run of the greedy algorithm returns a set with $f(S^g) \ge (1 - 1/e) f(S^\star)$.
```

With $\theta = 0$ and $c = 1$ (Lemma 2) the recursion becomes
$f(S^\star) - f(S_{i+1}) \le (1 - 1/k)(f(S^\star) - f(S_i))$, so
$f(S^\star) - f(S_k) \le (1 - 1/k)^k f(S^\star) \le e^{-1} f(S^\star)$.

:::{note}
**Differences from the paper.**
- Set functions are defined on all finite subsets of a type, and the problem is over the subsets of
  a finite ground set $V$. Instead of nonnegativity and $f(\emptyset) = 0$ only $f(\emptyset) \ge 0$
  is assumed, and monotonicity gives $f \ge 0$.
- The parameter $\theta$ ranges over $(0, 1]$, since the guarantee is not defined at $\theta = 0$.
  Submodular sharpness is required only for sets with $f(S) \lt f(S^\star)$; for the other sets the
  paper's inequality involves a power of a nonpositive number.
- Theorem 3 holds for every monotone function and every set $S^\star \subseteq V$ that satisfies the
  sharpness inequality; submodularity and the optimality of $S^\star$ are not needed.
- In the proof of Theorem 1 the paper applies the monotonicity of $h$ on the interval where $h$
  increases to $a_{i-1}$, which may lie beyond it. The formal proof treats this case separately.
- Corollary 1 is proved directly from the case $\theta = 0$ of the recursion. The paper argues by
  taking limits $c \to 1$ and $\theta \to 0$ in the guarantee of Theorem 1, where $\theta = 0$ is
  not allowed.
:::

## Coverage

This entry covers Definitions 1 and 3, Theorems 1 and 3, Corollary 1, Lemma 2, and the monotonicity
in the parameters from Lemmas 1 and 2. Not covered yet are dynamic sharpness (Definitions 2 and 4,
Theorems 2 and 4), the analysis of specific classes of functions (Propositions 1 to 4), the
reduction of monotonic sharpness to sets of size $k$ (Lemma 1), approximate sharpness, and the
experiments.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/GreedySharp/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/greedy-submodular-sharpness.md
```
