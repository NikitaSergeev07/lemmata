---
title: "Common information and unique disjointness"
numbering:
  headings: false
---

```{include} ../_generated/provenance/common-information-unique-disjointness.md
```

:::{note}
This entry formalizes results of the paper *Common information and unique disjointness* by Gábor
Braun and Sebastian Pokutta [@braun2013common; @braun2016common]: the bound on the entropy of a
bit by the Hellinger distance (Lemma 2.4), the cut-and-paste property of nonnegative
factorizations (Lemma 3.5), the lower bound on the common information of the matrices with the
pattern of unique disjointness (Theorem 4.1), the nonnegative rank of the shifts of the unique
disjointness matrix (Theorem 4.4), and the resulting bound for approximations of the correlation
polytope (Theorem 4.5). Numbers refer to revision 5 of the full version, ECCC report TR13-056.
:::

The unique disjointness matrix has a row and a column for every subset of
$[n] = \{1, \dots, n\}$. Its entry at $(a, b)$ is $1$ if $a$ and $b$ are disjoint and $0$ if they
have exactly one common element; the other entries are not prescribed. Every nonnegative matrix
with this pattern has exponential nonnegative rank, and this is the source of the lower bounds
for the correlation, cut, stable set and traveling salesman polytopes in the entry
[Exponential lower bounds for polytopes in combinatorial optimization](../exponential-lower-bounds-polytopes/index.md).

Approximation needs more. The slack matrix of the correlation polytope inside the dilate by
$\rho$ of its relaxation has the entries $\rho$ and $\rho - 1$ in place of $1$ and $0$. For
$\rho > 1$ all its entries are positive, so no bound that looks only at the zero pattern applies.
Braun, Fiorini, Pokutta and Steurer [@braun2015approximation] proved that the nonnegative rank of
such a shift still grows faster than every polynomial for $\rho = O(n^{1/2 - \epsilon})$, and
Braverman and Moitra [@braverman2013information] reached $\rho = O(n^{1 - \epsilon})$ with an
argument from information complexity, which matches the hardness of approximating the maximum
clique [@hastad1999clique].

The paper recasts and sharpens the argument through *common information*
[@wyner1975common]. A nonnegative factorization of a matrix $M$ makes the random row $A$ and
the random column $B$ of $M$ independent given the index $\Pi$ of the term of the factorization,
the *seed*. The information $I[A, B; \Pi \mid Z]$ that a seed has about the row and the column,
given a condition $Z$, is at most the logarithm of the number of terms, so a lower bound on it
for all seeds is a lower bound on the nonnegative rank. Seeds, conditions, the common
information $C[M \mid Z]$ and its bound by $\ln \operatorname{rank}_+ M$ are defined and proved
in the entry [Extended formulations: the core](../extended-formulations-core/index.md), together
with the calculus of entropy and mutual information for finite probability spaces. This entry
adds what is special to unique disjointness: the condition, the reduction to one element of the
ground set by the direct sum property, and the bound for one element through the Hellinger
distance. The result is the bound $\operatorname{rank}_+ M \ge 2^{n/(8\rho)}$ for the shifts.

Entropies and mutual informations are in nats here, as in the core, and $\ln$ is the natural
logarithm. The paper works in bits, so its bounds appear with a factor $\ln 2$.

## The entropy of a bit and the Hellinger distance

```{prf:theorem} Lin's inequality
:label: thm-common-information-unique-disjointness-lin
:nonumber:

For $0 \le p \le 1$ the entropy $h(p) = -p \ln p - (1 - p) \ln (1 - p)$ of a coin with bias $p$
satisfies

$$
h(p) \le 2 \ln 2 \, \sqrt{p (1 - p)} .
$$
```

This is Theorem 8 of @lin1991divergence; in bits the factor $\ln 2$ disappears. Equality holds
at $p = 0$, $p = 1/2$ and $p = 1$. For the proof let
$\psi(p) = 2 \ln 2 \sqrt{p(1 - p)} - h(p)$. It is symmetric about $1/2$, vanishes at $0$ and
$1/2$, and for $s = \sqrt{p(1 - p)}$

$$
\psi''(p) = \frac{1}{s^2} \Bigl(1 - \frac{\ln 2}{2 s}\Bigr) .
$$

Let $p_0 \lt 1/2$ be the point with $s = \ln 2 / 2$. On $[p_0, 1/2]$ the function $\psi$ is
convex with $\psi'(1/2) = 0$, so it decreases to $\psi(1/2) = 0$ and is nonnegative. On
$[0, p_0]$ it is concave, so it is at least the smaller of $\psi(0) = 0$ and $\psi(p_0) \ge 0$.
The proofs below use the homogeneous form: for $q_0, q_1 \ge 0$,

$$
q_0 \ln \frac{q_0 + q_1}{q_0} + q_1 \ln \frac{q_0 + q_1}{q_1} \le 2 \ln 2 \, \sqrt{q_0 q_1} .
$$

```{prf:definition} Squared Hellinger distance
:label: def-common-information-unique-disjointness-hellinger
:enumerator: 2.3

The *squared Hellinger distance* of two distributions $\mu$ and $\nu$ on a finite set is

$$
h^2(\mu; \nu) = 1 - \sum_{\pi} \sqrt{\mu(\pi)\, \nu(\pi)} .
$$
```

For distributions this is $\frac{1}{2} \sum_\pi (\sqrt{\mu(\pi)} - \sqrt{\nu(\pi)})^2$, half of
the squared Euclidean distance of the square roots.

```{prf:lemma} The entropy of a bit
:label: lem-common-information-unique-disjointness-entropy-hellinger
:enumerator: 2.4

Let $S$ be a random bit and $Y$ a random variable with finitely many values. Then

$$
H[S \mid Y] \le 2 \ln 2 \sum_{k} \sqrt{P[S = 0, Y = k] \; P[S = 1, Y = k]} .
$$
```

The left side is the sum over $k$ of the left side of the homogeneous form of Lin's inequality
for $q_s = P[S = s, Y = k]$. The sum on the right equals
$\sqrt{P[S = 0]\, P[S = 1]}\, (1 - h^2(Y_0; Y_1))$, where $Y_s$ is the distribution of $Y$ given
$S = s$; this is the form of the lemma in the paper. For a uniform bit it gives the second
statement of the lemma:

```{prf:lemma} Mutual information and Hellinger distance
:label: lem-common-information-unique-disjointness-mutual-info-hellinger
:enumerator: 2.4

Let $S$ be a uniform random bit and $Y$ a random variable with finitely many values, and let
$Y_0$ and $Y_1$ be the distributions of $Y$ given $S = 0$ and given $S = 1$. Then

$$
I[S; Y] \ge \ln 2 \cdot h^2(Y_0; Y_1) .
$$
```

Indeed $I[S; Y] = H[S] - H[S \mid Y]$ with $H[S] = \ln 2$, and the bound of the previous lemma
is $\ln 2 \, (1 - h^2(Y_0; Y_1))$ for a uniform bit.

## Cut and paste

```{prf:lemma} Cut and paste
:label: lem-common-information-unique-disjointness-cut-and-paste
:enumerator: 3.5

Let $M = TU$ be a nonnegative factorization with finitely many terms. For rows $a_1$, $a_2$ and
columns $b_1$, $b_2$,

$$
\sum_{k} \sqrt{T_{a_1 k} U_{k b_1}\, T_{a_2 k} U_{k b_2}}
  = \sum_{k} \sqrt{T_{a_1 k} U_{k b_2}\, T_{a_2 k} U_{k b_1}}
  \le \sqrt{M_{a_1 b_2}\, M_{a_2 b_1}} .
$$

If $M_{a_1 b_1}$ and $M_{a_2 b_2}$ are positive, then the distributions
$\Pi_{ab}(k) = T_{ak} U_{kb} / M_{ab}$ of the seed given the row $a$ and the column $b$ satisfy

$$
h^2(\Pi_{a_1 b_1}; \Pi_{a_2 b_2}) \ge
  1 - \sqrt{\frac{M_{a_1 b_2}\, M_{a_2 b_1}}{M_{a_1 b_1}\, M_{a_2 b_2}}} .
$$
```

The two sums have the same terms, because the product under the square root does not see which
row is paired with which column. This is the place where the product structure of a seed is
used: a rank-one term cannot tell the pairs $(a_1, b_1)$, $(a_2, b_2)$ from the pairs
$(a_1, b_2)$, $(a_2, b_1)$. The inequality is the Cauchy–Schwarz inequality, and the second
display is the first one divided by $\sqrt{M_{a_1 b_1} M_{a_2 b_2}}$.

## The condition

Let $A$ and $B$ be the random row and the random column of $M$, two subsets of $[n]$. The paper
adds $n$ fair coins $C_1, \dots, C_n$, independent of $(A, B)$, and lets $D_i$ be the indicator of
$i \in A$ if $C_i$ shows heads and the indicator of $i \in B$ if $C_i$ shows tails. The condition
is the event $D = 0$ together with the random variable $C$: the coins decide for every element
whether it is forbidden in the row or in the column. In the core a condition is given by its
conditional probabilities given the row and the column, up to a common factor.

```{prf:definition} The condition of unique disjointness
:label: def-common-information-unique-disjointness-condition
:nonumber:

The values of the condition are the subsets $c \subseteq [n]$, the sets of the elements whose
coin shows heads. The weight of $c$ given the row $a$ and the column $b$ is

$$
\omega_c(a, b) = \begin{cases} 1 & \text{if } a \cap c = \emptyset \text{ and } b \subseteq c, \\
  0 & \text{otherwise.} \end{cases}
$$
```

A triple $(a, b, c)$ of weight one has $a \cap b = \emptyset$, so $M_{ab} = 1$ there for a
matrix with the pattern of unique disjointness. Hence under the condition the triple $(A, B, C)$
is uniform on the $4^n$ triples of weight one: for every element $i$ independently, the coin is
heads or tails, the forbidden set does not contain $i$, and the other set contains it or not.

## The common information of unique disjointness

```{prf:theorem} Common information of unique disjointness
:label: thm-common-information-unique-disjointness-common-info
:enumerator: 4.1

Let $M$ be a nonnegative matrix whose rows and columns are the subsets of $[n]$, with

$$
M_{ab} = \begin{cases} 1 & \text{if } a \cap b = \emptyset, \\
  1 - \varepsilon & \text{if } |a \cap b| = 1, \end{cases}
$$

and arbitrary nonnegative entries elsewhere. Then the common information of $M$ given the
condition of unique disjointness satisfies

$$
C[M \mid D = 0, C] \ge \ln 2 \cdot \frac{\varepsilon n}{8},
$$

which is $\varepsilon n / 8$ bits.
```

The proof bounds $I[A, B; \Pi \mid D = 0, C]$ for the seed $\Pi$ of an arbitrary nonnegative
factorization $M = TU$, in three steps.

*One element at a time.* Let $A_j$ and $B_j$ be the indicators of $j \in A$ and $j \in B$. Under
the condition the pairs $(A_j, B_j)$ are independent given $C$, so the direct sum property of
the core gives

$$
I[A, B; \Pi \mid D = 0, C] \ge \sum_{j = 1}^{n} I[A_j, B_j; \Pi \mid D = 0, C] .
$$

*The law of one element.* Fix $j$ and write $c'$ for the coins of the other elements. Let
$\tau_s(c', k)$ be the sum of $T_{ak}$ over the rows $a$ that avoid the heads of $c'$ and have
$A_j = s$, and $\upsilon_t(c', k)$ the sum of $U_{kb}$ over the columns $b$ that avoid the tails
of $c'$ and have $B_j = t$. If $C_j$ shows heads, then $A_j = 0$, and the probability of
$B_j = t$, $\Pi = k$ and the coins is $\tau_0 \upsilon_t / 4^n$. If $C_j$ shows tails, then
$B_j = 0$, and the probability of $A_j = s$, $\Pi = k$ and the coins is
$\tau_s \upsilon_0 / 4^n$. Since the rows and columns in these sums are disjoint outside of $j$,
the pattern of $M$ gives, with $N = 2^{n - 1}$,

$$
\sum_k \tau_0 \upsilon_0 = \sum_k \tau_0 \upsilon_1 = \sum_k \tau_1 \upsilon_0 = N, \qquad
\sum_k \tau_1 \upsilon_1 = (1 - \varepsilon) N .
$$

*The bound for one element.* Given the coins, the pair $(A_j, B_j)$ is determined by the bit
$A_j \vee B_j$, which is uniform. The lemma on the entropy of a bit, applied given $\Pi$ and the
coins, yields

$$
I[A_j, B_j; \Pi \mid D = 0, C] \ge \ln 2 - \frac{2 \ln 2}{4^n} \sum_{c'} \sum_k
  \bigl(\sqrt{\tau_0 \upsilon_0 \cdot \tau_0 \upsilon_1}
    + \sqrt{\tau_0 \upsilon_0 \cdot \tau_1 \upsilon_0}\bigr) .
$$

Put $p = \sqrt{\tau_0 \upsilon_0}$, $q = \sqrt{\tau_0 \upsilon_1}$,
$r = \sqrt{\tau_1 \upsilon_0}$ and $t = \sqrt{\tau_1 \upsilon_1}$. Cut and paste is the identity
$q r = p t$. With it, $(q + r - 2p)^2 \ge 0$ reads
$4pq + 4pr \le q^2 + r^2 + 4p^2 + 2pt$, and summing over $k$ and using the Cauchy–Schwarz
inequality for $\sum_k pt$ gives

$$
4 \sum_k (pq + pr) \le 6N + 2N\sqrt{1 - \varepsilon} \le 8N - \varepsilon N .
$$

There are $2^{n-1}$ values of $c'$, so the double sum above is at most
$4^n (1 - \varepsilon/8)/2$ and $I[A_j, B_j; \Pi \mid D = 0, C] \ge \ln 2 \cdot \varepsilon / 8$.

In the paper the last step is phrased with the distributions $\Pi_{st}$ of the seed given
$A_j = s$ and $B_j = t$: the two terms are $h^2(\Pi_{00}; \Pi_{01})$ and
$h^2(\Pi_{00}; \Pi_{10})$, their sum is at least $\frac{1}{2} h^2(\Pi_{01}; \Pi_{10})$ by the
triangle inequality, and $h^2(\Pi_{01}; \Pi_{10}) \ge 1 - \sqrt{1 - \varepsilon}$ by cut and
paste. The inequality $(q + r - 2p)^2 \ge 0$ is the triangle inequality in this form.
Apart from the cut-and-paste property, which is stronger for seeds than for communication
protocols, the proof is the one of Bar-Yossef, Jayram, Kumar and Sivakumar
[@baryossef2004information] for the communication complexity of disjointness (Remark 4.2 of the
paper).

## Nonnegative rank and approximations of the correlation polytope

```{prf:theorem} Nonnegative rank of shifted unique disjointness
:label: thm-common-information-unique-disjointness-nonneg-rank
:enumerator: 4.4

Let $\rho > 0$ and let $M$ be a nonnegative matrix whose rows and columns are the subsets of
$[n]$, with $M_{ab} = \rho$ if $a \cap b = \emptyset$ and $M_{ab} = \rho - 1$ if
$|a \cap b| = 1$. Then

$$
\operatorname{rank}_+ M \ge 2^{n / (8\rho)} .
$$
```

The matrix $M / \rho$ has the pattern of Theorem 4.1 with $\varepsilon = 1/\rho$, and it has the
same nonnegative rank as $M$. By the core the common information given any condition is at most
$\ln \operatorname{rank}_+$, so $\ln \operatorname{rank}_+ M \ge \ln 2 \cdot n / (8 \rho)$.

The correlation polytope $\operatorname{COR}(n)$ is the convex hull of the matrices $b b^\top$
for $b \in \{0, 1\}^n$, and $Q(n)$ is the polyhedron of the matrices $x$ with
$\langle 2 \operatorname{diag}(a) - a a^\top, x \rangle \le 1$ for all $a \in \{0, 1\}^n$; both
are defined in the entry on exponential lower bounds. The extension complexity
$\operatorname{xc}(P, Q)$ of a pair is the least extension complexity of a set between $P$ and
$Q$.

```{prf:theorem} Approximations of the correlation polytope
:label: thm-common-information-unique-disjointness-cor-dilate
:enumerator: 4.5

For $\rho \ge 1$,

$$
\operatorname{xc}\bigl(\operatorname{COR}(n), \rho\, Q(n)\bigr) \ge 2^{n / (8\rho)} - 1 .
$$
```

The slack of the vertex $b b^\top$ in the inequality of $a$ of the dilate $\rho\, Q(n)$ is
$(1 - |a \cap b|)^2 + \rho - 1$, which is $\rho$ for disjoint sets and $\rho - 1$ for sets with
one common element. By the factorization theorem for pairs of the core, the extension complexity
of the pair is the LP rank of this slack matrix, which is at least the nonnegative rank minus
one. A set between $\operatorname{COR}(n)$ and $\rho\, Q(n)$ is a relaxation of the correlation
polytope on which every function $\langle 2 \operatorname{diag}(a) - a a^\top, x \rangle$ is at
most $\rho$, while its maximum on the polytope is $1$ for $a \ne 0$. For $\rho = n^{1 - \epsilon}$
the bound is $2^{n^{\epsilon}/8} - 1$. In @braun2015approximation this pair is the source of the
bounds for linear programs that approximate the maximum clique problem; the encoding of that
problem is not part of this entry.

:::{note}
**Differences from the paper.**
- Entropies are in nats, so the bounds of Lemma 2.4 and Theorem 4.1 carry the factor $\ln 2$.
- Seeds have finitely many values, as in the core: the common information is an infimum over the
  nonnegative factorizations with finitely many terms. The paper allows arbitrary seeds, so its
  common information is at most the one used here. Theorem 4.1 is proved here for the seeds of
  factorizations, which is what the bounds on the nonnegative rank use.
- The condition is given by its weights. The probability $2^{-n}$ of an outcome of the coins is
  left out; the common information does not change when the condition is scaled.
- The proof of Theorem 4.1 works with the sums $\tau_s \upsilon_t$ of the terms of the
  factorization and never divides by a probability. Lemma 2.4 and Lemma 3.5 are formalized as
  stated in the paper; the proof of Theorem 4.1 uses the homogeneous form of Lin's inequality
  and the identity $qr = pt$ directly.
- Theorem 4.4 is stated for $\rho > 0$. For $n \ge 1$ the entry $\rho - 1$ is nonnegative, so
  $\rho \ge 1$ as in the paper.
- Theorem 4.5 is stated in the paper as $\operatorname{xc}(P, \rho Q) = 2^{n/8\rho}$. What the
  argument gives, and what is formalized, is the lower bound $2^{n/(8\rho)} - 1$; the loss of one
  comes from Theorem 2.7 of the paper, which bounds the extension complexity of a pair by the
  nonnegative rank of the slack matrix minus one.
:::

## Coverage

This entry covers Lemma 2.4, Lemma 3.5, Theorem 4.1, the first claim of Theorem 4.4 and Theorem
4.5. The framework is in the core: Facts 2.1 and 2.2 (entropy and mutual information),
Definitions 3.1 and 3.3 (common information, induced distribution), Lemma 3.4 (the bound by the
nonnegative rank) and Theorem 2.7 (the factorization theorem for pairs). Not covered so far are
Lemma 2.5, the upper bounds of Proposition 4.3 with the second claim of Theorem 4.4 (the case
$\rho = 1$, where the entry on exponential lower bounds has the stronger bound $(3/2)^n$ for the
matrix $(1 - |a \cap b|)^2$), the robustness results of Section 5 and the approximate fooling
sets of Section 6.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/CommonInfoUDISJ/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/common-information-unique-disjointness.md
```
