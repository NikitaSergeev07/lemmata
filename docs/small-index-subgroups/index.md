---
title: "Subgroups of small index in the symmetric and alternating groups"
numbering:
  headings: false
---

```{include} ../_generated/provenance/small-index-subgroups.md
```

:::{note}
This entry proves that a subgroup of small index in the symmetric or the alternating group of
degree $n$ contains a large alternating group, in the range $4k \le n$, $n \ge 10$ that is used
for lower bounds on symmetric extended formulations. The general theorem, for $k \le n/2$ and
with its exceptions, is Theorems 5.2A and 5.2B of the book of Dixon and Mortimer
[@dixon1996permutation]. The proof given here is self-contained on top of Mathlib and is not the
one of the book. It uses Bochert's bound [@bochert1889ueber] for groups without three-cycles,
which is formalized as well.
:::

Yannakakis' method for symmetric formulations [@yannakakis1991expressing] starts with a count. If
a linear program for a problem on $n$ points is invariant under the symmetric group and has
fewer than $\binom{n}{k}$ inequalities, then the orbit of every inequality has fewer than
$\binom{n}{k}$ elements, so the stabilizer of the inequality has index less than $\binom{n}{k}$.
A subgroup of such small index is large: it contains all even permutations of the points outside
a set $W$ with fewer than $k$ points. So up to even permutations of the remaining points an
inequality depends on fewer than $k$ points only, and the lower bound arguments work with this
description [@kaibel2012symmetry; @braun2012algebraic; @braun2017matching;
@pokutta2026approximate]. This entry provides the group-theoretic step.

## The theorem

Let $\Omega$ be a finite set with $n$ points, and let $G$ be a group of permutations of
$\Omega$. We write $\operatorname{Sym}(\Omega)$ for the group of all permutations and
$\operatorname{Alt}(\Omega)$ for the group of the even ones.

```{prf:definition} Invariant sets
:label: def-small-index-subgroups-invariant
:nonumber:

A set $W \subseteq \Omega$ is invariant under $G$ if every element of $G$ maps $W$ into itself.
```

```{prf:definition} Fixing a set pointwise
:label: def-small-index-subgroups-fixes
:nonumber:

A permutation $g$ fixes a set $W \subseteq \Omega$ pointwise if $g(x) = x$ for all $x \in W$.
```

The even permutations that fix $W$ pointwise form the group
$\operatorname{Alt}(\Omega \setminus W)$, the alternating group of the complement of $W$.

```{prf:theorem} Subgroups of small index
:label: thm-small-index-subgroups-main
:nonumber:

Let $n \ge 10$ and $4k \le n$, and let the index of $G \cap \operatorname{Alt}(\Omega)$ in
$\operatorname{Alt}(\Omega)$ be less than $\binom{n}{k}$. Then there is a set
$W \subseteq \Omega$ with fewer than $k$ points that is invariant under $G$, such that $G$
contains every even permutation that fixes $W$ pointwise:

$$
\operatorname{Alt}(\Omega \setminus W) \le G \qquad \text{and} \qquad g(W) = W
\quad \text{for all } g \in G .
$$
```

The hypothesis is on the even permutations of $G$, so that the theorem applies to subgroups of
the symmetric group and of the alternating group alike.

```{prf:corollary} The symmetric group
:label: cor-small-index-subgroups-symmetric
:nonumber:

Let $n \ge 10$ and $4k \le n$, and let $G$ have index less than $\binom{n}{k}$ in
$\operatorname{Sym}(\Omega)$. Then there is an invariant set $W$ with fewer than $k$ points such
that $\operatorname{Alt}(\Omega \setminus W) \le G$.
```

The index of $G \cap \operatorname{Alt}(\Omega)$ in $\operatorname{Alt}(\Omega)$ is at most the
index of $G$ in $\operatorname{Sym}(\Omega)$.

```{prf:corollary} The alternating group
:label: cor-small-index-subgroups-alternating
:nonumber:

Let $n \ge 10$ and $4k \le n$, and let $H$ be a subgroup of $\operatorname{Alt}(\Omega)$ of
index less than $\binom{n}{k}$. Then there is a set $W$ with fewer than $k$ points that is
invariant under $H$, such that $\operatorname{Alt}(\Omega \setminus W) \le H$.
```

```{prf:remark} The range of $k$
:nonumber:

The conclusion does not hold for all $k \lt n/2$. Let $n = 2m$, and let $G$ consist of the
permutations that preserve a partition of $\Omega$ into two sets with $m$ points. Then
$|G| = 2\,(m!)^2$, and $G$ contains a transposition, so the index of
$G \cap \operatorname{Alt}(\Omega)$ in $\operatorname{Alt}(\Omega)$ is the index of $G$ in
$\operatorname{Sym}(\Omega)$, which is

$$
\tfrac{1}{2} \binom{2m}{m} \lt \frac{m}{m+1} \binom{2m}{m} = \binom{2m}{m-1}
\qquad \text{for } m \ge 2 .
$$

But $G$ is transitive and does not contain $\operatorname{Alt}(\Omega)$, so for $k = m - 1$
there is no set $W$ as in the theorem. The theorems of Dixon and Mortimer allow $k \le n/2$ and
have these groups as a second alternative, together with a list of exceptional groups of small
degree. For $4k \le n$ and $n \ge 10$ the index of these groups is too large, as the proof below
shows. The degree cannot be lowered to $8$: the affine group $\operatorname{AGL}_3(2)$ acts on
$8$ points, is contained in the alternating group and has index $15 \lt \binom{8}{2}$ in it, and
it is transitive.
```

The proof has three ingredients, which are presented in the next three sections: a bound on the
order of a group without three-cycles, a description of the three-cycles of a group, and a bound
on the order of a group that preserves a partition.

## Bochert's bound

```{prf:definition} Bases
:label: def-small-index-subgroups-base
:nonumber:

A set $B \subseteq \Omega$ is a base of $G$ if the identity is the only element of $G$ that
fixes $B$ pointwise.
```

Two elements of $G$ that agree on a base are equal, so a group with a base of $b$ points has at
most $n(n-1)\cdots(n-b+1)$ elements. Bochert's observation is that a group without three-cycles
has a base with at most half of the points. It rests on a computation with commutators.

```{prf:lemma} The commutator of two permutations with one common moved point
:label: lem-small-index-subgroups-commutator
:nonumber:

Let $x$ and $y$ be permutations that both move the point $\delta$ and move no other point in
common. Then the commutator $x^{-1} y^{-1} x y$ is a three-cycle.
```

The commutator $c = x^{-1} y^{-1} x y$ is even. It maps $\delta$ to $x^{-1}\delta \ne \delta$,
because $y\delta$ is moved by $y$ and therefore fixed by $x$. A point $z$ other than $\delta$,
$x^{-1}\delta$ and $y^{-1}\delta$ is fixed by $c$. This is clear if $x$ and $y$ fix $z$. If
$y$ moves $z$, then $yz$ is moved by $y$ and is not $\delta$, so $x$ fixes $yz$ and $z$, and
$c z = x^{-1} z = z$. If $y$ fixes $z$ and $x$ moves it, then $xz$ is moved by $x$ and is not
$\delta$, so $y$ fixes it and $c z = x^{-1} x z = z$. An even permutation other than the identity
that moves at most three points is a three-cycle.

```{prf:lemma} The complement of a minimal base
:label: lem-small-index-subgroups-minimal-base
:nonumber:

Let no three-cycle of $G$ fix the set $W$ pointwise. Let $D$ be disjoint from $W$ such that
$W \cup D$ is a base of $G$ and no set $W \cup (D \setminus \{\delta\})$ with $\delta \in D$ is.
Then $\Omega \setminus D$ is a base of $G$.
```

Let $y \ne 1$ in $G$ fix $\Omega \setminus D$ pointwise, and let $\delta$ be a point that $y$
moves; it lies in $D$. As $W \cup (D \setminus \{\delta\})$ is not a base, some $x \ne 1$ in $G$
fixes it pointwise, and $x$ moves $\delta$ because $W \cup D$ is a base. A point moved by both
$x$ and $y$ lies in $D$ and not in $D \setminus \{\delta\}$, so it is $\delta$. By the lemma the
commutator of $x$ and $y$ is a three-cycle of $G$, and it fixes $W$ pointwise since $x$ and $y$
do. This contradicts the assumption.

```{prf:theorem} Bochert's bound relative to an invariant set
:label: thm-small-index-subgroups-bochert-relative
:nonumber:

Let $W$ be invariant under $G$, with $w$ points, and let no three-cycle of $G$ fix $W$
pointwise. Then

$$
|G| \cdot \lceil (n-w)/2 \rceil! \le w!\,(n-w)! \qquad \text{and} \qquad
|\operatorname{Sym}(\Omega) : G| \ge \binom{n}{w} \lceil (n-w)/2 \rceil! .
$$
```

Take $D$ outside $W$ of the least size such that $W \cup D$ is a base. By the lemma
$W \cup D'$ with $D' = \Omega \setminus (W \cup D)$ is a base as well, and one of $D$ and $D'$
has at most $(n-w)/2$ points; call it $D_1$. An element of $G$ is determined by its
restrictions to $W$ and to $D_1$. The first is a permutation of $W$, and the second is an
injective map from $D_1$ to $\Omega \setminus W$. So

$$
|G| \le w! \cdot (n-w)(n-w-1) \cdots (n-w-|D_1|+1) \le \frac{w!\,(n-w)!}{\lceil (n-w)/2 \rceil!} .
$$

```{prf:theorem} Bochert's bound
:label: thm-small-index-subgroups-bochert
:nonumber:

A group of permutations of $n$ points that contains no three-cycle has index at least
$\lceil n/2 \rceil!$ in the symmetric group.
```

This is the case $W = \emptyset$. Bochert's theorem is usually stated for primitive groups. By
a theorem of Jordan, which is in Mathlib, a primitive group with a three-cycle contains the
alternating group, and this gives the classical form.

```{prf:corollary} Bochert's theorem
:label: cor-small-index-subgroups-bochert-primitive
:nonumber:

A primitive group of permutations of $n$ points that does not contain the alternating group has
index at least $\lceil n/2 \rceil!$ in the symmetric group.
```

## Points linked by three-cycles

```{prf:definition} Linked points
:label: def-small-index-subgroups-linked
:nonumber:

Two points of $\Omega$ are linked in $G$ if they are equal or some three-cycle of $G$ moves both
of them.
```

```{prf:proposition} Linked points form classes
:label: prop-small-index-subgroups-linked-equivalence
:nonumber:

Being linked in $G$ is an equivalence relation on $\Omega$, and the elements of $G$ map linked
points to linked points.
```

```{prf:theorem} Three-cycles on linked points
:label: thm-small-index-subgroups-three-cycle
:nonumber:

A three-cycle whose three points are pairwise linked in $G$ lies in $G$.
```

Write $(a\,b\,c)$ for the cycle $a \to b \to c \to a$. Conjugation gives
$g\,(a\,b\,c)\,g^{-1} = (ga\ gb\ gc)$, and $(a\,b\,c)^{-1} = (c\,b\,a)$. Both statements follow
from one exchange step: if $(x\,y\,p)$ and $(y\,z\,q)$ lie in $G$, where $z$ is not one of
$x, y, p$ and $x$ is not one of $y, z, q$, then $(x\,y\,z)$ lies in $G$. For the proof conjugate
$(x\,y\,p)$ by $(y\,z\,q)$. If $p = q$ the result is $(x\,z\,y)$, the inverse of $(x\,y\,z)$. If
$p \ne q$ the result is $(x\,z\,p)$, and conjugating it by $(y\,p\,x) = (x\,y\,p)$ gives
$(y\,z\,x) = (x\,y\,z)$.

Now let $x, y, z$ be distinct, with $x$ linked to $y$ and $y$ to $z$. There are cycles
$(x\,y\,p)$ and $(y\,z\,q)$ in $G$. If $p = z$ or $q = x$, one of them is a cycle on $x, y, z$,
and otherwise the exchange step applies. In all cases $(x\,y\,z) \in G$. This cycle moves $x$
and $z$, which proves transitivity; the other properties of the proposition are clear, and
conjugation by $g \in G$ maps three-cycles of $G$ to three-cycles of $G$. A three-cycle on three
pairwise linked points $x, y, z$ is $(x\,y\,z)$ or its inverse, so it lies in $G$.

```{prf:lemma} Even permutations are products of three-cycles
:label: lem-small-index-subgroups-even
:nonumber:

A group that contains every three-cycle fixing $W$ pointwise contains every even permutation
fixing $W$ pointwise.
```

An even permutation that fixes $W$ pointwise restricts to an even permutation of
$\Omega \setminus W$, and the alternating group of $\Omega \setminus W$ is generated by its
three-cycles.

```{prf:theorem} The alternating group of a class
:label: thm-small-index-subgroups-alternating-class
:nonumber:

If any two points outside $W$ are linked in $G$, then $G$ contains every even permutation that
fixes $W$ pointwise: $\operatorname{Alt}(\Omega \setminus W) \le G$.
```

## Groups that preserve a partition

```{prf:theorem} The order of a group that preserves a partition
:label: thm-small-index-subgroups-blocks
:nonumber:

Let $W$ be invariant under $G$, with $w$ points, and let the complement of $W$ be divided into
$r$ blocks with $s$ points each, such that every element of $G$ maps every block onto a block.
Then

$$
|G| \le w! \, (s!)^r \, r! .
$$
```

Formally the partition is given by a labelling of the points, and the elements of $G$ map points
with equal labels to points with equal labels. An element of $G$ induces a permutation of the
$r$ blocks. Two elements $g, g_0$ that induce the same permutation differ by $g g_0^{-1}$, which
maps every block and $W$ to itself, and there are $w!\,(s!)^r$ such permutations.

```{prf:lemma} Two blocks are the largest case
:label: lem-small-index-subgroups-wreath
:nonumber:

For $r \ge 2$ and $s \ge 2$,

$$
(s!)^r \, r! \le 2 \, \lfloor rs/2 \rfloor! \, \lceil rs/2 \rceil! .
$$
```

For $r = 2$ this is an equality. From $r$ to $r + 1$ the left side grows by the factor
$s!\,(r+1)$. With $a = \lfloor rs/2 \rfloor$ the right side grows at least by the factor
$(a+1)^s$, because the two factorials grow by $s$ factors in total, each at least $a + 1$. As
$a + 1 \ge r + 1$ and $a + 1 \ge s$, we have $(a+1)^s \ge (r+1) \cdot s^{s-1} \ge (r+1)\,s!$.

## The proof of the theorem

```{prf:proposition} Invariant sets bound the index
:label: prop-small-index-subgroups-invariant-index
:nonumber:

Let $n \ge 3$ and let $U$ be invariant under $G$. Then the index of
$G \cap \operatorname{Alt}(\Omega)$ in $\operatorname{Alt}(\Omega)$ is at least
$\binom{n}{|U|}$.
```

The group $G \cap \operatorname{Alt}(\Omega)$ lies in the stabilizer of the set $U$ in
$\operatorname{Alt}(\Omega)$. For $n \ge 3$ the alternating group is transitive on the sets with
$|U|$ points, so this stabilizer has index $\binom{n}{|U|}$.

```{prf:proposition} A large orbit
:label: prop-small-index-subgroups-large-orbit
:nonumber:

Let $n \ge 3$ and $3k \le n + 2$, and let the index of $G \cap \operatorname{Alt}(\Omega)$ in
$\operatorname{Alt}(\Omega)$ be less than $\binom{n}{k}$. Then there is an invariant set $W$
with fewer than $k$ points such that $G$ is transitive on $\Omega \setminus W$.
```

Binomial coefficients increase up to the middle, so by the previous proposition an invariant set
has fewer than $k$ or more than $n - k$ points. Let $U_0$ be an invariant set with fewer than
$k$ points and as many as possible, and let $O$ be the orbit of a point outside $U_0$. The
invariant set $U_0 \cup O$ is larger than $U_0$, so it has more than $n - k$ points, and $O$ has
more than $n - 2k + 1 \ge k - 1$ points. So $O$ does not have fewer than $k$ points, and
therefore more than $n - k$. Take $W = \Omega \setminus O$.

```{prf:lemma} Two inequalities for binomial coefficients
:label: lem-small-index-subgroups-binomial
:nonumber:

Let $d \ge 9$ and $4k \le d$, and not $d = 9$ and $k = 2$. Then

$$
4 \binom{d}{k} \le \binom{d}{\lfloor d/2 \rfloor} \qquad \text{and} \qquad
2 \binom{d}{k} \le \lceil d/2 \rceil! .
$$
```

For $d \ge 14$ the first inequality follows from
$\binom{d}{k+2} \big/ \binom{d}{k} = \frac{(d-k)(d-k-1)}{(k+1)(k+2)} \ge 4$, since the middle
binomial coefficient is the largest. For $d \ge 15$ the second follows from the first with
$\binom{d}{\lfloor d/2 \rfloor} \le 2^d$ and $2^{2m-1} \le m!$ for $m \ge 8$. The remaining
cases are checked one by one.

**Proof of the theorem.** By the proposition on large orbits there is an invariant set $W$ with
$w \lt k$ points such that $G$ is transitive on its complement. Let $d = n - w$ and
$k' = k - w$, and let $j \lt \binom{n}{k}$ be the index of $G \cap \operatorname{Alt}(\Omega)$
in $\operatorname{Alt}(\Omega)$. Then $n! \le 2j\,|G|$, and

$$
\binom{n}{k} \le \binom{n}{w} \binom{d}{k'}, \qquad d \ge 9, \qquad 4k' \le d,
$$

and $d = 9$ only for $k' = 1$, so the lemma applies to $d$ and $k'$.

*A three-cycle.* Suppose that no three-cycle of $G$ fixes $W$ pointwise. By Bochert's bound
relative to $W$,

$$
\binom{n}{w} \lceil d/2 \rceil! \le \frac{n!}{|G|} \le 2j \lt 2 \binom{n}{k} \le
\binom{n}{w} \cdot 2 \binom{d}{k'} ,
$$

which contradicts the second inequality of the lemma. So $G$ contains a three-cycle $c$ that
fixes $W$ pointwise. Let $a$ be a point that $c$ moves.

*One class.* If every point outside $W$ is linked to $a$, any two points outside $W$ are linked,
and $G$ contains $\operatorname{Alt}(\Omega \setminus W)$ by the theorem on the alternating group
of a class. This is the claim.

*Several classes.* Otherwise consider the classes of linked points. The elements of $G$ permute
them, and $G$ is transitive on $\Omega \setminus W$, so the classes of the points outside $W$
divide $\Omega \setminus W$ into $r$ blocks of the same size $s$. Here $r \ge 2$, and $s \ge 3$
since the class of $a$ contains the three points of $c$. By the bound for groups that preserve a
partition and the lemma on two blocks, $|G| \le 2\,w!\,\lfloor d/2 \rfloor!\,\lceil d/2 \rceil!$,
hence

$$
\binom{n}{w} \binom{d}{\lfloor d/2 \rfloor}
= \frac{n!}{w!\,\lfloor d/2 \rfloor!\,\lceil d/2 \rceil!}
\le 4j \lt 4 \binom{n}{k} \le \binom{n}{w} \cdot 4 \binom{d}{k'} ,
$$

which contradicts the first inequality of the lemma. $\qquad\blacksquare$

:::{note}
**Differences from the book.** Dixon and Mortimer state two theorems, for subgroups of the
alternating group (Theorem 5.2A) and of the symmetric group (Theorem 5.2B), for $k \le n/2$ and
with further alternatives. The theorem here has the narrower range $4k \le n$ and $n \ge 10$, in
which only the first alternative occurs, and one hypothesis, on the index of
$G \cap \operatorname{Alt}(\Omega)$ in $\operatorname{Alt}(\Omega)$, that covers both cases. The
constants in the proof are not optimized: the count of the elements of $G$ loses a factor $2$
twice, in $n! \le 2j\,|G|$ and in the lemma on two blocks. Bochert's bound is stated for all
groups without three-cycles and relative to an invariant set; the classical statement for
primitive groups is the corollary.
:::

## Coverage

The entry contains the theorem on subgroups of small index for $4k \le n$ and $n \ge 10$, in the
three forms above, with a complete proof. For $k = 3$ it applies to $n \ge 12$. The entry
[(Approximate) symmetric extension complexity of the spanning tree polytope](../spanning-tree-symmetric-ef/index.md)
uses the case $k = 3$, $n \ge 13$. Not covered are the range $n/4 \lt k \le n/2$ and the
degrees below $10$ with their exceptional groups.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/SmallIndex/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/small-index-subgroups.md
```
