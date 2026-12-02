module

public import Lemmata.SmallIndex.Defs

@[expose] public section

/-!
# Subgroups of small index in the symmetric and alternating groups: the statements

Bochert's bound for permutation groups without three-cycles, the classes of points linked by
three-cycles, the order of a group that preserves a partition, and the theorem on subgroups of
small index.
-/

namespace Lemmata.SmallIndex

open Equiv Equiv.Perm
open scoped Nat

universe u v

/-! ### Bochert's bound -/

/-- **The commutator of two permutations with one common moved point.** If the permutations
`x` and `y` both move the point `δ` and move no other point in common, then the commutator
`x⁻¹ y⁻¹ x y` is a three-cycle. -/
def CommutatorThreeCycle : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (x y : Perm α) (δ : α),
    (∀ z, x z ≠ z → y z ≠ z → z = δ) → x δ ≠ δ → y δ ≠ δ →
    (x⁻¹ * y⁻¹ * x * y).IsThreeCycle

/-- **The complement of a minimal base.** Let no three-cycle of `G` fix the set `W` pointwise,
and let `D` be disjoint from `W` and minimal such that `W ∪ D` is a base of `G`. Then the
complement of `D` is a base of `G`. -/
def MinimalBase : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : Subgroup (Perm α)) (W D : Finset α),
    (∀ t ∈ G, t.IsThreeCycle → ¬ FixesPointwise t W) → Disjoint W D → IsBase G (W ∪ D) →
    (∀ δ ∈ D, ¬ IsBase G (W ∪ D.erase δ)) → IsBase G Dᶜ

/-- **Bochert's bound relative to an invariant set.** Let `W` be invariant under `G`, with
`w` elements, let `n` be the number of all points, and let no three-cycle of `G` fix `W`
pointwise. Then `|G| ⌈(n - w)/2⌉! ≤ w! (n - w)!`, and the index of `G` in the symmetric group
is at least `C(n, w) ⌈(n - w)/2⌉!`. -/
def BochertRelative : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : Subgroup (Perm α)) (W : Finset α),
    IsInvariant G W → (∀ t ∈ G, t.IsThreeCycle → ¬ FixesPointwise t W) →
    Nat.card G * ((Fintype.card α - W.card + 1) / 2)! ≤
        W.card ! * (Fintype.card α - W.card)! ∧
      (Fintype.card α).choose W.card * ((Fintype.card α - W.card + 1) / 2)! ≤ G.index

/-- **Bochert's bound.** A group of permutations of `n` points that contains no three-cycle
has index at least `⌈n/2⌉!` in the symmetric group. -/
def BochertBound : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : Subgroup (Perm α)),
    (∀ t ∈ G, ¬ t.IsThreeCycle) → ((Fintype.card α + 1) / 2)! ≤ G.index

/-- **Bochert's theorem.** A primitive group of permutations of `n` points that does not
contain the alternating group has index at least `⌈n/2⌉!` in the symmetric group. -/
def BochertPrimitive : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : Subgroup (Perm α)),
    MulAction.IsPreprimitive G α → ¬ alternatingGroup α ≤ G →
    ((Fintype.card α + 1) / 2)! ≤ G.index

/-! ### Points linked by three-cycles -/

/-- **Linked points form classes.** Being linked in `G` is reflexive, symmetric and
transitive, and the elements of `G` preserve it. -/
def LinkedEquivalence : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : Subgroup (Perm α)),
    (∀ a, Linked G a a) ∧ (∀ a b, Linked G a b → Linked G b a) ∧
      (∀ a b c, Linked G a b → Linked G b c → Linked G a c) ∧
      ∀ g ∈ G, ∀ a b, Linked G (g a) (g b) ↔ Linked G a b

/-- **Three-cycles on linked points.** A three-cycle whose moved points are pairwise linked
in `G` lies in `G`. -/
def ThreeCycleOfLinked : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : Subgroup (Perm α)) (t : Perm α),
    t.IsThreeCycle → (∀ a b, t a ≠ a → t b ≠ b → Linked G a b) → t ∈ G

/-- **Even permutations are products of three-cycles, relative to a set.** A group that
contains every three-cycle fixing `W` pointwise contains every even permutation fixing `W`
pointwise. -/
def EvenOfThreeCycles : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : Subgroup (Perm α)) (W : Finset α),
    (∀ t : Perm α, t.IsThreeCycle → FixesPointwise t W → t ∈ G) →
    ∀ g ∈ alternatingGroup α, FixesPointwise g W → g ∈ G

/-- **The alternating group on a class.** If any two points outside `W` are linked in `G`,
then `G` contains every even permutation that fixes `W` pointwise. -/
def AlternatingOfLinked : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : Subgroup (Perm α)) (W : Finset α),
    (∀ x y, x ∉ W → y ∉ W → Linked G x y) →
    ∀ g ∈ alternatingGroup α, FixesPointwise g W → g ∈ G

/-! ### Groups that preserve a partition -/

/-- **The order of a group that preserves a partition.** Let `W` be invariant under `G`, and
let a labelling `b` of the points divide the complement of `W` into `r` blocks with `s` points
each, such that the elements of `G` map points with equal labels to points with equal labels.
Then `G` has at most `|W|! (s!)^r r!` elements. -/
def BlockCount : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] {β : Type v} [DecidableEq β]
    (G : Subgroup (Perm α)) (W : Finset α) (b : α → β) (r s : ℕ),
    IsInvariant G W →
    (∀ g ∈ G, ∀ x y, x ∉ W → y ∉ W → b x = b y → b (g x) = b (g y)) →
    (∀ x, x ∉ W → (Finset.univ.filter fun y => y ∉ W ∧ b y = b x).card = s) →
    (Wᶜ.image b).card = r →
    Nat.card G ≤ W.card ! * s ! ^ r * r !

/-- **Two blocks are the largest case.** For `r ≥ 2` and `s ≥ 2` one has
`(s!)^r r! ≤ 2 ⌊rs/2⌋! ⌈rs/2⌉!`. -/
def WreathBound : Prop :=
  ∀ r s : ℕ, 2 ≤ r → 2 ≤ s → s ! ^ r * r ! ≤ 2 * ((r * s / 2)! * (r * s - r * s / 2)!)

/-! ### Subgroups of small index -/

/-- **Invariant sets bound the index.** For at least three points, the even permutations of
`G` have index at least `C(n, |U|)` in the alternating group, for every set `U` that is
invariant under `G`. -/
def InvariantSetIndex : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : Subgroup (Perm α)) (U : Finset α),
    3 ≤ Fintype.card α → IsInvariant G U →
    (Fintype.card α).choose U.card ≤ G.relIndex (alternatingGroup α)

/-- **A large orbit.** Let the even permutations of `G` have index less than `C(n, k)` in the
alternating group, where `n ≥ 3` and `3k ≤ n + 2`. Then some set `W` with fewer than `k`
elements is invariant under `G`, and `G` is transitive on its complement. -/
def LargeOrbit : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : Subgroup (Perm α)) (k : ℕ),
    3 ≤ Fintype.card α → 3 * k ≤ Fintype.card α + 2 →
    G.relIndex (alternatingGroup α) < (Fintype.card α).choose k →
    ∃ W : Finset α, W.card < k ∧ IsInvariant G W ∧ ∀ a ∉ W, ∀ b ∉ W, ∃ g ∈ G, g a = b

/-- **Two inequalities between binomial coefficients and factorials.** For `d ≥ 9` and
`4k ≤ d`, with the exception of `d = 9` and `k = 2`, one has `4 C(d, k) ≤ C(d, ⌊d/2⌋)` and
`2 C(d, k) ≤ ⌈d/2⌉!`. -/
def BinomialBounds : Prop :=
  ∀ d k : ℕ, 9 ≤ d → 4 * k ≤ d → (d = 9 → k ≤ 1) →
    4 * d.choose k ≤ d.choose (d / 2) ∧ 2 * d.choose k ≤ ((d + 1) / 2)!

/-- **Subgroups of small index.** Let `G` be a group of permutations of `n ≥ 10` points, and
let `4k ≤ n`. If the even permutations of `G` have index less than `C(n, k)` in the alternating
group, then there is a set `W` with fewer than `k` elements that is invariant under `G`, such
that `G` contains every even permutation that fixes `W` pointwise. -/
def SmallIndexSubgroups : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : Subgroup (Perm α)) (k : ℕ),
    10 ≤ Fintype.card α → 4 * k ≤ Fintype.card α →
    G.relIndex (alternatingGroup α) < (Fintype.card α).choose k →
    ∃ W : Finset α, W.card < k ∧ IsInvariant G W ∧
      ∀ g ∈ alternatingGroup α, FixesPointwise g W → g ∈ G

/-- **Subgroups of small index in the symmetric group.** Let `G` be a group of permutations of
`n ≥ 10` points with index less than `C(n, k)` in the symmetric group, where `4k ≤ n`. Then
there is a set `W` with fewer than `k` elements that is invariant under `G`, such that `G`
contains every even permutation that fixes `W` pointwise. -/
def SmallIndexSymmetric : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : Subgroup (Perm α)) (k : ℕ),
    10 ≤ Fintype.card α → 4 * k ≤ Fintype.card α →
    G.index < (Fintype.card α).choose k →
    ∃ W : Finset α, W.card < k ∧ IsInvariant G W ∧
      ∀ g ∈ alternatingGroup α, FixesPointwise g W → g ∈ G

/-- **Subgroups of small index in the alternating group.** Let `H` be a subgroup of the
alternating group on `n ≥ 10` points with index less than `C(n, k)`, where `4k ≤ n`. Then there
is a set `W` with fewer than `k` elements that the elements of `H` map into itself, such that
`H` contains every even permutation that fixes `W` pointwise. -/
def SmallIndexAlternating : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (H : Subgroup (alternatingGroup α)) (k : ℕ),
    10 ≤ Fintype.card α → 4 * k ≤ Fintype.card α →
    H.index < (Fintype.card α).choose k →
    ∃ W : Finset α, W.card < k ∧ (∀ g ∈ H, ∀ x ∈ W, (g : Perm α) x ∈ W) ∧
      ∀ g : alternatingGroup α, FixesPointwise (g : Perm α) W → g ∈ H

end Lemmata.SmallIndex
