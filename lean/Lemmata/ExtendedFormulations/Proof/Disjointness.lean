module

public import Lemmata.ExtendedFormulations.Proof.ValidSets
public import Lemmata.ExtendedFormulations.Proof.Cover
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-!
# Rectangle covers of the support of the matrix of unique disjointness

The pairs of disjoint subsets of an `n`-element set number `3 ^ n` and lie in the support of the
matrix `M` of unique disjointness.
A rectangle inside the support contains a valid set of disjoint pairs, so at most `2 ^ n` of
them. Hence a rectangle cover of the support has at least `(3/2) ^ n` rectangles, and the
nonnegative rank of `M` is at least `(3/2) ^ n`.
-/

namespace Lemmata.ExtendedFormulations

variable {α : Type*} [DecidableEq α]

/-- The entry of `M` at `(a, b)` is nonzero exactly when `a ∩ b` does not have one element. -/
theorem udisjMatrix_ne_zero_iff (a b : Finset α) :
    udisjMatrix α a b ≠ 0 ↔ (a ∩ b).card ≠ 1 := by
  unfold udisjMatrix
  rw [Ne, pow_eq_zero_iff (two_ne_zero), sub_eq_zero]
  constructor
  · intro h h1
    exact h (by rw [h1, Nat.cast_one])
  · intro h h1
    exact h (by exact_mod_cast h1.symm)

/-- The entry of `M` at a pair of disjoint sets is one. -/
theorem udisjMatrix_of_disjoint {a b : Finset α} (h : Disjoint a b) : udisjMatrix α a b = 1 := by
  unfold udisjMatrix
  rw [Finset.disjoint_iff_inter_eq_empty.mp h]
  simp

/-- The entries of `M` are nonnegative. -/
theorem udisjMatrix_nonneg (a b : Finset α) : 0 ≤ udisjMatrix α a b :=
  sq_nonneg _

variable [Fintype α]

/-- The number of sets disjoint from a given set. -/
theorem card_filter_disjoint (a : Finset α) :
    (Finset.univ.filter fun b : Finset α => Disjoint a b).card =
      2 ^ (Fintype.card α - a.card) := by
  have e : (Finset.univ.filter fun b : Finset α => Disjoint a b) = aᶜ.powerset := by
    ext b
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.subset_compl_iff_disjoint_left]
    simp
  rw [e, Finset.card_powerset, Finset.card_compl]

/-- **Counting.** There are `3 ^ n` pairs of disjoint subsets of an `n`-element set. -/
theorem card_disjoint_pairs :
    (Finset.univ.filter fun p : Finset α × Finset α => Disjoint p.1 p.2).card =
      3 ^ Fintype.card α := by
  have h1 : (Finset.univ.filter fun p : Finset α × Finset α => Disjoint p.1 p.2).card =
      ∑ a : Finset α, (Finset.univ.filter fun b : Finset α => Disjoint a b).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
  rw [h1]
  simp_rw [card_filter_disjoint]
  have h2 := Finset.sum_pow_mul_eq_add_pow (1 : ℕ) 2 (Finset.univ : Finset α)
  simp only [one_pow, one_mul, Finset.powerset_univ, Finset.card_univ] at h2
  rw [h2]

/-- 0/1 vectors as subsets. -/
def vecSet : (α → Bool) ≃ Finset α where
  toFun a := Finset.univ.filter fun i => a i = true
  invFun s := fun i => decide (i ∈ s)
  left_inv a := by
    funext i
    simp
  right_inv s := by
    ext i
    simp

theorem mem_vecSet (a : α → Bool) (i : α) : i ∈ vecSet a ↔ a i = true := by
  simp [vecSet]

namespace Proof

/-- **Sets of disjoint pairs.** A valid set of pairs of subsets of an `n`-element set has at most
`2 ^ n` elements. -/
theorem disjoint_pairs_bound (R : Finset (Finset α × Finset α))
    (h1 : ∀ p ∈ R, Disjoint p.1 p.2) (h2 : ∀ p ∈ R, ∀ q ∈ R, (p.1 ∩ q.2).card ≠ 1) :
    R.card ≤ 2 ^ Fintype.card α := by
  have h := IsValidSet.card_le Finset.univ R
    (fun p _ => ⟨Finset.subset_univ _, Finset.subset_univ _⟩) ⟨h1, h2⟩
  rwa [Finset.card_univ] at h

/-- **Rectangles.** A rectangle inside the support of `M` contains at most `2 ^ n` pairs of
disjoint sets. -/
theorem card_disjoint_in_rectangle (A B : Set (Finset α))
    (h : A ×ˢ B ⊆ support (udisjMatrix α)) (R : Finset (Finset α × Finset α))
    (hR : ∀ p ∈ R, p ∈ A ×ˢ B ∧ Disjoint p.1 p.2) : R.card ≤ 2 ^ Fintype.card α := by
  have h2 : ∀ p ∈ R, ∀ q ∈ R, (p.1 ∩ q.2).card ≠ 1 := by
    intro p hp q hq
    have hmem : (p.1, q.2) ∈ A ×ˢ B := ⟨(hR p hp).1.1, (hR q hq).1.2⟩
    exact (udisjMatrix_ne_zero_iff p.1 q.2).mp (mem_support.mp (h hmem))
  exact disjoint_pairs_bound R (fun p hp => (hR p hp).2) h2

/-- **Rectangle covers of the support of `M`.** A rectangle cover of the support of `M` with `r`
rectangles satisfies `3 ^ n ≤ r * 2 ^ n`. -/
theorem cover_udisj {κ : Type*} [Fintype κ] (A B : κ → Set (Finset α))
    (hc : IsRectangleCover (support (udisjMatrix α)) A B) :
    3 ^ Fintype.card α ≤ Fintype.card κ * 2 ^ Fintype.card α := by
  classical
  set w : Finset α × Finset α → ℝ := fun p => if Disjoint p.1 p.2 then 1 else 0 with hw
  have hw0 : ∀ p, 0 ≤ w p := fun p => by
    simp only [hw]
    split_ifs <;> norm_num
  have hrect : ∀ (A' B' : Set (Finset α)), A' ×ˢ B' ⊆ support (udisjMatrix α) →
      ∑ p, (A' ×ˢ B').indicator w p ≤ (2 : ℝ) ^ Fintype.card α := by
    intro A' B' h
    have e : ∑ p, (A' ×ˢ B').indicator w p =
        ((Finset.univ.filter fun p : Finset α × Finset α =>
          p ∈ A' ×ˢ B' ∧ Disjoint p.1 p.2).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h1 : p ∈ A' ×ˢ B'
      · rw [Set.indicator_of_mem h1]
        by_cases h2 : Disjoint p.1 p.2 <;> simp [hw, h1, h2]
      · rw [Set.indicator_of_notMem h1]
        simp [h1]
    rw [e]
    have h1 := card_disjoint_in_rectangle A' B' h
      (Finset.univ.filter fun p : Finset α × Finset α => p ∈ A' ×ˢ B' ∧ Disjoint p.1 p.2)
      fun p hp => (Finset.mem_filter.mp hp).2
    exact_mod_cast h1
  have hbound := weight_le_cover hc w hw0 _ hrect
  have e : ∑ p, (support (udisjMatrix α)).indicator w p = (3 : ℝ) ^ Fintype.card α := by
    have e1 : ∑ p, (support (udisjMatrix α)).indicator w p =
        ((Finset.univ.filter fun p : Finset α × Finset α => Disjoint p.1 p.2).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h2 : Disjoint p.1 p.2
      · have h1 : p ∈ support (udisjMatrix α) := by
          rw [mem_support, udisjMatrix_of_disjoint h2]
          exact one_ne_zero
        rw [Set.indicator_of_mem h1]
        simp [hw, h2]
      · by_cases h1 : p ∈ support (udisjMatrix α)
        · rw [Set.indicator_of_mem h1]
          simp [hw, h2]
        · rw [Set.indicator_of_notMem h1]
          simp [h2]
    rw [e1, card_disjoint_pairs]
    norm_cast
  rw [e] at hbound
  exact_mod_cast hbound

/-- **The rectangle covering number of the support of `M`** is at least `(3/2) ^ n`. -/
theorem rectangleCoverNumber_udisj (r : ℕ)
    (h : rectangleCoverNumber (support (udisjMatrix α)) ≤ r) :
    (3 / 2 : ℝ) ^ Fintype.card α ≤ r := by
  obtain ⟨A, B, hc⟩ := rectangleCoverNumber_le_iff.mp h
  have h1 := cover_udisj A B hc
  rw [Fintype.card_fin] at h1
  have h2 : (3 : ℝ) ^ Fintype.card α ≤ r * 2 ^ Fintype.card α := by exact_mod_cast h1
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact h2

/-- **The nonnegative rank of `M`** is at least `(3/2) ^ n`. -/
theorem nonnegRank_udisj (r : ℕ) (h : nonnegRank (udisjMatrix α) ≤ r) :
    (3 / 2 : ℝ) ^ Fintype.card α ≤ r :=
  rectangleCoverNumber_udisj r ((rectangleCoverNumber_le_nonnegRank _).trans h)

end Proof

end Lemmata.ExtendedFormulations
