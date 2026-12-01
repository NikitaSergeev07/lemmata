module

public import Lemmata.ExtendedFormulations.Defs.Cover
public import Lemmata.ExtendedFormulations.Proof.Rank
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Lattice

@[expose] public section

/-!
# Lower bounds on the nonnegative rank

The rank-one terms of a nonnegative factorization cover the support of the matrix by rectangles.
So the nonnegative rank is at least the rectangle covering number of the support, which fooling
sets and weights bound from below. The hyperplane separation bound instead weighs the entries of
the matrix itself.
-/

namespace Lemmata.ExtendedFormulations

variable {I J κ κ' : Type*}

theorem mem_support {M : Matrix I J ℝ} {p : I × J} : p ∈ support M ↔ M p.1 p.2 ≠ 0 :=
  Iff.rfl

/-- A rectangle cover can be reindexed along a bijection. -/
theorem IsRectangleCover.reindex {S : Set (I × J)} {A : κ → Set I} {B : κ → Set J}
    (h : IsRectangleCover S A B) (e : κ' ≃ κ) :
    IsRectangleCover S (fun k => A (e k)) (fun k => B (e k)) :=
  ⟨fun k => h.1 _, fun p hp => by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (h.2 hp)
    exact Set.mem_iUnion.mpr ⟨e.symm k, by simpa using hk⟩⟩

/-- A rectangle cover can be padded with empty rectangles. -/
theorem IsRectangleCover.sumInl {S : Set (I × J)} {A : κ → Set I} {B : κ → Set J}
    (h : IsRectangleCover S A B) :
    IsRectangleCover (κ := κ ⊕ κ') S (Sum.elim A fun _ => ∅) (Sum.elim B fun _ => ∅) :=
  ⟨fun k => by
    cases k with
    | inl k => exact h.1 k
    | inr k => simp, fun p hp => by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (h.2 hp)
    exact Set.mem_iUnion.mpr ⟨Sum.inl k, hk⟩⟩

/-- A rectangle cover gives one indexed by `Fin r` for every `r` at least its size. -/
theorem IsRectangleCover.exists_fin [Fintype κ] {S : Set (I × J)} {A : κ → Set I}
    {B : κ → Set J} (h : IsRectangleCover S A B) {r : ℕ} (hr : Fintype.card κ ≤ r) :
    ∃ (A' : Fin r → Set I) (B' : Fin r → Set J), IsRectangleCover S A' B' := by
  have hcard : Fintype.card (κ ⊕ Fin (r - Fintype.card κ)) = r := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  exact ⟨_, _, (h.sumInl (κ' := Fin (r - Fintype.card κ))).reindex
    (Fintype.equivFinOfCardEq hcard).symm⟩

/-- The rectangle covering number is at most `r` exactly when there is a cover by `r`
rectangles. -/
theorem rectangleCoverNumber_le_iff {S : Set (I × J)} {r : ℕ} : rectangleCoverNumber S ≤ r ↔
    ∃ (A : Fin r → Set I) (B : Fin r → Set J), IsRectangleCover S A B := by
  constructor
  · intro h
    by_contra hno
    have hlt : ∀ (r' : ℕ), (∃ (A : Fin r' → Set I) (B : Fin r' → Set J),
        IsRectangleCover S A B) → ((r + 1 : ℕ) : ℕ∞) ≤ r' := by
      rintro r' ⟨A, B, hc⟩
      by_contra hle
      have hle' : r' ≤ r := by
        have : ¬ (r + 1 ≤ r') := fun h' => hle (by exact_mod_cast h')
        omega
      exact hno (hc.exists_fin (r := r) (by simpa using hle'))
    have h1 : ((r + 1 : ℕ) : ℕ∞) ≤ rectangleCoverNumber S := le_iInf₂ hlt
    have h3 : r + 1 ≤ r := by exact_mod_cast h1.trans h
    omega
  · rintro ⟨A, B, hc⟩
    exact iInf₂_le r ⟨A, B, hc⟩

/-- A rectangle cover bounds the rectangle covering number by its size. -/
theorem IsRectangleCover.number_le [Fintype κ] {S : Set (I × J)} {A : κ → Set I}
    {B : κ → Set J} (h : IsRectangleCover S A B) : rectangleCoverNumber S ≤ Fintype.card κ :=
  rectangleCoverNumber_le_iff.mpr (h.exists_fin le_rfl)

namespace Proof

/-- **The rectangles of a factorization.** The supports of the rank-one terms of a nonnegative
factorization form a rectangle cover of the support of the matrix. -/
theorem rectangleCover_of_factorization [Fintype κ] {M : Matrix I J ℝ} {T : Matrix I κ ℝ}
    {U : Matrix κ J ℝ} (h : IsNonnegFactorization M T U) :
    IsRectangleCover (support M) (fun k => {i | 0 < T i k}) (fun k => {j | 0 < U k j}) := by
  constructor
  · rintro k ⟨i, j⟩ ⟨hi, hj⟩
    have hi' : 0 < T i k := hi
    have hj' : 0 < U k j := hj
    have hle : T i k * U k j ≤ M i j := by
      rw [h.2.2 i j]
      exact Finset.single_le_sum (f := fun k => T i k * U k j)
        (fun k' _ => mul_nonneg (h.1 i k') (h.2.1 k' j)) (Finset.mem_univ k)
    exact ne_of_gt (lt_of_lt_of_le (mul_pos hi' hj') hle)
  · rintro ⟨i, j⟩ hp
    have hne : M i j ≠ 0 := hp
    rw [h.2.2 i j] at hne
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · exact lt_of_le_of_ne (h.1 i k) (Ne.symm (left_ne_zero_of_mul hk))
    · exact lt_of_le_of_ne (h.2.1 k j) (Ne.symm (right_ne_zero_of_mul hk))

/-- **The rectangle covering bound.** The nonnegative rank of a matrix is at least the rectangle
covering number of its support. -/
theorem rectangleCoverNumber_le_nonnegRank (M : Matrix I J ℝ) :
    rectangleCoverNumber (support M) ≤ nonnegRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, hf⟩ := nonnegRank_le_iff.mp hr
  simpa using (rectangleCover_of_factorization hf).number_le

/-- **The fooling set bound.** A rectangle cover of `S` has at least as many rectangles as a
fooling set for `S` has elements: no rectangle inside `S` contains two elements of a fooling
set. -/
theorem foolingSet_le_cover [Fintype κ] {S F : Set (I × J)} {A : κ → Set I} {B : κ → Set J}
    (hF : IsFoolingSet S F) (hc : IsRectangleCover S A B) : F.encard ≤ Fintype.card κ := by
  have hex : ∀ p : F, ∃ k, (p : I × J) ∈ A k ×ˢ B k := fun p =>
    Set.mem_iUnion.mp (hc.2 (hF.1 p.2))
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro p q hpq
    by_contra hne
    have hne' : (p : I × J) ≠ q := fun h => hne (Subtype.ext h)
    have hp := hf p
    have hq := hf q
    rw [hpq] at hp
    rcases hF.2 p p.2 q q.2 hne' with h | h
    · exact h (hc.1 (f q) ⟨hp.1, hq.2⟩)
    · exact h (hc.1 (f q) ⟨hq.1, hp.2⟩)
  have h := ENat.card_le_card_of_injective hinj
  rw [ENat.card_eq_coe_fintype_card (α := κ)] at h
  exact h

/-- **The fooling set bound.** The rectangle covering number of `S` is at least the number of
elements of a fooling set for `S`. -/
theorem foolingSet_le_rectangleCoverNumber {S F : Set (I × J)} (hF : IsFoolingSet S F) :
    F.encard ≤ rectangleCoverNumber S := by
  refine le_iInf₂ fun r hr => ?_
  obtain ⟨A, B, hc⟩ := hr
  simpa using foolingSet_le_cover hF hc

/-- **The weighted covering bound.** Let `w` be nonnegative weights on the positions of a finite
matrix such that every rectangle inside `S` has weight at most `c`. Then a rectangle cover of `S`
by `r` rectangles shows that `S` has weight at most `r * c`. -/
theorem weight_le_cover [Fintype I] [Fintype J] [Fintype κ] {S : Set (I × J)}
    {A : κ → Set I} {B : κ → Set J} (hc : IsRectangleCover S A B) (w : I × J → ℝ)
    (hw : ∀ p, 0 ≤ w p) (c : ℝ)
    (hrect : ∀ (A : Set I) (B : Set J), A ×ˢ B ⊆ S → ∑ p, (A ×ˢ B).indicator w p ≤ c) :
    ∑ p, S.indicator w p ≤ Fintype.card κ * c := by
  have hpt : ∀ p, S.indicator w p ≤ ∑ k, (A k ×ˢ B k).indicator w p := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hc.2 hp)
      rw [Set.indicator_of_mem hp]
      calc w p = (A k ×ˢ B k).indicator w p := (Set.indicator_of_mem hk w).symm
        _ ≤ ∑ k, (A k ×ˢ B k).indicator w p :=
          Finset.single_le_sum (f := fun k => (A k ×ˢ B k).indicator w p)
            (fun k' _ => Set.indicator_nonneg (fun q _ => hw q) p) (Finset.mem_univ k)
    · rw [Set.indicator_of_notMem hp]
      exact Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun q _ => hw q) p
  calc ∑ p, S.indicator w p ≤ ∑ p, ∑ k, (A k ×ˢ B k).indicator w p :=
        Finset.sum_le_sum fun p _ => hpt p
    _ = ∑ k, ∑ p, (A k ×ˢ B k).indicator w p := Finset.sum_comm
    _ ≤ ∑ _k : κ, c := Finset.sum_le_sum fun k _ => hrect (A k) (B k) (hc.1 k)
    _ = Fintype.card κ * c := by simp

/-- A linear function on the cube `[0, a]^I` is at most `a` times the sum of its positive
coefficients. -/
theorem sum_mul_le_of_mem_cube [Fintype I] (x c : I → ℝ) {a : ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hxa : ∀ i, x i ≤ a) :
    ∑ i, x i * c i ≤ a * ∑ i ∈ Finset.univ.filter (fun i => 0 < c i), c i := by
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hci : 0 < c i
  · simp only [hci, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (hxa i) hci.le
  · simp only [hci, ↓reduceIte]
    exact mul_nonpos_of_nonneg_of_nonpos (hx0 i) (not_lt.mp hci)

/-- A bilinear form whose sums over rectangles are at most `α` is at most `a * b * α` on the
product of the cubes `[0, a]^I` and `[0, b]^J`: its maximum over a cube is attained at a vertex,
first in one argument and then in the other. -/
theorem bilinear_le_of_rectangles [Fintype I] [Fintype J] (W : Matrix I J ℝ) {α : ℝ}
    (hW : ∀ (A : Finset I) (B : Finset J), ∑ i ∈ A, ∑ j ∈ B, W i j ≤ α) (x : I → ℝ)
    (y : J → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx0 : ∀ i, 0 ≤ x i)
    (hxa : ∀ i, x i ≤ a) (hy0 : ∀ j, 0 ≤ y j) (hyb : ∀ j, y j ≤ b) :
    ∑ i, ∑ j, W i j * (x i * y j) ≤ a * b * α := by
  set A := Finset.univ.filter (fun i => 0 < ∑ j, W i j * y j) with hA
  set B := Finset.univ.filter (fun j => 0 < ∑ i ∈ A, W i j) with hB
  have h1 : ∑ i, ∑ j, W i j * (x i * y j) = ∑ i, x i * ∑ j, W i j * y j :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, x i * ∑ j, W i j * y j ≤ a * ∑ i ∈ A, ∑ j, W i j * y j :=
    sum_mul_le_of_mem_cube x (fun i => ∑ j, W i j * y j) hx0 hxa
  have h3 : ∑ i ∈ A, ∑ j, W i j * y j = ∑ j, y j * ∑ i ∈ A, W i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : ∑ j, y j * ∑ i ∈ A, W i j ≤ b * ∑ j ∈ B, ∑ i ∈ A, W i j :=
    sum_mul_le_of_mem_cube y (fun j => ∑ i ∈ A, W i j) hy0 hyb
  have h5 : ∑ j ∈ B, ∑ i ∈ A, W i j ≤ α := by
    rw [Finset.sum_comm]
    exact hW A B
  calc ∑ i, ∑ j, W i j * (x i * y j) ≤ a * ∑ i ∈ A, ∑ j, W i j * y j := h1 ▸ h2
    _ = a * ∑ j, y j * ∑ i ∈ A, W i j := by rw [h3]
    _ ≤ a * (b * ∑ j ∈ B, ∑ i ∈ A, W i j) := mul_le_mul_of_nonneg_left h4 ha
    _ ≤ a * (b * α) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hb) ha
    _ = a * b * α := by ring

/-- The pairing of `W` with a nonnegative rank-one matrix whose entries are at most `m`. -/
theorem rankOne_pairing_le [Fintype I] [Fintype J] (W : Matrix I J ℝ) {α m : ℝ}
    (hW : ∀ (A : Finset I) (B : Finset J), ∑ i ∈ A, ∑ j ∈ B, W i j ≤ α) (hm : 0 ≤ m)
    (u : I → ℝ) (v : J → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (huv : ∀ i j, u i * v j ≤ m) : ∑ i, ∑ j, W i j * (u i * v j) ≤ α * m := by
  have hα : 0 ≤ α := by simpa using hW ∅ ∅
  by_cases hI : IsEmpty I
  · simpa using mul_nonneg hα hm
  by_cases hJ : IsEmpty J
  · simpa using mul_nonneg hα hm
  rw [not_isEmpty_iff] at hI hJ
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max u
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max v
  have h := bilinear_le_of_rectangles W hW u v (hu i₀) (hv j₀) hu hi₀ hv hj₀
  calc ∑ i, ∑ j, W i j * (u i * v j) ≤ u i₀ * v j₀ * α := h
    _ ≤ m * α := mul_le_mul_of_nonneg_right (huv i₀ j₀) hα
    _ = α * m := mul_comm _ _

/-- **The hyperplane separation bound.** Let the finite matrix `M` have a nonnegative
factorization of size `r` and entries at most `m`. If the sums of the entries of `W` over all
rectangles are at most `α`, then the pairing `∑ i j, W i j * M i j` is at most `α * m * r`. -/
theorem hyperplane_separation [Fintype I] [Fintype J] [Fintype κ] {M : Matrix I J ℝ}
    {T : Matrix I κ ℝ} {U : Matrix κ J ℝ} (h : IsNonnegFactorization M T U) (W : Matrix I J ℝ)
    {α m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ i j, M i j ≤ m)
    (hW : ∀ (A : Finset I) (B : Finset J), ∑ i ∈ A, ∑ j ∈ B, W i j ≤ α) :
    ∑ i, ∑ j, W i j * M i j ≤ α * m * Fintype.card κ := by
  have hterm : ∀ k, ∑ i, ∑ j, W i j * (T i k * U k j) ≤ α * m := fun k =>
    rankOne_pairing_le W hW hm0 (fun i => T i k) (fun j => U k j) (fun i => h.1 i k)
      (fun j => h.2.1 k j) (fun i j => by
        have hle : T i k * U k j ≤ M i j := by
          rw [h.2.2 i j]
          exact Finset.single_le_sum (f := fun k => T i k * U k j)
            (fun k' _ => mul_nonneg (h.1 i k') (h.2.1 k' j)) (Finset.mem_univ k)
        exact hle.trans (hm i j))
  have hsplit : ∑ i, ∑ j, W i j * M i j = ∑ k, ∑ i, ∑ j, W i j * (T i k * U k j) := by
    have e1 : ∀ i, ∑ j, W i j * M i j = ∑ k, ∑ j, W i j * (T i k * U k j) := fun i => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [h.2.2 i j, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => e1 i]
    exact Finset.sum_comm
  calc ∑ i, ∑ j, W i j * M i j = ∑ k, ∑ i, ∑ j, W i j * (T i k * U k j) := hsplit
    _ ≤ ∑ _k : κ, α * m := Finset.sum_le_sum fun k _ => hterm k
    _ = α * m * Fintype.card κ := by simp [mul_comm]

end Proof

end Lemmata.ExtendedFormulations
