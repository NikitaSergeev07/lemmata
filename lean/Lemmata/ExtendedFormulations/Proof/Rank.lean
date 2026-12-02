module

public import Lemmata.ExtendedFormulations.Defs.Rank
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-!
# Nonnegative rank and LP rank: the basic interface

Factorizations can be reindexed and padded, so the rank is at most `r` exactly when there is a
factorization indexed by `Fin r`, and a factorization with any finite index type bounds the rank
by the number of its indices. A nonnegative factorization is an LP factorization without shift,
and the shift of an LP factorization is one more nonnegative factor.
-/

namespace Lemmata.ExtendedFormulations

variable {I J κ κ' : Type*} [Fintype κ] [Fintype κ']
variable {M : Matrix I J ℝ} {T : Matrix I κ ℝ} {U : Matrix κ J ℝ} {μ : I → ℝ}

/-- Comparing with `ℕ∞` through the natural numbers above. -/
theorem enat_le_of_forall_nat {a b : ℕ∞} (h : ∀ r : ℕ, b ≤ r → a ≤ r) : a ≤ b := by
  induction b using ENat.recTopCoe with
  | top => exact le_top
  | coe n => exact h n le_rfl

/-- A lower bound on a quantity with values in `ℕ∞`, in the form used in statements: if every
natural number `r` above the quantity satisfies `b ≤ r`, then every natural number below `b` is
below the quantity. -/
theorem natCast_lt_of_forall_le {x : ℕ∞} {b : ℝ} (h : ∀ r : ℕ, x ≤ r → b ≤ r) (k : ℕ)
    (hk : (k : ℝ) < b) : (k : ℕ∞) < x := by
  by_contra hx
  exact absurd (h k (not_lt.mp hx)) (not_le.mpr hk)

/-- A nonnegative factorization is an LP factorization with zero shift. -/
theorem isNonnegFactorization_iff :
    IsNonnegFactorization M T U ↔ IsLPFactorization M T U 0 := by
  simp [IsNonnegFactorization, IsLPFactorization]

/-- The entries of a matrix with an LP factorization are nonnegative. -/
theorem IsLPFactorization.nonneg (h : IsLPFactorization M T U μ) (i : I) (j : J) :
    0 ≤ M i j := by
  rw [h.2.2.2 i j]
  exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (h.1 i k) (h.2.1 k j)) (h.2.2.1 i)

/-- The entries of a matrix with a nonnegative factorization are nonnegative. -/
theorem IsNonnegFactorization.nonneg (h : IsNonnegFactorization M T U) (i : I) (j : J) :
    0 ≤ M i j :=
  (isNonnegFactorization_iff.mp h).nonneg i j

/-- An LP factorization can be reindexed along a bijection of the inner index. -/
theorem IsLPFactorization.reindex (h : IsLPFactorization M T U μ) (e : κ' ≃ κ) :
    IsLPFactorization M (fun i k => T i (e k)) (fun k j => U (e k) j) μ :=
  ⟨fun i k => h.1 i _, fun k j => h.2.1 _ j, h.2.2.1, fun i j => by
    rw [h.2.2.2 i j, Equiv.sum_comp e (fun k => T i k * U k j)]⟩

/-- An LP factorization can be padded with zero factors. -/
theorem IsLPFactorization.sumInl (h : IsLPFactorization M T U μ) :
    IsLPFactorization (κ := κ ⊕ κ') M (fun i => Sum.elim (T i) fun _ => 0)
      (fun k j => Sum.elim (fun k => U k j) (fun _ => 0) k) μ :=
  ⟨fun i k => by cases k <;> simp [h.1], fun k j => by cases k <;> simp [h.2.1], h.2.2.1,
    fun i j => by simp [Fintype.sum_sum_type, h.2.2.2 i j]⟩

/-- An LP factorization gives one indexed by `Fin r` for every `r` at least its size. -/
theorem IsLPFactorization.exists_fin (h : IsLPFactorization M T U μ) {r : ℕ}
    (hr : Fintype.card κ ≤ r) :
    ∃ (T' : Matrix I (Fin r) ℝ) (U' : Matrix (Fin r) J ℝ), IsLPFactorization M T' U' μ := by
  have hcard : Fintype.card (κ ⊕ Fin (r - Fintype.card κ)) = r := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  exact ⟨_, _, (h.sumInl (κ' := Fin (r - Fintype.card κ))).reindex
    (Fintype.equivFinOfCardEq hcard).symm⟩

/-- The LP rank is at most `r` exactly when there is an LP factorization of size `r`. -/
theorem lpRank_le_iff {r : ℕ} : lpRank M ≤ r ↔
    ∃ (T : Matrix I (Fin r) ℝ) (U : Matrix (Fin r) J ℝ) (μ : I → ℝ),
      IsLPFactorization M T U μ := by
  constructor
  · intro h
    by_contra hno
    have hlt : ∀ (r' : ℕ), (∃ (T : Matrix I (Fin r') ℝ) (U : Matrix (Fin r') J ℝ) (μ : I → ℝ),
        IsLPFactorization M T U μ) → ((r + 1 : ℕ) : ℕ∞) ≤ r' := by
      rintro r' ⟨T, U, μ, hf⟩
      by_contra hle
      have hle' : r' ≤ r := by
        have : ¬ (r + 1 ≤ r') := fun h' => hle (by exact_mod_cast h')
        omega
      obtain ⟨T', U', hf'⟩ := hf.exists_fin (r := r) (by simpa using hle')
      exact hno ⟨T', U', μ, hf'⟩
    have h1 : ((r + 1 : ℕ) : ℕ∞) ≤ lpRank M := le_iInf₂ hlt
    have h2 : ((r + 1 : ℕ) : ℕ∞) ≤ r := h1.trans h
    have h3 : r + 1 ≤ r := by exact_mod_cast h2
    omega
  · rintro ⟨T, U, μ, hf⟩
    exact iInf₂_le r ⟨T, U, μ, hf⟩

/-- An LP factorization bounds the LP rank by its size. -/
theorem IsLPFactorization.lpRank_le (h : IsLPFactorization M T U μ) :
    lpRank M ≤ Fintype.card κ := by
  obtain ⟨T', U', h'⟩ := h.exists_fin le_rfl
  exact lpRank_le_iff.mpr ⟨T', U', μ, h'⟩

/-- A nonnegative factorization gives one indexed by `Fin r` for every `r` at least its size. -/
theorem IsNonnegFactorization.exists_fin (h : IsNonnegFactorization M T U) {r : ℕ}
    (hr : Fintype.card κ ≤ r) :
    ∃ (T' : Matrix I (Fin r) ℝ) (U' : Matrix (Fin r) J ℝ), IsNonnegFactorization M T' U' := by
  obtain ⟨T', U', h'⟩ := (isNonnegFactorization_iff.mp h).exists_fin hr
  exact ⟨T', U', isNonnegFactorization_iff.mpr h'⟩

/-- The nonnegative rank is at most `r` exactly when there is a nonnegative factorization of
size `r`. -/
theorem nonnegRank_le_iff {r : ℕ} : nonnegRank M ≤ r ↔
    ∃ (T : Matrix I (Fin r) ℝ) (U : Matrix (Fin r) J ℝ), IsNonnegFactorization M T U := by
  constructor
  · intro h
    by_contra hno
    have hlt : ∀ (r' : ℕ), (∃ (T : Matrix I (Fin r') ℝ) (U : Matrix (Fin r') J ℝ),
        IsNonnegFactorization M T U) → ((r + 1 : ℕ) : ℕ∞) ≤ r' := by
      rintro r' ⟨T, U, hf⟩
      by_contra hle
      have hle' : r' ≤ r := by
        have : ¬ (r + 1 ≤ r') := fun h' => hle (by exact_mod_cast h')
        omega
      exact hno (hf.exists_fin (r := r) (by simpa using hle'))
    have h1 : ((r + 1 : ℕ) : ℕ∞) ≤ nonnegRank M := le_iInf₂ hlt
    have h2 : ((r + 1 : ℕ) : ℕ∞) ≤ r := h1.trans h
    have h3 : r + 1 ≤ r := by exact_mod_cast h2
    omega
  · rintro ⟨T, U, hf⟩
    exact iInf₂_le r ⟨T, U, hf⟩

/-- A nonnegative factorization bounds the nonnegative rank by its size. -/
theorem IsNonnegFactorization.nonnegRank_le (h : IsNonnegFactorization M T U) :
    nonnegRank M ≤ Fintype.card κ :=
  nonnegRank_le_iff.mpr (h.exists_fin le_rfl)

/-- The shift of an LP factorization is one more nonnegative factor, paired with the row of
ones. -/
theorem IsLPFactorization.toNonneg (h : IsLPFactorization M T U μ) :
    IsNonnegFactorization (κ := κ ⊕ Unit) M (fun i => Sum.elim (T i) fun _ => μ i)
      (fun k j => Sum.elim (fun k => U k j) (fun _ => 1) k) :=
  ⟨fun i k => by cases k <;> simp [h.1, h.2.2.1], fun k j => by cases k <;> simp [h.2.1],
    fun i j => by simp [Fintype.sum_sum_type, h.2.2.2 i j]⟩

/-- An LP factorization restricts to submatrices, with rows and columns selected (and possibly
repeated) by arbitrary maps. -/
theorem IsLPFactorization.submatrix {I' J' : Type*} (h : IsLPFactorization M T U μ)
    (f : I' → I) (g : J' → J) :
    IsLPFactorization (M.submatrix f g) (fun i k => T (f i) k) (fun k j => U k (g j))
      (fun i => μ (f i)) :=
  ⟨fun _ k => h.1 _ k, fun k _ => h.2.1 k _, fun _ => h.2.2.1 _, fun _ _ => h.2.2.2 _ _⟩

/-- A nonnegative factorization restricts to submatrices. -/
theorem IsNonnegFactorization.submatrix {I' J' : Type*} (h : IsNonnegFactorization M T U)
    (f : I' → I) (g : J' → J) :
    IsNonnegFactorization (M.submatrix f g) (fun i k => T (f i) k) (fun k j => U k (g j)) :=
  ⟨fun _ k => h.1 _ k, fun k _ => h.2.1 k _, fun _ _ => h.2.2 _ _⟩

/-- A row with a zero entry has no shift. -/
theorem IsLPFactorization.shift_eq_zero (h : IsLPFactorization M T U μ) {i : I}
    (hz : ∃ j, M i j = 0) : μ i = 0 := by
  obtain ⟨j, hj⟩ := hz
  have h1 := h.2.2.2 i j
  have h2 : 0 ≤ ∑ k, T i k * U k j :=
    Finset.sum_nonneg fun k _ => mul_nonneg (h.1 i k) (h.2.1 k j)
  have h3 := h.2.2.1 i
  linarith

/-- **Absorbing the shift.** If two rows of `M` have a zero entry each and add up to a positive
constant, then the row of ones is a nonnegative combination of the rows of the right factor, and
an LP factorization of `M` becomes a nonnegative factorization of the same size. -/
theorem IsLPFactorization.absorb (h : IsLPFactorization M T U μ) {i₁ i₂ : I} {c : ℝ}
    (hc : 0 < c) (hsum : ∀ j, M i₁ j + M i₂ j = c) (hz₁ : ∃ j, M i₁ j = 0)
    (hz₂ : ∃ j, M i₂ j = 0) :
    IsNonnegFactorization M (fun i k => T i k + μ i * ((T i₁ k + T i₂ k) / c)) U := by
  have hμ₁ := h.shift_eq_zero hz₁
  have hμ₂ := h.shift_eq_zero hz₂
  have hone : ∀ j, ∑ k, (T i₁ k + T i₂ k) / c * U k j = 1 := fun j => by
    have e₁ := h.2.2.2 i₁ j
    have e₂ := h.2.2.2 i₂ j
    rw [hμ₁, add_zero] at e₁
    rw [hμ₂, add_zero] at e₂
    have e : ∑ k, (T i₁ k + T i₂ k) / c * U k j =
        (∑ k, T i₁ k * U k j + ∑ k, T i₂ k * U k j) / c := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, ← e₁, ← e₂, hsum j, div_self hc.ne']
  refine ⟨fun i k => add_nonneg (h.1 i k) (mul_nonneg (h.2.2.1 i)
    (div_nonneg (add_nonneg (h.1 _ k) (h.1 _ k)) hc.le)), h.2.1, fun i j => ?_⟩
  have e : ∑ k, (T i k + μ i * ((T i₁ k + T i₂ k) / c)) * U k j =
      ∑ k, T i k * U k j + μ i * ∑ k, (T i₁ k + T i₂ k) / c * U k j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, hone j, mul_one, h.2.2.2 i j]

/-- **Absorbing the shift, without zeros.** If two rows of `M` add up to a constant `c` and one
of them is not constant, then `c` exceeds the two shifts of an LP factorization of `M`, the row
of ones is a nonnegative combination of the rows of the right factor, and the LP factorization
becomes a nonnegative factorization of the same size. -/
theorem IsLPFactorization.absorb_of_ne (h : IsLPFactorization M T U μ) {i₁ i₂ : I} {c : ℝ}
    (hsum : ∀ j, M i₁ j + M i₂ j = c) {j₁ j₂ : J} (hne : M i₁ j₁ ≠ M i₁ j₂) :
    IsNonnegFactorization M
      (fun i k => T i k + μ i * ((T i₁ k + T i₂ k) / (c - μ i₁ - μ i₂))) U := by
  have hs : ∀ i j, 0 ≤ ∑ k, T i k * U k j := fun i j =>
    Finset.sum_nonneg fun k _ => mul_nonneg (h.1 i k) (h.2.1 k j)
  have hd : ∀ j, ∑ k, T i₁ k * U k j + ∑ k, T i₂ k * U k j = c - μ i₁ - μ i₂ := fun j => by
    have e₁ := h.2.2.2 i₁ j
    have e₂ := h.2.2.2 i₂ j
    have e₃ := hsum j
    linarith
  have hpos : 0 < c - μ i₁ - μ i₂ := by
    refine lt_of_le_of_ne (by linarith [hd j₁, hs i₁ j₁, hs i₂ j₁]) fun h0 => hne ?_
    have z : ∀ j, ∑ k, T i₁ k * U k j = 0 := fun j =>
      le_antisymm (by linarith [hd j, hs i₂ j]) (hs i₁ j)
    rw [h.2.2.2 i₁ j₁, h.2.2.2 i₁ j₂, z j₁, z j₂]
  have hone : ∀ j, ∑ k, (T i₁ k + T i₂ k) / (c - μ i₁ - μ i₂) * U k j = 1 := fun j => by
    have e : ∑ k, (T i₁ k + T i₂ k) / (c - μ i₁ - μ i₂) * U k j =
        (∑ k, T i₁ k * U k j + ∑ k, T i₂ k * U k j) / (c - μ i₁ - μ i₂) := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, hd j, div_self hpos.ne']
  refine ⟨fun i k => add_nonneg (h.1 i k) (mul_nonneg (h.2.2.1 i)
    (div_nonneg (add_nonneg (h.1 _ k) (h.1 _ k)) hpos.le)), h.2.1, fun i j => ?_⟩
  have e : ∑ k, (T i k + μ i * ((T i₁ k + T i₂ k) / (c - μ i₁ - μ i₂))) * U k j =
      ∑ k, T i k * U k j + μ i * ∑ k, (T i₁ k + T i₂ k) / (c - μ i₁ - μ i₂) * U k j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, hone j, mul_one, h.2.2.2 i j]

namespace Proof

/-- The LP rank is at most the nonnegative rank. -/
theorem lpRank_le_nonnegRank (M : Matrix I J ℝ) : lpRank M ≤ nonnegRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, h⟩ := nonnegRank_le_iff.mp hr
  exact lpRank_le_iff.mpr ⟨T, U, 0, isNonnegFactorization_iff.mp h⟩

/-- The nonnegative rank is at most the LP rank plus one. -/
theorem nonnegRank_le_lpRank_add_one (M : Matrix I J ℝ) : nonnegRank M ≤ lpRank M + 1 := by
  induction hl : lpRank M using ENat.recTopCoe with
  | top => simp
  | coe r =>
    obtain ⟨T, U, μ, h⟩ := lpRank_le_iff.mp hl.le
    have := h.toNonneg.nonnegRank_le
    simpa using this

/-- **Rows with a constant sum.** If two rows of `M` add up to a constant and one of them is not
constant, the LP rank of `M` is its nonnegative rank. -/
theorem lpRank_eq_nonnegRank_of_rows (M : Matrix I J ℝ) {i₁ i₂ : I} {c : ℝ}
    (hsum : ∀ j, M i₁ j + M i₂ j = c) {j₁ j₂ : J} (hne : M i₁ j₁ ≠ M i₁ j₂) :
    lpRank M = nonnegRank M := by
  refine le_antisymm (lpRank_le_nonnegRank M) (enat_le_of_forall_nat fun r hr => ?_)
  obtain ⟨T, U, μ, h⟩ := lpRank_le_iff.mp hr
  simpa using (h.absorb_of_ne hsum hne).nonnegRank_le

/-- **Submatrices.** The nonnegative rank does not increase when rows and columns are selected. -/
theorem nonnegRank_submatrix_le {I' J' : Type*} (M : Matrix I J ℝ) (f : I' → I)
    (g : J' → J) : nonnegRank (M.submatrix f g) ≤ nonnegRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, h⟩ := nonnegRank_le_iff.mp hr
  exact nonnegRank_le_iff.mpr ⟨_, _, h.submatrix f g⟩

/-- **Submatrices.** The LP rank does not increase when rows and columns are selected. -/
theorem lpRank_submatrix_le {I' J' : Type*} (M : Matrix I J ℝ) (f : I' → I) (g : J' → J) :
    lpRank (M.submatrix f g) ≤ lpRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, μ, h⟩ := lpRank_le_iff.mp hr
  exact lpRank_le_iff.mpr ⟨_, _, _, h.submatrix f g⟩

end Proof

end Lemmata.ExtendedFormulations
