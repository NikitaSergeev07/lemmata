module

public import Lemmata.ZeroOnePSD.Proof.Spectral
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Entries of positive semidefinite matrices and rounding to a grid

An entry of a positive semidefinite matrix is at most the mean of the two diagonal entries in
absolute value. So the entries of a matrix between `0` and the identity lie in `[-1, 1]`, and
the trace of the product of a positive semidefinite matrix `Y` with a matrix whose entries are
at most `η` in absolute value is at most `η` times the size times the trace of `Y`. The numbers
of `[-1, 1]` are rounded to the grid of the numbers `g / m - 1` with an error of at most `1 / m`.
-/

namespace Lemmata.ZeroOnePSD

open Matrix

variable {κ : Type*} [Fintype κ]

/-- A positive semidefinite matrix is the square of a symmetric matrix. -/
theorem exists_sqrt [DecidableEq κ] {Y : Matrix κ κ ℝ} (hY : Y.PosSemidef) :
    ∃ C : Matrix κ κ ℝ, (∀ k l, C k l = C l k) ∧ C * C = Y := by
  refine ⟨specFun hY.1 Real.sqrt, fun k l => ?_, ?_⟩
  · have h := congrFun (congrFun (specFun_isHermitian hY.1 Real.sqrt) l) k
    simpa using h
  · rw [specFun_mul]
    conv_rhs => rw [← specFun_id hY.1]
    exact specFun_congr hY.1 fun i => Real.mul_self_sqrt (hY.eigenvalues_nonneg i)

/-- An entry of a positive semidefinite matrix is at most the mean of the two diagonal entries
in absolute value. -/
theorem abs_apply_le {Y : Matrix κ κ ℝ} (hY : Y.PosSemidef) (k l : κ) :
    |Y k l| ≤ (Y k k + Y l l) / 2 := by
  classical
  obtain ⟨C, hC, rfl⟩ := exists_sqrt hY
  simp only [Matrix.mul_apply]
  have h1 : ∀ m, |C k m * C m l| ≤ (C k m * C m k + C l m * C m l) / 2 := fun m => by
    rw [hC m k, hC l m, abs_le]
    constructor <;> nlinarith [sq_nonneg (C k m + C m l), sq_nonneg (C k m - C m l)]
  calc |∑ m, C k m * C m l| ≤ ∑ m, |C k m * C m l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m, (C k m * C m k + C l m * C m l) / 2 := Finset.sum_le_sum fun m _ => h1 m
    _ = (∑ m, C k m * C m k + ∑ m, C l m * C m l) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]

/-- The entries of a matrix between `0` and the identity lie in `[-1, 1]`. -/
theorem abs_apply_le_one [DecidableEq κ] {A : Matrix κ κ ℝ} (hA : A.PosSemidef)
    (h1 : (1 - A).PosSemidef) (k l : κ) : |A k l| ≤ 1 := by
  have h2 : ∀ k, A k k ≤ 1 := fun k => by
    have := h1.diag_nonneg (i := k)
    simp only [Matrix.sub_apply, Matrix.one_apply_eq] at this
    linarith
  have h3 := abs_apply_le hA k l
  linarith [h2 k, h2 l]

omit [Fintype κ] in
/-- If the sum of positive semidefinite matrices is at most the identity, so is each of
them. -/
theorem one_sub_posSemidef [DecidableEq κ] {I : Type*} [Fintype I] {A : I → Matrix κ κ ℝ}
    (hA : ∀ i, (A i).PosSemidef) (h1 : (1 - ∑ i, A i).PosSemidef) (i : I) :
    (1 - A i).PosSemidef := by
  classical
  have e : 1 - A i = (1 - ∑ i', A i') + ∑ i' ∈ Finset.univ.erase i, A i' := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    abel
  rw [e]
  exact h1.add (Matrix.posSemidef_sum _ fun i' _ => hA i')

/-- The trace of the product of a matrix with small entries and a positive semidefinite
matrix. -/
theorem abs_trace_mul_le {Y : Matrix κ κ ℝ} (hY : Y.PosSemidef) (E : Matrix κ κ ℝ) {η : ℝ}
    (hE : ∀ k l, |E k l| ≤ η) : |(E * Y).trace| ≤ η * Fintype.card κ * Y.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have h1 : ∀ k l, |E k l * Y l k| ≤ η * ((Y l l + Y k k) / 2) := fun k l => by
    rw [abs_mul]
    exact mul_le_mul (hE k l) (abs_apply_le hY l k) (abs_nonneg _)
      ((abs_nonneg _).trans (hE k l))
  calc |∑ k, ∑ l, E k l * Y l k| ≤ ∑ k, |∑ l, E k l * Y l k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, ∑ l, |E k l * Y l k| :=
        Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, ∑ l, η * ((Y l l + Y k k) / 2) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h1 k l
    _ = η * Fintype.card κ * ∑ k, Y k k := by
        simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-! ### The grid -/

/-- The `g`-th number of the grid with step `1 / m` that starts at `-1`. -/
noncomputable def gridVal (m g : ℕ) : ℝ :=
  (g : ℝ) / m - 1

/-- The index of the grid number below `u`, among the `2 m + 1` grid numbers of `[-1, 1]`. -/
noncomputable def gridIdx (m : ℕ) (u : ℝ) : Fin (2 * m + 1) :=
  ⟨min ⌊(u + 1) * m⌋₊ (2 * m), by omega⟩

/-- Rounding a number of `[-1, 1]` to the grid changes it by at most `1 / m`. -/
theorem abs_gridVal_gridIdx_sub_le {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : |u| ≤ 1) :
    |gridVal m (gridIdx m u) - u| ≤ 1 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu
  have h0 : 0 ≤ (u + 1) * m := mul_nonneg (by linarith) hm'.le
  have h1 : ⌊(u + 1) * m⌋₊ ≤ 2 * m := by
    refine Nat.floor_le_of_le ?_
    push_cast
    nlinarith
  have h2 : ((gridIdx m u : Fin (2 * m + 1)) : ℕ) = ⌊(u + 1) * m⌋₊ := min_eq_left h1
  have h3 : (⌊(u + 1) * m⌋₊ : ℝ) ≤ (u + 1) * m := Nat.floor_le h0
  have h4 : (u + 1) * m < ⌊(u + 1) * m⌋₊ + 1 := Nat.lt_floor_add_one _
  unfold gridVal
  rw [h2]
  have e : (⌊(u + 1) * m⌋₊ : ℝ) / m - 1 - u = (⌊(u + 1) * m⌋₊ - (u + 1) * m) / m := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hm', div_le_div_iff_of_pos_right hm', abs_le]
  constructor <;> linarith

end Lemmata.ZeroOnePSD
