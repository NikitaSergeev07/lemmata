module

public import Lemmata.NesterovExactRate.NAGRelativeFIRWindows

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The frozen finite Laurent multiplier: measurability, Hermitian symmetry,
explicit entry bounds and exact identification of its scalar quadratic supply. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis

theorem fir_row_norm (q : ℝ) (γ : Cycle) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (j : Fin (γ.1+1)) : ‖firRow q γ ζ j‖ = Real.sqrt q^γ.2 j := by
  simp only [firRow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg q), norm_pow, norm_inv,
    hζ, inv_one, one_pow, mul_one]

theorem cycle_bound_nonneg (q : ℝ) (γ : Cycle) : 0 ≤ cycleBound q γ := by
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

theorem cycle_laurent_bound (q : ℝ) (γ : Cycle) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ‖cycleLaurent q γ ζ‖ ≤ cycleBound q γ := by
  calc
    _ ≤ ∑ j : Fin (γ.1+1), ‖star (firRow q γ ζ j)*
        (firRow q γ ζ j-firRow q γ ζ (j+1))‖ := norm_sum_le _ _
    _ ≤ cycleBound q γ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_star, fir_row_norm q γ ζ hζ j]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.sqrt_nonneg q) _)
      simpa only [fir_row_norm q γ ζ hζ] using
        norm_sub_le (firRow q γ ζ j) (firRow q γ ζ (j+1))

theorem laurent_bound (q : ℝ) (S : SeparatorData) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ‖laurent q S ζ‖ ≤ ∑ γ : S.cycles, |S.weight γ| * cycleBound q γ.val := by
  calc
    _ ≤ ∑ γ : S.cycles, ‖(S.weight γ : ℂ)*cycleLaurent q γ.val ζ‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro γ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (cycle_laurent_bound q γ.val ζ hζ) (abs_nonneg _)

theorem multiplier_entry_bound (s q : ℝ) (S : SeparatorData) :
    0 ≤ entryBound s q S ∧ ∀ d : ℕ, ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ i j,
      ‖multiplier s q S d ζ i j‖ ≤ entryBound s q S := by
  let L := ∑ γ : S.cycles, |S.weight γ| * cycleBound q γ.val
  have hL : 0 ≤ L := Finset.sum_nonneg fun γ _ ↦
    mul_nonneg (abs_nonneg _) (cycle_bound_nonneg q γ.val)
  have he : entryBound s q S = (1+|c s|)*L := rfl
  have hE : 0 ≤ entryBound s q S := by rw [he]; positivity
  refine ⟨hE, ?_⟩
  intro d ζ hζ i j
  have hΛ : ‖laurent q S ζ‖ ≤ L := laurent_bound q S ζ hζ
  have hhalf : ‖laurent q S ζ/2‖ ≤ entryBound s q S := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, he]
    have hc := abs_nonneg (c s)
    nlinarith
  have hneg : ‖-(c s : ℂ)*((laurent q S ζ).re : ℂ)‖ ≤ entryBound s q S := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, he]
    have h := mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm (laurent q S ζ)).trans hΛ) (abs_nonneg (c s))
    nlinarith
  cases i <;> cases j <;> simp only [multiplier]
  · simpa using hE
  · split_ifs
    · exact hhalf
    · simpa using hE
  · split_ifs
    · simpa only [norm_div, norm_star] using hhalf
    · simpa using hE
  · split_ifs
    · exact hneg
    · simpa using hE

theorem multiplier_hermitian (s q : ℝ) (S : SeparatorData) (d : ℕ) (ζ : ℂ) :
    (multiplier s q S d ζ).conjTranspose = multiplier s q S d ζ := by
  have hr (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  ext i j
  change star (multiplier s q S d ζ j i) = multiplier s q S d ζ i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact star_zero _
    | inr j =>
      change star (if j = i then star (laurent q S ζ)/2 else 0) =
        if i = j then laurent q S ζ/2 else 0
      by_cases h : i = j
      · subst j
        simp only [ite_true, star_div₀, star_star, star_ofNat]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]
  | inr i =>
    cases j with
    | inl j =>
      change star (if j = i then laurent q S ζ/2 else 0) =
        if i = j then star (laurent q S ζ)/2 else 0
      by_cases h : i = j
      · subst j
        simp only [ite_true, star_div₀, star_ofNat]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]
    | inr j =>
      change star (if j = i then -(c s : ℂ)*((laurent q S ζ).re : ℂ) else 0) =
        if i = j then -(c s : ℂ)*((laurent q S ζ).re : ℂ) else 0
      by_cases h : i = j
      · subst j
        simp only [ite_true, star_mul, star_neg, hr]
        ring
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]

theorem multiplier_measurable (s q : ℝ) (S : SeparatorData) (d : ℕ) :
    ∀ i j, Measurable (fun ζ : ℂ ↦ multiplier s q S d ζ i j) := by
  intro i j
  cases i <;> cases j <;> simp only [multiplier]
  · fun_prop
  all_goals
    split_ifs
    · unfold laurent cycleLaurent firRow
      fun_prop
    · fun_prop

theorem multiplier_admissible (s q : ℝ) (S : SeparatorData) (d : ℕ) :
    AdmissibleMultiplier (multiplier s q S d) :=
  ⟨multiplier_measurable s q S d, fun ζ _ ↦ multiplier_hermitian s q S d ζ,
    entryBound s q S, (multiplier_entry_bound s q S).1,
    (multiplier_entry_bound s q S).2 d⟩

theorem scalar_multiplier_identity (c : ℝ) (L v w : ℂ) :
    (star v*(L/2)*w+star w*(star L/2)*v+star w*(-(c : ℂ)*(L.re : ℂ))*w).re =
      (star (v-(c : ℂ)*w)*L*w).re := by
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem multiplier_quadratic (s q : ℝ) (S : SeparatorData) {d : ℕ}
    (ζ : ℂ) (v w : CVector d) :
    quadraticForm (multiplier s q S d) ζ v w =
      ∑ i, (star (v i-(c s : ℂ)*w i)*laurent q S ζ*w i).re := by
  simp only [quadraticForm, multiplier, Fintype.sum_sum_type, stack,
    Sum.elim_inl, Sum.elim_inr, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [add_left_comm, add_assoc] using
    scalar_multiplier_identity (c s) (laurent q S ζ) (v i) (w i)

theorem frequency_supply_laurent (s q : ℝ) {d : ℕ} (γ : Cycle)
    (ζ : ℂ) (v w : CVector d) :
    frequencySupply s q γ ζ v w =
      ∑ i, (star (v i-(c s : ℂ)*w i)*cycleLaurent q γ ζ*w i).re := by
  unfold frequencySupply
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.re_sum]
  congr 1
  simp only [cycleLaurent, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [star_mul]
  ring

/-- The same scalar block and FIR rows, for every complex argument, not only the circle. -/
theorem multiplier_frequency_supply (s q : ℝ) (S : SeparatorData) {d : ℕ}
    (ζ : ℂ) (v w : CVector d) :
    quadraticForm (multiplier s q S d) ζ v w =
      ∑ γ : S.cycles, S.weight γ*frequencySupply s q γ.val ζ v w := by
  rw [multiplier_quadratic]
  simp_rw [frequency_supply_laurent, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [laurent, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro γ _
  rw [show star (v i-(c s : ℂ)*w i)*((S.weight γ : ℂ)*cycleLaurent q γ.val ζ)*w i =
    (S.weight γ : ℂ)*(star (v i-(c s : ℂ)*w i)*cycleLaurent q γ.val ζ*w i) by ring]
  simp

end NAGRelative

end

end Lemmata.NesterovExactRate
