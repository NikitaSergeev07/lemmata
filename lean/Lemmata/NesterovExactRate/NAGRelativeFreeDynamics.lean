module

public import Lemmata.NesterovExactRate.NAGRelativeFreeEnergy
public import Lemmata.NesterovExactRate.NAGRelativeSemantics
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Actual standard-start queries satisfy the prescribed forced recurrence.
All centering is at the actual minimizer, and scaling retains every power. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis

theorem query_at_eq_query {κ : ℝ} (a : Instance κ) (n : ℕ) :
    queryAt a n = query a n := rfl

theorem centered_query_succ {κ : ℝ} (a : Instance κ) (n : ℕ) (i : Fin a.d) :
    (queryAt a (n+1)-a.minimizer) i =
      (1+beta κ)*(iterate a (n+1)-a.minimizer) i-
        beta κ*(iterate a n-a.minimizer) i := by
  simp only [queryAt, state_succ, ← iterate_succ, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

theorem centered_iterate_step (s : ℝ) (_hs : 1 < s) (a : Instance (s^2))
    (n : ℕ) (i : Fin a.d) :
    (iterate a (n+1)-a.minimizer) i =
      (1-1/s^2)*(queryAt a n-a.minimizer) i-
        (1/s^2)*shiftedGradient a (queryAt a n-a.minimizer) i := by
  have hy : a.minimizer+(query a n-a.minimizer) = query a n := by abel
  rw [iterate_succ]
  simp only [shiftedGradient, hy, query_at_eq_query, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

theorem query_coefficients (s : ℝ) (hs : 1 < s) :
    (1-1/s^2)*(1+beta (s^2)) = 2*root s ∧
      (1-1/s^2)*beta (s^2) = root s^2 ∧
      (1+beta (s^2))/s^2 = 2*c s*root s ∧
      beta (s^2)/s^2 = c s*root s^2 ∧
      2*root s-beta (s^2) = (1+1/(s+1))*root s := by
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s+1 ≠ 0 := by linarith
  have hs2 : s^2-1 ≠ 0 := by nlinarith
  simp only [beta, Real.sqrt_sq (by linarith : 0 ≤ s), root, c]
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

theorem centered_query_recurrence (s : ℝ) (hs : 1 < s) (a : Instance (s^2))
    (n : ℕ) (i : Fin a.d) :
    (queryAt a (n+2)-a.minimizer) i-
        2*root s*(queryAt a (n+1)-a.minimizer) i+
        root s^2*(queryAt a n-a.minimizer) i =
      -2*c s*root s*shiftedGradient a (queryAt a (n+1)-a.minimizer) i+
        c s*root s^2*shiftedGradient a (queryAt a n-a.minimizer) i := by
  have hc := query_coefficients s hs
  rw [show n+2 = (n+1)+1 by omega, centered_query_succ,
    centered_iterate_step s hs, centered_iterate_step s hs]
  linear_combination (queryAt a (n+1)-a.minimizer) i*hc.1 -
    (queryAt a n-a.minimizer) i*hc.2.1 -
    shiftedGradient a (queryAt a (n+1)-a.minimizer) i*hc.2.2.1 +
    shiftedGradient a (queryAt a n-a.minimizer) i*hc.2.2.2.1

theorem barred_sigma_formula (s q : ℝ) (hq : 0 < q) (a : Instance (s^2))
    (n : ℕ) (i : Fin a.d) :
    barredSigma s q a n i =
      (((Real.sqrt q)^n)⁻¹ • shiftedGradient a (queryAt a n-a.minimizer)) i := by
  have hp : Real.sqrt q^n ≠ 0 := pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.mpr hq))
  have hy : WithLp.toLp 2 (barredQuery s q a n) =
      (Real.sqrt q^n)⁻¹ • (queryAt a n-a.minimizer) := rfl
  change ((Real.sqrt q^n)⁻¹ • shiftedGradient a
    (Real.sqrt q^n • WithLp.toLp 2 (barredQuery s q a n))) i = _
  rw [hy, smul_smul, mul_inv_cancel₀ hp, one_smul]

theorem barred_query_recurrence (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (a : Instance (s^2)) (n : ℕ) (i : Fin a.d) :
    barredQuery s q a (n+2) i-2*pole s q*barredQuery s q a (n+1) i+
        pole s q^2*barredQuery s q a n i =
      -2*c s*pole s q*barredSigma s q a (n+1) i+
        c s*pole s q^2*barredSigma s q a n i := by
  have hρ : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  have ht := centered_query_recurrence s hs a n i
  simp only [barred_sigma_formula s q hq, barredQuery, PiLp.smul_apply, smul_eq_mul,
    pole, pow_add, pow_one]
  field_simp
  linear_combination ht

theorem free_coefficient_recurrence (s q : ℝ) (n : ℕ) :
    freeCoefficient s q (n+2)-2*pole s q*freeCoefficient s q (n+1)+
      pole s q^2*freeCoefficient s q n = 0 := by
  simp only [freeCoefficient, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_add]
  ring

theorem barred_query_initial (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (a : Instance (s^2)) (i : Fin a.d) :
    barredQuery s q a 0 i = (a.initial-a.minimizer) i ∧
      barredQuery s q a 1 i = -2*c s*pole s q*barredSigma s q a 0 i+
        freeResponse s q a 1 i := by
  have h0 : queryAt a 0 = a.initial := by rw [query_at_eq_query, query_zero]
  constructor
  · simp [barredQuery, h0]
  have h1 := centered_query_succ a 0 i
  rw [centered_iterate_step s hs, h0, iterate_zero] at h1
  have hc := query_coefficients s hs
  simp only [barredQuery, barred_sigma_formula s q hq, h0, freeResponse, freeCoefficient,
    Nat.cast_one, pow_one, pow_zero, inv_one, one_smul, PiLp.smul_apply, smul_eq_mul]
  unfold pole
  have hcoef : (1+beta (s^2))*(1-1/s^2)-beta (s^2) =
      (1+1/(s+1))*root s := by rw [mul_comm (1+beta _), hc.1, hc.2.2.2.2]
  have hg := hc.2.2.1
  linear_combination (Real.sqrt q)⁻¹*h1 +
    (Real.sqrt q)⁻¹*(a.initial-a.minimizer) i*hcoef -
    (Real.sqrt q)⁻¹*shiftedGradient a (a.initial-a.minimizer) i*hg

/-- The actual standard-start trajectory has the literal prescribed forcing. -/
theorem standard_start_feedback (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (G : StableRationalKernel) (hG : KernelMatches s q G) (a : Instance (s^2)) :
    Feedback G (centeredScaledGradient a q) (freeResponse s q a, fun _ _ ↦ 0)
      (barredQuery s q a, barredSigma s q a) := by
  refine ⟨?_, fun _ _ ↦ by simp [barredSigma]⟩
  intro n i
  change barredQuery s q a n i = response G (barredSigma s q a) n i+freeResponse s q a n i
  induction n using Nat.twoStepInduction with
  | zero =>
      rw [(barred_query_initial s q hs hq a i).1,
        (matching_response_zero_one s q G hG _ i).1]
      simp [freeResponse, freeCoefficient]
  | one =>
      rw [(barred_query_initial s q hs hq a i).2,
        (matching_response_zero_one s q G hG _ i).2]
  | more n hn hn1 =>
      have hv := barred_query_recurrence s q hs hq a n i
      have hg := matching_response_recurrence s q G hG (barredSigma s q a) n i
      have hf := free_coefficient_recurrence s q n
      simp only [freeResponse] at hn hn1 ⊢
      rw [hn, hn1] at hv
      linear_combination hv - hg - (a.initial-a.minimizer) i*hf

end NAGRelative

end

end Lemmata.NesterovExactRate
