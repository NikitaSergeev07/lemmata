module

public import Lemmata.NesterovExactRate.NAGRelativeFreeDynamics

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Exact standard-start forcing energy and iterate/output identities for the
actual objective and minimizer. No closed-loop square summability is assumed. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis

theorem centered_iterate_output (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (a : Instance (s^2)) (n : ℕ) (i : Fin a.d) :
    (iterate a (n+1)-a.minimizer) i =
      ((s^2-1)/s^2)*Real.sqrt q^n*(barredQuery s q a n i-c s*barredSigma s q a n i) := by
  have hs0 : s ≠ 0 := by linarith
  have hs2 : s^2-1 ≠ 0 := by nlinarith
  have hp : Real.sqrt q^n ≠ 0 := pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.mpr hq))
  rw [centered_iterate_step s hs, barred_sigma_formula s q hq]
  simp only [barredQuery, PiLp.smul_apply, smul_eq_mul]
  unfold c
  field_simp

theorem barred_iterate_output (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (a : Instance (s^2)) (n : ℕ) (i : Fin a.d) :
    (((Real.sqrt q)^(n+1))⁻¹ • (iterate a (n+1)-a.minimizer)) i =
      (s^2-1)/(s^2*Real.sqrt q)*(barredQuery s q a n i-c s*barredSigma s q a n i) := by
  have hp : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  simp only [PiLp.smul_apply, smul_eq_mul, centered_iterate_output s q hs hq, pow_succ]
  field_simp

theorem iterate_norm_output_bound (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (a : Instance (s^2)) (n : ℕ) :
    ‖iterate a (n+1)-a.minimizer‖^2 ≤
      ((s^2-1)/s^2)^2*q^n*(1+c s^2)*
        (∑ i, ((barredQuery s q a n i)^2+(barredSigma s q a n i)^2)) := by
  have hp : (Real.sqrt q^n)^2 = q^n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hq.le]
  have hi (i : Fin a.d) : (barredQuery s q a n i-c s*barredSigma s q a n i)^2 ≤
      (1+c s^2)*((barredQuery s q a n i)^2+(barredSigma s q a n i)^2) := by
    nlinarith [sq_nonneg (c s*barredQuery s q a n i+barredSigma s q a n i)]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [centered_iterate_output s q hs hq, mul_pow, hp, ← Finset.mul_sum]
  calc
    _ ≤ ((s^2-1)/s^2)^2*q^n*
        (∑ i, (1+c s^2)*((barredQuery s q a n i)^2+(barredSigma s q a n i)^2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi i) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The complete saved forcing contract with its literal standard-start energy. -/
theorem standard_start_free_response_bound : FocusedUpper.standard_start_free_response_bound := by
  intro s hs q hq hgap _hq1
  have hf := free_coefficient_hasSum s q hs hq hgap
  refine ⟨freeEnergy s q, rfl, free_energy_nonneg s q hs hq hgap, hf.summable,
    hf.tsum_eq, fun S _ ↦ rate_constant_ge_one s q S, ?_⟩
  intro G hG a
  have ha := free_response_hasSum s q hs hq hgap a
  exact ⟨ha.summable, ha.tsum_eq, standard_start_feedback s q hs hq G hG a,
    errorReal_zero a, barred_sigma_formula s q hq a, barred_iterate_output s q hs hq a,
    iterate_norm_output_bound s q hs hq a⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
