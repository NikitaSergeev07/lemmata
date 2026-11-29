module

public import Lemmata.NesterovExactRate.NAGRelativeTensorPerformance

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The exact squared energy of the prescribed standard-start free response.
The coefficient and energy are the frozen expressions, not enlarged bounds. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis

theorem hasSum_sq_mul_geometric (r : ℝ) (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ)^2*r^n) (r*(1+r)/(1-r)^3) := by
  have h0 := hasSum_geometric_of_norm_lt_one hr
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
  have hn : 1-r ≠ 0 := by
    intro h
    have : r = 1 := by linarith
    simp [this] at hr
  convert! ((h2.mul_left 2).sub (h1.mul_left 3)).sub (h0.mul_left 2) using 1
  · ext n
    rw [Nat.cast_choose_two]
    push_cast
    ring
  · field_simp
    ring

theorem free_coefficient_hasSum (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) :
    HasSum (fun n ↦ freeCoefficient s q n^2) (freeEnergy s q) := by
  have hr := upper_pole_bounds s q hs hq hgap
  have hR : ‖pole s q^2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have h0 := hasSum_geometric_of_norm_lt_one hR
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hR
  have h2 := hasSum_sq_mul_geometric (pole s q^2) hR
  convert! (h0.add (h1.mul_left (2/(s+1)))).add (h2.mul_left ((s+1)^2)⁻¹) using 1
  · ext n
    simp only [freeCoefficient, mul_pow, ← pow_mul, mul_comm 2 n,
      div_eq_mul_inv, ← inv_pow]
    ring
  · dsimp only [freeEnergy]
    simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    ring

theorem free_energy_nonneg (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) : 0 ≤ freeEnergy s q := by
  rw [← (free_coefficient_hasSum s q hs hq hgap).tsum_eq]
  exact tsum_nonneg fun _ ↦ sq_nonneg _

theorem free_response_hasSum (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (a : Instance (s^2)) :
    HasSum (fun n ↦ ∑ i, (freeResponse s q a n i)^2)
      (freeEnergy s q*‖a.initial-a.minimizer‖^2) := by
  have ht := (free_coefficient_hasSum s q hs hq hgap).mul_right
    (‖a.initial-a.minimizer‖^2)
  simpa only [freeResponse, mul_pow, Finset.mul_sum, EuclideanSpace.real_norm_sq_eq] using ht

theorem rate_constant_ge_one (s q : ℝ) (S : SeparatorData) : 1 ≤ rateConstant s q S :=
  le_max_left _ _

end NAGRelative

end

end Lemmata.NesterovExactRate
