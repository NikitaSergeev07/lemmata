module

public import Lemmata.NesterovExactRate.NAGRelativeKernelResponse

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Explicit unit-circle bounds for the reciprocal NAG coefficient and plant.
The separator margin must be multiplied by the fixed positive squared-gain lower bound. -/
noncomputable section
namespace NAGRelative
open FocusedUpper SignalAnalysis

theorem pole_circle_distance_bounds (s q : ℝ) (hr0 : 0 ≤ pole s q) (ζ : ℂ)
    (hζ : ‖ζ‖ = 1) :
    1-pole s q ≤ ‖ζ-(pole s q : ℂ)‖ ∧ ‖ζ-(pole s q : ℂ)‖ ≤ 1+pole s q := by
  constructor
  · simpa only [hζ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] using
      norm_sub_norm_le ζ (pole s q : ℂ)
  · simpa only [hζ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] using
      norm_sub_le ζ (pole s q : ℂ)

theorem coefficient_ne_zero_on_circle (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    nagIterateCoefficient (s : ℂ) ((Real.sqrt q : ℂ)*ζ) ≠ 0 := by
  have hr := upper_pole_bounds s q hs hq hgap
  have hz : ζ ≠ 0 := by intro h; simp [h] at hζ
  have hd : (s : ℂ)^2-1 ≠ 0 := by exact_mod_cast (show s^2-1 ≠ 0 by nlinarith)
  rw [coefficient_pole_form s q hs hq ζ hz]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd)
    (pow_ne_zero _ (plant_pole_ne_circle s q hr.1.le hr.2 ζ hζ))) (pow_ne_zero _ hz)

theorem reciprocal_norm_sq (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ‖reciprocalCoefficient s q ζ‖^2 = c s^2/‖ζ-(pole s q : ℂ)‖^4 := by
  have hz : ζ ≠ 0 := by intro h; simp [h] at hζ
  have hd : ‖(s : ℂ)^2-1‖ = s^2-1 := by
    rw [show (s : ℂ)^2-1 = ((s^2-1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith)]
  rw [reciprocalCoefficient, coefficient_pole_form s q hs hq ζ hz]
  simp only [norm_inv, norm_div, norm_mul, norm_neg, norm_pow, hd, hζ, one_pow, div_one]
  simp only [mul_inv_rev, mul_pow, ← inv_pow, c, div_eq_mul_inv]
  ring

theorem reciprocal_lower_bound (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    pLower s q ≤ ‖reciprocalCoefficient s q ζ‖^2 := by
  have hr := upper_pole_bounds s q hs hq hgap
  have hb := pole_circle_distance_bounds s q hr.1.le ζ hζ
  have hd : 0 < ‖ζ-(pole s q : ℂ)‖ := by linarith
  rw [pLower, reciprocal_norm_sq s q hs hq ζ hζ]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hd _)
    (pow_le_pow_left₀ (norm_nonneg _) hb.2 _)

theorem transfer_uniform_bound (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (G : StableRationalKernel) (hG : KernelMatches s q G)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ‖transfer G ζ‖ ≤ transferBound s q := by
  have hc := (upper_c_pos s hs).le
  have hr := upper_pole_bounds s q hs hq hgap
  have hb := pole_circle_distance_bounds s q hr.1.le ζ hζ
  have hr0 := hr.1
  have hn : ‖-2*(pole s q : ℂ)*ζ+(pole s q : ℂ)^2‖ ≤ 2*pole s q+pole s q^2 := by
    calc
      _ ≤ ‖-2*(pole s q : ℂ)*ζ‖+‖(pole s q : ℂ)^2‖ := norm_add_le _ _
      _ = _ := by simp [norm_pow, hζ, abs_of_nonneg hr.1.le]
  rw [matching_transfer_formula s q G hG, norm_div, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  calc
    _ ≤ c s*(2*pole s q+pole s q^2)/‖ζ-(pole s q : ℂ)‖^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn hc) (sq_nonneg _)
    _ ≤ transferBound s q := by
      dsimp only [transferBound]
      apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (by linarith))
      exact pow_le_pow_left₀ (by linarith) hb.1 2

theorem frequency_constants_positive (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (S : SeparatorData) (hS : Separates s q S) :
    0 < pLower s q ∧ 0 < strictMargin s q S ∧ 0 ≤ transferBound s q := by
  have hc := upper_c_pos s hs
  have hr0 := (upper_pole_bounds s q hs hq hgap).1
  have hm := hS.2.1
  have hp : 0 < pLower s q := by unfold pLower; positivity
  refine ⟨hp, mul_pos hm hp, ?_⟩
  unfold transferBound
  positivity

end NAGRelative

end

end Lemmata.NesterovExactRate
