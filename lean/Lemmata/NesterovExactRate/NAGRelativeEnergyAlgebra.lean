module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic

@[expose] public section

namespace Lemmata.NesterovExactRate

/-!
A proved algebraic implication, NOT an imported Nesterov energy theorem.
The three scalar premises are the two strong-convexity inequalities at the
query and the smooth gradient-step descent inequality. An application must
produce them from the actual objective and identify the two-state recurrence.
The vectors x and v are arbitrary: no standard-initial-history premise is
silently strengthened here. The minimizer has been translated to zero.
-/
noncomputable section
open scoped InnerProductSpace

namespace NAGRelative.DeltaProbe

/-- One-step accelerated energy estimate from the three ordinary first-order
inequalities, including a nonpositive squared-distance remainder. -/
theorem arbitrary_history_energy_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (alpha : ℝ) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (x v y g : E) (fX fY fNext fStar : ℝ)
    (hquery : (1 + alpha) • y = x + alpha • v)
    (hX : fY + ⟪g, x-y⟫_ℝ + ‖x-y‖ ^ 2 / 2 ≤ fX)
    (hStar : fY - ⟪g, y⟫_ℝ + ‖y‖ ^ 2 / 2 ≤ fStar)
    (hDescent : fNext ≤ fY - alpha ^ 2 * ‖g‖ ^ 2 / 2) :
    fNext - fStar + ‖(1-alpha) • v + alpha • y - alpha • g‖ ^ 2 / 2 ≤
      (1-alpha) * (fX-fStar + ‖v‖ ^ 2 / 2) -
        (1-alpha) / 2 * (‖x-y‖ ^ 2 + alpha * ‖v-y‖ ^ 2) := by
  have hinner := congrArg (fun z : E => ⟪g, z⟫_ℝ) hquery
  simp only [inner_smul_right, inner_add_right] at hinner
  have hcancel : (1-alpha) * ((1+alpha) * ⟪g, y⟫_ℝ -
      ⟪g, x⟫_ℝ - alpha * ⟪g, v⟫_ℝ) = 0 := by
    rw [hinner]
    ring
  have hnorm : ‖(1-alpha) • v + alpha • y - alpha • g‖ ^ 2 =
      (1-alpha) * ‖v‖ ^ 2 + alpha * ‖y‖ ^ 2 -
      alpha * (1-alpha) * ‖v-y‖ ^ 2 -
      2 * alpha * ((1-alpha) * ⟪g, v⟫_ℝ + alpha * ⟪g, y⟫_ℝ) +
      alpha ^ 2 * ‖g‖ ^ 2 := by
    simp only [norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_smul_right, inner_add_left,
      real_inner_comm]
    ring
  have hx := mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr ha1)
  have hs := mul_le_mul_of_nonneg_left hStar ha0
  simp only [inner_sub_right] at hx
  nlinarith only [hDescent, hx, hs, hnorm, hcancel]

/-- Dropping the explicit nonpositive remainder yields the usual contraction.
The required strong-convexity/descent premises remain explicit and must be
proved at an actual NAG function-class application. -/
theorem arbitrary_history_energy_contraction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (alpha : ℝ) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (x v y g : E) (fX fY fNext fStar : ℝ)
    (hquery : (1 + alpha) • y = x + alpha • v)
    (hX : fY + ⟪g, x-y⟫_ℝ + ‖x-y‖ ^ 2 / 2 ≤ fX)
    (hStar : fY - ⟪g, y⟫_ℝ + ‖y‖ ^ 2 / 2 ≤ fStar)
    (hDescent : fNext ≤ fY - alpha ^ 2 * ‖g‖ ^ 2 / 2) :
    fNext - fStar + ‖(1-alpha) • v + alpha • y - alpha • g‖ ^ 2 / 2 ≤
      (1-alpha) * (fX-fStar + ‖v‖ ^ 2 / 2) := by
  have h := arbitrary_history_energy_step alpha ha0 ha1 x v y g fX fY fNext fStar
    hquery hX hStar hDescent
  have hrem : 0 ≤ (1-alpha) / 2 * (‖x-y‖ ^ 2 + alpha * ‖v-y‖ ^ 2) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr ha1) (by norm_num))
      (add_nonneg (sq_nonneg _) (mul_nonneg ha0 (sq_nonneg _)))
  linarith

end NAGRelative.DeltaProbe

end

end Lemmata.NesterovExactRate
