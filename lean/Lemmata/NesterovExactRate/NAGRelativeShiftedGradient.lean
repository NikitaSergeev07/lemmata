module

public import Lemmata.NesterovExactRate.NAGRelativeSmooth
public import Lemmata.NesterovExactRate.NAGRelativeFocusedUpperIQC

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Sharp shifted support and smoothness of the actual objective. A descent
step on a tilted first-order model proves necessary interpolation, without
Hessians, a new classical field, or an assumed shifted-gradient gain. -/
noncomputable section
open scoped InnerProductSpace
namespace NAGRelative
open FocusedUpper

section Model
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A global convex lower model and quadratic upper model imply the sharp
necessary interpolation inequality. Both models are supplied below for the
same actual objective and shifted gradient. -/
theorem refined_support_of_models (H : E → ℝ) (G : E → E) (D : ℝ) (hD : 0 < D)
    (hl : ∀ x y, H x + inner ℝ (G x) (y-x) ≤ H y)
    (hu : ∀ x y, H y ≤ H x + inner ℝ (G x) (y-x) + D/2*‖y-x‖^2)
    (x y : E) :
    H y + inner ℝ (G y) (x-y) + ‖G x-G y‖^2/(2*D) ≤ H x := by
  let w := G x-G y
  let z := x-D⁻¹ • w
  have hz : z-x = (-D⁻¹) • w := by dsimp [z]; module
  have hzy : z-y = (x-y)-D⁻¹ • w := by dsimp [z]; module
  have hlo := hl y z
  have hup := hu x z
  rw [hzy, inner_sub_right, inner_smul_right] at hlo
  rw [hz, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hup
  have he : D/2 * (-D⁻¹)^2 = 1/(2*D) := by field_simp
  rw [← mul_assoc, he] at hup
  have hw : inner ℝ (G x) w-inner ℝ (G y) w = ‖w‖^2 := by
    rw [← inner_sub_left]
    exact real_inner_self_eq_norm_sq w
  have hc : D⁻¹ = 2*(1/(2*D)) := by ring
  rw [hc] at hlo hup
  change H y + inner ℝ (G y) (x-y) + ‖w‖^2/(2*D) ≤ H x
  linear_combination hlo + hup - (2*(1/(2*D))) * hw

end Model

/-- Subtract the unit quadratic AFTER translating by the actual minimizer. -/
def shiftedPotential {κ : ℝ} (a : Instance κ) (x : Space a.d) : ℝ :=
  a.objective (a.minimizer+x)-a.objective a.minimizer-‖x‖^2/2

theorem shifted_gradient_zero {κ : ℝ} (a : Instance κ) : shiftedGradient a 0 = 0 := by
  simp [shiftedGradient, minimizer_gradient_zero]

theorem shifted_potential_lower_model {κ : ℝ} (a : Instance κ) (x y : Space a.d) :
    shiftedPotential a x + inner ℝ (shiftedGradient a x) (y-x) ≤ shiftedPotential a y := by
  have h := stronglyConvex_gradient_support a.objective a.stronglyConvex a.differentiable
    (a.minimizer+x) (a.minimizer+y)
  rw [add_sub_add_left_eq_sub] at h
  dsimp only [shiftedPotential, shiftedGradient]
  simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
    norm_sub_sq_real] at h ⊢
  nlinarith only [h, real_inner_comm x y]

theorem shifted_potential_upper_model {κ : ℝ} (a : Instance κ) (hκ : 1 < κ)
    (x y : Space a.d) :
    shiftedPotential a y ≤ shiftedPotential a x + inner ℝ (shiftedGradient a x) (y-x) +
      (κ-1)/2*‖y-x‖^2 := by
  have hl (u v : Space a.d) : ‖gradient a.objective u-gradient a.objective v‖ ≤ κ*‖u-v‖ := by
    simpa only [Real.coe_toNNReal κ (by linarith)] using a.lipschitz.norm_sub_le u v
  have h := smooth_gradient_upper_support a.objective a.differentiable κ (by linarith) hl
    (a.minimizer+x) (a.minimizer+y)
  rw [add_sub_add_left_eq_sub] at h
  dsimp only [shiftedPotential, shiftedGradient]
  simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
    norm_sub_sq_real] at h ⊢
  nlinarith only [h, real_inner_comm x y]

theorem shifted_gradient_refined_support {κ : ℝ} (a : Instance κ) (hκ : 1 < κ)
    (x y : Space a.d) :
    shiftedPotential a y + inner ℝ (shiftedGradient a y) (x-y) +
      ‖shiftedGradient a x-shiftedGradient a y‖^2/(2*(κ-1)) ≤ shiftedPotential a x :=
  refined_support_of_models _ _ (κ-1) (by linarith)
    (shifted_potential_lower_model a) (shifted_potential_upper_model a hκ) x y

/-- The exact κ-1 bound, not the triangle-inequality κ+1 surrogate. -/
theorem shifted_gradient_cocoercive {κ : ℝ} (a : Instance κ) (hκ : 1 < κ)
    (x y : Space a.d) :
    ‖shiftedGradient a x-shiftedGradient a y‖^2 ≤
      (κ-1)*inner ℝ (shiftedGradient a x-shiftedGradient a y) (x-y) := by
  have hxy := shifted_gradient_refined_support a hκ x y
  have hyx := shifted_gradient_refined_support a hκ y x
  rw [norm_sub_rev (shiftedGradient a y), ← neg_sub x y, inner_neg_right] at hyx
  have hr : 2*(‖shiftedGradient a x-shiftedGradient a y‖^2/(2*(κ-1))) ≤
      inner ℝ (shiftedGradient a x-shiftedGradient a y) (x-y) := by
    rw [inner_sub_left]
    linarith only [hxy, hyx]
  have he : 2*(‖shiftedGradient a x-shiftedGradient a y‖^2/(2*(κ-1))) =
      ‖shiftedGradient a x-shiftedGradient a y‖^2/(κ-1) := by field_simp
  rw [he] at hr
  simpa only [mul_comm] using (div_le_iff₀ (by linarith : 0 < κ-1)).mp hr

theorem shifted_gradient_norm_sub_le {κ : ℝ} (a : Instance κ) (hκ : 1 < κ)
    (x y : Space a.d) :
    ‖shiftedGradient a x-shiftedGradient a y‖ ≤ (κ-1)*‖x-y‖ := by
  have h := shifted_gradient_cocoercive a hκ x y
  have hi := mul_le_mul_of_nonneg_left
    (real_inner_le_norm (shiftedGradient a x-shiftedGradient a y) (x-y))
    (by linarith : 0 ≤ κ-1)
  have hn := norm_nonneg (shiftedGradient a x-shiftedGradient a y)
  have hr : 0 ≤ (κ-1)*‖x-y‖ := by positivity
  nlinarith only [h, hi, hn, hr]

end NAGRelative

end

end Lemmata.NesterovExactRate
