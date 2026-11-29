module

public import Lemmata.NesterovExactRate.NAGRelativeSemantics
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Smooth upper support is derived from the actual Lipschitz gradient. No
Taylor-interpolation or arbitrary-history NAG theorem is assumed. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace NAGRelative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The descent-lemma upper support, valid on the whole C1,1 function class. -/
theorem smooth_gradient_upper_support (f : E → ℝ) (hd : Differentiable ℝ f)
    (L : ℝ) (_hL : 0 ≤ L) (hl : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x-y‖)
    (x y : E) : f y ≤ f x + inner ℝ (gradient f x) (y-x) + L / 2 * ‖y-x‖ ^ 2 := by
  let d := y - x
  let p : ℝ → E := fun t ↦ x + t • d
  let B : ℝ → ℝ := fun t ↦ f x + t * inner ℝ (gradient f x) d + (L / 2 * ‖d‖ ^ 2) * t ^ 2
  have hp : ∀ t, HasDerivAt p d t := by
    intro t
    simpa only [p, zero_add, one_smul, id_eq] using
      (hasDerivAt_const t x).fun_add ((hasDerivAt_id t).smul_const d)
  have hf : ∀ t, HasDerivAt (fun t ↦ f (p t)) (inner ℝ (gradient f (p t)) d) t := by
    intro t
    exact (hd (p t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hp t)
  have hB : ∀ t, HasDerivAt B (inner ℝ (gradient f x) d + L * ‖d‖ ^ 2 * t) t := by
    intro t
    convert ((hasDerivAt_const t (f x)).fun_add
      ((hasDerivAt_id t).mul_const (inner ℝ (gradient f x) d))).fun_add
      (((hasDerivAt_id t).pow 2).const_mul (L / 2 * ‖d‖ ^ 2)) using 1
    all_goals first | rfl | (simp only [id_eq, zero_add, mul_one]; ring)
  have hb : ∀ t ∈ Ico (0 : ℝ) 1,
      inner ℝ (gradient f (p t)) d ≤ inner ℝ (gradient f x) d + L * ‖d‖ ^ 2 * t := by
    intro t ht
    have hnorm : ‖p t - x‖ = t * ‖d‖ := by
      simp only [p, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hgrad := hl (p t) x
    rw [hnorm] at hgrad
    have hi := real_inner_le_norm (gradient f (p t) - gradient f x) d
    have hh := mul_le_mul_of_nonneg_right hgrad (norm_nonneg d)
    rw [inner_sub_left] at hi
    nlinarith
  have hc : ContinuousOn (fun t ↦ f (p t)) (Icc (0 : ℝ) 1) :=
    (show Differentiable ℝ (fun t ↦ f (p t)) from fun t ↦ (hf t).differentiableAt).continuous.continuousOn
  have hcB : ContinuousOn B (Icc (0 : ℝ) 1) :=
    (show Differentiable ℝ B from fun t ↦ (hB t).differentiableAt).continuous.continuousOn
  have h := image_le_of_deriv_right_le_deriv_boundary hc
    (fun t ht ↦ (hf t).hasDerivWithinAt) (by simp [p, B]) hcB
    (fun t ht ↦ (hB t).hasDerivWithinAt) hb (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  simpa [p, B, d] using h

end NAGRelative

end

end Lemmata.NesterovExactRate
