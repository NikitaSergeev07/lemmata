module

public import Lemmata.FrankWolfe.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# The squared distance to a point

The objective `x ↦ ‖x - p‖²` of projection problems in a real inner product space: it is
differentiable with derivative `h ↦ 2 ⟪x - p, h⟫`.
-/

namespace Lemmata.FrankWolfe

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hasFDerivAt_norm_sub_sq (p x : E) :
    HasFDerivAt (fun y : E => ‖y - p‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - p)) x := by
  have h := ((hasFDerivAt_id x).sub_const p).norm_sq
  have e : (2 • (innerSL ℝ (id x - p)).comp (ContinuousLinearMap.id ℝ E) : E →L[ℝ] ℝ) =
      (2 : ℝ) • innerSL ℝ (x - p) := by
    ext y
    simp
  rw [e] at h
  exact h

theorem differentiable_norm_sub_sq (p : E) : Differentiable ℝ (fun y : E => ‖y - p‖ ^ 2) :=
  fun x => (hasFDerivAt_norm_sub_sq p x).differentiableAt

theorem fderiv_norm_sub_sq (p x : E) :
    fderiv ℝ (fun y : E => ‖y - p‖ ^ 2) x = (2 : ℝ) • innerSL ℝ (x - p) :=
  (hasFDerivAt_norm_sub_sq p x).fderiv

theorem fderiv_norm_sub_sq_apply (p x h : E) :
    fderiv ℝ (fun y : E => ‖y - p‖ ^ 2) x h = 2 * ⟪x - p, h⟫_ℝ := by
  rw [fderiv_norm_sub_sq]
  simp [inner_sub_left]

end Lemmata.FrankWolfe
