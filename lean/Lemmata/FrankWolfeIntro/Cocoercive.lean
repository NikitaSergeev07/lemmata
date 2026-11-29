module

public import Lemmata.FrankWolfeIntro.Proof

@[expose] public section

/-!
# Lemma 4.9

For a convex `L`-smooth `f`, `‖f'(y) - f'(x)‖² ≤ 2L (f y - f x - f'(x)(y - x))`, in any real normed
space. This co-coercivity is `cocoercive` of the core; Lemma 4.9 follows from it.
-/

namespace Lemmata.FrankWolfeIntro

open Lemmata.FrankWolfe

universe u

namespace Proof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smoothness_revisited : SmoothnessRevisited.{u} := by
  intro E _ _ f L hconv hsm hL x y
  have hL' : (0 : ℝ) < L := hL
  have hcc := cocoercive hconv hsm hL' x y
  rcases eq_or_lt_of_le (norm_nonneg (y - x)) with h | h
  · have hy : y = x := by rw [← sub_eq_zero, ← norm_eq_zero]; exact h.symm
    subst hy
    simp
  · have hop := (fderiv ℝ f y - fderiv ℝ f x).le_opNorm (y - x)
    have habs : |(fderiv ℝ f y - fderiv ℝ f x) (y - x)| ≤
        ‖fderiv ℝ f y - fderiv ℝ f x‖ * ‖y - x‖ := by rwa [Real.norm_eq_abs] at hop
    have hsq : ((fderiv ℝ f y - fderiv ℝ f x) (y - x)) ^ 2 ≤
        ‖fderiv ℝ f y - fderiv ℝ f x‖ ^ 2 * ‖y - x‖ ^ 2 := by
      rw [← mul_pow]; exact sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hcc (by positivity : (0 : ℝ) ≤ ‖y - x‖ ^ 2)]

end Proof

end Lemmata.FrankWolfeIntro
