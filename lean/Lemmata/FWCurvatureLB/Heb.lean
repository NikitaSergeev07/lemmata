module

public import Lemmata.FWCurvatureLB.Start
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# The power transform (Proposition 15) and the Hölderian error bound

With `r = 1/(2θ) ≥ 1`, `g = μ^{-1/θ} f^r` for `f(x) = ‖x - e₁‖²`. Its derivative is
`μ^{-1/θ} r f^{r-1} f'`, a nonnegative multiple of `f'` that is positive away from `e₁`, where
`f' = 0`; so both objectives have the same atoms. Since `s ↦ s^r` is increasing on `[0, ∞)`, they
have the same exact line search steps. Finally `μ (g(x) - g(e₁))^θ = ‖x - e₁‖`.
-/

namespace Lemmata.FWCurvatureLB

open Lemmata.FrankWolfe

variable {n : ℕ}

theorem hebObj_eq {μ θ : ℝ} (hθ : 0 < θ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    hebObj μ θ n x = μ ^ (-1 / θ) * projObj n x ^ (1 / (2 * θ)) := by
  unfold hebObj projObj
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  field_simp

theorem fderiv_hebObj {μ θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    fderiv ℝ (hebObj μ θ n) x = (μ ^ (-1 / θ) * (1 / (2 * θ) *
      projObj n x ^ (1 / (2 * θ) - 1))) • fderiv ℝ (projObj n) x := by
  have hr : 1 ≤ 1 / (2 * θ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h := ((hasFDerivAt_projObj x).rpow_const (Or.inr hr)).const_mul (μ ^ (-1 / θ))
  have he : hebObj μ θ n = fun y => μ ^ (-1 / θ) * projObj n y ^ (1 / (2 * θ)) := by
    funext y
    exact hebObj_eq hθ y
  rw [he, h.fderiv, fderiv_projObj, smul_smul]

namespace Proof

theorem power_extension : PowerExtension := by
  intro n μ θ hμ hθ hθ2 C x v γ
  have hr : 1 ≤ 1 / (2 * θ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- the atoms agree
  have hlmo : ∀ (z w y : EuclideanSpace ℝ (Fin (n + 2))),
      fderiv ℝ (hebObj μ θ n) z w ≤ fderiv ℝ (hebObj μ θ n) z y ↔
        fderiv ℝ (projObj n) z w ≤ fderiv ℝ (projObj n) z y := by
    intro z w y
    rw [fderiv_hebObj hθ hθ2]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hz : z = e1 n
    · subst hz
      simp [fderiv_projObj]
    · have hf : 0 < projObj n z := by
        unfold projObj
        have : 0 < ‖z - e1 n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
        positivity
      have hc : 0 < μ ^ (-1 / θ) * (1 / (2 * θ) * projObj n z ^ (1 / (2 * θ) - 1)) :=
        mul_pos (Real.rpow_pos_of_pos hμ _) (mul_pos (by positivity)
          (Real.rpow_pos_of_pos hf _))
      exact mul_le_mul_iff_of_pos_left hc
  -- the line searches agree
  have hls : ∀ (a b : EuclideanSpace ℝ (Fin (n + 2))),
      hebObj μ θ n a ≤ hebObj μ θ n b ↔ projObj n a ≤ projObj n b := by
    intro a b
    rw [hebObj_eq hθ, hebObj_eq hθ, mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos hμ _)]
    exact Real.rpow_le_rpow_iff (by unfold projObj; positivity) (by unfold projObj; positivity)
      (by positivity)
  constructor
  · rintro ⟨⟨h0, hstep⟩, hels⟩
    refine ⟨⟨h0, fun t => ?_⟩, fun t s hs => (hls _ _).mpr (hels t s hs)⟩
    obtain ⟨h1, h2, h3, h4⟩ := hstep t
    exact ⟨h1, fun y hy => (hlmo _ _ _).mpr (h2 y hy), h3, h4⟩
  · rintro ⟨⟨h0, hstep⟩, hels⟩
    refine ⟨⟨h0, fun t => ?_⟩, fun t s hs => (hls _ _).mp (hels t s hs)⟩
    obtain ⟨h1, h2, h3, h4⟩ := hstep t
    exact ⟨h1, fun y hy => (hlmo _ _ _).mp (h2 y hy), h3, h4⟩

theorem heb_objective : HEBObjective := by
  intro n p μ θ hp hμ hθ hθ2
  have hp0 : 0 < p := by linarith
  have hg0 : ∀ x, 0 ≤ hebObj μ θ n x := fun x => by unfold hebObj; positivity
  have hge : hebObj μ θ n (e1 n) = 0 := by
    simp only [hebObj, sub_self, norm_zero]
    rw [Real.zero_rpow (by positivity), mul_zero]
  have hmin : minimizers (lpBall p (n + 2)) (hebObj μ θ n) = {e1 n} := by
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hm⟩
      have h := hm (e1 n) (e1_mem_lpBall hp0)
      rw [hge] at h
      have h0 : hebObj μ θ n x = 0 := le_antisymm h (hg0 x)
      unfold hebObj at h0
      have := (mul_eq_zero.mp h0).resolve_left (Real.rpow_pos_of_pos hμ _).ne'
      have := (Real.rpow_eq_zero (norm_nonneg _) (by positivity)).mp this
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    · rintro rfl
      exact ⟨e1_mem_lpBall hp0, fun y _ => by rw [hge]; exact hg0 y⟩
  refine ⟨hmin, fun x _ xStar hxStar => ?_⟩
  rw [hmin] at hxStar ⊢
  rw [Set.mem_singleton_iff] at hxStar
  rw [hxStar, hge, sub_zero, Metric.infDist_singleton, dist_eq_norm]
  unfold hebObj
  rw [Real.mul_rpow (Real.rpow_nonneg hμ.le _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul hμ.le, ← Real.rpow_mul (norm_nonneg _),
    show -1 / θ * θ = -1 by field_simp, show 1 / θ * θ = 1 by field_simp, Real.rpow_neg_one,
    Real.rpow_one, ← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]

end Proof

end Lemmata.FWCurvatureLB
