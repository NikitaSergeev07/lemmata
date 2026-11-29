module

public import Lemmata.FWLogAdaptive.Product
public import Lemmata.FWAffineOpenLoop.Weak

@[expose] public section

/-!
# One step of the run

A step whose gap is below the threshold `X_i = (M g(i) η_i/(2ε))^{1/(1-r)}` leaves a gap of at most
`X_i` (strong growth) or `X_i + η_i² M/2` (weak growth); every other step contracts by
`1 - (1 - ε/g(i)) η_i`. These are the step lemmas of the affine-invariant entry
(`growth_pd_step`, `growth_small_step`, `growth_big_step`), which hold for arbitrary step sizes,
with `θ = ε/g(i)`.
-/

namespace Lemmata.FWLogAdaptive

open Lemmata.FrankWolfe Lemmata.FWAffineOpenLoop

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two kinds of steps under strong `(M, r)`-growth, for the best duality gap: the general
step lemma of the affine-invariant entry with `θ = ε/g(i)`. -/
theorem strong_step {C : Set E} {f : E → ℝ} {g : ℕ → ℝ} {M r ε : ℝ} {x v : ℕ → E}
    (hC : Convex ℝ C) (hM : 0 < M) (hg2 : ∀ t, 2 ≤ g t) (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hε0 : 0 < ε) (hgr : IsStrongGrowth C f M r)
    (hrun : IsFWRun C (fderiv ℝ f) x v (etaG g)) (i : ℕ) (hεi : ε ≤ g i) :
    (fderiv ℝ f (x i) (x i - v i) ≤ (M * g i * etaG g i / (2 * ε)) ^ (1 / (1 - r)) →
      pdGap f x v (i + 1) ≤ (M * g i * etaG g i / (2 * ε)) ^ (1 / (1 - r))) ∧
    ((M * g i * etaG g i / (2 * ε)) ^ (1 / (1 - r)) < fderiv ℝ f (x i) (x i - v i) →
      pdGap f x v (i + 1) ≤
        pdGap f x v i - (1 - ε / g i) * (etaG g i * fderiv ℝ f (x i) (x i - v i))) := by
  have hgpos : (0 : ℝ) < g i := by linarith [hg2 i]
  have e : M * etaG g i / (2 * (ε / g i)) = M * g i * etaG g i / (2 * ε) := by field_simp
  have h := growth_pd_step hC hM hr (div_pos hε0 hgpos) ((div_le_one hgpos).mpr hεi) hgr hrun i
    (etaG_pos hg2 i)
  rwa [e] at h

/-- A step above the threshold contracts the primal gap, under weak `(M, r)`-growth: the general
step lemma of the affine-invariant entry with `θ = ε/g(i)`. -/
theorem weak_big_step {C : Set E} {f : E → ℝ} {g : ℕ → ℝ} {M r ε : ℝ} {x v : ℕ → E}
    {xStar : E} (hconv : ConvexOn ℝ C f) (hdiff : ∀ y ∈ C, DifferentiableAt ℝ f y)
    (hxs : xStar ∈ minimizers C f) (hM : 0 < M) (hg2 : ∀ t, 2 ≤ g t)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (hε0 : 0 < ε) (hw : IsWeakGrowth C f M r)
    (hrun : IsFWRun C (fderiv ℝ f) x v (etaG g)) (i : ℕ) (hεi : ε ≤ g i)
    (hbig : (M * g i * etaG g i / (2 * ε)) ^ (1 / (1 - r)) < f (x i) - f xStar) :
    f (x (i + 1)) - f xStar ≤ (1 - (1 - ε / g i) * etaG g i) * (f (x i) - f xStar) := by
  have hgpos : (0 : ℝ) < g i := by linarith [hg2 i]
  have e : M * etaG g i / (2 * (ε / g i)) = M * g i * etaG g i / (2 * ε) := by field_simp
  refine growth_big_step hconv hdiff hxs hM hr (div_pos hε0 hgpos) ((div_le_one hgpos).mpr hεi)
    hw hrun i (etaG_pos hg2 i) ?_
  rw [e]
  exact hbig

end Lemmata.FWLogAdaptive
