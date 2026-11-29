module

public import Lemmata.FWCaratheodory.Statement
public import Lemmata.FrankWolfe.Lp.Dual
public import Lemmata.CGBasics.Smoothness
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.Mul

@[expose] public section

/-!
# The objective `‖z - x⋆‖_p²/2` (Lemma 3.1)

The core (`FrankWolfe/Lp`) provides the functional `lpDual u`, the derivative of `‖·‖²` at `u`,
with the quadratic upper bound `‖u + h‖² ≤ ‖u‖² + lpDual u h + (p - 1)‖h‖²` and
`‖lpDual u‖ ≤ 2‖u‖`. This file applies them to the objective `‖z - x⋆‖_p²/2`.
-/

namespace Lemmata.FWCaratheodory

open Lemmata.FrankWolfe Lemmata.FrankWolfe.Lp Filter Topology

variable {n : ℕ} {p : ENNReal}

theorem lpObjective_eq [Fact (1 ≤ p)] (xStar : PiLp p (fun _ : Fin n => ℝ)) :
    lpObjective xStar = fun z => (1 / 2 : ℝ) * ‖z - xStar‖ ^ 2 := by
  funext z; simp only [lpObjective]; ring

theorem hasFDerivAt_lpObjective [Fact (1 ≤ p)] (hp2 : 2 ≤ p.toReal)
    (xStar z : PiLp p (fun _ : Fin n => ℝ)) :
    HasFDerivAt (lpObjective xStar) ((1 / 2 : ℝ) • lpDual (z - xStar)) z := by
  rw [lpObjective_eq]
  have h1 := (hasFDerivAt_norm_sq hp2 (z - xStar)).comp z (hasFDerivAt_sub_const (𝕜 := ℝ) xStar)
  have h2 := h1.const_mul (1 / 2 : ℝ)
  simpa using h2

theorem fderiv_lpObjective [Fact (1 ≤ p)] (hp2 : 2 ≤ p.toReal)
    (xStar z : PiLp p (fun _ : Fin n => ℝ)) :
    fderiv ℝ (lpObjective xStar) z = (1 / 2 : ℝ) • lpDual (z - xStar) :=
  (hasFDerivAt_lpObjective hp2 xStar z).fderiv

/-- `‖f'(z)‖ = ‖z - x⋆‖`. -/
theorem norm_fderiv_lpObjective [Fact (1 ≤ p)] (hp2 : 2 ≤ p.toReal)
    (xStar z : PiLp p (fun _ : Fin n => ℝ)) :
    ‖fderiv ℝ (lpObjective xStar) z‖ = ‖z - xStar‖ := by
  have hr : 0 < p.toReal := by linarith
  rw [fderiv_lpObjective hp2]
  set u := z - xStar
  apply le_antisymm
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := norm_lpDual_le hp2 u
    linarith
  · have h1 : ((1 / 2 : ℝ) • lpDual u) u = ‖u‖ ^ 2 := by
      rw [FunLike.coe_smul, Pi.smul_apply, lpDual_self hr, smul_eq_mul]; ring
    have h2 := ((1 / 2 : ℝ) • lpDual u).le_opNorm u
    rw [h1, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h2
    rcases eq_or_lt_of_le (norm_nonneg u) with h0 | hpos
    · rw [← h0]; exact norm_nonneg _
    · have : ‖u‖ * ‖u‖ ≤ ‖(1 / 2 : ℝ) • lpDual u‖ * ‖u‖ := by nlinarith
      exact le_of_mul_le_mul_right this hpos

theorem lpObjective_props [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hpt : p ≠ ⊤)
    (xStar : PiLp p (fun _ : Fin n => ℝ)) :
    Differentiable ℝ (lpObjective xStar) ∧ ConvexOn ℝ Set.univ (lpObjective xStar) ∧
      (∀ x y, lpObjective xStar y ≤ lpObjective xStar x + fderiv ℝ (lpObjective xStar) x (y - x) +
        (p.toReal - 1) / 2 * ‖y - x‖ ^ 2) ∧
      LipschitzWith (Real.toNNReal (p.toReal - 1)) (fderiv ℝ (lpObjective xStar)) ∧
      (∀ z, ‖fderiv ℝ (lpObjective xStar) z‖ = ‖z - xStar‖) ∧
      ∀ C : Set (PiLp p (fun _ : Fin n => ℝ)), xStar ∈ C →
        IsHolderErrorBound C (lpObjective xStar) (Real.sqrt 2) (1 / 2) := by
  have hr2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp2
  have hr : 0 < p.toReal := by linarith
  set f := lpObjective xStar with hf
  have hdiff : Differentiable ℝ f := fun z => (hasFDerivAt_lpObjective hr2 xStar z).differentiableAt
  have hconv : ConvexOn ℝ Set.univ f := by
    have h1 : ConvexOn ℝ Set.univ (fun z : PiLp p (fun _ : Fin n => ℝ) => ‖z - xStar‖) := by
      have := (convexOn_norm (convex_univ (𝕜 := ℝ)
        (E := PiLp p (fun _ : Fin n => ℝ)))).translate_right (-xStar)
      simp only [Set.preimage_univ] at this
      convert this using 1
      funext z; simp [Function.comp, sub_eq_neg_add]
    have h2 := ConvexOn.pow h1 (fun z _ => norm_nonneg _) 2
    have h3 := ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 1 / 2) h2
    convert h3 using 1
    funext z; simp only [hf, lpObjective, Pi.pow_apply, smul_eq_mul]; ring
  have hquad : ∀ x y, f y ≤ f x + fderiv ℝ f x (y - x) + (p.toReal - 1) / 2 * ‖y - x‖ ^ 2 := by
    intro x y
    have h := lp_sq_smooth hr2 (x - xStar) (y - x)
    rw [show x - xStar + (y - x) = y - xStar by abel] at h
    rw [hf, fderiv_lpObjective hr2, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp only [lpObjective]
    linarith
  have hL : ((Real.toNNReal (p.toReal - 1) : NNReal) : ℝ) = p.toReal - 1 :=
    Real.coe_toNNReal _ (by linarith)
  have hlip : LipschitzWith (Real.toNNReal (p.toReal - 1)) (fderiv ℝ f) := by
    apply (Lemmata.CGBasics.Proof.smooth_iff_lipschitz f _ hconv hdiff).mp
    intro x y
    rw [hL]
    exact hquad x y
  refine ⟨hdiff, hconv, hquad, hlip, norm_fderiv_lpObjective hr2 xStar, ?_⟩
  intro C hxC x hx y hy
  have hf0 : ∀ z, 0 ≤ f z := fun z => by simp only [hf, lpObjective]; positivity
  have hfx : f xStar = 0 := by simp [hf, lpObjective]
  have hxsmin : xStar ∈ minimizers C f := ⟨hxC, fun z _ => by rw [hfx]; exact hf0 z⟩
  have hfy : f y = 0 := le_antisymm (by rw [← hfx]; exact hy.2 xStar hxC) (hf0 y)
  rw [hfy, sub_zero]
  calc Metric.infDist x (minimizers C f) ≤ dist x xStar := Metric.infDist_le_dist_of_mem hxsmin
    _ = ‖x - xStar‖ := dist_eq_norm _ _
    _ = Real.sqrt 2 * f x ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
        simp only [hf, lpObjective]
        rw [show 2 * (‖x - xStar‖ ^ 2 / 2) = ‖x - xStar‖ ^ 2 by ring,
          Real.sqrt_sq (norm_nonneg _)]

namespace Proof

theorem lp_objective : LpObjective := by
  intro n p _ hp2 hpt xStar
  exact lpObjective_props hp2 hpt xStar

end Proof

end Lemmata.FWCaratheodory
