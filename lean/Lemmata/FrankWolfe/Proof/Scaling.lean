module

public import Lemmata.FrankWolfe.Proof.Run
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

@[expose] public section

/-!
# Scaling inequalities

A scaling inequality bounds the Frank–Wolfe gap `ψ(x - v)` of a minimizer `v` of `ψ` over `C`
from below by the norm of `ψ`. Linear and accelerated rates start from such an inequality. This
file has three of them:

* a ball in `C` around a point: `r ‖ψ‖ ≤ ψ(c - v)` (`ball_scaling`);
* a uniformly convex set: `α ‖ψ‖ ‖x - v‖^q ≤ ψ(x - v)` (`uniformlyConvex_scaling`);
* minimizers in the relative interior together with a Hölderian error bound:
  `(β/μ) h^{1-θ} ≤ f'(x)(x - v)` (`interior_gap`).

The first two use the same fact: the norm of `ψ` is bounded by its values at unit vectors.
-/

namespace Lemmata.FrankWolfe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A functional that is at most `M` on unit vectors has norm at most `M`. -/
theorem opNorm_le_of_forall_unit {ψ : StrongDual ℝ E} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z : E, ‖z‖ = 1 → ψ z ≤ M) : ‖ψ‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hM (fun z hz => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h2 := h (-z) (by rw [norm_neg, hz])
  rw [map_neg] at h2
  exact ⟨by linarith, h z hz⟩

/-- **Scaling from a ball.** If `C` contains the ball of radius `r` around `c` and `v` minimizes
`ψ` over `C`, then `r ‖ψ‖ ≤ ψ(c - v)`. -/
theorem ball_scaling {C : Set E} {ψ : StrongDual ℝ E} {c v : E} {r : ℝ} (hr : 0 ≤ r)
    (hball : Metric.closedBall c r ⊆ C) (hv : ∀ y ∈ C, ψ v ≤ ψ y) : r * ‖ψ‖ ≤ ψ (c - v) := by
  have hgap : 0 ≤ ψ (c - v) := by
    have := hv c (hball (Metric.mem_closedBall_self hr))
    rw [map_sub]; linarith
  rcases eq_or_lt_of_le hr with h0 | hpos
  · rw [← h0, zero_mul]; exact hgap
  have hop : ‖ψ‖ ≤ ψ (c - v) / r := by
    refine opNorm_le_of_forall_unit (div_nonneg hgap hr) (fun z hz => ?_)
    have hmem : c - r • z ∈ C := by
      apply hball
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hz,
        Real.norm_of_nonneg hr, mul_one]
    have := hv _ hmem
    rw [map_sub, map_smul, smul_eq_mul] at this
    rw [le_div_iff₀ hpos, map_sub]
    linarith
  rw [le_div_iff₀ hpos] at hop
  linarith

/-- **Scaling at an interior point.** If `C` contains the ball of radius `r` around `c`, `v`
minimizes `ψ` over `C` and `ψ(x - c) ≥ 0`, then `r ‖ψ‖ ≤ ψ(x - v)`. With `ψ = f'(x)` and a
minimizer `c` of a convex `f`, the last condition holds. -/
theorem interior_scaling {C : Set E} {ψ : StrongDual ℝ E} {x c v : E} {r : ℝ} (hr : 0 ≤ r)
    (hball : Metric.closedBall c r ⊆ C) (hv : ∀ y ∈ C, ψ v ≤ ψ y) (hx : 0 ≤ ψ (x - c)) :
    r * ‖ψ‖ ≤ ψ (x - v) := by
  have h := ball_scaling hr hball hv
  rw [map_sub] at h hx ⊢
  linarith

/-- **Scaling over a uniformly convex set.** If `C` is `(α, q)`-uniformly convex and `v ∈ C`
minimizes `ψ` over `C`, then `α ‖ψ‖ ‖x - v‖^q ≤ ψ(x - v)` for every `x ∈ C`. -/
theorem uniformlyConvex_scaling {C : Set E} {α q : ℝ} (hUC : IsUniformlyConvexSet C α q)
    (ψ : StrongDual ℝ E) {v : E} (hv : v ∈ C) (hmin : ∀ y ∈ C, ψ v ≤ ψ y) {x : E} (hx : x ∈ C) :
    α * ‖ψ‖ * ‖x - v‖ ^ q ≤ ψ (x - v) := by
  set A := α * ‖x - v‖ ^ q with hA
  have hgap : 0 ≤ ψ (x - v) := by rw [map_sub]; linarith [hmin x hx]
  have hre : α * ‖ψ‖ * ‖x - v‖ ^ q = A * ‖ψ‖ := by rw [hA]; ring
  rcases le_or_gt A 0 with hA0 | hApos
  · rw [hre]; nlinarith [norm_nonneg ψ]
  have hkey : ∀ z : E, ‖z‖ = 1 → A * (-ψ z) ≤ ψ (x - v) := by
    intro z hz
    by_contra hlt
    push Not at hlt
    set K := A * (-ψ z) with hK
    have hKpos : 0 < K := lt_of_le_of_lt hgap hlt
    set θ := (ψ (x - v) / K + 1) / 2 with hθ
    have hr0 : 0 ≤ ψ (x - v) / K := div_nonneg hgap hKpos.le
    have hr1 : ψ (x - v) / K < 1 := (div_lt_one hKpos).mpr hlt
    have hθ0 : 0 < θ := by rw [hθ]; linarith
    have hθ1 : θ < 1 := by rw [hθ]; linarith
    have hθK : θ * K = (ψ (x - v) + K) / 2 := by
      rw [hθ]; field_simp
    have hm := hUC v hv x hx θ ⟨hθ0.le, hθ1.le⟩ z hz
    have hle := hmin _ hm
    rw [map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      norm_sub_rev] at hle
    have e : θ * ψ v + (1 - θ) * ψ x + θ * (1 - θ) * α * ‖x - v‖ ^ q * ψ z - ψ v =
        (1 - θ) * (ψ x - ψ v - θ * K) := by
      rw [hK, hA]; ring
    have h1 : 0 < 1 - θ := by linarith
    have h2 : 0 ≤ ψ x - ψ v - θ * K := (mul_nonneg_iff_of_pos_left h1).mp (by linarith)
    rw [map_sub] at hlt hgap hθK
    linarith
  have hbound : ‖ψ‖ ≤ ψ (x - v) / A := by
    refine opNorm_le_of_forall_unit (div_nonneg hgap hApos.le) (fun z hz => ?_)
    have := hkey (-z) (by rw [norm_neg, hz])
    rw [map_neg, neg_neg] at this
    rw [le_div_iff₀ hApos]
    linarith
  calc α * ‖ψ‖ * ‖x - v‖ ^ q = A * ‖ψ‖ := hre
    _ ≤ A * (ψ (x - v) / A) := mul_le_mul_of_nonneg_left hbound hApos.le
    _ = ψ (x - v) := mul_div_cancel₀ _ hApos.ne'

/-- **Scaling at relatively interior minimizers under an error bound.** Let `C` be compact, `f`
convex over `C` and differentiable at its points, with a `(μ, θ)`-Hölderian error bound, and let
every minimizer have a ball of radius `β` of the affine hull of `C` inside `C`. Then at every
`x ∈ C`, for a minimizer `p` of `f'(x)` over `C`, `(β/μ) (f x - f x⋆)^{1-θ} ≤ f'(x)(x - p)`. -/
theorem interior_gap {C : Set E} {f : E → ℝ} {μ θ β : ℝ}
    (hC : IsCompact C) (hconv : ConvexOn ℝ C f) (hdiff : ∀ y ∈ C, DifferentiableAt ℝ f y)
    (heb : IsHolderErrorBound C f μ θ) (hμ : 0 < μ) (hθ : θ < 1) (hβ : 0 < β)
    (hball : ∀ y ∈ minimizers C f, ∀ z ∈ affineSpan ℝ C, ‖z - y‖ ≤ β → z ∈ C)
    {xStar : E} (hxs : xStar ∈ minimizers C f) {x : E} (hx : x ∈ C) {p : E}
    (hpmin : ∀ y ∈ C, fderiv ℝ f x p ≤ fderiv ℝ f x y) :
    β / μ * (f x - f xStar) ^ (1 - θ) ≤ fderiv ℝ f x (x - p) := by
  have hgap : 0 ≤ fderiv ℝ f x (x - p) := by
    have := hpmin x hx; rw [map_sub]; linarith
  rcases (hxs.2 x hx).eq_or_lt with heq | hlt
  · rw [heq, sub_self, Real.zero_rpow (by linarith), mul_zero]; exact hgap
  obtain ⟨y, hyM, hxy, -, hmain, -⟩ :=
    Proof.heb_scaling C f μ θ hC hconv hdiff heb xStar hxs x hx hlt
  set d := ‖x - y‖ with hd
  have hdpos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  set u := d⁻¹ • (x - y) with hu
  have hv : x - y ∈ vectorSpan ℝ C := by
    rw [← vsub_eq_sub]; exact vsub_mem_vectorSpan ℝ hx hyM.1
  have hmem : y - β • u ∈ C := by
    apply hball y hyM
    · have : y - β • u = (-(β • u)) +ᵥ y := by rw [vadd_eq_add]; abel
      rw [this]
      apply AffineSubspace.vadd_mem_of_mem_direction
      · rw [direction_affineSpan]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hv))
      · exact subset_affineSpan ℝ C hyM.1
    · rw [sub_sub_cancel_left, norm_neg, norm_smul, hu, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hdpos.ne', Real.norm_eq_abs, abs_of_pos hβ, mul_one]
  have h1 := hpmin _ hmem
  set F := fderiv ℝ f x (x - y) with hF
  set H := (f x - f xStar) ^ (1 - θ) with hH
  have hH0 : 0 ≤ H := Real.rpow_nonneg (by linarith) _
  have hlin : fderiv ℝ f x (y - β • u) = fderiv ℝ f x y - β * (d⁻¹ * F) := by
    rw [map_sub, map_smul, hu, map_smul, smul_eq_mul, smul_eq_mul]
  have hlin2 : fderiv ℝ f x (x - p) = fderiv ℝ f x x - fderiv ℝ f x p := map_sub _ _ _
  have hlin3 : F = fderiv ℝ f x x - fderiv ℝ f x y := map_sub _ _ _
  have hF0 : 0 ≤ F := by
    have : 0 ≤ H * d := mul_nonneg hH0 hdpos.le
    have := le_trans this hmain
    exact nonneg_of_mul_nonneg_right (by linarith) hμ
  have hstep : β * (d⁻¹ * F) ≤ fderiv ℝ f x (x - p) := by
    have : 0 ≤ F := hF0
    linarith
  have key : β * H ≤ β * (d⁻¹ * F) * μ := by
    have := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ β * d⁻¹)
    calc β * H = β * d⁻¹ * (H * d) := by field_simp
      _ ≤ β * d⁻¹ * (μ * F) := this
      _ = β * (d⁻¹ * F) * μ := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hμ]
  nlinarith

end Lemmata.FrankWolfe
