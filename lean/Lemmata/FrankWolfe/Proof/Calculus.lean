module

public import Lemmata.FrankWolfe.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope

@[expose] public section

/-!
# Calculus facts for the Frank–Wolfe core

First-order convexity and the descent lemma in a real normed space, with derivatives
`fderiv ℝ f : E → StrongDual ℝ E`.
-/

namespace Lemmata.FrankWolfe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The distance of two points of a bounded set is at most its diameter. -/
theorem norm_sub_le_diam {C : Set E} (hC : Bornology.IsBounded C) {x y : E} (hx : x ∈ C)
    (hy : y ∈ C) : ‖x - y‖ ≤ Metric.diam C := by
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hC hx hy

/-- The derivative of `t ↦ f (x + t • (y - x))` at `t`. -/
theorem hasDerivAt_segment {f : E → ℝ} (hf : Differentiable ℝ f) (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • (y - x))) (fderiv ℝ f (x + t • (y - x)) (y - x)) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  exact (hf (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t hline

/-- First-order convexity: a differentiable convex function lies above its tangent planes. -/
theorem add_fderiv_le_of_convexOn {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hf : Differentiable ℝ f) (x y : E) : f x + fderiv ℝ f x (y - x) ≤ f y := by
  let g : ℝ → ℝ := fun s => f (AffineMap.lineMap x y s)
  have hg : ConvexOn ℝ Set.univ g := by
    have h := hconv.comp_affineMap (AffineMap.lineMap x y)
    rw [Set.preimage_univ] at h
    exact h
  have hd : HasDerivAt g (fderiv ℝ f x (y - x)) 0 := by
    have hline : HasDerivAt (AffineMap.lineMap x y) (y - x) (0 : ℝ) :=
      AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := (0 : ℝ))
    have hfx : HasFDerivAt f (fderiv ℝ f x) (AffineMap.lineMap x y (0 : ℝ)) := by
      simpa using (hf x).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfx hline
  have hslope := hg.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) one_pos hd
  have : slope g 0 1 = f y - f x := by simp [g, slope]
  linarith

/-- The descent lemma: an `L`-smooth function lies below its quadratic upper model. -/
theorem IsSmooth.le_quadratic {f : E → ℝ} {L : NNReal} (h : IsSmooth f L) (x y : E) :
    f y ≤ f x + fderiv ℝ f x (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
  set d := y - x
  let φ : ℝ → ℝ := fun t => f (x + t • d) - f x - t * fderiv ℝ f x d - L / 2 * t ^ 2 * ‖d‖ ^ 2
  have hφ' : ∀ t, HasDerivAt φ (fderiv ℝ f (x + t • d) d - fderiv ℝ f x d - L * t * ‖d‖ ^ 2) t := by
    intro t
    have h1 := hasDerivAt_segment h.1 x y t
    have h2 : HasDerivAt (fun t : ℝ => t * fderiv ℝ f x d) (fderiv ℝ f x d) t := by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ f x d)
    have h3 : HasDerivAt (fun t : ℝ => L / 2 * t ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      have := ((hasDerivAt_pow 2 t).const_mul ((L : ℝ) / 2)).mul_const (‖d‖ ^ 2)
      convert this using 1; push_cast; ring
    exact ((h1.sub_const (f x)).sub h2).sub h3
  have hanti : AntitoneOn φ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun t _ => (hφ' t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ' t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hφ' t).deriv]
    have hlip : ‖fderiv ℝ f (x + t • d) - fderiv ℝ f x‖ ≤ L * ‖(x + t • d) - x‖ := by
      have := h.2.dist_le_mul (x + t • d) x
      rwa [dist_eq_norm, dist_eq_norm] at this
    have hnorm : ‖(x + t • d) - x‖ = t * ‖d‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
    rw [hnorm] at hlip
    have happ : fderiv ℝ f (x + t • d) d - fderiv ℝ f x d ≤
        ‖fderiv ℝ f (x + t • d) - fderiv ℝ f x‖ * ‖d‖ := by
      have h1 := le_abs_self ((fderiv ℝ f (x + t • d) - fderiv ℝ f x) d)
      have h2 := (fderiv ℝ f (x + t • d) - fderiv ℝ f x).le_opNorm d
      have h3 : (fderiv ℝ f (x + t • d) - fderiv ℝ f x) d =
          fderiv ℝ f (x + t • d) d - fderiv ℝ f x d := rfl
      rw [h3] at h1 h2
      exact h1.trans (by simpa [Real.norm_eq_abs] using h2)
    have hd0 : 0 ≤ ‖d‖ := norm_nonneg d
    have key : ‖fderiv ℝ f (x + t • d) - fderiv ℝ f x‖ * ‖d‖ ≤ L * (t * ‖d‖) * ‖d‖ :=
      mul_le_mul_of_nonneg_right hlip hd0
    nlinarith [key, happ]
  have h01 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simp only [φ, zero_smul, add_zero, sub_self, zero_mul, one_smul, one_mul, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, one_pow] at h01
  have : x + d = y := by simp [d]
  rw [this] at h01
  linarith

/-- Primal progress from smoothness, for a step of length `γ` from `x` toward `v`. -/
theorem IsSmooth.progress {f : E → ℝ} {L : NNReal} (h : IsSmooth f L) (x v : E) (γ : ℝ) :
    f (x + γ • (v - x)) ≤ f x - γ * fderiv ℝ f x (x - v) + γ ^ 2 * L / 2 * ‖v - x‖ ^ 2 := by
  have := h.le_quadratic x (x + γ • (v - x))
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at this
  have hneg : fderiv ℝ f x (v - x) = -fderiv ℝ f x (x - v) := by
    rw [← map_neg, neg_sub]
  rw [hneg] at this
  linarith

/-- The descent lemma along a direction: `f(x - σ d) ≤ f(x) - σ f'(x) d + σ² L/2 ‖d‖²`. -/
theorem quad_along {f : E → ℝ} {L : NNReal} (hsm : IsSmooth f L) (x d : E) (σ : ℝ) :
    f (x - σ • d) ≤ f x - σ * fderiv ℝ f x d + σ ^ 2 * L / 2 * ‖d‖ ^ 2 := by
  have hq := hsm.le_quadratic x (x - σ • d)
  rw [show x - σ • d - x = -(σ • d) by abel, map_neg, map_smul, smul_eq_mul, norm_neg,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hq
  linarith

/-- **Co-coercivity from the quadratic upper bound.** For a convex differentiable `f` with
`f y ≤ f x + f'(x)(y - x) + L/2 ‖y - x‖²` for all `x, y`,
`‖f'(y) - f'(x)‖² ≤ 2L (f y - f x - f'(x)(y - x))`, in any real normed space: compare the upper
bound at `y` with first-order convexity at `x`, at the point `y - (r/L) w` for a vector `w` nearly
attaining the norm of `f'(y) - f'(x)`. -/
theorem cocoercive_of_bound {f : E → ℝ} {L : NNReal} (hconv : ConvexOn ℝ Set.univ f)
    (hf : Differentiable ℝ f)
    (hq : ∀ x y : E, f y ≤ f x + fderiv ℝ f x (y - x) + L / 2 * ‖y - x‖ ^ 2)
    (hL : 0 < (L : ℝ)) (x y : E) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ^ 2 ≤ 2 * L * (f y - f x - fderiv ℝ f x (y - x)) := by
  set φ' := fderiv ℝ f y - fderiv ℝ f x with hφ'
  set A := 2 * (L : ℝ) * (f y - f x - fderiv ℝ f x (y - x)) with hA
  have claim : ∀ r : ℝ, 0 ≤ r → r < ‖φ'‖ → r ^ 2 ≤ A := by
    intro r hr0 hr
    obtain ⟨u, hu, hru⟩ := φ'.exists_lt_apply_of_lt_opNorm hr
    obtain ⟨w, hw, hrw⟩ : ∃ w : E, ‖w‖ ≤ 1 ∧ r < φ' w := by
      rcases le_or_gt 0 (φ' u) with h | h
      · exact ⟨u, hu.le, by rwa [Real.norm_eq_abs, abs_of_nonneg h] at hru⟩
      · refine ⟨-u, by rw [norm_neg]; exact hu.le, ?_⟩
        rw [map_neg]
        rw [Real.norm_eq_abs, abs_of_neg h] at hru
        linarith
    set t := r / (L : ℝ) with ht
    have ht0 : 0 ≤ t := by positivity
    have hd := hq y (y - t • w)
    have hfo := add_fderiv_le_of_convexOn hconv hf x (y - t • w)
    have e1 : y - t • w - y = -(t • w) := by abel
    have e2 : y - t • w - x = (y - x) - t • w := by abel
    rw [e1, map_neg, map_smul, smul_eq_mul, norm_neg, norm_smul, Real.norm_of_nonneg ht0,
      mul_pow] at hd
    rw [e2, map_sub, map_smul, smul_eq_mul] at hfo
    have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    have hφw : φ' w = fderiv ℝ f y w - fderiv ℝ f x w := rfl
    have hkey : t * φ' w ≤ (f y - f x - fderiv ℝ f x (y - x)) + L / 2 * t ^ 2 := by
      rw [hφw]
      nlinarith [mul_le_mul_of_nonneg_left hw2 (by positivity : (0 : ℝ) ≤ L / 2 * t ^ 2)]
    have htr : t * r ≤ t * φ' w := mul_le_mul_of_nonneg_left hrw.le ht0
    have hrt : t * r = r ^ 2 / L := by rw [ht]; ring
    have ht2 : (L : ℝ) / 2 * t ^ 2 = r ^ 2 / (2 * L) := by rw [ht]; field_simp
    have : r ^ 2 / (2 * L) ≤ (f y - f x - fderiv ℝ f x (y - x)) := by
      have h1 : r ^ 2 / L = r ^ 2 / (2 * L) + r ^ 2 / (2 * L) := by field_simp; ring
      linarith
    rw [div_le_iff₀ (by positivity)] at this
    rw [hA]; linarith
  have hA0 : 0 ≤ A := by
    have := add_fderiv_le_of_convexOn hconv hf x y
    have h0 : 0 ≤ f y - f x - fderiv ℝ f x (y - x) := by linarith
    positivity
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ‖φ'‖ := by
    rcases eq_or_lt_of_le (norm_nonneg φ') with h | h
    · rw [← h] at hlt; nlinarith
    · exact h
  have hsq : Real.sqrt A < ‖φ'‖ := (Real.sqrt_lt' hpos).mpr hlt
  obtain ⟨r, hr1, hr2⟩ := exists_between hsq
  have hr0 : 0 ≤ r := le_trans (Real.sqrt_nonneg _) hr1.le
  have h1 := claim r hr0 hr2
  have h2 := Real.lt_sq_of_sqrt_lt hr1
  linarith

/-- **Co-coercivity** of the derivative of a convex `L`-smooth function. -/
theorem cocoercive {f : E → ℝ} {L : NNReal} (hconv : ConvexOn ℝ Set.univ f) (hsm : IsSmooth f L)
    (hL : 0 < (L : ℝ)) (x y : E) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ^ 2 ≤ 2 * L * (f y - f x - fderiv ℝ f x (y - x)) :=
  cocoercive_of_bound hconv hsm.1 hsm.le_quadratic hL x y

end Lemmata.FrankWolfe
