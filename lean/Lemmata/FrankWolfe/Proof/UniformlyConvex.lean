module

public import Lemmata.FrankWolfe.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Algebra.Order.Group.Pointwise.Interval

@[expose] public section

/-!
# Rules for uniformly convex sets

Intersections of `(α, q)`-uniformly convex sets are `(α, q)`-uniformly convex, and scaling a set
by `c > 0` multiplies the modulus by `c^{1-q}`. In a real inner product space the closed ball of
radius `r > 0` is `(1/(2r), 2)`-uniformly convex: with `a = θ(1-θ)‖x - y‖²` the point
`m = θ x + (1-θ) y` has `‖m - c‖² ≤ r² - a`, and `√(r² - a) + a/(2r) ≤ r`. For convex sets and
`q = 2`, uniform convexity is the ball inclusion of strongly convex sets: a point at distance
`ρ ≤ R` from `m` is a convex combination of the two points at distance `R` on the line through
it, which the definition puts into the set.
-/

namespace Lemmata.FrankWolfe

open scoped Pointwise

section Rules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Intersections of a family of `(α, q)`-uniformly convex sets are `(α, q)`-uniformly convex. -/
theorem isUniformlyConvexSet_sInter {𝒞 : Set (Set E)} {α q : ℝ}
    (h : ∀ C ∈ 𝒞, IsUniformlyConvexSet C α q) : IsUniformlyConvexSet (⋂₀ 𝒞) α q := by
  intro x hx y hy θ hθ z hz
  rw [Set.mem_sInter] at hx hy ⊢
  exact fun C hC => h C hC x (hx C hC) y (hy C hC) θ hθ z hz

theorem IsUniformlyConvexSet.inter {C D : Set E} {α q : ℝ} (hC : IsUniformlyConvexSet C α q)
    (hD : IsUniformlyConvexSet D α q) : IsUniformlyConvexSet (C ∩ D) α q :=
  fun x hx y hy θ hθ z hz => ⟨hC x hx.1 y hy.1 θ hθ z hz, hD x hx.2 y hy.2 θ hθ z hz⟩

/-- Scaling by `c > 0` multiplies the modulus of uniform convexity by `c^{1-q}`. -/
theorem IsUniformlyConvexSet.smul {C : Set E} {α q : ℝ} (h : IsUniformlyConvexSet C α q) {c : ℝ}
    (hc : 0 < c) : IsUniformlyConvexSet (c • C) (α * c ^ (1 - q)) q := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ θ hθ z hz
  have hn : ‖c • x - c • y‖ ^ q = c ^ q * ‖x - y‖ ^ q := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      Real.mul_rpow hc.le (norm_nonneg _)]
  have hcq : c ^ (1 - q) * c ^ q = c := by
    rw [← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]
  refine ⟨_, h x hx y hy θ hθ z hz, ?_⟩
  simp only [smul_add, smul_smul, hn]
  congr 2
  · rw [mul_comm]
  · rw [mul_comm]
  · calc c * (θ * (1 - θ) * α * ‖x - y‖ ^ q)
        = θ * (1 - θ) * α * (c ^ (1 - q) * c ^ q) * ‖x - y‖ ^ q := by rw [hcq]; ring
      _ = θ * (1 - θ) * (α * c ^ (1 - q)) * (c ^ q * ‖x - y‖ ^ q) := by ring

/-- For `q = 2`, scaling by `c > 0` divides the modulus by `c`. -/
theorem IsUniformlyConvexSet.smul_two {C : Set E} {α : ℝ} (h : IsUniformlyConvexSet C α 2) {c : ℝ}
    (hc : 0 < c) : IsUniformlyConvexSet (c • C) (α / c) 2 := by
  have e : α * c ^ (1 - 2 : ℝ) = α / c := by
    rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]
  simpa only [e] using h.smul hc

/-- **Strongly convex sets.** For `α ≥ 0` a convex set is `(α, 2)`-uniformly convex exactly when it
contains the closed ball of radius `θ(1-θ) α ‖x - y‖²` around `θ x + (1-θ) y` for all `x, y` in it
and `θ ∈ [0, 1]`. -/
theorem isUniformlyConvexSet_two_iff {C : Set E} (hC : Convex ℝ C) {α : ℝ} (hα : 0 ≤ α) :
    IsUniformlyConvexSet C α 2 ↔ ∀ x ∈ C, ∀ y ∈ C, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      Metric.closedBall (θ • x + (1 - θ) • y) (θ * (1 - θ) * α * ‖x - y‖ ^ 2) ⊆ C := by
  constructor
  · intro h x hx y hy θ hθ u hu
    set m := θ • x + (1 - θ) • y with hm
    set R := θ * (1 - θ) * α * ‖x - y‖ ^ 2 with hR
    have hmC : m ∈ C := hC hx hy hθ.1 (sub_nonneg.2 hθ.2) (by ring)
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    by_cases hum : u - m = 0
    · rwa [sub_eq_zero.1 hum]
    have hρ : 0 < ‖u - m‖ := norm_pos_iff.2 hum
    have hRpos : 0 < R := lt_of_lt_of_le hρ hu
    set z := ‖u - m‖⁻¹ • (u - m) with hz
    have hz1 : ‖z‖ = 1 := by
      rw [hz, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hρ.ne']
    have hzn : ‖-z‖ = 1 := by rw [norm_neg, hz1]
    have hR2 : θ * (1 - θ) * α * ‖x - y‖ ^ (2 : ℝ) = R := by
      rw [hR, Real.rpow_two]
    have hp := h x hx y hy θ hθ z hz1
    have hn := h x hx y hy θ hθ (-z) hzn
    rw [hR2] at hp hn
    -- `u` lies on the segment between `m - R z` and `m + R z`
    have hu' : u = m + ‖u - m‖ • z := by
      rw [hz, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]; abel
    set A := (R + ‖u - m‖) / (2 * R) with hA
    set B := (R - ‖u - m‖) / (2 * R) with hB
    have e1 : A + B = 1 := by rw [hA, hB]; field_simp; ring
    have e2 : A * R - B * R = ‖u - m‖ := by rw [hA, hB]; field_simp; ring
    have hcomb : A • (m + R • z) + B • (m + R • -z) = u := by
      rw [show A • (m + R • z) + B • (m + R • -z) = (A + B) • m + (A * R - B * R) • z by module,
        e1, e2, one_smul]
      exact hu'.symm
    rw [← hcomb]
    exact hC hp hn (by rw [hA]; exact div_nonneg (by linarith) (by linarith))
      (by rw [hB]; exact div_nonneg (by linarith) (by linarith)) e1
  · intro h x hx y hy θ hθ z hz
    apply h x hx y hy θ hθ
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hz, mul_one,
      Real.norm_eq_abs, Real.rpow_two]
    exact (abs_of_nonneg (by have := hθ.1; have := hθ.2; positivity)).le

end Rules

section Inner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Balls of inner product spaces.** The closed ball of radius `r > 0` in a real inner product
space is `(1/(2r), 2)`-uniformly convex. -/
theorem uniformlyConvex_closedBall (c : F) {r : ℝ} (hr : 0 < r) :
    IsUniformlyConvexSet (Metric.closedBall c r) (1 / (2 * r)) 2 := by
  intro x hx y hy θ hθ z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hy ⊢
  have hθ0 : 0 ≤ θ := hθ.1
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  set a := θ * (1 - θ) * ‖x - y‖ ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  set m := θ • x + (1 - θ) • y with hm
  -- `‖m - c‖² = θ‖x - c‖² + (1-θ)‖y - c‖² - a`
  have hmc : ‖m - c‖ ^ 2 = θ * ‖x - c‖ ^ 2 + (1 - θ) * ‖y - c‖ ^ 2 - a := by
    have e : m - c = θ • (x - c) + (1 - θ) • (y - c) := by rw [hm]; module
    have e2 : x - y = (x - c) - (y - c) := by abel
    rw [e, ha, e2, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have hxc : ‖x - c‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hyc : ‖y - c‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hm2 : ‖m - c‖ ^ 2 ≤ r ^ 2 - a := by rw [hmc]; nlinarith
  -- `a ≤ r²`: `‖x - y‖ ≤ 2r` and `θ(1-θ) ≤ 1/4`
  have hxy : ‖x - y‖ ≤ 2 * r := by
    calc ‖x - y‖ = ‖(x - c) - (y - c)‖ := by congr 1; abel
      _ ≤ ‖x - c‖ + ‖y - c‖ := norm_sub_le _ _
      _ ≤ 2 * r := by linarith
  have hθq : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
  have ha1 : a ≤ r ^ 2 := by
    have h1 : ‖x - y‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy 2
    rw [ha]
    nlinarith [sq_nonneg ‖x - y‖]
  -- `‖m - c‖ ≤ r - a/(2r)`
  have hpos : 0 ≤ r - a / (2 * r) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  have hmle : ‖m - c‖ ≤ r - a / (2 * r) := by
    refine (sq_le_sq₀ (norm_nonneg _) hpos).1 ?_
    have : (r - a / (2 * r)) ^ 2 = r ^ 2 - a + (a / (2 * r)) ^ 2 := by
      field_simp; ring
    rw [this]
    nlinarith [sq_nonneg (a / (2 * r))]
  have hstep : ‖(θ * (1 - θ) * (1 / (2 * r)) * ‖x - y‖ ^ (2 : ℝ)) • z‖ = a / (2 * r) := by
    rw [norm_smul, hz, mul_one, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (by positivity), ha]
    ring
  calc ‖m + (θ * (1 - θ) * (1 / (2 * r)) * ‖x - y‖ ^ (2 : ℝ)) • z - c‖
      = ‖(m - c) + (θ * (1 - θ) * (1 / (2 * r)) * ‖x - y‖ ^ (2 : ℝ)) • z‖ := by
        congr 1; abel
    _ ≤ ‖m - c‖ + a / (2 * r) := by rw [← hstep]; exact norm_add_le _ _
    _ ≤ r := by linarith

end Inner

end Lemmata.FrankWolfe
