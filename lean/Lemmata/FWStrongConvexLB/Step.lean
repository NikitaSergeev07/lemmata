module

public import Lemmata.FWStrongConvexLB.Statement
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# One Frank–Wolfe step with exact line search on the ball

The gradient of `‖x - p‖²` is `2(x - p)`, so the oracle returns `v = -(x - p)/r` with
`r = ‖x - p‖`. Along `d = v - x = -(1 + 1/r)(x - p) - p` the objective is the quadratic
`φ(γ) = r² - 2γ r(1 + r + θ) + γ² D` with `D = ‖d‖² = (1+r)² + 2(1+r)θ + 1 ≥ r²`, whose minimizer
`γ⋆ = r(1+r+θ)/D` lies in `(0, 1]`; exact line search must take it, because
`φ(γ) - φ(γ⋆) = D(γ - γ⋆)²`. This gives the closed form of the next residual and of its component
along `p`.
-/

namespace Lemmata.FWStrongConvexLB

open scoped InnerProductSpace
open Lemmata.FWCurvatureLB Lemmata.FrankWolfe

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem fderiv_ballObj (p x h : E) : fderiv ℝ (ballObj p) x h = 2 * ⟪x - p, h⟫_ℝ := by
  have hd : HasFDerivAt (fun y : E => ‖y - p‖ ^ 2)
      (2 • (innerSL ℝ (x - p)).comp (ContinuousLinearMap.id ℝ E)) x :=
    ((hasFDerivAt_id x).sub_const p).norm_sq
  have : ballObj p = fun y : E => ‖y - p‖ ^ 2 := rfl
  rw [this, hd.fderiv]
  simp [inner_sub_left]

omit [InnerProductSpace ℝ E] in
theorem mem_ball_iff (y : E) : y ∈ Metric.closedBall (0 : E) 1 ↔ ‖y‖ ≤ 1 := by
  simp

/-- The oracle condition of a run, divided by two. -/
theorem lmo_of_run {p : E} {x v : ℕ → E} {γ : ℕ → ℝ}
    (h : IsFWRun (Metric.closedBall (0 : E) 1) (fderiv ℝ (ballObj p)) x v γ) (t : ℕ) :
    ∀ y ∈ Metric.closedBall (0 : E) 1, ⟪x t - p, v t⟫_ℝ ≤ ⟪x t - p, y⟫_ℝ := by
  intro y hy
  have := (h.2 t).2.1 y hy
  rw [fderiv_ballObj, fderiv_ballObj] at this
  linarith

theorem ballLMO_spec {p x : E} (hx : x ≠ p) :
    ballLMO p x ∈ Metric.closedBall (0 : E) 1 ∧
    (∀ y ∈ Metric.closedBall (0 : E) 1, ⟪x - p, ballLMO p x⟫_ℝ ≤ ⟪x - p, y⟫_ℝ) ∧
    ∀ v ∈ Metric.closedBall (0 : E) 1,
      (∀ y ∈ Metric.closedBall (0 : E) 1, ⟪x - p, v⟫_ℝ ≤ ⟪x - p, y⟫_ℝ) → v = ballLMO p x := by
  have hr : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hnorm : ‖ballLMO p x‖ = 1 := by
    unfold ballLMO
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hval : ⟪x - p, ballLMO p x⟫_ℝ = -‖x - p‖ := by
    unfold ballLMO
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hlow : ∀ y ∈ Metric.closedBall (0 : E) 1, -‖x - p‖ ≤ ⟪x - p, y⟫_ℝ := by
    intro y hy
    rw [mem_ball_iff] at hy
    have h1 := neg_abs_le ⟪x - p, y⟫_ℝ
    have h2 := abs_real_inner_le_norm (x - p) y
    have h3 : ‖x - p‖ * ‖y‖ ≤ ‖x - p‖ := by nlinarith [norm_nonneg y]
    linarith
  refine ⟨(mem_ball_iff _).2 hnorm.le, fun y hy => hval ▸ hlow y hy, fun v hv hmin => ?_⟩
  have hvle := hmin _ ((mem_ball_iff _).2 hnorm.le)
  rw [hval] at hvle
  rw [mem_ball_iff] at hv
  have hsq : ‖v - ballLMO p x‖ ^ 2 ≤ 0 := by
    have hinner : ⟪v, ballLMO p x⟫_ℝ = -‖x - p‖⁻¹ * ⟪x - p, v⟫_ℝ := by
      unfold ballLMO
      rw [inner_neg_right, real_inner_smul_right, real_inner_comm]; ring
    rw [norm_sub_sq_real, hnorm, hinner]
    have : -‖x - p‖⁻¹ * ⟪x - p, v⟫_ℝ ≥ 1 := by
      rw [neg_mul, ge_iff_le, le_neg, ← div_eq_inv_mul, div_le_iff₀ hr]; linarith
    nlinarith [norm_nonneg v]
  have : ‖v - ballLMO p x‖ = 0 := by nlinarith [norm_nonneg (v - ballLMO p x)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

namespace Proof

theorem ball_lmo : BallLMO := by
  intro E _ _ p x hx
  exact ballLMO_spec hx

end Proof

/-- The data of one exact step from `x ≠ p`. -/
theorem exact_step_aux {p : E} {x v : ℕ → E} {γ : ℕ → ℝ} (hp : ‖p‖ = 1)
    (hrun : IsELSRun (Metric.closedBall (0 : E) 1) (ballObj p) x v γ) {t : ℕ} (hxt : x t ≠ p) :
    v t = ballLMO p (x t) ∧
    0 < (1 + ‖x t - p‖) ^ 2 + 2 * (1 + ‖x t - p‖) * (⟪x t - p, p⟫_ℝ / ‖x t - p‖) + 1 ∧
    γ t = ‖x t - p‖ * (1 + ‖x t - p‖ + ⟪x t - p, p⟫_ℝ / ‖x t - p‖) /
      ((1 + ‖x t - p‖) ^ 2 + 2 * (1 + ‖x t - p‖) * (⟪x t - p, p⟫_ℝ / ‖x t - p‖) + 1) ∧
    ‖x (t + 1) - p‖ ^ 2 = ‖x t - p‖ ^ 2 * (1 - (⟪x t - p, p⟫_ℝ / ‖x t - p‖) ^ 2) /
      ((1 + ‖x t - p‖) ^ 2 + 2 * (1 + ‖x t - p‖) * (⟪x t - p, p⟫_ℝ / ‖x t - p‖) + 1) ∧
    ⟪x (t + 1) - p, p⟫_ℝ = -((1 + ‖x t - p‖) / ‖x t - p‖) * ‖x (t + 1) - p‖ ^ 2 := by
  obtain ⟨hfw, hels⟩ := hrun
  set g := x t - p with hg
  set r := ‖g‖ with hrdef
  set a := ⟪g, p⟫_ℝ with ha
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxt)
  have hr0 : r ≠ 0 := hr.ne'
  have habs : |a| ≤ r := by
    have := abs_real_inner_le_norm g p
    rwa [hp, mul_one] at this
  set θ := a / r with hθ
  have hθa : a = r * θ := by rw [hθ]; field_simp
  have hθ1 : -1 ≤ θ := by
    rw [hθ, le_div_iff₀ hr]; linarith [neg_abs_le a]
  have hθ2 : θ ≤ 1 := by
    rw [hθ, div_le_iff₀ hr]; linarith [le_abs_self a]
  -- the oracle answer
  have hv : v t = ballLMO p (x t) :=
    (ballLMO_spec hxt).2.2 _ (hfw.2 t).1 (lmo_of_run hfw t)
  -- the direction
  set D := (1 + r) ^ 2 + 2 * (1 + r) * θ + 1 with hD
  have hDpos : 0 < D := by
    have : r ^ 2 ≤ D := by rw [hD]; nlinarith
    nlinarith
  have hdir : v t - x t = -((1 + r⁻¹) • g) - p := by
    have h1 : ballLMO p (x t) = -(r⁻¹ • g) := rfl
    have h2 : x t = g + p := by rw [hg]; abel
    rw [hv, h1, h2, add_smul, one_smul]
    abel
  have hgd : ⟪g, v t - x t⟫_ℝ = -(r * (1 + r + θ)) := by
    rw [hdir, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← hrdef, ← ha, hθa]
    field_simp
    ring
  have hdd : ‖v t - x t‖ ^ 2 = D := by
    rw [hdir, show -((1 + r⁻¹) • g) - p = -((1 + r⁻¹) • g + p) by abel, norm_neg,
      norm_add_sq_real, norm_smul, real_inner_smul_left, hp, ← ha, hθa, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + r⁻¹), ← hrdef, hD]
    field_simp
    ring
  have hdp : ⟪v t - x t, p⟫_ℝ = -((r + 1) * θ) - 1 := by
    rw [hdir, inner_sub_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp,
      ← ha, hθa]
    field_simp
  -- the line search quadratic
  have hphi : ∀ s : ℝ, ballObj p (x t + s • (v t - x t)) =
      r ^ 2 + 2 * s * ⟪g, v t - x t⟫_ℝ + s ^ 2 * D := by
    intro s
    unfold ballObj
    rw [show x t + s • (v t - x t) - p = g + s • (v t - x t) by rw [hg]; abel, norm_add_sq_real,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hdd, ← hrdef]
    ring
  set γs := r * (1 + r + θ) / D with hγs
  have hγs0 : 0 ≤ γs := by rw [hγs]; apply div_nonneg <;> nlinarith
  have hγs1 : γs ≤ 1 := by
    rw [hγs, div_le_one hDpos, hD]; nlinarith
  have hsq : ∀ s : ℝ, ballObj p (x t + s • (v t - x t)) - ballObj p (x t + γs • (v t - x t)) =
      D * (s - γs) ^ 2 := by
    intro s
    rw [hphi, hphi, hgd, hγs]
    field_simp
    ring
  have hγ : γ t = γs := by
    have h1 := hels t γs ⟨hγs0, hγs1⟩
    have h2 := hsq (γ t)
    have h3 : D * (γ t - γs) ^ 2 ≤ 0 := by linarith
    have h4 : (γ t - γs) ^ 2 = 0 := by
      have := mul_nonneg hDpos.le (sq_nonneg (γ t - γs))
      nlinarith
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  have hnext : x (t + 1) = x t + γs • (v t - x t) := by rw [(hfw.2 t).2.2.2, hγ]
  have hres : ‖x (t + 1) - p‖ ^ 2 = r ^ 2 * (1 - θ ^ 2) / D := by
    have := hphi γs
    unfold ballObj at this
    rw [hnext, this, hgd, hγs]
    field_simp
    ring
  refine ⟨hv, hDpos, hγ, hres, ?_⟩
  rw [hres, hnext, show x t + γs • (v t - x t) - p = g + γs • (v t - x t) by rw [hg]; abel,
    inner_add_left, real_inner_smul_left, hdp, ← ha, hθa, hγs]
  field_simp
  ring

namespace Proof

theorem exact_step : ExactStep := by
  intro E _ _ p x v γ t hp hrun hxt
  obtain ⟨-, h1, h2, h3, h4⟩ := exact_step_aux hp hrun hxt
  exact ⟨h1, h2, h3, h4⟩

end Proof

end Lemmata.FWStrongConvexLB
