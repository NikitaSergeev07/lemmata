module

public import Lemmata.FWCurvatureLB.Statement

@[expose] public section

/-!
# Lower bounds for Frank–Wolfe on strongly convex sets: statements

The model problem is the projection `min_{‖x‖ ≤ 1} ‖x - p‖²` onto the Euclidean unit ball of a
real inner product space, with `‖p‖ = 1`: objective and set are smooth and strongly convex, and the
solution `p` lies on the boundary. Frank–Wolfe with exact line search (equivalently short steps)
moves in the plane of `p` and the starting point. In polar coordinates around `p`, the residual
`r_t = ‖x_t - p‖` and the cosine `θ_t = ⟪x_t - p, p⟫/r_t` evolve in closed form, and the residuals
and contraction factors `s_t = r_{t+1}/r_t` follow the forward dynamics
`F(r, s) = (rs, √((1 - (1+r)²s²)/(2 - 2s - (2+r)rs²)))`.
Runs are the Frank–Wolfe runs with exact line search of the curvature entry.
-/

namespace Lemmata.FWStrongConvexLB

open scoped InnerProductSpace
open Lemmata.FWCurvatureLB Lemmata.FrankWolfe

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The objective `f(x) = ‖x - p‖²` of the model problem. -/
noncomputable def ballObj (p x : E) : ℝ := ‖x - p‖ ^ 2

/-- The vertex `-(x - p)/‖x - p‖` returned by the linear minimization oracle of the unit ball for
the gradient `2(x - p)`. -/
noncomputable def ballLMO (p x : E) : E := -(‖x - p‖⁻¹ • (x - p))

end Defs

/-- The forward dynamics `F(r, s) = (rs, √((1 - (1+r)²s²)/(2 - 2s - (2+r)rs²)))` (Definition 7). -/
noncomputable def fwdMap (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * z.2, Real.sqrt ((1 - (1 + z.1) ^ 2 * z.2 ^ 2) / (2 - 2 * z.2 - (2 + z.1) * z.1 * z.2 ^ 2)))

/-- The domain `M` of the forward dynamics: `0 < r ≤ 1, 0 ≤ s ≤ 1/(1+r)`, or `1 < r ≤ 2,
0 ≤ s ≤ √((2-r)/4)`. -/
def domM : Set (ℝ × ℝ) :=
  {z | (0 < z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 / (1 + z.1)) ∨
    (1 < z.1 ∧ z.1 ≤ 2 ∧ 0 ≤ z.2 ∧ z.2 ≤ Real.sqrt ((2 - z.1) / 4))}

/-- **The linear minimization oracle of the ball** (equation (2)). For `x ≠ p`, the vertex
`-(x - p)/‖x - p‖` is the unique minimizer of `⟪x - p, ·⟫` over the unit ball. -/
def BallLMO : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p x : E), x ≠ p →
    ballLMO p x ∈ Metric.closedBall (0 : E) 1 ∧
    (∀ y ∈ Metric.closedBall (0 : E) 1, ⟪x - p, ballLMO p x⟫_ℝ ≤ ⟪x - p, y⟫_ℝ) ∧
    ∀ v ∈ Metric.closedBall (0 : E) 1,
      (∀ y ∈ Metric.closedBall (0 : E) 1, ⟪x - p, v⟫_ℝ ≤ ⟪x - p, y⟫_ℝ) → v = ballLMO p x

/-- **Lemma 1** (invariant subspace). The iterates of every Frank–Wolfe run on the model problem,
with any step sizes, lie in the plane spanned by `p` and `x_0` until they reach `p`. -/
def InvariantSubspace : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : E) (x v : ℕ → E)
    (γ : ℕ → ℝ), IsFWRun (Metric.closedBall (0 : E) 1) (fderiv ℝ (ballObj p)) x v γ →
      ∀ t, (∀ k < t, x k ≠ p) → x t ∈ Submodule.span ℝ {p, x 0}

/-- **Proposition 2** (two-step termination). From every starting point `x_0 ≠ p` in the ball,
suitable step sizes reach `p` in two Frank–Wolfe iterations. -/
def TwoStepTermination : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p x0 : E), ‖p‖ = 1 →
    x0 ∈ Metric.closedBall (0 : E) 1 → x0 ≠ p →
      ∃ (x v : ℕ → E) (γ : ℕ → ℝ),
        IsFWRun (Metric.closedBall (0 : E) 1) (fderiv ℝ (ballObj p)) x v γ ∧ x 0 = x0 ∧ x 2 = p

/-- **One step with exact line search** (Appendix A.3). For `x_t ≠ p`, with `r = ‖x_t - p‖`,
`θ = ⟪x_t - p, p⟫/r` and `D = (1+r)² + 2(1+r)θ + 1 > 0`, the step size is `γ_t = r(1+r+θ)/D`,
`‖x_{t+1} - p‖² = r²(1 - θ²)/D`, and `⟪x_{t+1} - p, p⟫ = -((1+r)/r) ‖x_{t+1} - p‖²`. -/
def ExactStep : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : E) (x v : ℕ → E)
    (γ : ℕ → ℝ) (t : ℕ), ‖p‖ = 1 → IsELSRun (Metric.closedBall (0 : E) 1) (ballObj p) x v γ →
    x t ≠ p →
      0 < (1 + ‖x t - p‖) ^ 2 + 2 * (1 + ‖x t - p‖) * (⟪x t - p, p⟫_ℝ / ‖x t - p‖) + 1 ∧
      γ t = ‖x t - p‖ * (1 + ‖x t - p‖ + ⟪x t - p, p⟫_ℝ / ‖x t - p‖) /
        ((1 + ‖x t - p‖) ^ 2 + 2 * (1 + ‖x t - p‖) * (⟪x t - p, p⟫_ℝ / ‖x t - p‖) + 1) ∧
      ‖x (t + 1) - p‖ ^ 2 = ‖x t - p‖ ^ 2 * (1 - (⟪x t - p, p⟫_ℝ / ‖x t - p‖) ^ 2) /
        ((1 + ‖x t - p‖) ^ 2 + 2 * (1 + ‖x t - p‖) * (⟪x t - p, p⟫_ℝ / ‖x t - p‖) + 1) ∧
      ⟪x (t + 1) - p, p⟫_ℝ = -((1 + ‖x t - p‖) / ‖x t - p‖) * ‖x (t + 1) - p‖ ^ 2

/-- **Proposition 3.** Along every run with exact line search, `r_{t+1} ≤ r_t/(1 + r_t)`, hence
`f(x_t) - f(p) = r_t² ≤ (r_0/(1 + t r_0))² = 1/(t + 1/r_0)²`. -/
def ResidualRate : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : E) (x v : ℕ → E)
    (γ : ℕ → ℝ), ‖p‖ = 1 → IsELSRun (Metric.closedBall (0 : E) 1) (ballObj p) x v γ →
      ∀ t, ‖x (t + 1) - p‖ ≤ ‖x t - p‖ / (1 + ‖x t - p‖) ∧
        ballObj p (x t) - ballObj p p ≤ (‖x 0 - p‖ / (1 + t * ‖x 0 - p‖)) ^ 2

/-- **Proposition 4** (forward dynamics). Along every run with exact line search, if `x_t` and
`x_{t+1}` differ from `p`, the residual and contraction factor `(r_t, s_t)` with
`s_t = r_{t+1}/r_t` evolve by the forward dynamics: `F(r_t, s_t) = (r_{t+1}, s_{t+1})`. -/
def ForwardDynamics : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : E) (x v : ℕ → E)
    (γ : ℕ → ℝ) (t : ℕ), ‖p‖ = 1 → IsELSRun (Metric.closedBall (0 : E) 1) (ballObj p) x v γ →
    x t ≠ p → x (t + 1) ≠ p →
      fwdMap (‖x t - p‖, ‖x (t + 1) - p‖ / ‖x t - p‖) =
        (‖x (t + 1) - p‖, ‖x (t + 2) - p‖ / ‖x (t + 1) - p‖)

/-- **Proposition 5** (jump characterization). If the contraction factor `s_{t+1}` falls below
`1/2`, then `s_t > 1/(1 + r_t)²`; if moreover `r_t < √2 - 1`, then `s_t > s_{t+1}`. -/
def JumpCharacterization : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : E) (x v : ℕ → E)
    (γ : ℕ → ℝ) (t : ℕ), ‖p‖ = 1 → IsELSRun (Metric.closedBall (0 : E) 1) (ballObj p) x v γ →
    x t ≠ p → x (t + 1) ≠ p →
    ‖x (t + 2) - p‖ / ‖x (t + 1) - p‖ < 1 / 2 →
      1 / (1 + ‖x t - p‖) ^ 2 < ‖x (t + 1) - p‖ / ‖x t - p‖ ∧
      (‖x t - p‖ < Real.sqrt 2 - 1 →
        ‖x (t + 2) - p‖ / ‖x (t + 1) - p‖ < ‖x (t + 1) - p‖ / ‖x t - p‖)

/-- **Lemma 8.** On `M` the radicand of the forward dynamics is nonnegative, with a positive
denominator, and the forward dynamics map the points of `M` with `s > 0` into `M`. -/
def ForwardWellDefined : Prop :=
  ∀ z ∈ domM, 0 < 2 - 2 * z.2 - (2 + z.1) * z.1 * z.2 ^ 2 ∧
    0 ≤ (1 - (1 + z.1) ^ 2 * z.2 ^ 2) / (2 - 2 * z.2 - (2 + z.1) * z.1 * z.2 ^ 2) ∧
    (0 < z.2 → fwdMap z ∈ domM)

/-- **Lemma 9** (reconstruction). In a space with orthonormal `p, q`, every `(r, s) ∈ M` is the
residual and contraction factor of a point of the ball: there is `x` with `‖x‖ ≤ 1` and
`‖x - p‖ = r` such that every run with exact line search from `x` has `‖x_1 - p‖ = s r`. -/
def Reconstruction : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p q : E), ‖p‖ = 1 → ‖q‖ = 1 →
    ⟪p, q⟫_ℝ = 0 → ∀ z ∈ domM, ∃ x ∈ Metric.closedBall (0 : E) 1, ‖x - p‖ = z.1 ∧
      ∀ (xs v : ℕ → E) (γ : ℕ → ℝ), IsELSRun (Metric.closedBall (0 : E) 1) (ballObj p) xs v γ →
        xs 0 = x → ‖xs 1 - p‖ = z.2 * z.1

end Lemmata.FWStrongConvexLB
