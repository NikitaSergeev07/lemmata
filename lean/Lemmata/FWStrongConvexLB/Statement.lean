module

public import Lemmata.FrankWolfe.Statement
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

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
Runs are the Frank–Wolfe runs with exact line search of the core (`IsELSRun`).
-/

namespace Lemmata.FWStrongConvexLB

open scoped InnerProductSpace
open Lemmata.FrankWolfe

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

/-! ### The backward dynamics and the lower bound -/

/-- `X(r, s) = (1+r)s² - r`. -/
def bwdX (r s : ℝ) : ℝ := (1 + r) * s ^ 2 - r

/-- `Y(r, s) = √((1 - s²)(1 - (1+r)²s²))`. -/
noncomputable def bwdY (r s : ℝ) : ℝ := Real.sqrt ((1 - s ^ 2) * (1 - (1 + r) ^ 2 * s ^ 2))

/-- The backward dynamics `G(r, s) = (r/(X+Y), X+Y)` (Definition 10). -/
noncomputable def bwdMap (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / (bwdX z.1 z.2 + bwdY z.1 z.2), bwdX z.1 z.2 + bwdY z.1 z.2)

/-- The domain `M̃ = {0 < r ≤ 1/3, 0 ≤ s ≤ 1/(1+r)}` of the backward dynamics. -/
def domMt : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 ≤ 1 / 3 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 / (1 + z.1)}

/-- **Lemma 11.** On `M̃` the radicand of `Y` is nonnegative and `X + Y ≥ 5/12`. -/
def BackwardBound : Prop :=
  ∀ z ∈ domMt, 0 ≤ (1 - z.2 ^ 2) * (1 - (1 + z.1) ^ 2 * z.2 ^ 2) ∧
    5 / 12 ≤ bwdX z.1 z.2 + bwdY z.1 z.2

/-- **Lemma 12.** The backward dynamics map `M̃` into `M`, and the forward dynamics invert them. -/
def BackwardInverse : Prop :=
  ∀ z ∈ domMt, bwdMap z ∈ domM ∧ fwdMap (bwdMap z) = z

/-- **Lemma 13** (monotonicity condition). On `M̃` with `s < 1`, the contraction factor does not
decrease from the backward step to `(r, s)`, `X + Y ≤ s`, if and only if
`(1 - s)(2s + 1) ≤ (1 + s) r (2s + r)`. -/
def MonotoneCondition : Prop :=
  ∀ z ∈ domMt, z.2 < 1 → (bwdX z.1 z.2 + bwdY z.1 z.2 ≤ z.2 ↔
    (1 - z.2) * (2 * z.2 + 1) ≤ (1 + z.2) * z.1 * (2 * z.2 + z.1))

/-- **Lemma 14.** For `0 < r ≤ 1/10` and `s = 1 - 4r/3 + c r²` with `1 ≤ c ≤ 5/2`, the point
`(r, s)` lies in `M̃` and `X + Y` agrees with `1 - 4r/3 + (11/9 - c/2) r²` up to `-5r³` and
`+2r³`. -/
def XYBounds : Prop :=
  ∀ r c : ℝ, 0 < r → r ≤ 1 / 10 → 1 ≤ c → c ≤ 5 / 2 →
    (r, 1 - 4 / 3 * r + c * r ^ 2) ∈ domMt ∧
    1 - 4 / 3 * r + (11 / 9 - c / 2) * r ^ 2 - 5 * r ^ 3 ≤
      bwdX r (1 - 4 / 3 * r + c * r ^ 2) + bwdY r (1 - 4 / 3 * r + c * r ^ 2) ∧
    bwdX r (1 - 4 / 3 * r + c * r ^ 2) + bwdY r (1 - 4 / 3 * r + c * r ^ 2) ≤
      1 - 4 / 3 * r + (11 / 9 - c / 2) * r ^ 2 + 2 * r ^ 3

/-- **Lemma 15** (the stable trajectory). For `0 < r ≤ 1/10` and `s = 1 - 4r/3 + c r²` with
`1 ≤ c ≤ 5/2`, the backward step `(r', s') = G(r, s)` satisfies `s' = 1 - 4r'/3 + c' r'²` with
`1 ≤ c' ≤ 5/2`. -/
def StableInvariant : Prop :=
  ∀ r c : ℝ, 0 < r → r ≤ 1 / 10 → 1 ≤ c → c ≤ 5 / 2 →
    ∃ c' : ℝ, 1 ≤ c' ∧ c' ≤ 5 / 2 ∧
      (bwdMap (r, 1 - 4 / 3 * r + c * r ^ 2)).2 =
        1 - 4 / 3 * (bwdMap (r, 1 - 4 / 3 * r + c * r ^ 2)).1 +
          c' * (bwdMap (r, 1 - 4 / 3 * r + c * r ^ 2)).1 ^ 2

/-- **Theorem 6** (lower bound) for the model problem. In a space with orthonormal `p, q`, for
every horizon `T` there is a starting point `x_0` in the ball with `‖x_0 - p‖ ≥ 1/18` such that
every run with exact line search from `x_0` has `r_t ≥ r_0/(1 + 8r_0t/3)` and hence
`f(x_t) - f(p) ≥ 9/(54 + 8t)²` for all `t ≤ T`. -/
def LowerBound : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p q : E), ‖p‖ = 1 → ‖q‖ = 1 →
    ⟪p, q⟫_ℝ = 0 → ∀ T : ℕ, ∃ x0 ∈ Metric.closedBall (0 : E) 1, (1 / 18 : ℝ) ≤ ‖x0 - p‖ ∧
      ∀ (x v : ℕ → E) (γ : ℕ → ℝ), IsELSRun (Metric.closedBall (0 : E) 1) (ballObj p) x v γ →
        x 0 = x0 → ∀ t : ℕ, t ≤ T →
          ‖x0 - p‖ / (1 + 8 / 3 * ‖x0 - p‖ * t) ≤ ‖x t - p‖ ∧
          9 / (54 + 8 * (t : ℝ)) ^ 2 ≤ ballObj p (x t) - ballObj p p

/-- **Theorem 6** (lower bound), general constants. For `μ > 0` and `D > 0`, on the ball of
diameter `D` with the `μ`-strongly convex objective `f(x) = μ/2 ‖x - (D/2)p‖²` (minimum `0` at
`(D/2)p`), for every horizon `T` there is a starting point such that every run with exact line
search has `f(x_t) ≥ (μD²/8) · 9/(54 + 8t)²` for all `t ≤ T`, that is `Ω(μD²/t²)`. -/
def LowerBoundScaled : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p q : E) (μ D : ℝ), ‖p‖ = 1 →
    ‖q‖ = 1 → ⟪p, q⟫_ℝ = 0 → 0 < μ → 0 < D → ∀ T : ℕ,
      ∃ x0 ∈ Metric.closedBall (0 : E) (D / 2),
        ∀ (x v : ℕ → E) (γ : ℕ → ℝ),
          IsELSRun (Metric.closedBall (0 : E) (D / 2)) (fun y => μ / 2 * ‖y - (D / 2) • p‖ ^ 2)
            x v γ → x 0 = x0 → ∀ t : ℕ, t ≤ T →
              μ * D ^ 2 / 8 * (9 / (54 + 8 * (t : ℝ)) ^ 2) ≤ μ / 2 * ‖x t - (D / 2) • p‖ ^ 2

/-- **Corollary 16** (monotone contraction factors). For every horizon `T` there is a starting
state in `M` whose forward orbit has nondecreasing contraction factors for `T` steps. -/
def MonotoneContraction : Prop :=
  ∀ T : ℕ, ∃ z0 ∈ domM, ∀ t < T, (fwdMap^[t] z0).2 ≤ (fwdMap^[t + 1] z0).2

/-- **Corollary 17** (ellipsoids). Frank–Wolfe with exact line search is invariant under linear
isomorphisms, so the bound of Theorem 6 holds on every ellipsoid `{x : ‖Φ x‖ ≤ 1}`, for a
continuous linear equivalence `Φ` onto an inner product space, with the quadratic `‖Φ x - p‖²`,
whose minimum `0` over the ellipsoid is attained at `Φ⁻¹ p`. -/
def EllipsoidLowerBound : Prop :=
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (Φ : E ≃L[ℝ] F) (p q : F), ‖p‖ = 1 → ‖q‖ = 1 → ⟪p, q⟫_ℝ = 0 →
    ∀ T : ℕ, ∃ x0 ∈ Φ ⁻¹' Metric.closedBall (0 : F) 1,
      ∀ (x v : ℕ → E) (γ : ℕ → ℝ),
        IsELSRun (Φ ⁻¹' Metric.closedBall (0 : F) 1) (fun y => ‖Φ y - p‖ ^ 2) x v γ →
        x 0 = x0 → ∀ t : ℕ, t ≤ T → 9 / (54 + 8 * (t : ℝ)) ^ 2 ≤ ‖Φ (x t) - p‖ ^ 2

end Lemmata.FWStrongConvexLB
