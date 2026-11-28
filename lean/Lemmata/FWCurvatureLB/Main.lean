module

public import Lemmata.FWCurvatureLB.Laws

@[expose] public section

namespace Lemmata.FWCurvatureLB

-- DOCS_BEGIN_MAIN
/-- The model problem: `f(x) = ‖x - e₁‖²` is `2`-smooth and `2`-strongly convex with the unique
minimizer `e₁` over `B_p`. -/
theorem model_problem : ModelProblem := Proof.model_problem

/-- For `p ≥ 2`, the unit `ℓ^p` ball is `p`-uniformly convex for the Euclidean norm. -/
theorem lp_ball_uniformly_convex : LpBallUniformlyConvex := Proof.lp_ball_uniformly_convex

/-- Lemma 6: the linear minimization oracle of `B_p` in closed form, with a unique minimizer. -/
theorem lmo_closed_form : LmoClosedForm := Proof.lmo_closed_form

/-- Proposition 3: started in the plane of `e₁` and `e₂`, Frank–Wolfe with exact line search for
the model problem stays in this plane. -/
theorem confinement : Confinement := Proof.confinement

/-- For the model objective, short steps are the exact line search steps. -/
theorem short_step_exact : ShortStepExact := Proof.short_step_exact

/-- Proposition 7: one Frank–Wolfe step in the plane, in closed form. -/
theorem one_step : OneStep := Proof.one_step

/-- Corollary 8: the next point satisfies `u' = |d₂| P/(d₁² + d₂²)` and
`|w'| = |d₁| P/(d₁² + d₂²)`. -/
theorem ratio_identity : RatioIdentity := Proof.ratio_identity

/-- Lemma 11: the slow initialization lies in the interior of `B_p` for small `u₀ > 0`. -/
theorem slow_start_feasible : SlowStartFeasible := Proof.slow_start_feasible

/-- Proposition 15: Frank–Wolfe with exact line search runs identically for `f` and for
`g = μ^{-1/θ} f^{1/(2θ)}`. -/
theorem power_extension : PowerExtension := Proof.power_extension

/-- Theorem 5, the objective: `g` has the unique minimizer `e₁` over `B_p` and satisfies the
`(μ, θ)`-Hölderian error bound. -/
theorem heb_objective : HEBObjective := Proof.heb_objective
/-- Proposition 13 for `p > 3`: from the slow start, the run tracks the slow regime, with `u_t → 0`
and scaled variable tending to `C_p`. -/
theorem slow_tracking : SlowTracking := Proof.slow_tracking

/-- Proposition 14 for `p > 3`: `1 - r_{t+1}/r_t = 2 C_p² r_t^κ (1 + o(1))`. -/
theorem contraction_law : ContractionLaw := Proof.contraction_law

/-- Theorem 4 for `p > 3`: `(f(x_T) - f(e₁)) T^{p/(p-1)} → ((p+1)/p)² (p/(4(p-1)))^{p/(p-1)}`,
and `f(x_T) - f(e₁) = Ω(T^{-p/(p-1)})`. -/
theorem lower_bound : LowerBound := Proof.lower_bound

/-- Theorem 5 for `p > 3`: the lower bound `Ω(T^{-p/(2θ(p-1))})` with the exact constant for
`(μ, θ)`-Hölderian error bounds. -/
theorem heb_lower_bound : HEBLowerBound := Proof.heb_lower_bound
-- DOCS_END_MAIN

end Lemmata.FWCurvatureLB
