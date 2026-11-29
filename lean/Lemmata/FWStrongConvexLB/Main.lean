module

public import Lemmata.FWStrongConvexLB.Dynamics

@[expose] public section

/-!
# Lower bounds for Frank–Wolfe on strongly convex sets

Frank–Wolfe with exact line search on the projection onto the Euclidean unit ball, following
Halbey, Deza, Zimmer, Roux, Stellato and Pokutta: the closed form of one step, the
`O(1/√ε)` upper bound, and the forward dynamics of residuals and contraction factors.
-/

namespace Lemmata.FWStrongConvexLB

-- DOCS_BEGIN_MAIN
/-- Equation (2): the oracle of the ball returns `-(x - p)/‖x - p‖`, uniquely. -/
theorem ball_lmo : BallLMO := Proof.ball_lmo

/-- Lemma 1: the iterates stay in the plane of `p` and `x_0`. -/
theorem invariant_subspace : InvariantSubspace := Proof.invariant_subspace

/-- Proposition 2: suitable step sizes reach `p` in two iterations. -/
theorem two_step_termination : TwoStepTermination := Proof.two_step_termination

/-- One step with exact line search in closed form. -/
theorem exact_step : ExactStep := Proof.exact_step

/-- Proposition 3: `r_{t+1} ≤ r_t/(1 + r_t)` and `f(x_t) - f(p) ≤ 1/(t + 1/r_0)²`. -/
theorem residual_rate : ResidualRate := Proof.residual_rate

/-- Proposition 4: residuals and contraction factors follow the forward dynamics. -/
theorem forward_dynamics : ForwardDynamics := Proof.forward_dynamics

/-- Proposition 5: jumps need a large preceding contraction factor. -/
theorem jump_characterization : JumpCharacterization := Proof.jump_characterization

/-- Lemma 8: the forward dynamics preserve `M` (for `s > 0`). -/
theorem forward_well_defined : ForwardWellDefined := Proof.forward_well_defined

/-- Lemma 9: every point of `M` is realized by a point of the ball. -/
theorem reconstruction : Reconstruction := Proof.reconstruction
-- DOCS_END_MAIN

end Lemmata.FWStrongConvexLB
