module

public import Lemmata.FWStrongConvexLB.Dynamics
public import Lemmata.FWStrongConvexLB.Ellipsoid

@[expose] public section

/-!
# Lower bounds for Frank–Wolfe on strongly convex sets

Frank–Wolfe with exact line search on the projection onto the Euclidean unit ball, following
Halbey, Deza, Zimmer, Roux, Stellato and Pokutta: the closed form of one step, the
`O(1/√ε)` upper bound, the forward and backward dynamics of residuals and contraction factors,
and the matching `Ω(1/t²)` lower bound, also on ellipsoids.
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

/-- Lemma 11: on `M̃` the backward map is defined and `X + Y ≥ 5/12`. -/
theorem backward_bound : BackwardBound := Proof.backward_bound

/-- Lemma 12: the backward map lands in `M` and is undone by the forward map. -/
theorem backward_inverse : BackwardInverse := Proof.backward_inverse

/-- Lemma 13: when the contraction factor does not decrease. -/
theorem monotone_condition : MonotoneCondition := Proof.monotone_condition

/-- Lemma 14: two-sided bounds on `X + Y` along `s = 1 - 4r/3 + c r²`. -/
theorem xy_bounds : XYBounds := Proof.xy_bounds

/-- Lemma 15: the backward map preserves the stable trajectory. -/
theorem stable_invariant : StableInvariant := Proof.stable_invariant

/-- Theorem 6: the `Ω(1/t²)` lower bound on the unit ball. -/
theorem lower_bound : LowerBound := Proof.lower_bound

/-- Theorem 6 with general constants `μ` and `D`. -/
theorem lower_bound_scaled : LowerBoundScaled := Proof.lower_bound_scaled

/-- Corollary 16: nondecreasing contraction factors along the constructed orbit. -/
theorem monotone_contraction : MonotoneContraction := Proof.monotone_contraction

/-- Corollary 17: the lower bound on every ellipsoid. -/
theorem ellipsoid_lower_bound : EllipsoidLowerBound := Proof.ellipsoid_lower_bound
-- DOCS_END_MAIN

end Lemmata.FWStrongConvexLB
