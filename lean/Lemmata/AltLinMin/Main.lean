module

public import Lemmata.AltLinMin.Vertex

@[expose] public section

/-!
# Alternating linear minimization

Each theorem proves the statement of the result named in its docstring, in the numbering of
arXiv:2212.02933.
-/

namespace Lemmata.AltLinMin

-- DOCS_BEGIN_MAIN
/-- The projection inequality (2.1): projections onto convex sets are firmly nonexpansive. -/
theorem projection_inequality : ProjectionInequality := Proof.projection_inequality

/-- The distance vector (2.2): all pairs of minimal distance have the same difference `d`, and
`⟪x - y, z₁ - z₂⟫ ≥ ‖z₁ - z₂‖²` on `P × Q`. -/
theorem distance_vector : DistanceVector := Proof.distance_vector

/-- Proposition 2.1 (rate): the squared deviations from the distance vector sum to at most
`‖y₀ - z₂‖²`. -/
theorem pocs_rate : POCSRate := Proof.pocs_rate

/-- Proposition 2.1 (convergence): for compact convex sets, the iterates of alternating
projections converge to a pair of minimal distance. -/
theorem pocs_convergence : POCSConvergence := Proof.pocs_convergence

/-- Proposition 2.1 (intersecting sets): `‖x_T - y_T‖² ≤ ‖y₀ - z‖²/T` for `z ∈ P ∩ Q`. -/
theorem pocs_intersect : POCSIntersect := Proof.pocs_intersect

/-- One round of ALM: the Frank–Wolfe recursion for `‖x - y‖²` with curvature `(D_P + D_Q)²`. -/
theorem one_round : OneRound := Proof.one_round

/-- Proposition 4.1 (primal bound): `‖x_t - y_t‖² ≤ dist(P, Q)² + 4(D_P + D_Q)²/(t + 2)`, and the
midpoint is within `‖x_t - y_t‖/2` of both sets. -/
theorem alm_rate : ALMRate := Proof.alm_rate

/-- Proposition 4.1 (dual gap): some `1 ≤ τ ≤ T` has gap at most `6.75 (D_P + D_Q)²/(T + 2)`. -/
theorem alm_gap_rate : ALMGapRate := Proof.alm_gap_rate

/-- Corollary 4.3: certifying `P ∩ Q = ∅` from the primal bound. -/
theorem certify_disjoint : CertifyDisjoint := Proof.certify_disjoint

/-- Corollary 4.4: a separating certificate without knowledge of the diameters. -/
theorem certify_separation : CertifySeparation := Proof.certify_separation

/-- Observation 4.6: close hulls of vertex sets of two polytopes intersect. -/
theorem vertex_separation : VertexSeparation := Proof.vertex_separation

/-- Remark 4.7: once `‖x_t - y_t‖ < ε_{PQ}`, the hulls of the answers of the oracles intersect. -/
theorem exact_recovery : ExactRecovery := Proof.exact_recovery
-- DOCS_END_MAIN

end Lemmata.AltLinMin
