module

public import Lemmata.FWPivoting.Examples
public import Lemmata.FWPivoting.Weighted
public import Lemmata.FWPivoting.BPCG

@[expose] public section

/-!
# The pivoting framework

The pivoting meta algorithm of Wirth, Besançon and Pokutta keeps the active set of
Frank–Wolfe-type algorithms at most as large as Carathéodory's theorem requires, through one
simplex pivot per new vertex. Proposition 4.1 and Theorem 4.2 are stated in corrected form, with
counterexamples to the printed pivot weights and to the inclusion of the active set in the support;
the active set identification of the blended pairwise algorithm over the simplex completes the
picture. States and updates are weighted active sets of the core, and the identification applies to
the runs of blended pairwise conditional gradients of the BPCG entry.
-/

namespace Lemmata.FWPivoting

-- DOCS_BEGIN_MAIN
/-- Theorem 4.2, Properties 1 and 3: states are weighted active sets with positive weights. -/
theorem state_representation : StateRepresentation := Proof.state_representation

/-- The update of the underlying algorithm is a weighted active set with positive weights. -/
theorem update_weighted : UpdateWeighted := Proof.update_weighted

/-- Proposition 4.1 for updates without a new point. -/
theorem cleanup_no_new_point : CleanupNoNewPoint := Proof.cleanup_no_new_point

/-- Proposition 4.1 (corrected) for updates with a new point. -/
theorem cleanup_new_point : CleanupNewPoint := Proof.cleanup_new_point

/-- The pivot data always exist. -/
theorem pivot_exists : PivotExists := Proof.pivot_exists

/-- Theorem 4.2 (corrected): runs keep a state and at most `n + 1` active points. -/
theorem pm_properties : PMProperties := Proof.pm_properties

/-- Runs whose updates use points of `V` keep weighted active sets over `V`. -/
theorem pm_weighted_states : PMWeightedStates := Proof.pm_weighted_states

/-- Theorem 5.1 and Corollary 5.2: the active points are affinely independent. -/
theorem active_set_dimension : ActiveSetDimension := Proof.active_set_dimension

/-- Section 3.1: a pairwise update is an away update followed by a Frank–Wolfe update. -/
theorem pairwise_decomposition : PairwiseDecomposition := Proof.pairwise_decomposition

/-- The pivot weights as printed in Algorithm 5 do not represent the new point. -/
theorem paper_pivot_fails : PaperPivotFails := Proof.paper_pivot_fails

/-- The active set need not stay in the support of the update. -/
theorem active_set_leaves_support : ActiveSetLeavesSupport := Proof.active_set_leaves_support

/-- Lemma 9.1: the step choice of BPFW in terms of multipliers. -/
theorem step_multipliers : StepMultipliers := Proof.step_multipliers

/-- Lemma 3.1 of Bomze, Rinaldi and Zeffiro: the multipliers move by at most
`‖x - x⋆‖₁ (L + δ/2)`. -/
theorem multiplier_perturbation : MultiplierPerturbation := Proof.multiplier_perturbation

/-- Lemma 9.2: bounds on the multipliers near a stationary point. -/
theorem multiplier_bounds : MultiplierBounds := Proof.multiplier_bounds

/-- Theorem 9.3: near a stationary point, every BPFW iteration drops a coordinate of `J`. -/
theorem bpfw_identification : BPFWIdentification := Proof.bpfw_identification

/-- Over the simplex, every BPCG step is a BPFW step: exact line search satisfies Assumption 1. -/
theorem bpcg_step_is_bpfw_step : BPCGStepIsBPFWStep := Proof.bpcg_step_is_bpfw_step

/-- Theorem 9.3 for the runs of BPCG over the simplex (Algorithm 7 with line search). -/
theorem bpcg_identification : BPCGIdentification := Proof.bpcg_identification
-- DOCS_END_MAIN

end Lemmata.FWPivoting
