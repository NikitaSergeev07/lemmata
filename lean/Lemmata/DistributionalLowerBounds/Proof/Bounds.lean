module

public import Lemmata.DistributionalLowerBounds.Proof.Model
public import Lemmata.DistributionalLowerBounds.Proof.OriginalModel

@[expose] public section

/-!
# The main bounds in the vocabulary of the core

The restated bounds follow from the endpoints of the original model: a selection of minimizers is
the minimizer `x⋆_π`, membership of the returned point in `S̃_π` is the feasibility predicate of
the model, the gap `f̃(x) - f̃(x⋆_π)` is the loss of the model, and `c L D²/(T + 1)²` is its
threshold.
-/

namespace Lemmata.DistributionalLowerBounds

open MeasureTheory Lemmata.FrankWolfe

namespace Proof

open DeterministicAdaptiveStrategy

variable {T : ℕ}

/-- A minimizer of `f̃` over `S̃_π` is `x⋆_π`. -/
theorem eq_hardMinimizer {L alpha : ℝ} (hL : 0 < L) (ha : 0 < alpha)
    {π : Equiv.Perm (Fin (dim T))} {x : Space T}
    (hx : x ∈ minimizers (hardSet T alpha π) (hardObjective T L alpha)) :
    x = hardMinimizer T alpha π := by
  rw [((hard_optimum T L alpha hL ha).2.2 π π).1] at hx
  exact hx

/-- The gap of the returned point is the loss of the model. -/
theorem gap_eq_fullFinalGap {L alpha : ℝ} (ha : 0 < alpha) (s : FullFamilyStrategy (dim T))
    (r : StopRule (PairedQuery (dim T) × PairedAnswer (dim T))) (π : Equiv.Perm (Fin (dim T))) :
    hardObjective T L alpha
        (WithLp.toLp 2 (s.stoppedRun r (recordedOracle (hardOracle T L alpha)) π)) -
      hardObjective T L alpha (hardMinimizer T alpha π) =
      fullFinalGap s r (hardRho T) L alpha π := by
  rw [hardObjective_eq_coord ha.ne', hardObjective_eq_coord ha.ne']
  simp only [fullFinalGap, scaledFamilyLoss, hardFamilyLoss, hardMinimizer, hardOracle,
    WithLp.ofLp_toLp, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  ring

/-- The threshold `c L D²/(T + 1)²` of the model. -/
theorem threshold_eq {L alpha : ℝ} (ha : 0 < alpha) :
    sharpConstant * L * hardDiam T alpha ^ 2 / (T + 1 : ℝ) ^ 2 = scaledThreshold T L alpha := by
  rw [scaledThreshold_eq_diameter T L alpha ha (Equiv.refl _),
    ← (hard_sets T alpha ha (Equiv.refl _)).2.2.2]
  rfl

theorem main_bounds : MainBounds := by
  intro Seed _ μ _ T L alpha hL ha s r hs hBudget hFeas xStar hxStar
  have hx : ∀ π, xStar π = hardMinimizer T alpha π := fun π => eq_hardMinimizer hL ha (hxStar π)
  have hfeas : ∀ seed π, ScaledFeasible alpha π ((s seed).stoppedRun (r seed)
      (recordedOracle (hardOracle T L alpha)) π) :=
    fun seed π => (toLp_mem_hardSet_iff _).1 (hFeas seed π)
  have h := original_model_lower_bounds μ T L alpha hL ha s r hs hBudget hfeas (Equiv.refl _)
  dsimp only at h ⊢
  simp only [hx, gap_eq_fullFinalGap ha]
  rw [threshold_eq ha, scaledThreshold_eq_diameter T L alpha ha (Equiv.refl _)]
  exact h

theorem fixed_bounds : FixedInstanceBounds := by
  intro Seed _ μ _ T L alpha hL ha s r hs hBudget hFeas xStar hxStar
  have hx : ∀ π, xStar π = hardMinimizer T alpha π := fun π => eq_hardMinimizer hL ha (hxStar π)
  have hfeas : ∀ seed π, ScaledFeasible alpha π ((s seed).stoppedRun (r seed)
      (recordedOracle (hardOracle T L alpha)) π) :=
    fun seed π => (toLp_mem_hardSet_iff _).1 (hFeas seed π)
  have h := original_model_fixed_instances μ T L alpha hL ha s r hs hBudget hfeas
  dsimp only
  simp only [hx, gap_eq_fullFinalGap ha, threshold_eq ha]
  exact h

theorem stopping_bound : StoppingTailBound := by
  intro Seed _ μ _ T L alpha hL ha s r hs hFeas xStar hxStar eta
  have hx : ∀ π, xStar π = hardMinimizer T alpha π := fun π => eq_hardMinimizer hL ha (hxStar π)
  have hfeas : ∀ seed π, ScaledFeasible alpha π ((s seed).stoppedRun (r seed)
      (recordedOracle (hardOracle T L alpha)) π) :=
    fun seed π => (toLp_mem_hardSet_iff _).1 (hFeas seed π)
  dsimp only
  simp only [hx, gap_eq_fullFinalGap ha, threshold_eq ha]
  exact original_model_stopping_tail μ T L alpha hL ha s r hs hfeas eta

end Proof

end Lemmata.DistributionalLowerBounds
