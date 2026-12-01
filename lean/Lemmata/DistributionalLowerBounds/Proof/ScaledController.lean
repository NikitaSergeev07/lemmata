module

public import Lemmata.DistributionalLowerBounds.Proof.UnconditionalController
public import Lemmata.DistributionalLowerBounds.Proof.ControllerTransport
public import Lemmata.DistributionalLowerBounds.Proof.Scaling

@[expose] public section

/-!
# Actual positive-rescaling simulation and the general fixed-budget bound

Directions are unchanged; objective points are multiplied by alpha. Returned
values, gradients, and atoms are multiplied by L/alpha², L/alpha, and 1/alpha.
The simulated base controller outputs alpha times the original output.
-/
namespace Lemmata.DistributionalLowerBounds.Proof
open MeasureTheory

noncomputable def scaleQuery {d : ℕ} (alpha : ℝ) (q : PairedQuery d) : PairedQuery d :=
  (alpha • q.1, q.2)

noncomputable def scaleAnswer {d : ℕ} (L alpha : ℝ) (a : PairedAnswer d) : PairedAnswer d :=
  (L/alpha^2*a.1, (L/alpha) • a.2.1, alpha⁻¹ • a.2.2)

noncomputable def scaledConcreteOracle (d : ℕ) (rho L alpha : ℝ)
    (π : Equiv.Perm (Fin d)) (q : PairedQuery d) : PairedAnswer d :=
  scaleAnswer L alpha (concreteOracle d rho π (scaleQuery alpha q))

noncomputable def scaledFamilyLoss (d : ℕ) (rho L alpha : ℝ)
    (π : Equiv.Perm (Fin d)) (x : Fin d → ℝ) : ℝ :=
  (L/alpha^2)*hardFamilyLoss d rho π (alpha • x)

lemma scaleQuery_measurable (d : ℕ) (alpha : ℝ) :
    Measurable (scaleQuery (d := d) alpha) := by unfold scaleQuery; fun_prop

lemma scaleAnswer_measurable (d : ℕ) (L alpha : ℝ) :
    Measurable (scaleAnswer (d := d) L alpha) := by unfold scaleAnswer; fun_prop

lemma scaledConcreteOracle_measurable (d : ℕ) (rho L alpha : ℝ)
    (π : Equiv.Perm (Fin d)) : Measurable (scaledConcreteOracle d rho L alpha π) :=
  (scaleAnswer_measurable d L alpha).comp
    ((concreteOracle_measurable d rho π).comp (scaleQuery_measurable d alpha))

lemma scaledFamilyLoss_measurable (d : ℕ) (rho L alpha : ℝ)
    (π : Equiv.Perm (Fin d)) : Measurable (scaledFamilyLoss d rho L alpha π) := by
  unfold scaledFamilyLoss hardFamilyLoss
  have h := (continuous_coordinateObjective d (objectiveCenter rho (hardTopWeight d))).measurable
  exact measurable_const.mul ((h.comp (by fun_prop)).sub measurable_const)

/-- Pointwise feasibility is stated in the original scaled set, not as an
additional transport certificate. -/
def ScaledFeasible {d : ℕ} (alpha : ℝ) (π : Equiv.Perm (Fin d)) (x : Fin d → ℝ) : Prop :=
  coordinateEnergy (permutedHardWeight d π) (alpha • x) ≤ hardC d^2

lemma scaledFeasible_zero {d : ℕ} (alpha : ℝ) (π : Equiv.Perm (Fin d)) :
    ScaledFeasible alpha π 0 := by
  simp only [ScaledFeasible, smul_zero, coordinateEnergy, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
    mul_zero, abs_zero, add_zero, Finset.sum_const_zero]
  positivity

noncomputable def baseSimulation {d : ℕ}
    (s : DeterministicAdaptiveStrategy (PairedQuery d) (PairedAnswer d) (Fin d → ℝ))
    (L alpha : ℝ) := s.transport (scaleQuery alpha) (scaleAnswer L alpha) (fun x => alpha • x)

lemma baseSimulation_run {d : ℕ}
    (s : DeterministicAdaptiveStrategy (PairedQuery d) (PairedAnswer d) (Fin d → ℝ))
    (rho L alpha : ℝ) (π : Equiv.Perm (Fin d)) (T : ℕ) :
    (baseSimulation s L alpha).run (concreteOracle d rho) π T =
      alpha • s.run (scaledConcreteOracle d rho L alpha) π T :=
  s.transport_run _ _ _ _ _ _

lemma baseSimulation_measurable {Seed : Type} [MeasurableSpace Seed] {d T : ℕ}
    {s : Seed → DeterministicAdaptiveStrategy (PairedQuery d) (PairedAnswer d) (Fin d → ℝ)}
    (hs : MeasurableStrategy s T) (L alpha : ℝ) :
    MeasurableStrategy (fun seed => baseSimulation (s seed) L alpha) T :=
  hs.transport _ _ _ (scaleQuery_measurable d alpha) (scaleAnswer_measurable d L alpha)
    (by fun_prop)

noncomputable def scaledThreshold (T : ℕ) (L alpha : ℝ) : ℝ :=
  (L/alpha^2)*(hardC (linearProofDimension T)^2/(768*(linearProofDimension T : ℝ)^2))

theorem scaled_controller_sharp_lower_bounds
    {Seed : Type} [MeasurableSpace Seed] (μ : Measure Seed) [IsProbabilityMeasure μ]
    (T : ℕ) (L alpha : ℝ) (hL : 0 < L) (ha : 0 < alpha)
    (s : Seed → DeterministicAdaptiveStrategy (PairedQuery (linearProofDimension T))
      (PairedAnswer (linearProofDimension T)) (Fin (linearProofDimension T) → ℝ))
    (hs : MeasurableStrategy s T)
    (hFeas : ∀ seed π, ScaledFeasible alpha π
      ((s seed).run (scaledConcreteOracle (linearProofDimension T) (hardRho T) L alpha) π T)) :
    let P := FinitePMF.uniform (Equiv.Perm (Fin (linearProofDimension T)))
    let G := fun seed π => scaledFamilyLoss (linearProofDimension T) (hardRho T) L alpha π
      ((s seed).run (scaledConcreteOracle (linearProofDimension T) (hardRho T) L alpha) π T)
    scaledThreshold T L alpha ≤ P.expect (fun π => ∫ seed, G seed π ∂μ) ∧
    (3 : ℝ)/4 ≤ P.expect (fun π => μ.real {seed | scaledThreshold T L alpha ≤ G seed π}) := by
  dsimp only
  have hk : 0 < L/alpha^2 := by positivity
  have hf : ∀ seed π, coordinateEnergy (permutedHardWeight (linearProofDimension T) π)
      ((baseSimulation (s seed) L alpha).run (concreteOracle _ (hardRho T)) π T) ≤
        hardC (linearProofDimension T)^2 := by
    intro seed π
    simpa only [baseSimulation_run, ScaledFeasible] using hFeas seed π
  have hb := baseFamily_sharp_lower_bounds μ T (fun seed => baseSimulation (s seed) L alpha)
    (baseSimulation_measurable hs L alpha) hf
  simp only [baseSimulation_run] at hb
  constructor
  · simpa only [scaledThreshold, scaledFamilyLoss, integral_const_mul,
      FinitePMF.expect_const_mul] using mul_le_mul_of_nonneg_left hb.1 hk.le
  · simpa only [scaledThreshold, scaledFamilyLoss, mul_le_mul_iff_right₀ hk] using hb.2

lemma concreteHardSet_isBounded (d : ℕ) (π : Equiv.Perm (Fin d)) :
    Bornology.IsBounded (weightedHardSet (hardC d) (permutedHardWeight d π)) := by
  rw [Metric.isBounded_iff]
  refine ⟨2*hardRadius d, ?_⟩
  intro x hx y hy
  calc
    dist x y ≤ ‖x‖+‖y‖ := by simpa [dist_eq_norm] using norm_sub_le x y
    _ ≤ 2*hardRadius d := by
      linarith [concreteHardSet_norm_le_radius π hx, concreteHardSet_norm_le_radius π hy]

lemma scaledThreshold_eq_diameter (T : ℕ) (L alpha : ℝ) (ha : 0 < alpha)
    (π : Equiv.Perm (Fin (linearProofDimension T))) :
    scaledThreshold T L alpha = sharpConstant * L *
      (Metric.diam (scaledSet (weightedHardSet (hardC (linearProofDimension T))
        (permutedHardWeight (linearProofDimension T) π)) alpha))^2/(T+1 : ℝ)^2 := by
  rw [diam_scaledSet ha (concreteHardSet_isBounded _ π)]
  unfold scaledThreshold
  rw [sharp_threshold_eq_diameter T π]
  ring

/-- The coordinate predicate is exactly membership in the scaled Euclidean set. -/
lemma scaledFeasible_iff_mem {d : ℕ} (alpha : ℝ) (π : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ScaledFeasible alpha π (fun i => x i) ↔
      x ∈ scaledSet (weightedHardSet (hardC d) (permutedHardWeight d π)) alpha := by
  exact (mem_weightedHardSet_iff_coordinateEnergy _ _ (alpha • x)).symm

lemma scaledConcreteOracle_zero (d : ℕ) (rho L alpha : ℝ)
    (π : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    (scaledConcreteOracle d rho L alpha π (x, 0)).2.2 = 0 := by
  simp [scaledConcreteOracle, scaleAnswer, scaleQuery, concreteOracle, concreteLMO_zero]

lemma coordinateObjective_eq_norm (d : ℕ) (M : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordinateObjective M (fun i => x i) =
      (1/2 : ℝ)*‖x - WithLp.toLp 2 (fun _ : Fin d => M)‖^2 := by
  simp [coordinateObjective, EuclideanSpace.norm_sq_eq, Finset.mul_sum]

lemma concreteLMO_unique {d : ℕ} (π : Equiv.Perm (Fin d)) (p : Fin d → ℝ)
    (hp : ∃ i, p i ≠ 0) (x : Fin d → ℝ)
    (hx : coordinateEnergy (permutedHardWeight d π) x ≤ hardC d^2)
    (hv : (∑ i, p i*x i) = ∑ i, p i*concreteLMO d π p i) : x = concreteLMO d π p := by
  exact explicitLMO_unique p _ _ (hardC_pos d) (fun i => hardWeight_nonneg d (π i))
    (fun i => by dsimp [permutedRank]; positivity) (permutedHardWeight_sq_rank π) hp hx hv

end Lemmata.DistributionalLowerBounds.Proof
