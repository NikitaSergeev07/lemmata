module

public import Lemmata.NesterovExactRate.NAGExact
public import Lemmata.NesterovExactRate.NAGRelativeFiniteSeparation
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Actual probability/cycle application slice. The only remaining mathematical
premise at the separator endpoint is infeasibility of all cycle moments; D02,
not an external field, must produce it from failure of the all-lag predicate. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace NAGRelative

def cycleCost (s q : ℝ) (n : ℕ) (v : Fin (n+1) → ℕ) (θ : Angle) : ℝ :=
  ∑ k : Fin (n+1), edge s q (v k) (v (k+1)) θ

def cycleMoment (s q : ℝ) (γ : Cycle) (ν : ProbabilityMeasure Angle) : ℝ :=
  ∫ θ, cycleCost s q γ.1 γ.2 θ ∂(ν : Measure Angle)

def diracProbability (θ : Angle) : ProbabilityMeasure Angle :=
  ⟨Measure.dirac θ, Measure.dirac.isProbabilityMeasure⟩

def probability_mix (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (ν η : ProbabilityMeasure Angle) : ProbabilityMeasure Angle :=
  ⟨ENNReal.ofReal a • (ν : Measure Angle) + ENNReal.ofReal (1-a) • (η : Measure Angle),
    ⟨by
      simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add ha (sub_nonneg.mpr ha1)]
      simp⟩⟩

theorem integral_probability_mix (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (ν η : ProbabilityMeasure Angle) (f : Angle → ℝ) (hf : Continuous f) :
    (∫ θ, f θ ∂(probability_mix a ha ha1 ν η : Measure Angle)) =
      a * (∫ θ, f θ ∂(ν : Measure Angle)) +
      (1-a) * (∫ θ, f θ ∂(η : Measure Angle)) := by
  change (∫ θ, f θ ∂(ENNReal.ofReal a • (ν : Measure Angle) +
    ENNReal.ofReal (1-a) • (η : Measure Angle))) = _
  rw [integral_add_measure
    ((hf.integrable_of_hasCompactSupport (μ := (ν : Measure Angle)) (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top)
    ((hf.integrable_of_hasCompactSupport (μ := (η : Measure Angle)) (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha1)]

theorem continuous_z (q : ℝ) : Continuous (z q) := by
  unfold z
  fun_prop

theorem z_ne_zero {q : ℝ} (hq : 0 < q) (θ : Angle) : z q θ ≠ 0 := by
  unfold z
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hq)))
    (Complex.exp_ne_zero _)

theorem continuous_edge (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (i j : ℕ) :
    Continuous (edge s q i j) := by
  have hz := continuous_z q
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hd : Continuous (fun θ : Angle ↦ nagIterateCoefficient (s : ℂ) (z q θ)) := by
    unfold nagIterateCoefficient
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro θ
      exact mul_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ (z_ne_zero hq θ))
  unfold edge
  fun_prop

theorem continuous_cycleCost (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (_hq1 : q < 1)
    (γ : Cycle) : Continuous (cycleCost s q γ.1 γ.2) := by
  unfold cycleCost
  exact continuous_finsetSum _ fun k _ ↦ continuous_edge s q hs hq _ _

theorem continuous_cycleMoment (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (hq1 : q < 1)
    (γ : Cycle) : Continuous (cycleMoment s q γ) := by
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨cycleCost s q γ.1 γ.2, continuous_cycleCost s q hs hq hq1 γ⟩ : C(Angle, ℝ))

theorem convex_finite_cycle_moment_image (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hq1 : q < 1) (t : Finset Cycle) :
    Convex ℝ ((fun ν : ProbabilityMeasure Angle ↦ fun γ : t ↦ cycleMoment s q γ ν) ''
      Set.univ) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨ν, _, rfl⟩ := hx
  obtain ⟨η, _, rfl⟩ := hy
  have ha1 : a ≤ 1 := by linarith
  refine ⟨probability_mix a ha ha1 ν η, mem_univ _, ?_⟩
  ext γ
  change cycleMoment s q γ (probability_mix a ha ha1 ν η) =
    a * cycleMoment s q γ ν + b * cycleMoment s q γ η
  unfold cycleMoment
  rw [integral_probability_mix a ha ha1 ν η _ (continuous_cycleCost s q hs hq hq1 γ)]
  congr 1
  congr 1
  linarith

theorem cycleMoment_dirac (s q : ℝ) (_hs : 1 < s) (_hq : 0 < q) (_hq1 : q < 1)
    (γ : Cycle) (θ : Angle) :
    cycleMoment s q γ (diracProbability θ) = cycleCost s q γ.1 γ.2 θ := by
  simp [cycleMoment, diracProbability]

/-- Compactness and finite separation applied to the angular probability measures. -/
theorem cycle_infeasible_has_finite_separator (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hq1 : q < 1)
    (hinfeasible : ¬ ∃ ν : ProbabilityMeasure Angle, ∀ γ : Cycle, 0 ≤ cycleMoment s q γ ν) :
    ∃ t : Finset Cycle, ∃ w : t → ℝ, ∃ ε : ℝ, (∀ γ, 0 ≤ w γ) ∧ 0 < ε ∧
      ∀ θ : Angle, (∑ γ : t, w γ * cycleCost s q γ.val.1 γ.val.2 θ) ≤ -ε := by
  have hn : (Set.univ : Set (ProbabilityMeasure Angle)).Nonempty :=
    ⟨diracProbability ⟨0, le_rfl, Real.pi_pos.le⟩, mem_univ _⟩
  obtain ⟨t, w, ε, hw, he, hsep⟩ := DeltaProbe.finite_strict_separator Set.univ
    isCompact_univ hn (cycleMoment s q)
    (continuous_cycleMoment s q hs hq hq1)
    (convex_finite_cycle_moment_image s q hs hq hq1) (by simpa using hinfeasible)
  refine ⟨t, w, ε, hw, he, ?_⟩
  intro θ
  simpa only [cycleMoment_dirac s q hs hq hq1] using hsep (diracProbability θ) (mem_univ _)

end NAGRelative

end

end Lemmata.NesterovExactRate
