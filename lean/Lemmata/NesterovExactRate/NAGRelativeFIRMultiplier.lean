module

public import Lemmata.NesterovExactRate.NAGRelativeFIRFourier

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Complete saved FIR multiplier producer. The soft IQC uses the proved
finite-Fourier limit and absolute time summability, not prefix signs alone. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis SourceFourier
local instance multiplier_period_pos : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def canonicalFourier {d : ℕ} {u : Seq d} (hu : InL2 u) : ℝ → CVector d :=
  fun θ i ↦ circleSynthesis hu i (θ : AddCircle (2*Real.pi))

/-- The specific canonical transform has every clause of the frozen representation. -/
theorem canonical_fourier_represents {d : ℕ} {u : Seq d} (hu : InL2 u) :
    Represents u (canonicalFourier hu) := by
  have hm (i : Fin d) : MemLp (fun θ ↦ canonicalFourier hu θ i) 2 angularMeasure :=
    (Lp.memLp (circleSynthesis hu i)).comp_measurePreserving angular_measurePreserving
  refine ⟨(fun i ↦ (hm i).aestronglyMeasurable), hm, circleTruncation_mse hu, ?_, ?_⟩
  · intro n i
    rw [← neg_neg n, ← circleSynthesis_coeff hu i (-n)]
    rw [fourierCoeff, ← angular_integral_circle]
    simp only [neg_neg, fourier_circle, smul_eq_mul, canonicalFourier, mul_comm]
  · rw [integral_finsetSum _ (fun i _ ↦ (hm i).integrable_norm_pow (by decide))]
    have hi (i : Fin d) : (∫ θ, ‖canonicalFourier hu θ i‖^2 ∂angularMeasure) =
        ∑' n, (u n i)^2 := by
      change (∫ θ, ‖circleSynthesis hu i (θ : AddCircle (2*Real.pi))‖^2
        ∂angularMeasure) = _
      rw [angular_integral_circle (fun x ↦ ‖circleSynthesis hu i x‖^2),
        ← tsum_sq_fourierCoeff]
      simp_rw [circleSynthesis_coeff]
      exact (zeroExtend_norm_hasSum hu i).tsum_eq
    simp_rw [hi]
    exact (Summable.tsum_finsetSum (s := Finset.univ)
      (fun i _ ↦ coord_summable hu i)).symm

theorem weighted_fourier_hasSum (s q : ℝ) (S : SeparatorData) {d : ℕ}
    (u w : Seq d) (hu : InL2 u) (hw : InL2 w) :
    HasSum (weightedSupply s q S u w)
      (sourceSupply (multiplier s q S d) (canonicalFourier hu) (canonicalFourier hw)) := by
  have hc (γ : S.cycles) := cycle_fourier_hasSum s q γ.val u w hu hw
  have ht := hasSum_sum (s := Finset.univ) fun γ _ ↦ (hc γ).2.mul_left (S.weight γ)
  convert! ht using 1
  simp only [sourceSupply, multiplier_frequency_supply]
  calc
    _ = ∫ x : AddCircle (2*Real.pi), ∑ γ : S.cycles,
        S.weight γ*frequencySupply s q γ.val (fourier 1 x)
          (fun i ↦ circleSynthesis hu i x) (fun i ↦ circleSynthesis hw i x)
          ∂AddCircle.haarAddCircle := by
      rw [← angular_integral_circle]
      simp only [fourier_circle, zpow_one]
      rfl
    _ = _ := by
      rw [integral_finsetSum _ (fun γ _ ↦ (hc γ).1.const_mul (S.weight γ))]
      simp only [integral_const_mul]

theorem weighted_fourier_prefix_limit (s q : ℝ) (S : SeparatorData) {d : ℕ}
    (u w : Seq d) (hu : InL2 u) (hw : InL2 w) :
    Tendsto (prefixSupply (multiplier s q S d) u w) atTop
      (nhds (∑' k, weightedSupply s q S u w k)) := by
  have hi := source_supply_identification d (multiplier s q S d)
    (multiplier_admissible s q S d) u w hu hw (canonicalFourier hu) (canonicalFourier hw)
    (canonical_fourier_represents hu) (canonical_fourier_represents hw)
  simpa only [← (weighted_fourier_hasSum s q S u w hu hw).tsum_eq] using hi.2

/-- All clauses of the unchanged saved FIR/soft-IQC contract. -/
theorem finite_delay_cycle_multiplier : FocusedUpper.finite_delay_cycle_multiplier := by
  intro s hs q hq S hS
  refine ⟨(multiplier_entry_bound s q S).1, ?_, ?_⟩
  · intro d
    refine ⟨multiplier_admissible s q S d, (multiplier_entry_bound s q S).2 d,
      multiplier_frequency_supply s q S, fir_supply_eq_local s q,
      fir_rows_prefix_eq q, ?_⟩
    intro u w hu hw
    exact ⟨weighted_supply_summable_abs s q S u w hu hw,
      weighted_fourier_prefix_limit s q S u w hu hw⟩
  · intro a tau hτ
    have hh := actual_finite_hard_supply s q hs hq S hS a tau hτ
    refine ⟨hh, ?_⟩
    intro u hu hw
    refine ⟨∑' k, weightedSupply s q S u (scaled tau (centeredScaledGradient a q) u) k,
      ?_, weighted_fourier_prefix_limit s q S u _ hu hw⟩
    have ht := (weighted_supply_summable_abs s q S u _ hu hw).of_abs.hasSum.tendsto_sum_nat
    exact ge_of_tendsto ht (Filter.Eventually.of_forall (hh u))

end NAGRelative

end

end Lemmata.NesterovExactRate
