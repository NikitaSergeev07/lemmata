module

public import Lemmata.NesterovExactRate.NAGRelativeResponseFourier
public import Lemmata.NesterovExactRate.NAGRelativeTensorPerformance

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Integration of the quantitative FDI and actual soft IQC gives a loop gain
under explicit L2 forcing and internal-signal hypotheses. No stability theorem
is used to supply those hypotheses, and no finite truncation is a feedback loop. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis SourceFourier

theorem total_energy_nonneg {d : ℕ} (u : Seq d) : 0 ≤ totalEnergy u :=
  tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem prefix_energy_le_total {d : ℕ} (u : Seq d) (hu : InL2 u) (N : ℕ) :
    energy u N ≤ totalEnergy u :=
  hu.sum_le_tsum _ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem canonical_energy_integrable {d : ℕ} {u : Seq d} (hu : InL2 u) :
    Integrable (fun θ ↦ ∑ i, ‖canonicalFourier hu θ i‖^2) angularMeasure :=
  integrable_finsetSum _ fun i _ ↦
    ((canonical_fourier_represents hu).2.1 i).integrable_norm_pow (by decide)

theorem actual_soft_supply (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (S : SeparatorData) (hS : ∀ γ, 0 ≤ S.weight γ) (a : Instance (s^2))
    (v w : Seq a.d) (hv : InL2 v) (hw : InL2 w)
    (heq : w = centeredScaledGradient a q v) :
    Integrable (fun θ ↦ quadraticForm (multiplier s q S a.d) (circlePoint θ)
      (canonicalFourier hv θ) (canonicalFourier hw θ)) angularMeasure ∧
      0 ≤ sourceSupply (multiplier s q S a.d) (canonicalFourier hv) (canonicalFourier hw) := by
  have hscale : scaled 1 (centeredScaledGradient a q) = centeredScaledGradient a q := by
    funext u n i
    simp only [scaled, one_mul]
  have hi : SatisfiesIQC (centeredScaledGradient a q) (multiplier s q S a.d) := by
    simpa only [hscale] using
      ((finite_delay_cycle_multiplier s hs q hq S hS).2.2 a 1 (by constructor <;> norm_num)).2
  have hf := source_supply_identification a.d (multiplier s q S a.d)
    (multiplier_admissible s q S a.d) v w hv hw
    (canonicalFourier hv) (canonicalFourier hw)
    (canonical_fourier_represents hv) (canonical_fourier_represents hw)
  obtain ⟨value, hvalue, hlim⟩ := hi v hv (heq ▸ hw)
  have hlim' : Tendsto (prefixSupply (multiplier s q S a.d) v w) atTop (nhds value) := by
    change Tendsto (fun N ↦ prefixSupply (multiplier s q S a.d) v w N) atTop (nhds value)
    simpa only [prefixSupply, heq] using hlim
  exact ⟨hf.1, (tendsto_nhds_unique hlim' hf.2) ▸ hvalue⟩

theorem integrated_performance_bound (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (hq1 : q < 1) (S : SeparatorData) (hS : Separates s q S)
    (G : StableRationalKernel) (hG : KernelMatches s q G) {d : ℕ}
    (v w e : Seq d) (hv : InL2 v) (hw : InL2 w) (he : InL2 e)
    (h : ∀ n i, v n i = response G w n i+e n i) :
    sourceSupply (multiplier s q S d) (canonicalFourier hv) (canonicalFourier hw)+
        alpha s q S*(totalEnergy v+totalEnergy w) ≤
      -strictMargin s q S/4*totalEnergy w+gamma s q S*totalEnergy e := by
  have hf := tensor_identity_dimension_free_bound s hs q hq hgap hq1 S hS G hG
  have hi := source_supply_identification d (multiplier s q S d)
    (multiplier_admissible s q S d) v w hv hw
    (canonicalFourier hv) (canonicalFourier hw)
    (canonical_fourier_represents hv) (canonical_fourier_represents hw)
  have hve := canonical_energy_integrable hv
  have hwe := canonical_energy_integrable hw
  have hee := canonical_energy_integrable he
  have hpoint : ∀ᵐ θ ∂angularMeasure,
      quadraticForm (multiplier s q S d) (circlePoint θ)
          (canonicalFourier hv θ) (canonicalFourier hw θ)+
        alpha s q S*((∑ i, ‖canonicalFourier hv θ i‖^2)+
          ∑ i, ‖canonicalFourier hw θ i‖^2) ≤
      -strictMargin s q S/4*(∑ i, ‖canonicalFourier hw θ i‖^2)+
        gamma s q S*(∑ i, ‖canonicalFourier he θ i‖^2) := by
    filter_upwards [ae_all_iff.mpr
      (fun i ↦ forced_fourier_equation s q hs hq hgap G hG v w e hv hw he h i)] with θ hθ
    have hx : canonicalFourier hv θ =
        fun i ↦ transfer G (circlePoint θ)*canonicalFourier hw θ i+canonicalFourier he θ i :=
      funext hθ
    rw [← Finset.sum_add_distrib, hx]
    exact ((hf.2.2 d (circlePoint θ) (circlePoint_norm θ)
      (canonicalFourier hv θ) (canonicalFourier hw θ)).2 (canonicalFourier he θ))
  have hl := hi.1.add ((hve.add hwe).const_mul (alpha s q S))
  have hr := (hwe.const_mul (-strictMargin s q S/4)).add (hee.const_mul (gamma s q S))
  have hb := integral_mono_ae hl hr hpoint
  have hleft := integral_add hi.1 ((hve.add hwe).const_mul (alpha s q S))
  have hsum := integral_add hve hwe
  simp only [Pi.add_apply] at hleft hsum
  simp only [Pi.add_apply, hleft,
    integral_add (hwe.const_mul (-strictMargin s q S/4)) (hee.const_mul (gamma s q S)),
    integral_const_mul, hsum,
    (canonical_fourier_represents hv).2.2.2.2,
    (canonical_fourier_represents hw).2.2.2.2,
    (canonical_fourier_represents he).2.2.2.2] at hb
  exact hb

/-- The exact saved loop gain retains every forcing and internal L2 antecedent. -/
theorem parseval_loop_gain : FocusedUpper.parseval_loop_gain := by
  intro s hs q hq hgap hq1 S hS G hG
  have hc := performance_constants_positive s q hs hq hgap S hS
  have hδ := (frequency_constants_positive s q hs hq hgap S hS).2.1
  refine ⟨hc.1, hc.2.2, ?_⟩
  intro a e v w he hv hw hfb
  have hwv : w = centeredScaledGradient a q v := by
    funext n i
    simpa only [add_zero] using hfb.2 n i
  have hsoft := actual_soft_supply s q hs hq S hS.1 a v w hv hw hwv
  have hb := integrated_performance_bound s q hs hq hgap hq1 S hS G hG v w e hv hw he hfb.1
  have ht : alpha s q S*(totalEnergy v+totalEnergy w) ≤ gamma s q S*totalEnergy e := by
    nlinarith [mul_nonneg hδ.le (total_energy_nonneg w)]
  refine ⟨ht, ?_⟩
  intro N
  calc
    energy v N+energy w N ≤ totalEnergy v+totalEnergy w :=
      add_le_add (prefix_energy_le_total v hv N) (prefix_energy_le_total w hw N)
    _ ≤ (gamma s q S/alpha s q S)*totalEnergy e := by
      rw [show (gamma s q S/alpha s q S)*totalEnergy e =
        (gamma s q S*totalEnergy e)/alpha s q S by ring]
      exact (le_div_iff₀ hc.1).mpr (by nlinarith [ht])

end NAGRelative

end

end Lemmata.NesterovExactRate
