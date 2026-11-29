module

public import Lemmata.NesterovExactRate.NAGRelativeFIRMultiplier

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Finite real linear relations and causal delays of the canonical L2 Fourier
representatives, derived from all integer coefficients rather than pointwise series. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis SourceFourier
local instance linear_period_pos : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem circle_synthesis_linear_relation {ι : Type*} [Fintype ι] {d : ℕ}
    (u : ι → Seq d) (hu : ∀ j, InL2 (u j)) (a : ι → ℝ)
    (h : ∀ n i, ∑ j, a j*u j n i = 0) (i : Fin d) :
    ∑ j, (a j : ℂ) • circleSynthesis (hu j) i = 0 := by
  have hc (k : ℤ) : (∑ j, (a j : ℂ)*zeroExtend (u j) k i) = 0 := by
    by_cases hk : 0 ≤ k
    · simp only [zeroExtend, ite_eq_left hk]
      exact_mod_cast h k.toNat i
    · simp only [zeroExtend, ite_eq_right hk, mul_zero, Finset.sum_const_zero]
  apply (fourierBasis (T := 2*Real.pi)).repr.injective
  ext k
  simp only [map_sum, map_smul, map_zero, circleSynthesis,
    LinearIsometryEquiv.apply_symm_apply, lp.coeFn_sum, lp.coeFn_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coefficientVector, lp.coeFn_zero,
    Pi.zero_apply]
  exact hc (-k)

theorem canonical_linear_relation {ι : Type*} [Fintype ι] {d : ℕ}
    (u : ι → Seq d) (hu : ∀ j, InL2 (u j)) (a : ι → ℝ)
    (h : ∀ n i, ∑ j, a j*u j n i = 0) (i : Fin d) :
    ∀ᵐ θ ∂angularMeasure, ∑ j, (a j : ℂ)*canonicalFourier (hu j) θ i = 0 := by
  have he := circle_synthesis_linear_relation u hu a h i
  have hc : ∀ᵐ x ∂(AddCircle.haarAddCircle (T := 2*Real.pi)),
      ∑ j, (a j : ℂ)*circleSynthesis (hu j) i x = 0 := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun j ↦ (a j : ℂ) • circleSynthesis (hu j) i),
      ae_all_iff.mpr (fun j ↦ Lp.coeFn_smul (a j : ℂ) (circleSynthesis (hu j) i)),
      Lp.coeFn_zero ℂ 2 (AddCircle.haarAddCircle (T := 2*Real.pi))] with x hx hm hz
    rw [he] at hx
    simpa only [hz, Finset.sum_apply, Pi.smul_apply, hm, smul_eq_mul,
      Pi.zero_apply] using hx.symm
  exact angular_measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually hc

theorem canonical_delay_ae {d : ℕ} (u : Seq d) (hu : InL2 u) (l : ℕ) (i : Fin d) :
    ∀ᵐ θ ∂angularMeasure, canonicalFourier (delay_l2 u hu l) θ i =
      (circlePoint θ)⁻¹^l*canonicalFourier hu θ i := by
  have h := angular_measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually
    (circle_delay_ae u hu l i)
  simpa only [canonicalFourier, fourier_circle, zpow_neg, zpow_natCast, inv_pow] using h

end NAGRelative

end

end Lemmata.NesterovExactRate
