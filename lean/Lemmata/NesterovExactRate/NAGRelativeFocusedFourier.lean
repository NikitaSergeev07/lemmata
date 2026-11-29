module

public import Lemmata.NesterovExactRate.NAGRelativeSourceFourier
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Generic angular-measure bridges.  Frozen signal and source contracts are unchanged. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate
namespace NAGRelative.SourceFourier
open SignalAnalysis

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem angular_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ θ, f θ ∂angularMeasure) =
      (1 / (2 * Real.pi)) • ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  rw [angularMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by positivity)]

theorem angular_measurePreserving :
    MeasurePreserving (fun θ : ℝ ↦ (θ : AddCircle (2 * Real.pi)))
      angularMeasure AddCircle.haarAddCircle := by
  have h := (AddCircle.measurePreserving_mk (2 * Real.pi) 0).smul_measure
    (ENNReal.ofReal (1 / (2 * Real.pi)))
  have hn : ENNReal.ofReal (1 / (2 * Real.pi)) •
      (volume : Measure (AddCircle (2 * Real.pi))) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * Real.pi)),
      one_div_mul_cancel (by positivity : 2 * Real.pi ≠ 0), ENNReal.ofReal_one, one_smul]
  rw [hn] at h
  simpa only [zero_add, angularMeasure] using h

instance angular_probability : IsProbabilityMeasure angularMeasure := by
  apply (Measure.isProbabilityMeasure_map_iff angular_measurePreserving.aemeasurable).mp
  rw [angular_measurePreserving.map_eq]
  infer_instance

theorem circlePoint_norm (θ : ℝ) : ‖circlePoint θ‖ = 1 := by
  simp [circlePoint, Complex.norm_exp]

theorem continuous_circlePoint : Continuous circlePoint := by
  unfold circlePoint
  fun_prop

theorem fourier_circle (n : ℤ) (θ : ℝ) :
    fourier n (θ : AddCircle (2 * Real.pi)) = circlePoint θ ^ n := by
  rw [fourier_coe_apply, circlePoint, ← Complex.exp_int_mul]
  congr 1
  push_cast
  field_simp

theorem fourier_circle_neg_nat (n : ℕ) (θ : ℝ) :
    fourier (-(n : ℤ)) (θ : AddCircle (2 * Real.pi)) = circlePoint (-θ) ^ n := by
  rw [fourier_coe_apply, circlePoint, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem prefixSupply_eq_angular {d : ℕ} (Pi : Multiplier d) (u w : Signal d) (N : ℕ) :
    prefixSupply Pi u w N =
    ∫ θ, quadraticForm Pi (circlePoint θ) (fourierPolynomial u N θ)
      (fourierPolynomial w N θ) ∂angularMeasure := by
  rw [angular_integral]
  rfl

theorem represents_dim_zero (u : Signal 0) (F : ℝ → CVector 0) : Represents u F := by
  refine ⟨(fun i ↦ Fin.elim0 i), (fun i ↦ Fin.elim0 i),
    (fun i ↦ Fin.elim0 i), (fun _ i ↦ Fin.elim0 i), ?_⟩
  simp

theorem l2_integral_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  have h := congr_arg RCLike.re (@L2.inner_def α ℂ ℂ _ _ μ _ _ f f)
  rw [← integral_re (L2.integrable_inner f f)] at h
  simpa only [← norm_sq_eq_re_inner] using h.symm

theorem toLp_integral_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  rw [← l2_integral_norm_sq]
  exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun z : ℂ ↦ ‖z‖ ^ 2)).symm

end NAGRelative.SourceFourier

end

end Lemmata.NesterovExactRate
