module

public import Lemmata.NesterovExactRate.NAGRelativeFocusedFourier
public import Mathlib.Algebra.Order.Star.Int

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! One-sided synthesis via the inverse Hilbert-basis isometry, not scalar Parseval alone. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate
namespace NAGRelative.SourceFourier
open SignalAnalysis
local instance existence_period_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem angular_integral_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : AddCircle (2 * Real.pi) → E) :
    (∫ θ, f (θ : AddCircle (2 * Real.pi)) ∂angularMeasure) =
      ∫ x, f x ∂AddCircle.haarAddCircle := by
  rw [angular_integral, AddCircle.integral_haarAddCircle]
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 f]
  simp only [zero_add, one_div]

theorem hasSum_negative_indices {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (hz : ∀ n, 0 < n → f n = 0) :
    HasSum (fun n : ℕ ↦ f (-(n : ℤ))) a ↔ HasSum f a := by
  apply Function.Injective.hasSum_iff
    (g := fun n : ℕ ↦ -(n : ℤ)) (by
      intro a b h
      change -(a : ℤ) = -(b : ℤ) at h
      omega)
  intro n hn
  apply hz
  by_contra h
  apply hn
  refine ⟨(-n).toNat, ?_⟩
  change -((-n).toNat : ℤ) = n
  omega

theorem coord_summable {d : ℕ} {u : Signal d} (hu : InL2 u) (i : Fin d) :
    Summable (fun n ↦ (u n i) ^ 2) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hu
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (u n j)) (Finset.mem_univ i)

theorem zeroExtend_norm_hasSum {d : ℕ} {u : Signal d} (hu : InL2 u) (i : Fin d) :
    HasSum (fun n : ℤ ↦ ‖zeroExtend u (-n) i‖ ^ 2) (∑' n, (u n i) ^ 2) := by
  apply (hasSum_negative_indices (fun n hn ↦ ?_)).mp
  · simpa [zeroExtend, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (coord_summable hu i).hasSum
  · simp only [zeroExtend, ite_eq_right (show ¬0 ≤ -n by omega), norm_zero, zero_pow two_ne_zero]

def coefficientVector {d : ℕ} {u : Signal d} (hu : InL2 u) (i : Fin d) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨fun n ↦ zeroExtend u (-n) i, by
    apply memℓp_gen
    simpa using (zeroExtend_norm_hasSum hu i).summable⟩

def circleSynthesis {d : ℕ} {u : Signal d} (hu : InL2 u) (i : Fin d) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  fourierBasis.repr.symm (coefficientVector hu i)

theorem circleSynthesis_coeff {d : ℕ} {u : Signal d} (hu : InL2 u)
    (i : Fin d) (n : ℤ) : fourierCoeff (circleSynthesis hu i) n = zeroExtend u (-n) i := by
  rw [← fourierBasis_repr, circleSynthesis, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem circleSynthesis_hasSum {d : ℕ} {u : Signal d} (hu : InL2 u) (i : Fin d) :
    HasSum (fun n : ℕ ↦ (u n i : ℂ) •
      (fourierLp 2 (-(n : ℤ)) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))))
      (circleSynthesis hu i) := by
  have h := (fourierBasis (T := 2 * Real.pi)).hasSum_repr_symm (coefficientVector hu i)
  simp only [coe_fourierBasis] at h
  have hz : ∀ n : ℤ, 0 < n → coefficientVector hu i n •
      (fourierLp 2 n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) = 0 := by
    intro n hn
    change zeroExtend u (-n) i • _ = _
    simp only [zeroExtend, ite_eq_right (show ¬0 ≤ -n by omega), zero_smul]
  have hh := (hasSum_negative_indices hz).mpr h
  simpa [coefficientVector, zeroExtend, circleSynthesis] using hh

def circleTruncation {d : ℕ} (u : Signal d) (i : Fin d) (N : ℕ) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  ∑ n ∈ Finset.range N, (u n i : ℂ) • fourierLp 2 (-(n : ℤ))

theorem circleTruncation_ae {d : ℕ} (u : Signal d) (i : Fin d) (N : ℕ) :
    circleTruncation u i N =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ ∑ n ∈ Finset.range N, (u n i : ℂ) * fourier (-(n : ℤ)) x := by
  unfold circleTruncation
  filter_upwards [Lp.coeFn_finsetSum (Finset.range N)
    (fun n ↦ (u n i : ℂ) • (fourierLp 2 (-(n : ℤ)) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)))),
    ae_all_iff.mpr (fun n : ℕ ↦ Lp.coeFn_smul (u n i : ℂ)
      (fourierLp 2 (-(n : ℤ)) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)))),
    ae_all_iff.mpr (fun n : ℕ ↦ coeFn_fourierLp (T := 2 * Real.pi) 2 (-(n : ℤ)))]
    with x hs hm hf
  simpa only [Finset.sum_apply, Pi.smul_apply, hm, hf, smul_eq_mul] using hs

theorem circleTruncation_tendsto {d : ℕ} {u : Signal d} (hu : InL2 u) (i : Fin d) :
    Tendsto (circleTruncation u i) atTop (nhds (circleSynthesis hu i)) :=
  (circleSynthesis_hasSum hu i).tendsto_sum_nat

theorem circleTruncation_mse {d : ℕ} {u : Signal d} (hu : InL2 u) (i : Fin d) :
    Tendsto (fun N : ℕ ↦ ∫ θ,
      ‖fourierPolynomial u N θ i - circleSynthesis hu i (θ : AddCircle (2 * Real.pi))‖ ^ 2
      ∂angularMeasure) atTop (nhds 0) := by
  have heq (N : ℕ) : (∫ θ,
      ‖fourierPolynomial u N θ i - circleSynthesis hu i (θ : AddCircle (2 * Real.pi))‖ ^ 2
      ∂angularMeasure) = ‖circleTruncation u i N - circleSynthesis hu i‖ ^ 2 := by
    rw [← l2_integral_norm_sq]
    calc
      _ = ∫ x, ‖(∑ n ∈ Finset.range N, (u n i : ℂ) * fourier (-(n : ℤ)) x) -
          circleSynthesis hu i x‖ ^ 2 ∂AddCircle.haarAddCircle := by
        rw [← angular_integral_circle]
        simp only [fourier_circle_neg_nat, fourierPolynomial]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (circleTruncation u i N) (circleSynthesis hu i),
          circleTruncation_ae u i N] with x hs hp
        simp only [hs, Pi.sub_apply, hp]
  simp_rw [heq]
  simpa using ((circleTruncation_tendsto hu i).sub
    (tendsto_const_nhds (x := circleSynthesis hu i))).norm.pow 2

theorem source_fourier_exists_proof : Existence := by
  intro d u hu
  let F : ℝ → CVector d := fun θ i ↦ circleSynthesis hu i (θ : AddCircle (2 * Real.pi))
  have hm (i : Fin d) : MemLp (fun θ ↦ F θ i) 2 angularMeasure :=
    (Lp.memLp (circleSynthesis hu i)).comp_measurePreserving angular_measurePreserving
  refine ⟨F, (fun i ↦ (hm i).aestronglyMeasurable), hm, circleTruncation_mse hu, ?_, ?_⟩
  · intro n i
    rw [← neg_neg n, ← circleSynthesis_coeff hu i (-n)]
    rw [fourierCoeff, ← angular_integral_circle]
    simp only [neg_neg, fourier_circle, smul_eq_mul, F, mul_comm]
  · rw [integral_finsetSum _ (fun i _ ↦ (hm i).integrable_norm_pow (by decide))]
    have hi (i : Fin d) : (∫ θ, ‖F θ i‖ ^ 2 ∂angularMeasure) = ∑' n, (u n i) ^ 2 := by
      change (∫ θ, ‖circleSynthesis hu i (θ : AddCircle (2 * Real.pi))‖ ^ 2
        ∂angularMeasure) = _
      rw [angular_integral_circle (fun x ↦ ‖circleSynthesis hu i x‖ ^ 2),
        ← tsum_sq_fourierCoeff]
      simp_rw [circleSynthesis_coeff]
      exact (zeroExtend_norm_hasSum hu i).tsum_eq
    simp_rw [hi]
    exact (Summable.tsum_finsetSum (s := Finset.univ)
      (fun i _ ↦ coord_summable hu i)).symm

end NAGRelative.SourceFourier
namespace NAGRelative
theorem source_fourier_exists : SourceFourier.Existence :=
  SourceFourier.source_fourier_exists_proof
end NAGRelative

end

end Lemmata.NesterovExactRate
