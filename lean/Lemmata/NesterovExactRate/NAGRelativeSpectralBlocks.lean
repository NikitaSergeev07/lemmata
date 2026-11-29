module

public import Lemmata.NesterovExactRate.NAGRelativeRealModes

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Exact integer-time norms and spectral cross moments for every positive
atomization of the fixed probability measure, including repeated angles and
scalar endpoint modes. This completes the frozen real-block contract. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace NAGRelative
open FocusedLower

theorem sqrt_weight_inner (p : ℝ) (hp : 0 ≤ p) (u v : ℂ) :
    (star ((Real.sqrt p : ℂ)*u) * ((Real.sqrt p : ℂ)*v)).re = p*(star u*v).re := by
  have he : star ((Real.sqrt p : ℂ)*u) * ((Real.sqrt p : ℂ)*v) =
      (p : ℂ)*(star u*v) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    calc
      _ = (Real.sqrt p : ℂ)^2*((starRingEnd ℂ) u*v) := by ring
      _ = _ := by rw [← Complex.ofReal_pow, Real.sq_sqrt hp]
  rw [he]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem complexR_norm_sq (q : ℝ) (hq : 0 ≤ q) (A : Atoms)
    (hw : ∀ j, 0 ≤ A.weight j) (t : ℤ) (j : Fin A.count) :
    ‖complexR q A t j‖ ^ 2 = A.weight j * q ^ t := by
  simp only [complexR, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hw j), norm_z_zpow_sq q hq]

theorem tailR_norm_sq (q : ℝ) (hq : 0 ≤ q) (ν : ProbabilityMeasure Angle)
    (A : Atoms) (hA : AtomicData ν A) (t : ℤ) : ‖tailR q A t‖ ^ 2 = q ^ t := by
  rw [tailR, pack_norm_sq A _ (complexR_boundary_real q A t)]
  simp_rw [complexR_norm_sq q hq A (fun j ↦ (hA.1 j).le)]
  rw [← Finset.sum_mul, hA.2.1, one_mul]

/-- Both integer indices are unrestricted, including negative initial indices. -/
theorem tailR_tailSigma_inner (s q : ℝ) (ν : ProbabilityMeasure Angle)
    (A : Atoms) (hA : AtomicData ν A) (i j : ℤ) :
    inner ℝ (tailR q A i) (tailSigma s q A j) =
      ∫ θ, (star (z q θ ^ i) * nagIterateCoefficient (s : ℂ) (z q θ) *
        z q θ ^ j).re ∂(ν : Measure Angle) := by
  rw [tailR, tailSigma, pack_inner A _ _ (complexR_boundary_real q A i)
    (complexSigma_boundary_real s q A j), atomicData_integral ν A hA]
  apply Finset.sum_congr rfl
  intro k _
  simpa only [complexR, complexSigma, mul_left_comm, mul_assoc] using
    sqrt_weight_inner (A.weight k) (hA.1 k).le (z q (A.angle k)^i)
      (nagIterateCoefficient (s : ℂ) (z q (A.angle k)) * z q (A.angle k)^j)

/-- The complete saved D05 real-block producer, without choosing a new measure
or restricting the atomization to distinct/interior angles. -/
theorem spectral_real_blocks : FocusedLower.SpectralRealBlocks := by
  intro s q _hs hq _hq1 ν
  refine ⟨finite_concentration_atomicData ν, ?_⟩
  intro A hA
  refine ⟨atomicData_modeDimension_pos ν A hA, pack_inner A, ?_, ?_⟩
  · exact fun t ↦ ⟨complexR_boundary_real q A t, complexSigma_boundary_real s q A t,
      tailR_norm_sq q hq.le ν A hA t⟩
  · exact tailR_tailSigma_inner s q ν A hA

end NAGRelative

end

end Lemmata.NesterovExactRate
