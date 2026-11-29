module

public import Lemmata.NesterovExactRate.NAGRelativeSpectralTail

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Every ordered spectral-tail residual and both origin orientations, from the
same all-lag potential. Origin inequalities are derived, not additional inputs. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace NAGRelative
open FocusedLower

theorem tail_inner_difference (s q : ℝ) (ν : ProbabilityMeasure Angle)
    (A : Atoms) (hA : AtomicData ν A) (i j : ℕ) :
    inner ℝ (tailR q A i) (tailSigma s q A j - tailSigma s q A i) =
      -averageEdge s q ν i j := by
  rw [inner_sub_right, tailR_tailSigma_inner s q ν A hA,
    tailR_tailSigma_inner s q ν A hA,
    ← integral_sub (atomicData_integrable ν A hA _) (atomicData_integrable ν A hA _),
    averageEdge, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp only [zpow_natCast, edge, Complex.star_def, ← map_pow,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem tail_inner_diagonal (s q : ℝ) (hq : 0 ≤ q) (ν : ProbabilityMeasure Angle)
    (A : Atoms) (hA : AtomicData ν A) (i : ℕ) :
    inner ℝ (tailR q A i) (tailSigma s q A i) =
      q^i * ∫ θ, (nagIterateCoefficient (s : ℂ) (z q θ)).re ∂(ν : Measure Angle) := by
  rw [tailR_tailSigma_inner s q ν A hA, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp only [zpow_natCast]
  have he : star (z q θ^i) * nagIterateCoefficient (s : ℂ) (z q θ) * z q θ^i =
      (q : ℂ)^i * nagIterateCoefficient (s : ℂ) (z q θ) := by
    rw [← z_mul_star q hq θ]
    simp only [mul_pow, star_pow]
    ring
  rw [he, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem origin_dual_coordinates (s : ℝ) (d : ℕ) :
    dualPoint (origin d) = 0 ∧ dualSlope s (origin d) = 0 ∧ dualValue s (origin d) = 0 := by
  simp [origin, dualPoint, dualSlope, dualValue]

/-- This exact identity includes both time orientations and equal times. -/
theorem tail_residual_identity (s q φ : ℝ) (hs : 1 < s) (ν : ProbabilityMeasure Angle)
    (A : Atoms) (hA : AtomicData ν A) (i j : ℕ) :
    residual s (tailSample s q φ A i) (tailSample s q φ A j) =
      q^i*φ - averageEdge s q ν i j - q^j*φ := by
  rw [residual_dual_gap s hs, (tailSample_coordinates s q φ A i).2.2,
    (tailSample_coordinates s q φ A i).2.1, (tailSample_coordinates s q φ A j).1,
    (tailSample_coordinates s q φ A i).1, (tailSample_coordinates s q φ A j).2.2,
    tail_inner_difference s q ν A hA]
  simp only [zpow_natCast, sub_eq_add_neg]

/-- No feasibility is needed for these exact origin formulas. -/
theorem tail_origin_residuals (s q φ : ℝ) (hs : 1 < s) (hq : 0 ≤ q)
    (ν : ProbabilityMeasure Angle) (A : Atoms) (hA : AtomicData ν A) (i : ℕ) :
    residual s (origin _) (tailSample s q φ A i) = -(q^i*φ) ∧
    residual s (tailSample s q φ A i) (origin _) = q^i *
      (φ - ∫ θ, (nagIterateCoefficient (s : ℂ) (z q θ)).re ∂(ν : Measure Angle)) := by
  have h0 := origin_dual_coordinates s (modeDimension A)
  have hc := tailSample_coordinates s q φ A i
  constructor
  · rw [residual_dual_gap s hs, h0.2.2, h0.2.1, hc.2.2]
    simp only [inner_zero_left, zero_add, zero_sub, zpow_natCast]
  · rw [residual_dual_gap s hs, hc.2.2, hc.2.1, h0.1, hc.1, h0.2.2]
    rw [zero_sub, inner_neg_right, tail_inner_diagonal s q hq ν A hA]
    simp only [zpow_natCast]
    ring

/-- The exact saved all-pair contract, including the single optimum entry. -/
theorem spectral_all_pair_residuals : FocusedLower.SpectralAllPairResiduals := by
  intro s q φ hs hq hq1 ν hν A hA
  have ho := allLags_origin_bounds s q hs hq hq1 ν φ hν
  have hpair (i j : ℕ) : residual s (tailSample s q φ A i) (tailSample s q φ A j) ≤ 0 := by
    rw [tail_residual_identity s q φ hs ν A hA]
    have h := (allLags_iff_geometric_potential s q hq.le hq1 ν φ).mp hν i j
    nlinarith only [h]
  have horigin (i : ℕ) : residual s (origin _) (tailSample s q φ A i) ≤ 0 ∧
      residual s (tailSample s q φ A i) (origin _) ≤ 0 := by
    rw [(tail_origin_residuals s q φ hs hq.le ν A hA i).1,
      (tail_origin_residuals s q φ hs hq.le ν A hA i).2]
    exact ⟨neg_nonpos.mpr (mul_nonneg (pow_nonneg hq.le _) ho.1),
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq.le _) (sub_nonpos.mpr ho.2)⟩
  intro i j
  cases i with
  | zero =>
    cases j with
    | zero => simp [tailSamples, FocusedLower.residual, origin, scInterpolationResidual]
    | succ j => simpa only [tailSamples, Nat.cast_add, Nat.cast_one] using (horigin (j+1)).1
  | succ i =>
    cases j with
    | zero => simpa only [tailSamples, Nat.cast_add, Nat.cast_one] using (horigin (i+1)).2
    | succ j => simpa only [tailSamples, Nat.cast_add, Nat.cast_one] using hpair (i+1) (j+1)

end NAGRelative

end

end Lemmata.NesterovExactRate
