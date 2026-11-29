module

public import Lemmata.NesterovExactRate.NAGRelativeBufferParameters

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The prescribed prefix has the two required algebraic dynamics identities.
Its comparisons to the same whole tail have a common upper bound in both
orientations, without assuming prefix interpolation or nonpositive residuals. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace NAGRelative
open FocusedLower

theorem prefix_dynamics_identities (s q φ : ℝ) (hs : 1 < s) (A : Atoms) :
    (prefixSample s q A).y - (1/s^2) • (prefixSample s q A).g = tailX s q A 1 ∧
      (tailSample s q φ A 1).y = (1+momentum s) • tailX s q A 1 -
        momentum s • prefixX s q A := by
  have hs2 : s^2 ≠ 0 := by nlinarith
  have hβ : momentum s ≠ 0 := ne_of_gt (momentum_pos_lt_one s hs).1
  constructor
  · dsimp [prefixSample]
    rw [smul_smul, one_div_mul_cancel hs2, one_smul]
    module
  · unfold prefixX
    rw [smul_smul, mul_one_div_cancel hβ, one_smul]
    have hy : (tailSample s q φ A 1).y = (tailSample s q 0 A 1).y := rfl
    rw [hy]
    module

/-- A polynomial norm-box bound on the original ordered residual, with its
actual curvature denominators. It applies in either orientation. -/
def residualBoxBound (s H : ℝ) : ℝ :=
  2*H + H*(2*H) + (1/(2*s^2))*(2*H)^2 +
    (s^2/(2*(s^2-1)))*(2*H+(1/s^2)*(2*H))^2

theorem residual_box_bound_nonneg (s H : ℝ) (hs : 1 < s) (hH : 0 ≤ H) :
    0 ≤ residualBoxBound s H := by
  have hD : 0 < s^2-1 := by nlinarith
  unfold residualBoxBound
  positivity

theorem sample_residual_box_bound (s H : ℝ) (hs : 1 < s) (hH : 0 ≤ H) {d : ℕ}
    (a b : Sample d) (ha : ‖a.y‖ ≤ H ∧ ‖a.g‖ ≤ H ∧ |a.value| ≤ H)
    (hb : ‖b.y‖ ≤ H ∧ ‖b.g‖ ≤ H ∧ |b.value| ≤ H) :
    FocusedLower.residual s a b ≤ residualBoxBound s H := by
  have hs2 : 0 < s^2 := by positivity
  have hD : 0 < s^2-1 := by nlinarith
  have hy : ‖a.y-b.y‖ ≤ 2*H := (norm_sub_le _ _).trans (by linarith [ha.1, hb.1])
  have hg : ‖a.g-b.g‖ ≤ 2*H := (norm_sub_le _ _).trans (by linarith [ha.2.1, hb.2.1])
  have hf : b.value-a.value ≤ 2*H := by
    linarith [ha.2.2, hb.2.2, neg_abs_le a.value, le_abs_self b.value]
  have hi : inner ℝ b.g (a.y-b.y) ≤ H*(2*H) := by
    calc
      _ ≤ ‖b.g‖*‖a.y-b.y‖ := real_inner_le_norm _ _
      _ ≤ _ := by gcongr; exact hb.2.1
  have ht : ‖(a.y-b.y)-(1/s^2) • (a.g-b.g)‖ ≤ 2*H+(1/s^2)*(2*H) := by
    calc
      _ ≤ ‖a.y-b.y‖ + ‖(1/s^2) • (a.g-b.g)‖ := norm_sub_le _ _
      _ = ‖a.y-b.y‖ + (1/s^2)*‖a.g-b.g‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1/s^2)]
      _ ≤ _ := by gcongr
  simp only [FocusedLower.residual, scInterpolationResidual, one_mul,
    real_inner_self_eq_norm_sq]
  unfold residualBoxBound
  gcongr

/-- One fixed box contains the origin and every tail sample; the geometric
bounds are converted using q < 1, not by choosing a finite horizon. -/
theorem tail_samples_uniform_box (s q φ : ℝ) (hs : 1 < s) (hq : 0 ≤ q) (hq1 : q < 1)
    (ν : ProbabilityMeasure Angle) (A : Atoms) (hA : AtomicData ν A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ,
      ‖(tailSamples s q φ A i).y‖ ≤ K ∧ ‖(tailSamples s q φ A i).g‖ ≤ K ∧
        |(tailSamples s q φ A i).value| ≤ K := by
  obtain ⟨K, hK, ht⟩ := tail_sample_geometric_envelope s q φ hs hq ν A hA
  refine ⟨K, hK, ?_⟩
  intro i
  cases i with
  | zero => simpa [tailSamples, origin] using hK
  | succ n =>
    have hh := ht (n+1)
    have hρ : Real.sqrt q^(n+1) ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg q)
      (by simpa using Real.sqrt_le_sqrt hq1.le)
    have hp : q^(n+1) ≤ 1 := pow_le_one₀ hq hq1.le
    have hsum : ‖(tailSample s q φ A (n+1 : ℕ)).y‖ +
        ‖(tailSample s q φ A (n+1 : ℕ)).g‖ ≤ K := by
      exact hh.1.trans (by nlinarith [mul_nonneg hK (sub_nonneg.mpr hρ)])
    have hv : |(tailSample s q φ A (n+1 : ℕ)).value| ≤ K :=
      hh.2.trans (by nlinarith [mul_nonneg hK (sub_nonneg.mpr hp)])
    have hy : ‖(tailSample s q φ A (n+1 : ℕ)).y‖ ≤ K := by
      linarith [norm_nonneg (tailSample s q φ A (n+1 : ℕ)).g]
    have hg : ‖(tailSample s q φ A (n+1 : ℕ)).g‖ ≤ K := by
      linarith [norm_nonneg (tailSample s q φ A (n+1 : ℕ)).y]
    simpa only [tailSamples, Nat.cast_add, Nat.cast_one] using ⟨hy, hg, hv⟩

/-- Exact saved D06 prefix contract. B precedes both the sample index and its
orientation; it is an upper bound, not a feasibility assertion. -/
theorem prefix_both_residuals_bounded : FocusedLower.PrefixBothResidualsBounded := by
  intro s q φ hs hq hq1 ν _hν A hA
  obtain ⟨K, hK, ht⟩ := tail_samples_uniform_box s q φ hs hq.le hq1 ν A hA
  let p := prefixSample s q A
  let H := K + ‖p.y‖ + ‖p.g‖ + |p.value|
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hKH : K ≤ H := by
    dsimp [H]
    linarith [norm_nonneg p.y, norm_nonneg p.g, abs_nonneg p.value]
  have hp : ‖p.y‖ ≤ H ∧ ‖p.g‖ ≤ H ∧ |p.value| ≤ H := by
    dsimp [H]
    have hn := norm_nonneg p.y
    have hg := norm_nonneg p.g
    have hf := abs_nonneg p.value
    constructor
    · linarith
    constructor <;> linarith
  refine ⟨(prefix_dynamics_identities s q φ hs A).1,
    (prefix_dynamics_identities s q φ hs A).2, residualBoxBound s H,
    residual_box_bound_nonneg s H hs hH, ?_⟩
  intro i
  have hi : ‖(tailSamples s q φ A i).y‖ ≤ H ∧ ‖(tailSamples s q φ A i).g‖ ≤ H ∧
      |(tailSamples s q φ A i).value| ≤ H :=
    ⟨(ht i).1.trans hKH, (ht i).2.1.trans hKH, (ht i).2.2.trans hKH⟩
  exact ⟨sample_residual_box_bound s H hs hH p _ hp hi,
    sample_residual_box_bound s H hs hH _ p hi hp⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
