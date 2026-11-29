module

public import Lemmata.NesterovExactRate.NAGRelativeSpectralResiduals

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The two countable-interpolation dual bounds and a common geometric envelope
for all spectral samples. Constants depend on the fixed data, never on time.
No prefix compatibility or cold-start interpolant is assumed. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace NAGRelative
open FocusedLower

theorem sqrt_pow_sq (q : ℝ) (hq : 0 ≤ q) (t : ℕ) : (Real.sqrt q ^ t)^2 = q^t := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hq]

theorem tailR_norm_geometric (q : ℝ) (hq : 0 ≤ q) (ν : ProbabilityMeasure Angle)
    (A : Atoms) (hA : AtomicData ν A) (t : ℕ) : ‖tailR q A t‖ = Real.sqrt q ^ t := by
  apply (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg q) _)).mp
  rw [tailR_norm_sq q hq ν A hA, sqrt_pow_sq q hq, zpow_natCast]

theorem tailSigma_norm_sq (s q : ℝ) (hq : 0 ≤ q) (ν : ProbabilityMeasure Angle)
    (A : Atoms) (hA : AtomicData ν A) (t : ℤ) :
    ‖tailSigma s q A t‖^2 = ‖tailSigma s q A 0‖^2 * q^t := by
  simp only [tailSigma, pack_norm_sq A _ (complexSigma_boundary_real s q A _),
    complexSigma, norm_mul, mul_pow,
    complexR_norm_sq q hq A (fun j ↦ (hA.1 j).le), zpow_zero, mul_one]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem tailSigma_norm_geometric (s q : ℝ) (hq : 0 ≤ q) (ν : ProbabilityMeasure Angle)
    (A : Atoms) (hA : AtomicData ν A) (t : ℕ) :
    ‖tailSigma s q A t‖ = ‖tailSigma s q A 0‖ * Real.sqrt q ^ t := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _)
    (pow_nonneg (Real.sqrt_nonneg q) _))).mp
  rw [tailSigma_norm_sq s q hq ν A hA, mul_pow, sqrt_pow_sq q hq, zpow_natCast]

/-- A generic value estimate for the actual dual-coordinate sample definition. -/
theorem sampleFromDual_value_bound (s : ℝ) (hD : 0 < s^2-1) {d : ℕ}
    (r σ : Space d) (v : ℝ) :
    |(sampleFromDual s r σ v).value| ≤ ‖σ‖ * ‖(sampleFromDual s r σ v).y‖ + |v| +
      ‖σ‖^2/(2*(s^2-1)) + ‖(sampleFromDual s r σ v).y‖^2/2 := by
  let y := (sampleFromDual s r σ v).y
  change |inner ℝ σ y - v - ‖σ‖^2/(2*(s^2-1)) + ‖y‖^2/2| ≤ _
  calc
    _ ≤ |inner ℝ σ y - v - ‖σ‖^2/(2*(s^2-1))| + |‖y‖^2/2| := abs_add_le _ _
    _ ≤ (|inner ℝ σ y-v| + |‖σ‖^2/(2*(s^2-1))|) + |‖y‖^2/2| := by
      gcongr
      simpa using abs_sub_le (inner ℝ σ y-v) 0 (‖σ‖^2/(2*(s^2-1)))
    _ ≤ ((|inner ℝ σ y|+|v|) + |‖σ‖^2/(2*(s^2-1))|) + |‖y‖^2/2| := by
      gcongr
      simpa using abs_sub_le (inner ℝ σ y) 0 v
    _ ≤ _ := by
      rw [abs_of_nonneg (by positivity : 0 ≤ ‖σ‖^2/(2*(s^2-1))),
        abs_of_nonneg (by positivity : 0 ≤ ‖y‖^2/2)]
      gcongr
      exact abs_real_inner_le_norm σ y

/-- A single explicit envelope constant before all natural times; no feasibility
is required for the geometric estimate itself. -/
theorem tail_sample_geometric_envelope (s q φ : ℝ) (hs : 1 < s) (hq : 0 ≤ q)
    (ν : ProbabilityMeasure Angle) (A : Atoms) (hA : AtomicData ν A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℕ,
      ‖(tailSample s q φ A t).y‖ + ‖(tailSample s q φ A t).g‖ ≤ K * Real.sqrt q ^ t ∧
      |(tailSample s q φ A t).value| ≤ K * q^t := by
  have hD : 0 < s^2-1 := by nlinarith
  let C := ‖tailSigma s q A 0‖
  let a := 1 + (1/(s^2-1))*C
  let b := C*a + |φ| + C^2/(2*(s^2-1)) + a^2/2
  have hC : 0 ≤ C := norm_nonneg _
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let K := (2*a+C)+b
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hbK : b ≤ K := by dsimp [K]; linarith
  have hgK : 2*a+C ≤ K := by dsimp [K]; linarith
  refine ⟨K, hk, ?_⟩
  intro t
  have hρ : 0 ≤ Real.sqrt q ^ t := pow_nonneg (Real.sqrt_nonneg q) t
  have hσ : ‖tailSigma s q A t‖ = C * Real.sqrt q ^ t :=
    tailSigma_norm_geometric s q hq ν A hA t
  have hy : ‖(tailSample s q φ A t).y‖ ≤ a * Real.sqrt q ^ t := by
    calc
      _ ≤ ‖tailR q A t‖ + ‖(1/(s^2-1)) • tailSigma s q A t‖ := norm_add_le _ _
      _ = a * Real.sqrt q ^ t := by
        rw [tailR_norm_geometric q hq ν A hA, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ 1/(s^2-1)), hσ]
        dsimp [a]
        ring
  have hg : ‖(tailSample s q φ A t).g‖ ≤ (a+C)*Real.sqrt q ^ t := by
    calc
      _ ≤ ‖(tailSample s q φ A t).y‖ + ‖tailSigma s q A t‖ := norm_add_le _ _
      _ ≤ a*Real.sqrt q^t + C*Real.sqrt q^t := by rw [hσ]; gcongr
      _ = _ := by ring
  constructor
  · calc
      _ ≤ a*Real.sqrt q^t + (a+C)*Real.sqrt q^t := add_le_add hy hg
      _ = (2*a+C)*Real.sqrt q^t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hgK hρ
  · have hv : |(tailSample s q φ A t).value| ≤
        ‖tailSigma s q A t‖ * ‖(tailSample s q φ A t).y‖ + |q^t*φ| +
        ‖tailSigma s q A t‖^2/(2*(s^2-1)) + ‖(tailSample s q φ A t).y‖^2/2 := by
      simpa only [zpow_natCast] using! sampleFromDual_value_bound s hD
        (tailR q A t) (tailSigma s q A t) (q^(t : ℤ)*φ)
    calc
      _ ≤ _ := hv
      _ ≤ (C*Real.sqrt q^t)*(a*Real.sqrt q^t) + q^t*|φ| +
          (C*Real.sqrt q^t)^2/(2*(s^2-1)) + (a*Real.sqrt q^t)^2/2 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hq _), hσ]
        gcongr
      _ = b*q^t := by
        rw [← sqrt_pow_sq q hq t]
        dsimp [b]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbK (pow_nonneg hq t)

/-- Exact saved D05 dual bounds. The intercept bound comes from the already
proved tail-to-origin residual, not from an extra bounded-data assumption. -/
theorem spectral_dual_bounds : FocusedLower.SpectralDualBounds := by
  intro s q φ hs hq hq1 ν hν A hA
  have hres := spectral_all_pair_residuals s q φ hs hq hq1 ν hν A hA
  constructor
  · intro i
    constructor
    · cases i with
      | zero => simp [tailSamples, (origin_dual_coordinates s (modeDimension A)).2.1]
      | succ i =>
        have hn := tailR_norm_geometric q hq.le ν A hA (i+1)
        have hb : ‖tailR q A (i+1 : ℕ)‖ ≤ 1 := by
          rw [hn]
          exact pow_le_one₀ (Real.sqrt_nonneg q)
            (by simpa using Real.sqrt_le_sqrt hq1.le)
        simpa only [tailSamples, (tailSample_coordinates s q φ A _).2.1,
          Nat.cast_add, Nat.cast_one] using hb
    · have h := hres i 0
      rw [residual_dual_gap s hs] at h
      simp only [tailSamples, (origin_dual_coordinates s (modeDimension A)).1,
        (origin_dual_coordinates s (modeDimension A)).2.2, zero_sub, inner_neg_right,
        sub_zero, ← sub_eq_add_neg] at h
      exact h
  · obtain ⟨K, hK, ht⟩ := tail_sample_geometric_envelope s q φ hs hq.le ν A hA
    exact ⟨K, hK, fun t _ ↦ ht t⟩

/-- One objective for the whole countable tail, not a family of finite-horizon
objectives. This does NOT interpolate the extra standard-start prefix. -/
theorem spectral_tail_interpolates (s q φ : ℝ) (hs : 1 < s) (hq : 0 < q) (hq1 : q < 1)
    (ν : ProbabilityMeasure Angle) (hν : allLags s q ν φ) (A : Atoms) (hA : AtomicData ν A) :
    ∃ F : Space (modeDimension A) → ℝ, Interpolates s (tailSamples s q φ A) F := by
  have hb := (spectral_dual_bounds s q φ hs hq hq1 ν hν A hA).1
  exact countable_samples_interpolate s hs (tailSamples s q φ A) rfl 1 0
    (fun i ↦ (hb i).1) (fun i ↦ (hb i).2)
    (spectral_all_pair_residuals s q φ hs hq hq1 ν hν A hA)

end NAGRelative

end

end Lemmata.NesterovExactRate
