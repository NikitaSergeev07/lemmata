module

public import Lemmata.NesterovExactRate.NAGRelativeSpliceTrajectory

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Persistent rate of the same fixed standard-start splice. The exact squared
norm identity supplies a positive geometric lower term; the independently
proved buffer envelope supplies a geometric upper bound at the same factor.
This is a fixed-objective limit, not a horizon-wise choice of objectives. -/
noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace NAGRelative
open FocusedLower

theorem splice_norm_sq (s q B : ℝ) (hq : 0 ≤ q) (ν : ProbabilityMeasure Angle)
    (A : Atoms) (hA : AtomicData ν A) (n : ℕ) (hn : 1 ≤ n) :
    ‖spliceX s q B A n‖^2 = bufferU s n^2 +
      spliceScale s B^2*iterateFactor s^2*q^((n : ℤ)-1) := by
  rw [spliceX, ite_eq_right (by omega : n ≠ 0), join_norm_sq]
  simp only [tailX, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    tailR_norm_sq q hq ν A hA]
  ring

/-- Both positive constants are chosen before time. They are data-dependent
and are not the objective-uniform upper-performance constants. -/
theorem splice_norm_geometric_bounds (s q B : ℝ) (hs : 1 < s) (hgap : qZero s < q)
    (hB : 0 ≤ B) (ν : ProbabilityMeasure Angle) (A : Atoms) (hA : AtomicData ν A) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ n : ℕ, 1 ≤ n →
      L*q^n ≤ ‖spliceX s q B A n‖^2 ∧ ‖spliceX s q B A n‖^2 ≤ U*q^n := by
  have hq : 0 < q := (sq_nonneg (1-1/s)).trans_lt hgap
  have he := (splice_scale_bounds s B hs hB).1
  have hc : 0 < iterateFactor s := div_pos (by nlinarith) (by positivity)
  have hf := buffer_curvature_and_factor s hs
  have hfactor : bufferA s*momentum s ≤ q := (hf.2.2.2.trans hgap).le
  obtain ⟨C, hC, hdecay⟩ := buffer_geometric_decay s hs
  let L := spliceScale s B^2*iterateFactor s^2/q
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 0 < L+C^2 := by positivity
  refine ⟨L, L+C^2, hL, hU, ?_⟩
  intro n hn
  have hb : bufferU s n^2 ≤ C^2*q^n := by
    have hu : |bufferU s n| ≤ C*Real.sqrt (bufferA s*momentum s)^n := by
      have h := hdecay n
      linarith [abs_nonneg (bufferY s n)]
    have hsq := (sq_le_sq₀ (abs_nonneg (bufferU s n))
      (by positivity : 0 ≤ C*Real.sqrt (bufferA s*momentum s)^n)).mpr hu
    have hpow := pow_le_pow_left₀ hf.2.2.1.le hfactor n
    calc
      _ ≤ C^2*(bufferA s*momentum s)^n := by
        simpa only [sq_abs, mul_pow, sqrt_pow_sq _ hf.2.2.1.le] using hsq
      _ ≤ C^2*q^n := by gcongr
  have heq : ‖spliceX s q B A n‖^2 = bufferU s n^2+L*q^n := by
    rw [splice_norm_sq s q B hq.le ν A hA n hn,
      zpow_sub₀ (ne_of_gt hq), zpow_natCast, zpow_one]
    dsimp [L]
    ring
  rw [heq]
  constructor <;> nlinarith [sq_nonneg (bufferU s n)]

/-- The positive finite prefactor disappears under the positive-time root. -/
theorem positive_geometric_root_tendsto (C q : ℝ) (hC : 0 < C) (hq : 0 ≤ q) :
    Tendsto (fun n : ℕ ↦ (C*q^n)^(1/(n : ℝ))) atTop (nhds q) := by
  have hc := (Real.continuousAt_const_rpow (a := C) (b := 0) (ne_of_gt hC)).tendsto.comp
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht : Tendsto (fun n : ℕ ↦ C^(1/(n : ℝ))*q) atTop (nhds q) := by
    simpa only [Function.comp_def, Real.rpow_zero, one_mul] using hc.mul_const q
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [Real.mul_rpow hC.le (pow_nonneg hq n), one_div,
    Real.pow_rpow_inv_natCast hq (Nat.ne_of_gt hn)]

/-- A reusable fixed-instance root-limit bridge. Both actual error inequalities
are required; none is inferred from a finite window or from a limiting norm. -/
theorem persistent_rate_of_real_geometric_sandwich {κ : ℝ} (a : Instance κ)
    (L U q : ℝ) (hL : 0 < L) (hU : 0 < U) (hq : 0 ≤ q)
    (h : ∀ᶠ n : ℕ in atTop, L*q^n ≤ errorReal a n ∧ errorReal a n ≤ U*q^n) :
    persistentRate a = ENNReal.ofReal q := by
  have hl := positive_geometric_root_tendsto L q hL hq
  have hu := positive_geometric_root_tendsto U q hU hq
  have ht : Tendsto (fun n : ℕ ↦ (errorReal a n)^(1/(n : ℝ))) atTop (nhds q) := by
    apply hl.squeeze' hu
    · filter_upwards [h] with n hn
      exact Real.rpow_le_rpow (mul_nonneg hL.le (pow_nonneg hq n)) hn.1 (by positivity)
    · filter_upwards [h] with n hn
      exact Real.rpow_le_rpow (errorReal_nonneg a n) hn.2 (by positivity)
  have he : (fun n ↦ asymptoticRoot (error a n) n) =
      fun n ↦ ENNReal.ofReal ((errorReal a n)^(1/(n : ℝ))) := by
    funext n
    exact ENNReal.ofReal_rpow_of_nonneg (errorReal_nonneg a n) (by positivity)
  unfold persistentRate
  rw [he]
  exact ((ENNReal.continuous_ofReal.tendsto q).comp ht).limsup_eq

/-- Exact saved D06 persistence producer, for the SAME interpolant, scale,
initialization and actual trajectory furnished by the preceding two producers. -/
theorem splice_persistent_limsup : FocusedLower.SplicePersistentLimsup := by
  intro s q φ hs hgap _hq1 ν _hν A hA B hB F hF hX
  dsimp only
  intro hi
  have hq : 0 < q := (sq_nonneg (1-1/s)).trans_lt hgap
  let a := spliceInstance s q φ B A F hF hX
  have herr (n : ℕ) : errorReal a n = ‖spliceX s q B A n‖^2/‖spliceX s q B A 0‖^2 := by
    dsimp only [errorReal, a, spliceInstance]
    have hit := hi n
    dsimp only [spliceInstance] at hit
    rw [hit]
    simp only [sub_zero]
  constructor
  · intro n hn
    rw [hi n]
    exact splice_norm_sq s q B hq.le ν A hA n hn
  · obtain ⟨L, U, hL, hU, hb⟩ := splice_norm_geometric_bounds s q B hs hgap hB.1 ν A hA
    have hD : 0 < ‖spliceX s q B A 0‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hX)
    apply persistent_rate_of_real_geometric_sandwich a
      (L/‖spliceX s q B A 0‖^2) (U/‖spliceX s q B A 0‖^2) q
      (div_pos hL hD) (div_pos hU hD) hq.le
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [herr]
    constructor
    · simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_right (hb n hn).1 hD.le
    · simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_right (hb n hn).2 hD.le

end NAGRelative

end

end Lemmata.NesterovExactRate
