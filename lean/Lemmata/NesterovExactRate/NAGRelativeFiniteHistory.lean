module

public import Lemmata.NesterovExactRate.NAGRelativeInterpolation
public import Lemmata.NesterovExactRate.NAGRelativeLagLimits

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The finite-history construction uses one probability Gram matrix and one
actual interpolating function. All origin constraints and recurrences are produced. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace NAGRelative

@[simp] theorem beta_sq_eq_momentum (s : ℝ) (hs : 0 ≤ s) :
    beta (s^2) = FocusedLower.momentum s := by simp [beta, Real.sqrt_sq hs]

/-- Scalar polynomial identity with integer, not truncated natural, exponents. -/
theorem coefficient_query_identity (s : ℝ) (hs : 1 < s) (w : ℂ) (hw : w ≠ 0) (k : ℤ) :
    ((1 / (s^2-1) : ℝ) : ℂ) * nagIterateCoefficient (s : ℂ) w * w^k + w^k -
      ((FocusedLower.iterateFactor s * (1+FocusedLower.momentum s) : ℝ) : ℂ) * w^(k-1) +
      ((FocusedLower.iterateFactor s * FocusedLower.momentum s : ℝ) : ℂ) * w^(k-2) = 0 := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hs1 : (s : ℂ)+1 ≠ 0 := by exact_mod_cast (by linarith : s+1 ≠ 0)
  have hD : (s : ℂ)^2-1 ≠ 0 := by exact_mod_cast (by nlinarith : s^2-1 ≠ 0)
  simp only [zpow_sub₀ hw, zpow_ofNat]
  unfold nagIterateCoefficient FocusedLower.iterateFactor FocusedLower.momentum
  push_cast
  field_simp
  ring

/-- The Gram realization preserves the actual query recurrence. -/
theorem history_query_identity (s q φ : ℝ) (hs : 1 < s) (hq : 0 < q)
    (ν : ProbabilityMeasure Angle) {T : ℕ} (V : FocusedLower.HistoryVectors T)
    (hV : FocusedLower.HistoryGram s q ν V) (k : Fin T) :
    (FocusedLower.historySample s q φ V k).y =
      FocusedLower.historyX s V ⟨k.val+1, by omega⟩ + beta (s^2) •
        (FocusedLower.historyX s V ⟨k.val+1, by omega⟩ -
          FocusedLower.historyX s V ⟨k.val, by omega⟩) := by
  let γ : Fin 4 → FocusedLower.HistoryLabel T := ![.inr k,
    .inl ⟨k.val+2, by omega⟩, .inl ⟨k.val+1, by omega⟩, .inl ⟨k.val, by omega⟩]
  let a : Fin 4 → ℝ := ![1/(s^2-1), 1,
    -(FocusedLower.iterateFactor s * (1+FocusedLower.momentum s)),
    FocusedLower.iterateFactor s * FocusedLower.momentum s]
  have h := probability_gram_preserves_relation ν
    (fun i ↦ FocusedLower.historySymbol s q (γ i))
    (fun i ↦ continuous_historySymbol s q hs hq (γ i)) (fun i ↦ V (γ i))
    (fun i j ↦ hV (γ i) (γ j)) a (fun θ ↦ by
      simpa [a, γ, Fin.sum_univ_succ, FocusedLower.historySymbol, smul_eq_mul,
        sub_eq_add_neg, mul_assoc, add_assoc] using coefficient_query_identity s hs (z q θ) (z_ne_zero hq θ) k.val)
  simp [a, γ, Fin.sum_univ_succ] at h
  rw [beta_sq_eq_momentum s (by linarith)]
  dsimp [FocusedLower.historySample, FocusedLower.historyX]
  linear_combination (norm := module) h

theorem sampleFromDual_gradient_step (s : ℝ) (hs : 1 < s) {d : ℕ}
    (r σ : Space d) (v : ℝ) :
    (sampleFromDual s r σ v).y - (1/s^2) • (sampleFromDual s r σ v).g =
      FocusedLower.iterateFactor s • r := by
  have hs0 : s ≠ 0 := by linarith
  have hD : s^2-1 ≠ 0 := by nlinarith
  ext i
  simp only [sampleFromDual, FocusedLower.iterateFactor, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The upper and lower sample orientations reduce to exactly the frozen edge. -/
theorem history_inner_difference (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (ν : ProbabilityMeasure Angle) {T : ℕ} (V : FocusedLower.HistoryVectors T)
    (hV : FocusedLower.HistoryGram s q ν V) (i j : Fin T) :
    inner ℝ (V (.inl ⟨i.val+2, by omega⟩)) (V (.inr j) - V (.inr i)) =
      -averageEdge s q ν i.val j.val := by
  have hi (k : Fin T) : Integrable (fun θ ↦
      (star (FocusedLower.historySymbol (T := T) s q (.inl ⟨i.val+2, by omega⟩) θ) *
        FocusedLower.historySymbol s q (.inr k) θ).re) (ν : Measure Angle) := by
    have hcont := Complex.continuous_re.comp
      ((continuous_historySymbol (T := T) s q hs hq (.inl ⟨i.val+2, by omega⟩)).star.mul
        (continuous_historySymbol s q hs hq (.inr k)))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [inner_sub_right, hV, hV, ← integral_sub (hi j) (hi i), averageEdge, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp only [FocusedLower.historySymbol, Nat.cast_add, Nat.cast_ofNat,
    add_sub_cancel_right, zpow_natCast, edge, Complex.star_def, ← map_pow,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The diagonal cross moment is a geometric multiple of the mean coefficient. -/
theorem history_inner_diagonal (s q : ℝ) (hq : 0 ≤ q)
    (ν : ProbabilityMeasure Angle) {T : ℕ} (V : FocusedLower.HistoryVectors T)
    (hV : FocusedLower.HistoryGram s q ν V) (i : Fin T) :
    inner ℝ (V (.inl ⟨i.val+2, by omega⟩)) (V (.inr i)) =
      q^i.val * ∫ θ, (nagIterateCoefficient (s : ℂ) (z q θ)).re ∂(ν : Measure Angle) := by
  rw [hV, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp only [FocusedLower.historySymbol, Nat.cast_add, Nat.cast_ofNat,
    add_sub_cancel_right, zpow_natCast]
  have he : star (z q θ ^ i.val) * (nagIterateCoefficient (s : ℂ) (z q θ) * z q θ ^ i.val) =
      (q : ℂ)^i.val * nagIterateCoefficient (s : ℂ) (z q θ) := by
    rw [← z_mul_star q hq θ]
    simp only [mul_pow, star_pow]
    ring
  rw [he, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Both ordered pairs, including the origin, follow from the SAME all-lag potential. -/
theorem finite_history_residuals (s q φ : ℝ) (hs : 1 < s) (hq : 0 < q) (hq1 : q < 1)
    (ν : ProbabilityMeasure Angle) (h : allLags s q ν φ) {T : ℕ}
    (V : FocusedLower.HistoryVectors T) (hV : FocusedLower.HistoryGram s q ν V) :
    ∀ i j : Option (Fin T), FocusedLower.residual s (FocusedLower.finiteSample s q φ V i)
      (FocusedLower.finiteSample s q φ V j) ≤ 0 := by
  have ho := allLags_origin_bounds s q hs hq hq1 ν φ h
  have hc (i : Fin T) := sampleFromDual_coordinates s (V (.inl ⟨i.val+2, by omega⟩))
    (V (.inr i)) (q^i.val*φ)
  change ∀ i : Fin T, FocusedLower.dualPoint (FocusedLower.historySample s q φ V i) = _ ∧
    FocusedLower.dualSlope s (FocusedLower.historySample s q φ V i) = _ ∧
    FocusedLower.dualValue s (FocusedLower.historySample s q φ V i) = _ at hc
  have hpoint (i : Fin T) := (hc i).1
  have hslope (i : Fin T) := (hc i).2.1
  have hvalue (i : Fin T) := (hc i).2.2
  have h0 : FocusedLower.dualPoint (FocusedLower.origin (2*T+2)) = 0 ∧
      FocusedLower.dualSlope s (FocusedLower.origin (2*T+2)) = 0 ∧
      FocusedLower.dualValue s (FocusedLower.origin (2*T+2)) = 0 := by
    simp [FocusedLower.origin, FocusedLower.dualPoint, FocusedLower.dualSlope, FocusedLower.dualValue]
  intro i j
  rw [residual_dual_gap s hs]
  cases i <;> cases j
  · simp [FocusedLower.finiteSample, h0.1, h0.2.1, h0.2.2]
  · simp only [FocusedLower.finiteSample, h0.1, h0.2.1, h0.2.2, hpoint, hvalue,
      inner_zero_left, zero_add]
    exact sub_nonpos.mpr (mul_nonneg (pow_nonneg hq.le _) ho.1)
  · rename_i i
    simp only [FocusedLower.finiteSample, h0.1, h0.2.2, hpoint, hslope, hvalue,
      zero_sub, inner_neg_right, sub_zero]
    rw [history_inner_diagonal s q hq.le ν V hV]
    nlinarith [mul_le_mul_of_nonneg_left ho.2 (pow_nonneg hq.le i.val)]
  · rename_i i j
    simp only [FocusedLower.finiteSample, hpoint, hslope, hvalue]
    rw [history_inner_difference s q hs hq ν V hV]
    have hab := (allLags_iff_geometric_potential s q hq.le hq1 ν φ).mp h i.val j.val
    nlinarith only [hab]

/-- The second proved quantitative producer: one exact finite realization,
interpolant, pairwise certificate, free-history recurrence and norm formula. -/
theorem finite_history_interpolation_bridge : FocusedLower.FiniteHistoryInterpolation := by
  intro s q hs hq hq1 ν φ h T
  obtain ⟨V, hV⟩ := finite_history_gram_exists s q hs hq ν T
  have hres := finite_history_residuals s q φ hs hq hq1 ν h V hV
  obtain ⟨F, hF, hM⟩ := finite_samples_interpolate s hs (FocusedLower.finiteSample s q φ V) rfl hres
  refine ⟨V, F, hV, hF, hM, hres,
    finite_sample_dual_bounds s (FocusedLower.finiteSample s q φ V), ?_, ?_⟩
  · intro k
    refine ⟨history_query_identity s q φ hs hq ν V hV k, ?_⟩
    have hm := (hM (some k)).2
    change gradient F (FocusedLower.historySample s q φ V k).y = _ at hm
    rw [hm]
    exact (sampleFromDual_gradient_step s hs (V (.inl ⟨k.val+2, by omega⟩))
      (V (.inr k)) (q^k.val*φ)).symm
  · exact historyX_norm_sq s q hq.le ν V hV

end NAGRelative

end

end Lemmata.NesterovExactRate
