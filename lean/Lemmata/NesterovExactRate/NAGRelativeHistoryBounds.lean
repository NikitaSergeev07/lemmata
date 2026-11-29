module

public import Lemmata.NesterovExactRate.NAGRelativeEnergy
public import Lemmata.NesterovExactRate.NAGRelativeCycles
public import Lemmata.NesterovExactRate.NAGRelativeFocusedLowerContracts

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The quantitative initial-energy producer for the SAME Gram realization and
objective, uniformly before the horizon. This does not construct the Gram
realization or the interpolating objective; those remain a separate producer. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace NAGRelative

/-- Integer powers include the negative initial-history indices. -/
theorem norm_z_zpow_sq (q : ℝ) (hq : 0 ≤ q) (θ : Angle) (k : ℤ) :
    ‖z q θ ^ k‖ ^ 2 = q ^ k := by
  rw [Complex.norm_zpow, ← zpow_natCast, zpow_comm, zpow_natCast, norm_z_sq q hq θ]

/-- The exact history norms follow from the same probability Gram matrix. -/
theorem historyX_norm_sq (s q : ℝ) (hq : 0 ≤ q) (ν : ProbabilityMeasure Angle)
    {T : ℕ} (V : FocusedLower.HistoryVectors T) (hV : FocusedLower.HistoryGram s q ν V)
    (k : Fin (T+2)) :
    ‖FocusedLower.historyX s V k‖ ^ 2 =
      (FocusedLower.iterateFactor s) ^ 2 * q ^ ((k.val : ℤ)-2) := by
  have hg := hV (.inl k) (.inl k)
  have hi (θ : Angle) :
      (star (FocusedLower.historySymbol s q (.inl k) θ) *
        FocusedLower.historySymbol s q (.inl k) θ).re = q ^ ((k.val : ℤ)-2) := by
    dsimp only [FocusedLower.historySymbol]
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, norm_z_zpow_sq q hq θ]
  simp_rw [hi] at hg
  rw [real_inner_self_eq_norm_sq] at hg
  have hv : ‖V (.inl k)‖ ^ 2 = q ^ ((k.val : ℤ)-2) := by simpa using hg
  simp only [FocusedLower.historyX, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv]

/-- One of the 25 saved quantitative contracts, now with a proof. The constant
is fixed before T,V,F; both bounds use their unchanged Gram/objective premises. -/
theorem finite_history_uniform_initial_energy_bound :
    FocusedLower.FiniteHistoryUniformInitialEnergy := by
  intro s q hs hq _hq1
  have hs0 : 0 ≤ s := by linarith
  have hsm : 0 ≤ s-1 := by linarith
  have hc : 0 ≤ FocusedLower.iterateFactor s := by
    unfold FocusedLower.iterateFactor
    exact div_nonneg (by nlinarith) (sq_nonneg s)
  have hroot : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  constructor
  · unfold FocusedLower.initialEnergyCap
    positivity
  intro T ν V hV F hF
  rcases hF with ⟨hDiff, hSC, hLip, hF0, hG0, _hMin⟩
  let c := FocusedLower.iterateFactor s
  let curr := FocusedLower.historyX s V ⟨1, by omega⟩
  let prev := FocusedLower.historyX s V ⟨0, by omega⟩
  have hcSq : ‖curr‖ ^ 2 = c ^ 2 / q := by
    simpa [curr, c, zpow_neg_one, div_eq_mul_inv] using
      historyX_norm_sq s q hq.le ν V hV ⟨1, by omega⟩
  have hpSq : ‖prev‖ ^ 2 = c ^ 2 / q ^ 2 := by
    simpa [prev, c, zpow_neg, zpow_ofNat, div_eq_mul_inv] using
      historyX_norm_sq s q hq.le ν V hV ⟨0, by omega⟩
  have hcNorm : ‖curr‖ = c / Real.sqrt q := by
    apply (sq_eq_sq₀ (norm_nonneg curr) (div_nonneg hc hroot.le)).mp
    rw [div_pow, Real.sq_sqrt hq.le]
    exact hcSq
  have hpNorm : ‖prev‖ = c / q := by
    apply (sq_eq_sq₀ (norm_nonneg prev) (div_nonneg hc hq.le)).mp
    rw [div_pow]
    exact hpSq
  have hFupper : F curr ≤ s ^ 2 * c ^ 2 / (2*q) := by
    have h := smooth_gradient_upper_support F hDiff (s^2) (sq_nonneg s)
      (fun x y ↦ by simpa only [Real.coe_toNNReal _ (sq_nonneg s)] using hLip.norm_sub_le x y) 0 curr
    simp only [hG0, hF0, inner_zero_left, sub_zero, zero_add] at h
    rw [hcSq] at h
    convert h using 1
    ring
  have hm : ‖s • curr - (s-1) • prev‖ ≤
      s*c/Real.sqrt q + (s-1)*c/q := by
    calc
      _ ≤ ‖s • curr‖ + ‖(s-1) • prev‖ := norm_sub_le _ _
      _ = _ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0,
          Real.norm_of_nonneg hsm, hcNorm, hpNorm]
        ring
  have hmSq := (sq_le_sq₀ (norm_nonneg (s • curr - (s-1) • prev))
    (by positivity : 0 ≤ s*c/Real.sqrt q + (s-1)*c/q)).mpr hm
  constructor
  · change F curr - F 0 + ‖s • curr - (s-1) • prev‖^2/2 ≤ _
    unfold FocusedLower.initialEnergyCap
    change F curr - F 0 + ‖s • curr - (s-1) • prev‖^2/2 ≤
      s^2*c^2/(2*q) + (s*c/Real.sqrt q + (s-1)*c/q)^2/2
    rw [hF0]
    linarith
  · let tail := FocusedLower.historyX s V ⟨T+1, by omega⟩
    have htSq : ‖tail‖ ^ 2 = c ^ 2 * q ^ ((T : ℤ)-1) := by
      have h := historyX_norm_sq s q hq.le ν V hV ⟨T+1, by omega⟩
      have he : ((T+1 : ℕ) : ℤ)-2 = (T : ℤ)-1 := by omega
      simpa only [he] using h
    have ht := stronglyConvex_gradient_support F hSC hDiff 0 tail
    simp only [hG0, hF0, inner_zero_left, sub_zero, zero_add, htSq] at ht
    change c^2*q^((T : ℤ)-1)/2 ≤ F tail - F 0 +
      ‖s • tail - (s-1) • FocusedLower.historyX s V ⟨T, by omega⟩‖^2/2
    rw [hF0]
    nlinarith only [ht, sq_nonneg ‖s • tail - (s-1) • FocusedLower.historyX s V ⟨T, by omega⟩‖]

end NAGRelative

end

end Lemmata.NesterovExactRate
