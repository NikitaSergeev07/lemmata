module

public import Lemmata.NesterovExactRate.NAGRelativeFiniteInduction
public import Lemmata.NesterovExactRate.NAGRelativeRateAssembly

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Unconditional assembly for the angular rate problem. The older relative
endpoint and its frozen type are unchanged. No classical stability interface
is needed: the upper estimate uses the proved finite induction. -/
noncomputable section
namespace NAGRelative

/-- Uniform bound at each strict factor, in the original condition-number variable. -/
theorem uniform_error_bound_angular (κ : ℝ) (hκ : 1 < κ)
    (q : ℝ) (hqs : qStar (Real.sqrt κ) < q) (hq1 : q < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : Instance κ, ∀ n : ℕ, errorReal a n ≤ C*q^n := by
  have hs : 1 < Real.sqrt κ := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hκ
  have hb := uniform_error_bound_finite_induction (Real.sqrt κ) q hs hqs hq1
  rw [Real.sq_sqrt (by linarith : 0 ≤ κ)] at hb
  exact hb

/-- The exact (independently defined) all-lag angular factor for both rate orders,
attained by one fixed standard-start instance. The paper uses the equivalent disk
optimum; its identification is proved in the disk development. -/
theorem exact_angular_rate (κ : ℝ) (hκ : 1 ≤ κ) :
    rhoFix κ = ENNReal.ofReal (qStar (Real.sqrt κ)) ∧
    rhoHor κ = ENNReal.ofReal (qStar (Real.sqrt κ)) ∧
    (∃ a : Instance κ, persistentRate a = ENNReal.ofReal (qStar (Real.sqrt κ))) ∧
    qZero (Real.sqrt κ) ≤ qStar (Real.sqrt κ) ∧
    qStar (Real.sqrt κ) ≤ 1 - 1 / Real.sqrt κ := by
  have hatt := variational_optimum_persistent_attained κ hκ
  rcases hκ.eq_or_lt with h | h
  · subst κ
    refine ⟨?_, ?_, hatt, by simp [qZero], by simp⟩
    · simpa using kappa_one_complete.1
    · simpa using kappa_one_complete.2.1
  · have hs : 1 < Real.sqrt κ := by
      simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) h
    have hb := (variational_optimum_attained (Real.sqrt κ) hs).2.2
    obtain ⟨hfix, hhor⟩ := rates_equal_of_uniform_estimates κ h (fun q hqs hq1 ↦ by
      obtain ⟨C, hC, hu⟩ := uniform_error_bound_angular κ h q hqs hq1
      exact ⟨C, zero_le_one.trans hC, hu⟩)
    exact ⟨hfix, hhor, hatt, hb⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
