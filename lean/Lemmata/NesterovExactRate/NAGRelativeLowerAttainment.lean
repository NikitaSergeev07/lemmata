module

public import Lemmata.NesterovExactRate.NAGRelativeSplicePersistence
public import Lemmata.NesterovExactRate.NAGRelativeQuadratic

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Unconditional persistent attainment of the independently defined variational
optimum, and hence its lower bound for both original rate quantifier orders.
The strict-gap branch uses the complete countable splice. Equality uses the
scalar quadratic fallback; the unit-condition endpoint is separate. This does
not assert the still-open class-wide sharp upper bound or main exact-rate theorem. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace NAGRelative
open FocusedLower

/-- Fixed atomic data yield one fixed, genuinely standard-start instance, not
an objective selected separately at each horizon. -/
theorem standard_start_instance_of_atoms (s q φ : ℝ) (hs : 1 < s) (hgap : qZero s < q)
    (hq1 : q < 1) (ν : ProbabilityMeasure Angle) (hν : allLags s q ν φ)
    (A : Atoms) (hA : AtomicData ν A) :
    ∃ a : Instance (s^2), a.d = modeDimension A+1 ∧ a.minimizer = 0 ∧
      persistentRate a = ENNReal.ofReal q := by
  have hq : 0 < q := (sq_nonneg (1-1/s)).trans_lt hgap
  obtain ⟨_, _, B, hB⟩ := prefix_both_residuals_bounded s q φ hs hq hq1 ν hν A hA
  obtain ⟨_, _, hX, _, _, F, hF⟩ :=
    splice_countable_interpolant s q φ hs hgap hq1 ν hν A hA B hB
  have ht := splice_is_actual_trajectory s q φ hs hgap hq1 ν hν A hA B hB F hF hX
  have hp := splice_persistent_limsup s q φ hs hgap hq1 ν hν A hA B hB F hF hX ht.1
  exact ⟨spliceInstance s q φ B A F hF hX, rfl, rfl, hp.2⟩

/-- The equality branch does not assume finite support at the quadratic factor. -/
theorem optimal_standard_start_instance_sq (s : ℝ) (hs : 1 < s) :
    ∃ a : Instance (s^2), persistentRate a = ENNReal.ofReal (qStar s) := by
  have ha := variational_optimum_attained s hs
  rcases lt_or_eq_of_le ha.2.2.1 with hgap | heq
  · obtain ⟨ν, φ, hν⟩ := ha.1.2.2
    obtain ⟨A, hA⟩ := optimal_allLags_atomicData s hs hgap ν φ hν
    obtain ⟨a, _, _, hp⟩ := standard_start_instance_of_atoms s (qStar s) φ hs hgap
      ha.1.2.1 ν hν A hA
    exact ⟨a, hp⟩
  · refine ⟨quadraticInstance (s^2) (by nlinarith), ?_⟩
    rw [← heq]
    exact quadratic_persistent_rate s hs

/-- A headline lower-bound endpoint in the original condition-number variable.
It covers every κ≥1 and uses the original objective class and initialization. -/
theorem variational_optimum_persistent_attained (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ a : Instance κ, persistentRate a = ENNReal.ofReal (qStar (Real.sqrt κ)) := by
  rcases eq_or_lt_of_le hκ with heq | hgt
  · subst κ
    exact ⟨quadraticInstance 1 le_rfl, by simpa [qStar_one] using kappa_one_persistent _⟩
  · have hsqrt : 1 < Real.sqrt κ := by
      simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hgt
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 1 < s ∧ κ = s^2 :=
      ⟨Real.sqrt κ, hsqrt, (Real.sq_sqrt (by linarith : 0 ≤ κ)).symm⟩
    simpa only [Real.sqrt_sq (by linarith : 0 ≤ s)] using optimal_standard_start_instance_sq s hs

/-- Lower bounds only. The reverse inequalities, their uniform constants, and
the main exact-rate theorem remain separate obligations. -/
theorem variational_optimum_le_both_rates (κ : ℝ) (hκ : 1 ≤ κ) :
    ENNReal.ofReal (qStar (Real.sqrt κ)) ≤ rhoFix κ ∧
      ENNReal.ofReal (qStar (Real.sqrt κ)) ≤ rhoHor κ := by
  obtain ⟨a, ha⟩ := variational_optimum_persistent_attained κ hκ
  have hf : ENNReal.ofReal (qStar (Real.sqrt κ)) ≤ rhoFix κ := by
    rw [← ha]
    exact le_iSup (fun b : Instance κ ↦ persistentRate b) a
  refine ⟨hf, hf.trans ?_⟩
  rw [rhoHor_eq_existing]
  exact fixedObjectiveRate_le_horizonDependentRate (error (κ := κ))

end NAGRelative

end

end Lemmata.NesterovExactRate
