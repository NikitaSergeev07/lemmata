module

public import Lemmata.NesterovExactRate.NAGRelativeSeparatorLimit

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Finite concentration is now obtained by constructing the previously missing
separator limit. The strict-gap branch is explicit; no infinite NAG trajectory,
real spectral realization, or standard-start splice is asserted here. -/
noncomputable section
open MeasureTheory
open scoped Topology
namespace NAGRelative
open FocusedLower

/-- Every optimal all-lag measure in the strict-gap branch has finite support and
finite concentration. Its measure and potential are fixed BEFORE limit extraction. -/
theorem optimal_allLags_finite_concentration (s : ℝ) (hs : 1 < s)
    (hgap : qZero s < qStar s) (ν : ProbabilityMeasure Angle) (φ : ℝ)
    (hν : allLags s (qStar s) ν φ) :
    (ν : Measure Angle).support.Finite ∧ ∃ N : ℕ, ∃ θ : Fin N → Angle,
      ∀ᵐ x ∂(ν : Measure Angle), x ∈ Set.range θ := by
  have hq1 := (variational_optimum_attained s hs).1.2.1
  let lo := (qZero s+qStar s)/2
  let hi := (qStar s+1)/2
  have hlo : qZero s < lo := by dsimp [lo]; linarith
  have hl : lo < qStar s := by dsimp [lo]; linarith
  have hh : qStar s < hi := by dsimp [hi]; linarith
  have hhi : hi < 1 := by dsimp [hi]; linarith
  obtain ⟨δ, d0, M, hB, _, _, _⟩ := normalized_cycle_common_strip s lo hi hs hlo (hl.trans hh) hhi
  obtain ⟨L, hQ⟩ := normalized_cycle_uniform_q_derivative s lo hi δ d0 M hs hlo
    (hl.trans hh) hhi hB
  obtain ⟨_, _, W, sub, Φ, hSL⟩ := normalized_separator_nonzero_limit s lo hi δ d0 M L
    hs hlo hl hh hhi hB hQ
  exact optimal_finite_concentration_of_separator_limit s lo hi δ d0 M hs hlo hl hh hhi
    hB ν φ hν W sub Φ hSL

/-- Exact saved D04-F endpoint. Neither finite concentration nor a SeparatorLimit
is an input. Atomic weights, real modes and a persistent cold-start witness remain separate. -/
theorem optimal_measure_finite_support (s : ℝ) (hs : 1 < s) (hgap : qZero s < qStar s) :
    ∃ ν : ProbabilityMeasure Angle, ∃ φ : ℝ, allLags s (qStar s) ν φ ∧
      ∃ N : ℕ, ∃ θ : Fin N → Angle, ∀ᵐ x ∂(ν : Measure Angle), x ∈ Set.range θ := by
  obtain ⟨ν, φ, hν⟩ := (variational_optimum_attained s hs).1.2.2
  exact ⟨ν, φ, hν, (optimal_allLags_finite_concentration s hs hgap ν φ hν).2⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
