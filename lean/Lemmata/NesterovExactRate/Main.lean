module

public import Lemmata.NesterovExactRate.Statement
public import Lemmata.NesterovExactRate.NAGDiskReduction
public import Lemmata.NesterovExactRate.NAGRelativeAngularRate

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Public verification entry point for the NAG paper's Section 3 and
Theorem 4.1. These declarations use the literal fixed-disk optimization and
have no external classical stability premise. See the proof-free `Statement` module. -/
noncomputable section
open NAGRelative NAGPaper Filter Set
open scoped Topology

private theorem one_le_sqrt {κ : ℝ} (hκ : 1 ≤ κ) : 1 ≤ Real.sqrt κ := by
  simpa using Real.sqrt_le_sqrt hκ

-- DOCS_BEGIN_MAIN
/-- Theorem 4.1, including the boundary `κ = 1`. The two rate orders use the
paper's normalized squared iterate distance and full class of admissible
standard-start instances. The value is the *disk* optimum, not a definition
in terms of either rate. -/
theorem exact_asymptotic_rate : ExactAsymptoticRate := by
  intro κ hκ
  rw [diskOptimum_eq_qStar _ (one_le_sqrt hκ)]
  exact exact_angular_rate κ hκ

/-- The disk and angular optimization problems have the same optimum. -/
theorem common_circle_reduction : CommonCircleReduction :=
  NAGPaper.common_circle_reduction
-- DOCS_END_MAIN

/-- The strict-factor bound is uniform in the dimension, objective, initial
point and iteration count. Nothing is asserted about the prefactor at the
optimum. -/
theorem uniform_error_bound (κ : ℝ) (hκ : 1 < κ) (q : ℝ)
    (hq : diskOptimum (Real.sqrt κ) < q) (hq1 : q < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : Instance κ, ∀ n : ℕ, errorReal a n ≤ C*q^n := by
  rw [diskOptimum_eq_qStar _ (one_le_sqrt hκ.le)] at hq
  exact uniform_error_bound_angular κ hκ q hq hq1

/-- The curvature-one scalar quadratic attains the disk optimum when the
classical bracket is sharp at its lower end. -/
theorem quadratic_fallback (κ : ℝ) (hκ : 1 < κ)
    (h : diskOptimum (Real.sqrt κ) = (1 - 1 / Real.sqrt κ)^2) :
    ∃ a : Instance κ, a.d = 1 ∧ a.objective = (fun w ↦ ‖w‖^2/2) ∧
      persistentRate a = ENNReal.ofReal (diskOptimum (Real.sqrt κ)) := by
  rw [h]
  exact curvature_one_standard_start_rate κ hκ

/-- The endpoint assertion in Theorem 4.1 as the condition number decreases to one. -/
theorem rate_tendsto_at_one :
    Tendsto (fun κ : ℝ ↦ diskOptimum (Real.sqrt κ)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hu : ContinuousAt (fun κ : ℝ ↦ 1 - 1 / Real.sqrt κ) 1 :=
    continuousAt_const.sub (continuousAt_const.div Real.continuous_sqrt.continuousAt (by simp))
  have hu' : Tendsto (fun κ : ℝ ↦ 1 - 1 / Real.sqrt κ) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa using hu.tendsto.mono_left nhdsWithin_le_nhds
  have hκ : ∀ᶠ κ : ℝ in 𝓝[>] (1 : ℝ), 1 ≤ κ :=
    (show ∀ᶠ κ in 𝓝[>] (1 : ℝ), κ ∈ Ioi (1 : ℝ) from self_mem_nhdsWithin).mono
      (fun _ h ↦ (mem_Ioi.mp h).le)
  refine squeeze_zero' ?_ ?_ hu'
  · filter_upwards [hκ] with κ h
    exact (sq_nonneg _).trans (exact_asymptotic_rate κ h).2.2.2.1
  · exact hκ.mono fun κ h ↦ (exact_asymptotic_rate κ h).2.2.2.2

/-- The other endpoint assertion in Theorem 4.1. This is the classical-bracket
limit, not the sharp first-order coefficient in Corollary 4.3. -/
theorem rate_tendsto_at_infinity :
    Tendsto (fun κ : ℝ ↦ diskOptimum (Real.sqrt κ)) atTop (𝓝 1) := by
  have hu : Tendsto (fun κ : ℝ ↦ 1 - 1 / Real.sqrt κ) atTop (𝓝 1) := by
    simpa only [one_div, sub_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
  have hl : Tendsto (fun κ : ℝ ↦ (1 - 1 / Real.sqrt κ)^2) atTop (𝓝 1) := by
    simpa using hu.pow 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ h
    exact (exact_asymptotic_rate κ h).2.2.2.1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ h
    exact (exact_asymptotic_rate κ h).2.2.2.2

end

end Lemmata.NesterovExactRate
