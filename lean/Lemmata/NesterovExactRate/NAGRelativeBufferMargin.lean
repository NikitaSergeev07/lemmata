module

public import Lemmata.NesterovExactRate.NAGRelativeBufferRecurrence

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Scalar quadratic residuals and the uniform strict initialization margin.
The origin is included explicitly; all physical tail queries use n >= 1. -/
noncomputable section
open scoped BigOperators InnerProductSpace
namespace NAGRelative
open FocusedLower

theorem scalar_sample_residual (s : ℝ) (hs : 1 < s) (v w : ℝ) :
    FocusedLower.residual s (scalarSample s v) (scalarSample s w) =
      bufferChi s*(v-w)^2 := by
  have hs0 : s ≠ 0 := by linarith
  have hD : s^2-1 ≠ 0 := by nlinarith
  dsimp [FocusedLower.residual, scalarSample, scInterpolationResidual]
  simp only [PiLp.inner_apply, Fin.sum_univ_one, PiLp.sub_apply, PiLp.smul_apply,
    RCLike.inner_apply]
  simp only [conj_trivial, smul_eq_mul]
  unfold bufferChi
  field_simp
  ring

theorem buffer_tail_query_gap (s : ℝ) (hs : 1 < s) (i : ℕ) :
    bufferDelta s ≤ |1-bufferTailQuery s i| := by
  have hb : |bufferTailQuery s i| ≤ bufferMax s := by
    cases i with
    | zero => simpa only [bufferTailQuery, abs_zero] using (buffer_max_bounds s hs).1
    | succ n => exact (buffer_query_uniform_bounds s hs (n+1) (by omega)).2
  have ht : 1 ≤ |1-bufferTailQuery s i| + |bufferTailQuery s i| := by
    simpa using abs_sub_le (1 : ℝ) (bufferTailQuery s i) 0
  unfold bufferDelta
  linarith

theorem buffer_prefix_residual_margin (s : ℝ) (hs : 1 < s) (i : ℕ) :
    FocusedLower.residual s (scalarSample s 1) (scalarSample s (bufferTailQuery s i)) ≤
        -bufferMargin s ∧
      FocusedLower.residual s (scalarSample s (bufferTailQuery s i)) (scalarSample s 1) ≤
        -bufferMargin s := by
  have hp := buffer_margin_pos s hs
  have hg := buffer_tail_query_gap s hs i
  have hsq : bufferDelta s^2 ≤ (1-bufferTailQuery s i)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ hp.1.le (abs_nonneg _)).mpr hg
  have hm := mul_le_mul_of_nonpos_left hsq hp.2.1.le
  rw [scalar_sample_residual s hs, scalar_sample_residual s hs]
  dsimp [bufferMargin]
  constructor
  · nlinarith only [hm]
  · nlinarith only [hm]

/-- Exact saved D06 buffer producer, including actual recurrence decay. -/
theorem buffer_query_uniform_margin : FocusedLower.BufferQueryUniformMargin := by
  intro s hs
  have ha := bufferA_bounds s hs
  have hc := buffer_curvature_and_factor s hs
  have hi := buffer_initial_values s
  have hm := buffer_margin_pos s hs
  exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
    hi.1, hi.2.2.2.1, hm.1, hm.2.2, buffer_query_uniform_bounds s hs,
    scalar_sample_residual s hs,
    fun i ↦ ⟨buffer_tail_query_gap s hs i, buffer_prefix_residual_margin s hs i⟩,
    buffer_geometric_decay s hs⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
