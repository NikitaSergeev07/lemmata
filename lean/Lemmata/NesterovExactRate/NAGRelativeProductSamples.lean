module

public import Lemmata.NesterovExactRate.NAGRelativeBufferMargin
public import Lemmata.NesterovExactRate.NAGRelativePrefixBounds

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Exact orthogonal-product algebra for the frozen combined samples. The
spectral value scales quadratically while its query and gradient scale linearly.
No compatibility, interpolant, or trajectory is assumed. -/
noncomputable section
open scoped BigOperators InnerProductSpace
namespace NAGRelative
open FocusedLower

theorem join_add {d : ℕ} (u w : ℝ) (v x : Space d) :
    join u v + join w x = join (u+w) (v+x) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

theorem join_sub {d : ℕ} (u w : ℝ) (v x : Space d) :
    join u v - join w x = join (u-w) (v-x) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

theorem join_smul {d : ℕ} (c u : ℝ) (v : Space d) :
    c • join u v = join (c*u) (c • v) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

theorem join_zero (d : ℕ) : join 0 (0 : Space d) = 0 := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

theorem join_inner {d : ℕ} (u w : ℝ) (v x : Space d) :
    inner ℝ (join u v) (join w x) = u*w + inner ℝ v x := by
  simp only [join, PiLp.inner_apply, Fin.sum_univ_succ,
    Fin.cases_zero, Fin.cases_succ, RCLike.inner_apply, conj_trivial]
  ring

theorem join_norm_sq {d : ℕ} (u : ℝ) (v : Space d) :
    ‖join u v‖^2 = u^2+‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq, join_inner, real_inner_self_eq_norm_sq]
  ring

theorem join_norm_le {d : ℕ} (u : ℝ) (v : Space d) :
    ‖join u v‖ ≤ |u|+‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ |u|+‖v‖)).mp
  rw [join_norm_sq]
  nlinarith [sq_abs u, mul_nonneg (abs_nonneg u) (norm_nonneg v)]

theorem join_ne_zero_of_first {d : ℕ} (u : ℝ) (v : Space d) (hu : u ≠ 0) :
    join u v ≠ 0 := by
  intro h
  apply hu
  simpa [join] using congrArg (fun x : Space (d+1) ↦ x 0) h

theorem productSample_origin (s ε : ℝ) (d : ℕ) :
    productSample s ε 0 (origin d) = origin (d+1) := by
  simp [productSample, origin, join_zero]

/-- The exact original residual splits into the scalar quadratic residual and
one squared scaling of the original ordered spectral residual. -/
theorem productSample_residual (s ε v w : ℝ) (hs : 1 < s) {d : ℕ} (a b : Sample d) :
    FocusedLower.residual s (productSample s ε v a) (productSample s ε w b) =
      bufferChi s*(v-w)^2 + ε^2*FocusedLower.residual s a b := by
  have hc := scalar_sample_residual s hs v w
  dsimp [FocusedLower.residual, scalarSample, scInterpolationResidual] at hc
  simp only [PiLp.inner_apply, Fin.sum_univ_one, PiLp.sub_apply, PiLp.smul_apply,
    RCLike.inner_apply, conj_trivial, smul_eq_mul] at hc
  rw [← hc]
  dsimp [FocusedLower.residual, productSample, scInterpolationResidual]
  simp only [join_sub, join_smul, join_inner, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  ring

theorem sample_residual_self (s : ℝ) {d : ℕ} (a : Sample d) :
    FocusedLower.residual s a a = 0 := by
  simp [FocusedLower.residual, scInterpolationResidual]

theorem sample_residual_origin_intercept (s : ℝ) (hs : 1 < s) {d : ℕ} (a : Sample d) :
    FocusedLower.residual s a (origin d) = dualIntercept s a := by
  rw [residual_dual_gap s hs]
  simp only [(origin_dual_coordinates s d).1, (origin_dual_coordinates s d).2.2,
    zero_sub, inner_neg_right, sub_zero]
  rfl

/-- A uniform query/gradient box gives a uniform dual-slope bound, also in
zero dimension. The intercept is handled separately by the origin residual. -/
theorem sample_dualSlope_box (s K : ℝ) (hs : 1 < s) {d : ℕ} (a : Sample d)
    (hy : ‖a.y‖ ≤ K) (hg : ‖a.g‖ ≤ K) :
    ‖dualSlope s a‖ ≤ K+(1/(s^2-1))*(2*K) := by
  have hD : 0 < s^2-1 := by nlinarith
  calc
    _ ≤ ‖a.y‖ + ‖(1/(s^2-1)) • (a.g-a.y)‖ := norm_sub_le _ _
    _ = ‖a.y‖ + (1/(s^2-1))*‖a.g-a.y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1/(s^2-1))]
    _ ≤ K+(1/(s^2-1))*(2*K) := by
      have hd := (norm_sub_le a.g a.y).trans (by linarith : ‖a.g‖+‖a.y‖ ≤ 2*K)
      gcongr

end NAGRelative

end

end Lemmata.NesterovExactRate
