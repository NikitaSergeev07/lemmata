module

public import Lemmata.NesterovExactRate.NAGRelativeGram

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Actual interpolation from the existing proved countable theorem. The
sample residuals and bounds are project premises, never classical fields. -/
noncomputable section
open scoped BigOperators InnerProductSpace
namespace NAGRelative

/-- One common dual-coordinate formula underlying the finite histories and tails. -/
def sampleFromDual (s : ℝ) {d : ℕ} (r σ : Space d) (v : ℝ) : FocusedLower.Sample d :=
  let y := r + (1 / (s^2-1)) • σ
  ⟨y, y + σ, inner ℝ σ y - v - ‖σ‖^2/(2*(s^2-1)) + ‖y‖^2/2⟩

theorem sampleFromDual_coordinates (s : ℝ) {d : ℕ} (r σ : Space d) (v : ℝ) :
    FocusedLower.dualPoint (sampleFromDual s r σ v) = σ ∧
    FocusedLower.dualSlope s (sampleFromDual s r σ v) = r ∧
    FocusedLower.dualValue s (sampleFromDual s r σ v) = v := by
  dsimp [sampleFromDual, FocusedLower.dualSlope, FocusedLower.dualValue, FocusedLower.dualPoint]
  simp only [add_sub_cancel_left, add_sub_cancel_right, true_and]
  ring

theorem residual_dual_gap (s : ℝ) (hs : 1 < s) {d : ℕ} (a b : FocusedLower.Sample d) :
    FocusedLower.residual s a b = FocusedLower.dualValue s a +
      inner ℝ (FocusedLower.dualSlope s a)
        (FocusedLower.dualPoint b - FocusedLower.dualPoint a) - FocusedLower.dualValue s b := by
  have h := scInterpolationResidual_eq_dualMinorantGap 1 (s^2)
    (by nlinarith : s^2 ≠ 0) (by nlinarith : s^2-1 ≠ 0)
    b.y b.g b.value a.y a.g a.value
  simpa [FocusedLower.residual, FocusedLower.dualValue, FocusedLower.dualSlope,
    FocusedLower.dualPoint, real_inner_self_eq_norm_sq, div_eq_mul_inv, mul_comm] using h

/-- Apply the existing countable interpolator to these exact sample predicates,
then derive the global minimum at zero from the matched actual gradient. -/
theorem countable_samples_interpolate (s : ℝ) (hs : 1 < s) {d : ℕ}
    (S : ℕ → FocusedLower.Sample d) (h0 : S 0 = FocusedLower.origin d)
    (R C : ℝ) (hR : ∀ i, ‖FocusedLower.dualSlope s (S i)‖ ≤ R)
    (hC : ∀ i, FocusedLower.dualIntercept s (S i) ≤ C)
    (hres : ∀ i j, FocusedLower.residual s (S i) (S j) ≤ 0) :
    ∃ F : Space d → ℝ, FocusedLower.Interpolates s S F := by
  obtain ⟨F, hD, hSC, hL, hM⟩ := countableSmoothStronglyConvexInterpolate 1 (s^2)
    (by norm_num) (by nlinarith) (fun i ↦ (S i).y) (fun i ↦ (S i).g)
    (fun i ↦ (S i).value) R C
    (by simpa [FocusedLower.dualSlope, FocusedLower.dualPoint] using hR)
    (by simpa [FocusedLower.dualIntercept, FocusedLower.dualValue,
      FocusedLower.dualSlope, FocusedLower.dualPoint, real_inner_self_eq_norm_sq,
      div_eq_mul_inv, mul_comm] using hC) hres
  have hm0 := hM 0
  rw [h0] at hm0
  change F 0 = 0 ∧ gradient F 0 = 0 at hm0
  refine ⟨F, ⟨hD, hSC, hL, hm0.1, hm0.2, ?_⟩, hM⟩
  rw [isMinOn_iff]
  intro x _
  have hx := stronglyConvex_gradient_support F hSC hD 0 x
  rw [hm0.2, inner_zero_left, sub_zero] at hx
  nlinarith only [hx, sq_nonneg ‖x‖]

/-- Finite samples have explicit finite dual-data bounds. No norm bound is
assumed in order to invoke the countable extension theorem. -/
theorem finite_sample_dual_bounds (s : ℝ) {d : ℕ} {ι : Type*} [Fintype ι]
    (S : ι → FocusedLower.Sample d) :
    ∃ R C : ℝ, 0 ≤ R ∧ 0 ≤ C ∧ ∀ i,
      ‖FocusedLower.dualSlope s (S i)‖ ≤ R ∧ FocusedLower.dualIntercept s (S i) ≤ C := by
  classical
  refine ⟨∑ i, ‖FocusedLower.dualSlope s (S i)‖,
    ∑ i, |FocusedLower.dualIntercept s (S i)|,
    Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _),
    Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _), ?_⟩
  intro i
  exact ⟨Finset.single_le_sum (fun j _ ↦ norm_nonneg (FocusedLower.dualSlope s (S j)))
      (Finset.mem_univ i),
    (le_abs_self _).trans (Finset.single_le_sum
      (fun j _ ↦ abs_nonneg (FocusedLower.dualIntercept s (S j))) (Finset.mem_univ i))⟩

/-- Extend exactly a finite sample list containing the origin. The countable
sequence repeats the origin after exhausting that list. -/
theorem finite_samples_interpolate (s : ℝ) (hs : 1 < s) {d T : ℕ}
    (S : Option (Fin T) → FocusedLower.Sample d) (h0 : S none = FocusedLower.origin d)
    (hres : ∀ i j, FocusedLower.residual s (S i) (S j) ≤ 0) :
    ∃ F : Space d → ℝ, FocusedLower.ObjectiveAtOrigin s F ∧ ∀ i, FocusedLower.Matches F (S i) := by
  classical
  let e : ℕ → Option (Fin T) := fun n ↦ if h : 1 ≤ n ∧ n ≤ T then
    some ⟨n-1, by omega⟩ else none
  have he0 : e 0 = none := by simp [e]
  have hes (i : Fin T) : e (i.val+1) = some i := by
    simp [e, Nat.lt_iff_add_one_le.mp i.isLt]
  obtain ⟨R, C, _, _, hb⟩ := finite_sample_dual_bounds s S
  obtain ⟨F, hF, hM⟩ := countable_samples_interpolate s hs (fun n ↦ S (e n))
    (by rw [he0, h0]) R C (fun n ↦ (hb (e n)).1) (fun n ↦ (hb (e n)).2)
    (fun i j ↦ hres (e i) (e j))
  refine ⟨F, hF, ?_⟩
  intro i
  cases i with
  | none => simpa only [he0] using hM 0
  | some i => simpa only [hes] using hM (i.val+1)

end NAGRelative

end

end Lemmata.NesterovExactRate
