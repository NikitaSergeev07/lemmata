module

public import Lemmata.NesterovExactRate.NAGRelativeShiftedGradient

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Actual centered exponential feedback has sharp dimension- and horizon-free
prefix gain κ-1 for every q>0. The matched homotopies therefore map L2 inputs
to L2 outputs, without invoking any stability or strict-IQC theorem. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis

theorem shifted_gradient_lipschitz {κ : ℝ} (a : Instance κ) (hκ : 1 < κ) :
    LipschitzWith (κ-1).toNNReal (shiftedGradient a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_eq_norm, Real.coe_toNNReal _ (by linarith : 0 ≤ κ-1)] using
    shifted_gradient_norm_sub_le a hκ x y

theorem centered_gradient_vector {κ : ℝ} (a : Instance κ) (q : ℝ)
    (u : Seq a.d) (n : ℕ) :
    WithLp.toLp 2 (centeredScaledGradient a q u n) =
      (Real.sqrt q ^ n)⁻¹ • shiftedGradient a (Real.sqrt q ^ n • WithLp.toLp 2 (u n)) := rfl

/-- Exponential factors cancel exactly at each time; no gain depending on q or n. -/
theorem centered_gradient_norm_le {κ : ℝ} (a : Instance κ) (hκ : 1 < κ)
    (q : ℝ) (hq : 0 < q) (u : Seq a.d) (n : ℕ) :
    ‖(WithLp.toLp 2 (centeredScaledGradient a q u n) : Space a.d)‖ ≤
      (κ-1)*‖(WithLp.toLp 2 (u n) : Space a.d)‖ := by
  have hp : 0 < Real.sqrt q ^ n := pow_pos (Real.sqrt_pos.mpr hq) n
  have h := shifted_gradient_norm_sub_le a hκ
    (Real.sqrt q ^ n • WithLp.toLp 2 (u n)) 0
  rw [shifted_gradient_zero, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos hp] at h
  rw [centered_gradient_vector, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  calc
    _ ≤ (Real.sqrt q ^ n)⁻¹ * ((κ-1)*(Real.sqrt q ^ n*‖WithLp.toLp 2 (u n)‖)) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)
    _ = (κ-1)*‖(WithLp.toLp 2 (u n) : Space a.d)‖ := by field_simp

theorem centered_gradient_prefix_gain {κ : ℝ} (a : Instance κ) (hκ : 1 < κ)
    (q : ℝ) (hq : 0 < q) (u : Seq a.d) (N : ℕ) :
    energy (centeredScaledGradient a q u) N ≤ (κ-1)^2*energy u N := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have h := centered_gradient_norm_le a hκ q hq u n
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  simpa only [mul_pow, EuclideanSpace.real_norm_sq_eq] using hs

/-- Exact saved auxiliary producer, outside the 25-contract inventory. The
single gain is fixed before signals/horizons, and actual L2 membership follows. -/
theorem scaled_gradient_bounded_causal : GradientContracts.scaled_gradient_bounded_causal := by
  intro κ hκ q hq a
  have hb : Bounded (centeredScaledGradient a q) :=
    ⟨κ-1, by linarith, centered_gradient_prefix_gain a hκ q hq⟩
  refine ⟨centeredScaledGradient_causal a q, hb, centered_gradient_prefix_gain a hκ q hq, ?_⟩
  intro tau _hτ u hu
  exact bounded_maps_l2 (SourceFourier.scaled_bounded hb tau) hu

end NAGRelative

end

end Lemmata.NesterovExactRate
