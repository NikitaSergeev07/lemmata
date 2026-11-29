module

public import Lemmata.NesterovExactRate.NAGRelativeSpectralBounds

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Strict inequalities for the frozen deterministic scalar buffer. No choice
of a different buffer parameter, initial state, or curvature is made here. -/
noncomputable section
namespace NAGRelative
open FocusedLower

theorem momentum_pos_lt_one (s : ℝ) (hs : 1 < s) :
    0 < momentum s ∧ momentum s < 1 := by
  constructor
  · exact div_pos (by linarith) (by linarith)
  · exact (div_lt_one (by linarith : 0 < s+1)).mpr (by linarith)

/-- All three strict upper bounds use the literal half-minimum in the contract. -/
theorem bufferA_bounds (s : ℝ) (hs : 1 < s) :
    0 < bufferA s ∧ bufferA s < 1 - 1/s^2 ∧
      bufferA s < 4*momentum s/(1+momentum s)^2 ∧
      bufferA s < 1/(1+2*momentum s) := by
  have hβ := (momentum_pos_lt_one s hs).1
  have hs2 : 0 < s^2 := by positivity
  have h1 : 0 < 1-1/s^2 := sub_pos.mpr ((div_lt_one hs2).mpr (by nlinarith))
  have h2 : 0 < 4*momentum s/(1+momentum s)^2 := by positivity
  have h3 : 0 < 1/(1+2*momentum s) := by positivity
  have hm : 0 < min (1-1/s^2)
      (min (4*momentum s/(1+momentum s)^2) (1/(1+2*momentum s))) :=
    lt_min h1 (lt_min h2 h3)
  have hh : bufferA s < min (1-1/s^2)
      (min (4*momentum s/(1+momentum s)^2) (1/(1+2*momentum s))) := by
    unfold bufferA
    linarith
  exact ⟨by unfold bufferA; positivity,
    hh.trans_le (min_le_left _ _),
    hh.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
    hh.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩

theorem buffer_curvature_and_factor (s : ℝ) (hs : 1 < s) :
    1 < bufferCurvature s ∧ bufferCurvature s < s^2 ∧
      0 < bufferA s * momentum s ∧ bufferA s * momentum s < qZero s := by
  have ha := bufferA_bounds s hs
  have hβ := (momentum_pos_lt_one s hs).1
  have hs2 : 0 < s^2 := by positivity
  have hn : s ≠ 0 := by linarith
  have hid : 1-1/s^2 = (s^2-1)/s^2 := by field_simp
  have ham : bufferA s * s^2 < s^2-1 :=
    (lt_div_iff₀ hs2).mp (hid ▸ ha.2.1)
  have hq : (1-1/s^2)*momentum s = qZero s := by
    unfold momentum qZero
    field_simp
    ring
  refine ⟨?_, ?_, mul_pos ha.1 hβ, ?_⟩
  · unfold bufferCurvature
    nlinarith
  · unfold bufferCurvature
    nlinarith [mul_pos ha.1 hs2]
  · exact (mul_lt_mul_of_pos_right ha.2.1 hβ).trans_eq hq

/-- The recurrence discriminant is strictly negative, written with positive sign. -/
theorem buffer_discriminant_pos (s : ℝ) (hs : 1 < s) :
    0 < 4*(bufferA s*momentum s) - (bufferA s*(1+momentum s))^2 := by
  have ha := bufferA_bounds s hs
  have hβ := (momentum_pos_lt_one s hs).1
  have hd : 0 < (1+momentum s)^2 := by positivity
  have hm := (lt_div_iff₀ hd).mp ha.2.2.1
  have hh := mul_lt_mul_of_pos_left hm ha.1
  nlinarith only [hh]

theorem buffer_max_bounds (s : ℝ) (hs : 1 < s) :
    0 ≤ bufferMax s ∧ bufferMax s < 1 := by
  have ha := bufferA_bounds s hs
  have hβ := momentum_pos_lt_one s hs
  have ha1 : bufferA s < 1 := by
    have hp : 0 < 1/s^2 := by positivity
    linarith [ha.2.1]
  have hp : 0 < 1+momentum s := by linarith [hβ.1]
  have hupper := mul_lt_mul_of_pos_left ha1 hp
  have hlower := mul_pos hp ha.1
  have hab : |(1+momentum s)*bufferA s-momentum s| < 1 :=
    abs_lt.mpr ⟨by linarith [hβ.2], by linarith⟩
  have hlast : bufferA s*(1+2*momentum s) < 1 :=
    (lt_div_iff₀ (by linarith [hβ.1])).mp ha.2.2.2
  exact ⟨(abs_nonneg _).trans (le_max_left _ _), max_lt hab hlast⟩

theorem buffer_margin_pos (s : ℝ) (hs : 1 < s) :
    0 < bufferDelta s ∧ bufferChi s < 0 ∧ 0 < bufferMargin s := by
  have hc := buffer_curvature_and_factor s hs
  have hδ : 0 < bufferDelta s := sub_pos.mpr (buffer_max_bounds s hs).2
  have hχ : bufferChi s < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.mpr hc.1) (sub_neg.mpr hc.2.1))
    (by nlinarith : 0 < 2*(s^2-1))
  exact ⟨hδ, hχ, mul_pos (neg_pos.mpr hχ) (sq_pos_of_pos hδ)⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
