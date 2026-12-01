module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Lin's inequality

The binary entropy satisfies `h(p) ≤ 2 log 2 · √(p (1 - p))` on `[0, 1]`, in nats. The function
`ψ(p) = 2 log 2 · √(p (1 - p)) - h(p)` vanishes at `0` and at `1/2`, and its second derivative is
`(1 - log 2 / (2 s)) / s ^ 2` with `s = √(p (1 - p))`. So `ψ` is concave on `[0, p₀]` and convex on
`[p₀, 1/2]`, where `s(p₀) = log 2 / 2`. On the second interval `ψ' ≤ ψ'(1/2) = 0`, so
`ψ ≥ ψ(1/2) = 0`, and on the first interval `ψ` is at least the smaller of its values at the ends.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Set

/-- The function `ψ(p) = 2 log 2 · √(p (1 - p)) - h(p)`. -/
noncomputable def linGap (p : ℝ) : ℝ := 2 * log 2 * √(p * (1 - p)) - binEntropy p

/-- The derivative of `linGap` on `(0, 1)`. -/
noncomputable def linGapDeriv (p : ℝ) : ℝ :=
  log 2 * (1 - 2 * p) / √(p * (1 - p)) - (log (1 - p) - log p)

theorem mul_one_sub_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : 0 < p * (1 - p) :=
  mul_pos h0 (by linarith)

theorem hasDerivAt_sqrt_mul_one_sub {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt (fun p : ℝ => √(p * (1 - p))) ((1 - 2 * p) / (2 * √(p * (1 - p)))) p := by
  have h : HasDerivAt (fun p : ℝ => p * (1 - p)) (1 * (1 - p) + p * (-1)) p :=
    (hasDerivAt_id' p).mul ((hasDerivAt_id' p).const_sub 1)
  refine (h.sqrt (mul_one_sub_pos h0 h1).ne').congr_deriv ?_
  ring

theorem hasDerivAt_linGap {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt linGap (linGapDeriv p) p := by
  have hs : HasDerivAt (fun p : ℝ => 2 * log 2 * √(p * (1 - p)))
      (2 * log 2 * ((1 - 2 * p) / (2 * √(p * (1 - p))))) p :=
    (hasDerivAt_sqrt_mul_one_sub h0 h1).const_mul (2 * log 2)
  have hb := hasDerivAt_binEntropy h0.ne' h1.ne
  have h : HasDerivAt linGap
      (2 * log 2 * ((1 - 2 * p) / (2 * √(p * (1 - p)))) - (log (1 - p) - log p)) p :=
    hs.sub hb
  have hpos : 0 < √(p * (1 - p)) := sqrt_pos.mpr (mul_one_sub_pos h0 h1)
  refine h.congr_deriv ?_
  unfold linGapDeriv
  field_simp

theorem hasDerivAt_linGapDeriv {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt linGapDeriv
      ((1 - log 2 / (2 * √(p * (1 - p)))) / (p * (1 - p))) p := by
  have hpos := mul_one_sub_pos h0 h1
  have hs : 0 < √(p * (1 - p)) := sqrt_pos.mpr hpos
  have hsq : √(p * (1 - p)) ^ 2 = p * (1 - p) := sq_sqrt hpos.le
  have h1p : (1 - p) ≠ 0 := by linarith
  have hnum : HasDerivAt (fun p : ℝ => log 2 * (1 - 2 * p)) (log 2 * (-(2 * 1))) p :=
    (((hasDerivAt_id' p).const_mul 2).const_sub 1).const_mul (log 2)
  have hquot : HasDerivAt (fun p : ℝ => log 2 * (1 - 2 * p) / √(p * (1 - p)))
      ((log 2 * (-(2 * 1)) * √(p * (1 - p)) -
        log 2 * (1 - 2 * p) * ((1 - 2 * p) / (2 * √(p * (1 - p))))) / √(p * (1 - p)) ^ 2) p :=
    hnum.div (hasDerivAt_sqrt_mul_one_sub h0 h1) hs.ne'
  have hl1 : HasDerivAt (fun p : ℝ => log (1 - p)) (-1 / (1 - p)) p :=
    ((hasDerivAt_id' p).const_sub 1).log h1p
  have hl2 : HasDerivAt (fun p : ℝ => log p) (p⁻¹) p := hasDerivAt_log h0.ne'
  have h : HasDerivAt linGapDeriv
      ((log 2 * (-(2 * 1)) * √(p * (1 - p)) -
        log 2 * (1 - 2 * p) * ((1 - 2 * p) / (2 * √(p * (1 - p))))) / √(p * (1 - p)) ^ 2 -
          (-1 / (1 - p) - p⁻¹)) p :=
    hquot.sub (hl1.sub hl2)
  refine h.congr_deriv ?_
  rw [hsq]
  have hp0 : p ≠ 0 := h0.ne'
  generalize √(p * (1 - p)) = s at hs hsq
  have e1 : 4 * s ^ 2 + (1 - 2 * p) ^ 2 = 1 := by
    rw [hsq]
    ring
  have e2 : log 2 * -(2 * 1) * s - log 2 * (1 - 2 * p) * ((1 - 2 * p) / (2 * s)) =
      -(log 2 / (2 * s)) := by
    field_simp
    linear_combination (-log 2) * e1 + (4 * log 2 - 4) * hsq
  rw [e2]
  field_simp
  ring

theorem continuous_linGap : Continuous linGap := by
  unfold linGap
  fun_prop

theorem linGap_zero : linGap 0 = 0 := by simp [linGap]

theorem linGap_half : linGap (1 / 2) = 0 := by
  have h1 : √((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  have h2 : binEntropy (1 / 2) = log 2 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
    exact binEntropy_two_inv
  rw [linGap, h1, h2]
  ring

theorem linGapDeriv_half : linGapDeriv (1 / 2) = 0 := by
  unfold linGapDeriv
  norm_num

theorem linGap_one_sub (p : ℝ) : linGap (1 - p) = linGap p := by
  unfold linGap
  rw [binEntropy_one_sub, show (1 - p) * (1 - (1 - p)) = p * (1 - p) by ring]

/-- The point `p₀` with `p₀ (1 - p₀) = (log 2 / 2) ^ 2`. -/
noncomputable def linPoint : ℝ := (1 - √(1 - log 2 ^ 2)) / 2

theorem log_two_lt_one : log 2 < 1 := by
  have h := log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
  linarith

theorem linPoint_spec :
    0 < linPoint ∧ linPoint < 1 / 2 ∧ linPoint * (1 - linPoint) = (log 2 / 2) ^ 2 := by
  have hL0 : 0 < log 2 := log_pos one_lt_two
  have hL1 := log_two_lt_one
  have h1 : 0 < 1 - log 2 ^ 2 := by nlinarith
  have hr0 : 0 < √(1 - log 2 ^ 2) := sqrt_pos.mpr h1
  have hrsq : √(1 - log 2 ^ 2) ^ 2 = 1 - log 2 ^ 2 := sq_sqrt h1.le
  have hr1 : √(1 - log 2 ^ 2) < 1 := by
    by_contra h
    have h' : 1 ≤ √(1 - log 2 ^ 2) := not_lt.mp h
    nlinarith
  unfold linPoint
  refine ⟨by linarith, by linarith, ?_⟩
  linear_combination (-1 / 4 : ℝ) * hrsq

/-- **Lin's inequality** on `[0, 1/2]`. -/
theorem linGap_nonneg_of_le_half {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 1 / 2) : 0 ≤ linGap p := by
  obtain ⟨hp0, hp1, hpq⟩ := linPoint_spec
  have hL0 : 0 < log 2 := log_pos one_lt_two
  -- the second interval
  have hA : ∀ x ∈ Icc linPoint (1 / 2), 0 ≤ linGap x := by
    have hsub : ∀ x ∈ Icc linPoint (1 / 2), 0 < x ∧ x < 1 := fun x hx =>
      ⟨lt_of_lt_of_le hp0 hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
    have hmono : MonotoneOn linGapDeriv (Icc linPoint (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx =>
        ((hasDerivAt_linGapDeriv (hsub x hx).1 (hsub x hx).2).continuousAt).continuousWithinAt)
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        have hx' := hsub x ⟨hx.1.le, hx.2.le⟩
        exact (hasDerivAt_linGapDeriv hx'.1 hx'.2).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        have hx' := hsub x ⟨hx.1.le, hx.2.le⟩
        rw [(hasDerivAt_linGapDeriv hx'.1 hx'.2).deriv]
        have hpos := mul_one_sub_pos hx'.1 hx'.2
        have hs : 0 < √(x * (1 - x)) := sqrt_pos.mpr hpos
        have hge : (log 2 / 2) ^ 2 ≤ x * (1 - x) := by
          rw [← hpq]
          nlinarith [hx.1, hx.2]
        have hs2 : log 2 / 2 ≤ √(x * (1 - x)) := (le_sqrt' (by positivity)).mpr hge
        refine div_nonneg ?_ hpos.le
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
    have hd : ∀ x ∈ Icc linPoint (1 / 2), linGapDeriv x ≤ 0 := fun x hx => by
      have := hmono hx ⟨hp1.le, le_rfl⟩ hx.2
      rwa [linGapDeriv_half] at this
    have hanti : AntitoneOn linGap (Icc linPoint (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) continuous_linGap.continuousOn
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        have hx' := hsub x ⟨hx.1.le, hx.2.le⟩
        exact (hasDerivAt_linGap hx'.1 hx'.2).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        have hx' := hsub x ⟨hx.1.le, hx.2.le⟩
        rw [(hasDerivAt_linGap hx'.1 hx'.2).deriv]
        exact hd x ⟨hx.1.le, hx.2.le⟩
    intro x hx
    have := hanti hx ⟨hp1.le, le_rfl⟩ hx.2
    rwa [linGap_half] at this
  by_cases hcase : linPoint ≤ p
  · exact hA p ⟨hcase, hp⟩
  · -- the first interval
    have hlt : p < linPoint := not_le.mp hcase
    have hsub : ∀ x ∈ Ioo (0 : ℝ) linPoint, 0 < x ∧ x < 1 := fun x hx =>
      ⟨hx.1, lt_trans hx.2 (lt_trans hp1 (by norm_num))⟩
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) linPoint, HasDerivAt (deriv linGap)
        ((1 - log 2 / (2 * √(x * (1 - x)))) / (x * (1 - x))) x := by
      intro x hx
      have hx' := hsub x hx
      refine (hasDerivAt_linGapDeriv hx'.1 hx'.2).congr_of_eventuallyEq ?_
      have hopen : Ioo (0 : ℝ) 1 ∈ nhds x := Ioo_mem_nhds hx'.1 hx'.2
      filter_upwards [hopen] with y hy
      exact (hasDerivAt_linGap hy.1 hy.2).deriv
    have hconc : ConcaveOn ℝ (Icc 0 linPoint) linGap := by
      refine concaveOn_of_deriv2_nonpos (convex_Icc _ _) continuous_linGap.continuousOn
        (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        have hx' := hsub x hx
        exact (hasDerivAt_linGap hx'.1 hx'.2).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        exact (hderiv x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        have hx' := hsub x hx
        rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
          (hderiv x hx).deriv]
        have hpos := mul_one_sub_pos hx'.1 hx'.2
        have hs : 0 < √(x * (1 - x)) := sqrt_pos.mpr hpos
        have hle : x * (1 - x) ≤ (log 2 / 2) ^ 2 := by
          rw [← hpq]
          nlinarith [hx.1, hx.2, hp1]
        have hs2 : √(x * (1 - x)) ≤ log 2 / 2 := by
          calc √(x * (1 - x)) ≤ √((log 2 / 2) ^ 2) := sqrt_le_sqrt hle
            _ = log 2 / 2 := sqrt_sq (by positivity)
        refine div_nonpos_of_nonpos_of_nonneg ?_ hpos.le
        rw [sub_nonpos, one_le_div (by positivity)]
        linarith
    have hmin := hconc.min_le_of_mem_Icc ⟨le_rfl, hp0.le⟩ ⟨hp0.le, le_rfl⟩ ⟨h0, hlt.le⟩
    rw [linGap_zero] at hmin
    exact le_trans (le_min le_rfl (hA linPoint ⟨le_rfl, hp1.le⟩)) hmin

/-- **Lin's inequality.** For `0 ≤ p ≤ 1`, the binary entropy of `p`, in nats, is at most
`2 log 2 · √(p (1 - p))`. -/
theorem binEntropy_le_sqrt {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    binEntropy p ≤ 2 * log 2 * √(p * (1 - p)) := by
  have h : 0 ≤ linGap p := by
    by_cases hp : p ≤ 1 / 2
    · exact linGap_nonneg_of_le_half h0 hp
    · rw [← linGap_one_sub]
      exact linGap_nonneg_of_le_half (by linarith) (by linarith)
  unfold linGap at h
  linarith

/-- **Lin's inequality, homogeneous form.** For nonnegative `q₀` and `q₁`, the entropy of the
split of `q₀ + q₁` into `q₀` and `q₁` is at most `2 log 2 · √(q₀ q₁)`. -/
theorem negMulLog_add_le {q₀ q₁ : ℝ} (h0 : 0 ≤ q₀) (h1 : 0 ≤ q₁) :
    negMulLog q₀ + negMulLog q₁ - negMulLog (q₀ + q₁) ≤ 2 * log 2 * √(q₀ * q₁) := by
  rcases eq_or_lt_of_le (add_nonneg h0 h1) with hs | hs
  · have e0 : q₀ = 0 := by linarith
    have e1 : q₁ = 0 := by linarith
    simp [e0, e1]
  · set s := q₀ + q₁ with hs_def
    have hp0 : 0 ≤ q₁ / s := div_nonneg h1 hs.le
    have hp1 : q₁ / s ≤ 1 := by
      rw [div_le_one hs]
      linarith
    have hlin := binEntropy_le_sqrt hp0 hp1
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub] at hlin
    have e0 : q₀ = s * (1 - q₁ / s) := by
      field_simp
      linarith
    have e1 : q₁ = s * (q₁ / s) := by field_simp
    have hneg0 : negMulLog q₀ = (1 - q₁ / s) * negMulLog s + s * negMulLog (1 - q₁ / s) := by
      conv_lhs => rw [e0]
      exact negMulLog_mul _ _
    have hneg1 : negMulLog q₁ = (q₁ / s) * negMulLog s + s * negMulLog (q₁ / s) := by
      conv_lhs => rw [e1]
      exact negMulLog_mul _ _
    have hsqrt : √(q₀ * q₁) = s * √(q₁ / s * (1 - q₁ / s)) := by
      have e : q₀ * q₁ = s ^ 2 * (q₁ / s * (1 - q₁ / s)) := by
        have hq0 : q₀ = s - q₁ := by
          rw [hs_def]
          ring
        rw [hq0]
        field_simp
      rw [e, sqrt_mul (sq_nonneg s), sqrt_sq hs.le]
    rw [hneg0, hneg1, hsqrt]
    nlinarith [hlin, hs]

end Lemmata.CommonInfoUDISJ
