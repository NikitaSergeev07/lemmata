module

public import Lemmata.NesterovExactRate.NAGRelativeRadialBounds

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Uniform real q derivatives of the frozen normalized family, including its
real-part normalizer. The phase strip and all quantified choices are unchanged.
No separating sequence or normal-family extraction is assumed or produced. -/
noncomputable section
open scoped Topology
namespace NAGRelative
open FocusedLower

/-- Differentiate the ACTUAL real normalizer. No complex analyticity of Re is used. -/
theorem normalizer_hasDerivAt (s q : ℝ) (γ : Cycle) (E : ℂ)
    (hE : HasDerivAt (fun p : ℝ ↦ complexCycle s p γ 0) E q) :
    HasDerivAt (fun p : ℝ ↦ normalizer s p γ) (-E.re) q := by
  simpa only [normalizer, Function.comp_def, Complex.reCLM_apply] using!
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt q hE).neg

/-- A quantitative quotient rule with a real, varying denominator. All calculus
and numerical premises are discharged below for the actual cycle functions. -/
theorem real_denominator_quotient_derivative_bound
    (f : ℝ → ℂ) (g : ℝ → ℝ) (x : ℝ) (D : ℂ) (E d0 M K : ℝ)
    (hf : HasDerivAt f D x) (hg : HasDerivAt g E x)
    (hd0 : 0 < d0) (hg0 : d0 ≤ g x) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hD : ‖D‖ ≤ K) (hE : |E| ≤ K) (hval : ‖f x / (g x : ℂ)‖ ≤ M) :
    ∃ H : ℂ, HasDerivAt (fun p : ℝ ↦ f p / (g p : ℂ)) H x ∧
      ‖H‖ ≤ K/d0 + M*(K/d0) := by
  have hpos : 0 < g x := hd0.trans_le hg0
  have hn : (g x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  let H := (D*(g x : ℂ)-f x*(E : ℂ))/(g x : ℂ)^2
  refine ⟨H, hf.div hg.ofReal_comp hn, ?_⟩
  have heq : H = D/(g x : ℂ) - (f x/(g x : ℂ))*((E : ℂ)/(g x : ℂ)) := by
    dsimp [H]
    field_simp
  have h1 : ‖D/(g x : ℂ)‖ ≤ K/d0 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    gcongr
  have h2 : ‖(E : ℂ)/(g x : ℂ)‖ ≤ K/d0 := by
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    gcongr
  rw [heq]
  calc
    _ ≤ ‖D/(g x : ℂ)‖ + ‖(f x/(g x : ℂ))*((E : ℂ)/(g x : ℂ))‖ := norm_sub_le _ _
    _ = ‖D/(g x : ℂ)‖ + ‖f x/(g x : ℂ)‖ * ‖(E : ℂ)/(g x : ℂ)‖ := by rw [norm_mul]
    _ ≤ K/d0 + M*(K/d0) := by gcongr

/-- The saved contract: constants precede every q, cycle, and point, and the
Lipschitz statement uses the SAME normalized family and the SAME half-strip. -/
theorem normalized_cycle_uniform_q_derivative : FocusedLower.NormalizedCycleUniformQDerivative := by
  intro s lo hi δ d0 M hs hlo hlh hhi hB
  have hs0 : 0 < s := by linarith
  have hlo0 : 0 < lo := (sq_pos_of_pos (sub_pos.mpr ((div_lt_one hs0).mpr hs))).trans hlo
  obtain ⟨K, hK, hraw⟩ := raw_cycle_uniform_q_derivative s lo hi δ hs hlo0 hlh.le
    hB.1.1 hB.1.2.2
  have hd0 : 0 < d0 := hB.2.1
  have hM : 0 ≤ M := hB.2.2.1
  let L := K/d0 + M*(K/d0)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hpoint : ∀ q ∈ Set.Icc lo hi, ∀ γ : Cycle, SimpleAtZero γ →
      ∀ ζ ∈ strip (δ/2), ∃ D : ℂ,
        HasDerivAt (fun p : ℝ ↦ normalizedCycle s p γ ζ) D q ∧ ‖D‖ ≤ L := by
    intro q hq γ hγ ζ hζ
    have hz : ζ ∈ strip δ := lt_of_lt_of_le (show |ζ.im| < δ/2 from hζ)
      (by linarith [hB.1.1])
    obtain ⟨D, hD, hDK⟩ := hraw q hq γ hγ ζ hz
    obtain ⟨E, hE, hEK⟩ := hraw q hq γ hγ 0 (by simpa [strip] using hB.1.1)
    have hb := hB.2.2.2 q hq γ hγ
    exact real_denominator_quotient_derivative_bound
      (fun p ↦ complexCycle s p γ ζ) (fun p ↦ normalizer s p γ) q D (-E.re) d0 M K
      hD (normalizer_hasDerivAt s q γ E hE) hB.2.1 hb.1 hB.2.2.1 hK hDK
      (by simpa only [abs_neg] using (Complex.abs_re_le_norm E).trans hEK) (hb.2.2.2.2.1 ζ hz)
  refine ⟨L, hL, hpoint, ?_⟩
  intro q hq p hp γ hγ ζ hζ
  let f : ℝ → ℂ := fun x ↦ normalizedCycle s x γ ζ
  have hd : ∀ x ∈ Set.Icc lo hi, DifferentiableAt ℝ f x := by
    intro x hx
    obtain ⟨D, hD, _⟩ := hpoint x hx γ hγ ζ hζ
    exact hD.differentiableAt
  have hb : ∀ x ∈ Set.Icc lo hi, ‖deriv f x‖ ≤ L := by
    intro x hx
    obtain ⟨D, hD, hDK⟩ := hpoint x hx γ hγ ζ hζ
    rwa [hD.deriv]
  simpa only [Real.norm_eq_abs] using
    (convex_Icc lo hi).norm_image_sub_le_of_norm_deriv_le hd hb hp hq

end NAGRelative

end

end Lemmata.NesterovExactRate
