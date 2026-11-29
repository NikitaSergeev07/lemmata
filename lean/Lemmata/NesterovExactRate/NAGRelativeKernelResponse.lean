module

public import Lemmata.NesterovExactRate.NAGRelativeKernelData

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Exact transfer and finite convolution recurrence for every matching kernel.
The time-zero impulse is zero, and its exceptional first recurrence is retained. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis

theorem coefficient_pole_form (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (ζ : ℂ) (hζ : ζ ≠ 0) :
    nagIterateCoefficient (s : ℂ) ((Real.sqrt q : ℂ)*ζ) =
      -((s : ℂ)^2-1)*(ζ-(pole s q : ℂ))^2/ζ^2 := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hρ : (Real.sqrt q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hq))
  simp only [nagIterateCoefficient, pole, root, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_one]
  field_simp

theorem matching_transfer_formula (s q : ℝ) (G : StableRationalKernel)
    (hG : KernelMatches s q G) (ζ : ℂ) :
    transfer G ζ = (c s : ℂ)*(-2*(pole s q : ℂ)*ζ+(pole s q : ℂ)^2)/
      (ζ-(pole s q : ℂ))^2 := by
  rw [transfer, hG.2.1, hG.2.2, rational_plant_formula]

theorem matching_transfer_reciprocal (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (G : StableRationalKernel) (hG : KernelMatches s q G)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    transfer G ζ = reciprocalCoefficient s q ζ+(c s : ℂ) := by
  have hp := upper_pole_bounds s q hs hq hgap
  have hz : ζ ≠ 0 := by intro h; simp [h] at hζ
  have hd := plant_pole_ne_circle s q hp.1.le hp.2 ζ hζ
  have hD : (s : ℂ)^2-1 ≠ 0 := by
    exact_mod_cast (show s^2-1 ≠ 0 by nlinarith)
  rw [matching_transfer_formula s q G hG]
  unfold reciprocalCoefficient
  rw [coefficient_pole_form s q hs hq ζ hz]
  simp only [c, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_one]
  field_simp
  ring

theorem impulse_zero (s q : ℝ) : impulse s q 0 = 0 := by simp [impulse]

theorem impulse_one (s q : ℝ) : impulse s q 1 = -2*c s*pole s q := by
  simp only [impulse, Nat.one_ne_zero, ite_false, Nat.cast_one, pow_one]
  ring

theorem impulse_two (s q : ℝ) : impulse s q 2 = -3*c s*pole s q^2 := by
  simp only [impulse, OfNat.ofNat_ne_zero, ite_false, Nat.cast_ofNat]
  ring

theorem impulse_shift_recurrence (s q : ℝ) (n : ℕ) :
    impulse s q (n+3)-2*pole s q*impulse s q (n+2)+
      pole s q^2*impulse s q (n+1) = 0 := by
  simp only [impulse, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, Nat.one_ne_zero,
    and_false, ite_false,
    Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring

/-- Reindex by input time and remove exactly the zero-lag term. -/
theorem matching_response_past (s q : ℝ) (G : StableRationalKernel)
    (hG : KernelMatches s q G) {d : ℕ} (u : Seq d) (n : ℕ) (i : Fin d) :
    response G u n i = ∑ k ∈ Finset.range n, impulse s q (n-k)*u k i := by
  unfold response
  rw [hG.1, ← Finset.sum_range_reflect _ (n+1)]
  simp only [Nat.add_sub_cancel]
  have he : (∑ k ∈ Finset.range (n+1), impulse s q (n-k)*u (n-(n-k)) i) =
      ∑ k ∈ Finset.range (n+1), impulse s q (n-k)*u k i := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.sub_sub_self (by have := Finset.mem_range.mp hk; omega)]
  rw [he, Finset.sum_range_succ, Nat.sub_self, impulse_zero, zero_mul, add_zero]

theorem matching_response_zero_one (s q : ℝ) (G : StableRationalKernel)
    (hG : KernelMatches s q G) {d : ℕ} (u : Seq d) (i : Fin d) :
    response G u 0 i = 0 ∧ response G u 1 i = -2*c s*pole s q*u 0 i := by
  constructor
  · simp [matching_response_past s q G hG]
  · simp [matching_response_past s q G hG, impulse_one]

theorem matching_response_recurrence (s q : ℝ) (G : StableRationalKernel)
    (hG : KernelMatches s q G) {d : ℕ} (u : Seq d) (n : ℕ) (i : Fin d) :
    response G u (n+2) i-2*pole s q*response G u (n+1) i+
      pole s q^2*response G u n i =
      -2*c s*pole s q*u (n+1) i+c s*pole s q^2*u n i := by
  have hsum : (∑ k ∈ Finset.range n, impulse s q (n+2-k)*u k i)-
      2*pole s q*(∑ k ∈ Finset.range n, impulse s q (n+1-k)*u k i)+
      pole s q^2*(∑ k ∈ Finset.range n, impulse s q (n-k)*u k i) = 0 := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    have hi := impulse_shift_recurrence s q (n-k-1)
    rw [show n-k-1+3 = n+2-k by omega, show n-k-1+2 = n+1-k by omega,
      show n-k-1+1 = n-k by omega] at hi
    linear_combination u k i*hi
  rw [matching_response_past s q G hG, matching_response_past s q G hG,
    matching_response_past s q G hG]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [show n+2-(n+1) = 1 by omega, Nat.add_sub_cancel_left,
    impulse_one, impulse_two]
  linear_combination hsum

/-- Exact saved stable-recurrence producer, including an actual kernel choice. -/
theorem scaled_recurrence_stable : FocusedUpper.scaled_recurrence_stable := by
  intro s hs q hq hgap _hq1
  have hp := upper_pole_bounds s q hs hq hgap
  let G := nagKernel s q hs hq hgap
  have hG : KernelMatches s q G := nag_kernel_matches s q hs hq hgap
  refine ⟨hp.1, hp.2, G, hG, impulse_zero s q, ?_, ?_⟩
  · exact matching_transfer_reciprocal s q hs hq hgap G hG
  · intro d u
    exact ⟨fun i ↦ (matching_response_zero_one s q G hG u i).1,
      fun i ↦ (matching_response_zero_one s q G hG u i).2,
      matching_response_recurrence s q G hG u⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
