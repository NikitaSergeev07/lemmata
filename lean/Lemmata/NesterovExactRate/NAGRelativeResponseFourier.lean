module

public import Lemmata.NesterovExactRate.NAGRelativeFourierLinear
public import Lemmata.NesterovExactRate.NAGRelativeFrequencyBounds

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The actual plant equation becomes the matching transfer equation in L2.
Internal membership is an explicit hypothesis; a finite difference filter avoids
any assertion of pointwise convergence or truncation compatibility of the loop. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis SourceFourier

theorem response_delay_equation (s q : ℝ) (G : StableRationalKernel)
    (hG : KernelMatches s q G) {d : ℕ} (w : Seq d) (n : ℕ) (i : Fin d) :
    response G w n i-2*pole s q*delay (response G w) 1 n i+
        pole s q^2*delay (response G w) 2 n i =
      -2*c s*pole s q*delay w 1 n i+c s*pole s q^2*delay w 2 n i := by
  rcases n with _ | n
  · simp [delay, (matching_response_zero_one s q G hG w i).1]
  rcases n with _ | n
  · simp [delay, (matching_response_zero_one s q G hG w i).1,
      (matching_response_zero_one s q G hG w i).2]
  have hn1 : 1 ≤ n+2 := by omega
  have hn2 : 2 ≤ n+2 := by omega
  simpa only [show n+1+1 = n+2 by omega, delay, hn1, hn2, ite_true,
    show n+2-1 = n+1 by omega, show n+2-2 = n by omega] using
      matching_response_recurrence s q G hG w n i

theorem forced_delay_equation (s q : ℝ) (G : StableRationalKernel)
    (hG : KernelMatches s q G) {d : ℕ} (v w e : Seq d)
    (h : ∀ n i, v n i = response G w n i+e n i) (n : ℕ) (i : Fin d) :
    v n i-2*pole s q*delay v 1 n i+pole s q^2*delay v 2 n i =
      e n i-2*pole s q*delay e 1 n i+pole s q^2*delay e 2 n i-
        2*c s*pole s q*delay w 1 n i+c s*pole s q^2*delay w 2 n i := by
  have hd (l : ℕ) : delay v l n i = delay (response G w) l n i+delay e l n i := by
    unfold delay
    split_ifs <;> simp [h]
  rw [h, hd 1, hd 2]
  linear_combination response_delay_equation s q G hG w n i

theorem forced_frequency_algebra (c r ζ V W E : ℂ) (hζ : ζ ≠ 0) (hr : ζ-r ≠ 0)
    (h : V-2*r*ζ⁻¹*V+r^2*ζ⁻¹^2*V-E+2*r*ζ⁻¹*E-r^2*ζ⁻¹^2*E+
      2*c*r*ζ⁻¹*W-c*r^2*ζ⁻¹^2*W = 0) :
    V = c*(-2*r*ζ+r^2)/(ζ-r)^2*W+E := by
  field_simp at h ⊢
  linear_combination h

/-- The linear feedback equation holds for the actual canonical representatives
almost everywhere. -/
theorem forced_fourier_equation (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (G : StableRationalKernel) (hG : KernelMatches s q G)
    {d : ℕ} (v w e : Seq d) (hv : InL2 v) (hw : InL2 w) (he : InL2 e)
    (h : ∀ n i, v n i = response G w n i+e n i) (i : Fin d) :
    ∀ᵐ θ ∂angularMeasure, canonicalFourier hv θ i =
      transfer G (circlePoint θ)*canonicalFourier hw θ i+canonicalFourier he θ i := by
  let U : Fin 8 → Seq d := ![v, delay v 1, delay v 2, e, delay e 1, delay e 2,
    delay w 1, delay w 2]
  let A : Fin 8 → ℝ := ![1, -2*pole s q, pole s q^2, -1, 2*pole s q, -pole s q^2,
    2*c s*pole s q, -c s*pole s q^2]
  have hU : ∀ j, InL2 (U j) := by
    intro j
    fin_cases j
    · exact hv
    · exact delay_l2 v hv 1
    · exact delay_l2 v hv 2
    · exact he
    · exact delay_l2 e he 1
    · exact delay_l2 e he 2
    · exact delay_l2 w hw 1
    · exact delay_l2 w hw 2
  have htime (n : ℕ) (j : Fin d) : ∑ k, A k*U k n j = 0 := by
    simp only [A, U, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.sum_univ_zero]
    linear_combination forced_delay_equation s q G hG v w e h n j
  have hf := canonical_linear_relation U hU A htime i
  filter_upwards [hf, canonical_delay_ae v hv 1 i, canonical_delay_ae v hv 2 i,
    canonical_delay_ae e he 1 i, canonical_delay_ae e he 2 i,
    canonical_delay_ae w hw 1 i, canonical_delay_ae w hw 2 i]
    with θ ht hv1 hv2 he1 he2 hw1 hw2
  have hz : circlePoint θ ≠ 0 := by
    intro hz
    have := circlePoint_norm θ
    simp [hz] at this
  have hp := upper_pole_bounds s q hs hq hgap
  have hd := plant_pole_ne_circle s q hp.1.le hp.2 (circlePoint θ) (circlePoint_norm θ)
  rw [matching_transfer_formula s q G hG]
  apply forced_frequency_algebra _ _ _ _ _ _ hz hd
  simp only [A, U, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero] at ht
  rw [hv1, hv2, he1, he2, hw1, hw2] at ht
  push_cast at ht
  simp only [pow_one] at ht
  linear_combination ht

end NAGRelative

end

end Lemmata.NesterovExactRate
