module

public import Lemmata.NesterovExactRate.NAGRelativeAnalyticBase
public import Lemmata.NesterovExactRate.NAGRelativeMultiplier

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Conjugation and periodicity of the actual cycle symbols, and transfer of
half-circle separation to every point of the complex unit circle. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis

theorem full_edge_conj (s q : ℝ) (ζ : ℂ) (i j : ℕ) :
    fullEdge s q (star ζ) i j = fullEdge s q ζ i j := by
  have hz : (Real.sqrt q : ℂ)*star ζ = star ((Real.sqrt q : ℂ)*ζ) := by simp
  dsimp only [fullEdge]
  rw [hz, iterateCoefficient_conj]
  have hre (v : ℂ) : (star v).re = v.re := Complex.conj_re v
  conv_rhs => rw [← hre]
  congr 1
  simp only [star_mul, star_sub, star_pow, star_star]
  ring

theorem full_cycle_conj (s q : ℝ) (γ : Cycle) (ζ : ℂ) :
    fullCycle s q γ (star ζ) = fullCycle s q γ ζ := by
  simp only [fullCycle, full_edge_conj]

theorem symbol_conj (s q : ℝ) (S : SeparatorData) (ζ : ℂ) :
    symbol s q S (star ζ) = symbol s q S ζ := by
  simp only [symbol, full_cycle_conj]

theorem fir_row_conj (q : ℝ) (γ : Cycle) (ζ : ℂ) (j : Fin (γ.1+1)) :
    firRow q γ (star ζ) j = star (firRow q γ ζ j) := by
  simp [firRow]

theorem cycle_laurent_conj (q : ℝ) (γ : Cycle) (ζ : ℂ) :
    cycleLaurent q γ (star ζ) = star (cycleLaurent q γ ζ) := by
  simp only [cycleLaurent, fir_row_conj, star_sum, star_mul, star_sub, star_star]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem laurent_conj (q : ℝ) (S : SeparatorData) (ζ : ℂ) :
    laurent q S (star ζ) = star (laurent q S ζ) := by
  have hr (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  simp only [laurent, cycle_laurent_conj, star_sum, star_mul, hr]
  apply Finset.sum_congr rfl
  intro γ _
  ring

theorem full_cycle_on_angle (s q : ℝ) (γ : Cycle) (θ : Angle) :
    fullCycle s q γ (circlePoint θ.val) = cycleCost s q γ.1 γ.2 θ := rfl

theorem symbol_on_angle (s q : ℝ) (S : SeparatorData) (θ : Angle) :
    symbol s q S (circlePoint θ.val) =
      ∑ γ : S.cycles, S.weight γ*cycleCost s q γ.val.1 γ.val.2 θ := rfl

theorem circle_point_periodic (θ : ℝ) :
    circlePoint (θ+2*Real.pi) = circlePoint θ := by
  have he : Complex.exp (Complex.I*((2*Real.pi : ℝ) : ℂ)) = 1 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm Complex.I] using
      Complex.exp_two_pi_mul_I
  simp only [circlePoint, Complex.ofReal_add, mul_add, Complex.exp_add, he, mul_one]

theorem circle_point_conj (θ : ℝ) : circlePoint (-θ) = star (circlePoint θ) := by
  simp [circlePoint, ← Complex.exp_conj]

theorem circle_point_arg (ζ : ℂ) (hζ : ‖ζ‖ = 1) : circlePoint ζ.arg = ζ := by
  simpa only [circlePoint, hζ, Complex.ofReal_one, one_mul,
    mul_comm (ζ.arg : ℂ)] using Complex.norm_mul_exp_arg_mul_I ζ

/-- Real coefficients and the principal argument cover the lower half-circle too. -/
theorem separator_full_circle (s q : ℝ) (S : SeparatorData) (hS : Separates s q S)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) : symbol s q S ζ ≤ -S.margin := by
  by_cases ha : 0 ≤ ζ.arg
  · let θ : Angle := ⟨ζ.arg, ha, Complex.arg_le_pi ζ⟩
    have h := hS.2.2 θ
    rw [← symbol_on_angle s q S θ] at h
    simpa only [θ, circle_point_arg ζ hζ] using h
  · let θ : Angle := ⟨-ζ.arg, by linarith, by linarith [Complex.neg_pi_lt_arg ζ]⟩
    have h := hS.2.2 θ
    rw [← symbol_on_angle s q S θ] at h
    simpa only [θ, circle_point_conj, circle_point_arg ζ hζ, symbol_conj] using h

end NAGRelative

end

end Lemmata.NesterovExactRate
