module

public import Lemmata.NesterovExactRate.NAGRelativeFIRSummability
public import Lemmata.NesterovExactRate.NAGRelativeFocusedFourierSupply
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! A causal delay is multiplication by the same negative Fourier character.
The Hilbert-basis isometry identifies delayed correlations on the positive
angular measure, without assuming pointwise convergence of Fourier series. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis SourceFourier
local instance fir_period_pos : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

abbrev CircleL2 := Lp ℂ 2 (AddCircle.haarAddCircle (T := 2*Real.pi))

theorem circle_modulate_memLp (m : ℤ) (F : CircleL2) :
    MemLp (fun x : AddCircle (2*Real.pi) ↦ fourier m x*F x) 2
      AddCircle.haarAddCircle := by
  apply bounded_mul_memLp (Continuous.aestronglyMeasurable (fourier m).continuous)
    (M := 1) _ (Lp.memLp F)
  filter_upwards [] with x
  exact le_of_eq (Circle.norm_coe _)

def circleModulate (m : ℤ) (F : CircleL2) : CircleL2 :=
  (circle_modulate_memLp m F).toLp (fun x ↦ fourier m x*F x)

theorem circle_modulate_coeff (m n : ℤ) (F : CircleL2) :
    fourierCoeff (circleModulate m F) n = fourierCoeff F (n-m) := by
  unfold fourierCoeff
  apply integral_congr_ae
  filter_upwards [(circle_modulate_memLp m F).coeFn_toLp] with x hx
  change fourier (-n) x*circleModulate m F x = fourier (-(n-m)) x*F x
  rw [show circleModulate m F x = fourier m x*F x from hx,
    ← mul_assoc, ← fourier_add, show -n+m = -(n-m) by ring]

theorem circle_synthesis_delay {d : ℕ} (u : Seq d) (hu : InL2 u) (l : ℕ) (i : Fin d) :
    circleModulate (-(l : ℤ)) (circleSynthesis hu i) =
      circleSynthesis (delay_l2 u hu l) i := by
  apply (fourierBasis (T := 2*Real.pi)).repr.injective
  ext n
  rw [fourierBasis_repr, fourierBasis_repr, circle_modulate_coeff,
    circleSynthesis_coeff, circleSynthesis_coeff, delay_zero_extend]
  congr 2
  ring

theorem circle_delay_ae {d : ℕ} (u : Seq d) (hu : InL2 u) (l : ℕ) (i : Fin d) :
    (circleSynthesis (delay_l2 u hu l) i : AddCircle (2*Real.pi) → ℂ) =ᵐ[
      AddCircle.haarAddCircle] fun x ↦ fourier (-(l : ℤ)) x*circleSynthesis hu i x := by
  rw [← circle_synthesis_delay]
  exact (circle_modulate_memLp _ _).coeFn_toLp

theorem circle_inner_time {d : ℕ} (u w : Seq d) (hu : InL2 u) (hw : InL2 w) (i : Fin d) :
    inner ℂ (circleSynthesis hu i) (circleSynthesis hw i) =
      ((∑' n, u n i*w n i : ℝ) : ℂ) := by
  rw [circleSynthesis, circleSynthesis, LinearIsometryEquiv.inner_map_map, lp.inner_eq_tsum]
  have ht : Summable (fun n ↦ u n i*w n i) := by
    simpa only [delay, Nat.zero_le, ite_true, Nat.sub_zero] using
      (delay_product_summable u w hu hw 0 0 i).of_abs
  have hc := ht.hasSum.mapL Complex.ofRealCLM
  have hn : HasSum (fun n : ℕ ↦ inner ℂ (coefficientVector hu i (-(n : ℤ)))
      (coefficientVector hw i (-(n : ℤ)))) ((∑' n, u n i*w n i : ℝ) : ℂ) := by
    simpa [coefficientVector, zeroExtend, RCLike.inner_apply, mul_comm] using hc
  have hz (n : ℤ) (hn : 0 < n) :
      inner ℂ (coefficientVector hu i n) (coefficientVector hw i n) = 0 := by
    simp only [coefficientVector, zeroExtend, ite_eq_right (show ¬0 ≤ -n by omega),
      inner_zero_left]
  exact ((hasSum_negative_indices hz).mp hn).tsum_eq

theorem delayed_fourier_product_integrable {d : ℕ} (u w : Seq d)
    (hu : InL2 u) (hw : InL2 w) (l m : ℕ) (i : Fin d) :
    Integrable (fun x : AddCircle (2*Real.pi) ↦
      star (fourier (-(l : ℤ)) x*circleSynthesis hu i x)*
        (fourier (-(m : ℤ)) x*circleSynthesis hw i x)) AddCircle.haarAddCircle := by
  exact (circle_modulate_memLp _ _).star.integrable_mul (circle_modulate_memLp _ _)

/-- The entire delayed correlation, not just a finite prefix or a rounded integral. -/
theorem delayed_fourier_correlation {d : ℕ} (u w : Seq d)
    (hu : InL2 u) (hw : InL2 w) (l m : ℕ) (i : Fin d) :
    (∫ x : AddCircle (2*Real.pi),
      (star (fourier (-(l : ℤ)) x*circleSynthesis hu i x)*
        (fourier (-(m : ℤ)) x*circleSynthesis hw i x)).re ∂AddCircle.haarAddCircle) =
      ∑' k, delay u l k i*delay w m k i := by
  have he : (∫ x : AddCircle (2*Real.pi),
      star (fourier (-(l : ℤ)) x*circleSynthesis hu i x)*
        (fourier (-(m : ℤ)) x*circleSynthesis hw i x) ∂AddCircle.haarAddCircle) =
      inner ℂ (circleSynthesis (delay_l2 u hu l) i) (circleSynthesis (delay_l2 w hw m) i) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [circle_delay_ae u hu l i, circle_delay_ae w hw m i] with x hx hy
    simp only [hx, hy, RCLike.inner_apply', starRingEnd_apply]
  calc
    _ = (∫ x : AddCircle (2*Real.pi),
        star (fourier (-(l : ℤ)) x*circleSynthesis hu i x)*
          (fourier (-(m : ℤ)) x*circleSynthesis hw i x) ∂AddCircle.haarAddCircle).re :=
      integral_re (delayed_fourier_product_integrable u w hu hw l m i)
    _ = _ := by rw [he, circle_inner_time, Complex.ofReal_re]

theorem fir_row_fourier (q : ℝ) (γ : Cycle) (θ : ℝ) (j : Fin (γ.1+1)) :
    firRow q γ (circlePoint θ) j = ((Real.sqrt q^γ.2 j : ℝ) : ℂ)*
      fourier (-((radius γ-γ.2 j : ℕ) : ℤ)) (θ : AddCircle (2*Real.pi)) := by
  simp only [firRow, fourier_circle, zpow_neg, zpow_natCast, inv_pow]

end NAGRelative

end

end Lemmata.NesterovExactRate
