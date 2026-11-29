module

public import Lemmata.NesterovExactRate.NAGRelativeFreeResponse
public import Lemmata.NesterovExactRate.NAGRelativeParsevalGain

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Quantitative upper assembly conditional only on the two actual internal L2
memberships. This is not the generic rate theorem or a stability assertion. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis

/-- The explicit uniform constant controls the actual normalized error once the
actual barred signals have been shown to belong to L2. -/
theorem geometric_error_of_internal_l2 (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (hq1 : q < 1) (S : SeparatorData) (hS : Separates s q S)
    (G : StableRationalKernel) (hG : KernelMatches s q G) (a : Instance (s^2))
    (hv : InL2 (barredQuery s q a)) (hw : InL2 (barredSigma s q a)) (n : ℕ) :
    errorReal a n ≤ rateConstant s q S*q^n := by
  cases n with
  | zero => simpa only [errorReal_zero, pow_zero, mul_one] using rate_constant_ge_one s q S
  | succ n =>
    have hf := free_response_hasSum s q hs hq hgap a
    have he : totalEnergy (freeResponse s q a) =
        freeEnergy s q*‖a.initial-a.minimizer‖^2 := hf.tsum_eq
    have hp := (parseval_loop_gain s hs q hq hgap hq1 S hS G hG).2.2 a
      (freeResponse s q a) (barredQuery s q a) (barredSigma s q a)
      hf.summable hv hw (standard_start_feedback s q hs hq G hG a)
    have hlocal : (∑ i, ((barredQuery s q a n i)^2+(barredSigma s q a n i)^2)) ≤
        energy (barredQuery s q a) (n+1)+energy (barredSigma s q a) (n+1) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add
        (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_self n)))
        (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    have hbound := hlocal.trans (hp.2 (n+1))
    rw [he] at hbound
    have hnorm := iterate_norm_output_bound s q hs hq a n
    have hnonneg : 0 ≤ ((s^2-1)/s^2)^2*q^n*(1+c s^2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbound hnonneg
    change ‖iterate a (n+1)-a.minimizer‖^2/‖a.initial-a.minimizer‖^2 ≤ _
    apply (div_le_iff₀ (initialDenominator_pos a)).mpr
    calc
      _ ≤ ((s^2-1)/s^2)^2*q^n*(1+c s^2)*
          ((gamma s q S/alpha s q S)*(freeEnergy s q*‖a.initial-a.minimizer‖^2)) :=
        hnorm.trans hmul
      _ = (((s^2-1)/s^2)^2/q*(1+c s^2)*(gamma s q S/alpha s q S)*freeEnergy s q)*
          q^(n+1)*‖a.initial-a.minimizer‖^2 := by
        rw [pow_succ]
        field_simp
        rw [pow_succ]
        ring
      _ ≤ rateConstant s q S*q^(n+1)*‖a.initial-a.minimizer‖^2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (sq_nonneg _)

end NAGRelative

end

end Lemmata.NesterovExactRate
