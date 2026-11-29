module

public import Lemmata.NesterovExactRate.NAGRelativeCompact
public import Lemmata.NesterovExactRate.Statement

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The fixed-domain probability-measure problem from Section 3 of the NAG
paper. The polynomial cost is defined at every complex point, including zero.
`diskOptimum` is defined from this problem, not from the angular optimum or
the worst-case rates. -/
noncomputable section
open MeasureTheory Set NAGRelative
open scoped BigOperators
namespace NAGPaper

theorem alpha_pos {s : ℝ} (hs : 1 < s) : 0 < alpha s :=
  sub_pos.mpr ((div_lt_one (zero_lt_one.trans hs)).mpr hs)

theorem alpha_lt_one {s : ℝ} (hs : 0 < s) : alpha s < 1 :=
  sub_lt_self _ (one_div_pos.mpr hs)

instance diskCompact (s : ℝ) : CompactSpace (Disk s) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : ℂ) (Real.sqrt (max (alpha s) 0))).of_isClosed_subset
  · exact isClosed_le (continuous_norm.pow 2) continuous_const
  · intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le (le_trans (show ‖w‖^2 ≤ alpha s from hw) (le_max_left _ _))

theorem continuous_radiusSq (s : ℝ) : Continuous (radiusSq (s := s)) := by
  unfold radiusSq
  fun_prop

theorem radiusSq_nonneg {s : ℝ} (w : Disk s) : 0 ≤ radiusSq w := sq_nonneg _

theorem radiusSq_le_alpha {s : ℝ} (w : Disk s) : radiusSq w ≤ alpha s := w.property

theorem continuous_diskCycleCost (s : ℝ) (γ : Cycle) : Continuous (diskCycleCost s γ) := by
  unfold diskCycleCost
  refine continuous_finsetSum _ (fun k _ ↦ ?_)
  unfold diskEdgeCost
  fun_prop

@[simp] theorem diskCycleCost_zero (s : ℝ) (γ : Cycle) : diskCycleCost s γ 0 = 0 := by
  simp [diskCycleCost, diskEdgeCost, show ∀ i : ℕ, i+2 ≠ 0 from fun _ ↦ by omega]

@[simp] theorem diskCycleCost_alpha (s : ℝ) (γ : Cycle) :
    diskCycleCost s γ (alpha s : ℂ) = 0 := by
  simp [diskCycleCost, diskEdgeCost]

/-- Folding a lower-half-plane point by conjugation leaves every cost unchanged. -/
theorem diskCycleCost_star (s : ℝ) (γ : Cycle) (w : ℂ) :
    diskCycleCost s γ (star w) = diskCycleCost s γ w := by
  unfold diskCycleCost
  apply Finset.sum_congr rfl
  intro k _
  unfold diskEdgeCost
  have hre (v : ℂ) : (star v).re = v.re := Complex.conj_re v
  have hr : star (alpha s : ℂ) = (alpha s : ℂ) := Complex.conj_ofReal _
  conv_rhs => rw [← hre]
  simp only [star_mul', star_pow, star_sub, star_star, hr]

def shiftCycle (γ : Cycle) (t : ℕ) : Cycle := ⟨γ.1, fun k ↦ γ.2 k+t⟩

/-- Shifting every index multiplies the polynomial cost by the radial weight.
The proof is polynomial and includes `w = 0` and `t = 0`. -/
theorem diskCycleCost_shift (s : ℝ) (γ : Cycle) (t : ℕ) (w : ℂ) :
    diskCycleCost s (shiftCycle γ t) w = (‖w‖^2)^t * diskCycleCost s γ w := by
  simp only [diskCycleCost, shiftCycle, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  let i := γ.2 k
  let j := γ.2 (k+1)
  change diskEdgeCost s (i+t) (j+t) w = (‖w‖^2)^t * diskEdgeCost s i j w
  have h : (star w - (alpha s : ℂ))^2 * w^(i+t+2) *
      ((star w)^(i+t)-(star w)^(j+t)) =
      (w * star w)^t * ((star w - (alpha s : ℂ))^2 * w^(i+2) *
      ((star w)^i-(star w)^j)) := by
    rw [show i+t+2 = i+2+t by omega]
    simp only [pow_add, mul_pow]
    ring
  unfold diskEdgeCost
  rw [h, Complex.star_def, Complex.mul_conj']
  simp only [← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_neg]

/-- Exact relation between the polynomial and the angular cycle cost.
In particular, no division by the mode's transformed-gradient coefficient
is used, so this also holds at the quadratic factor and angle zero. -/
theorem diskCycleCost_on_angle (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (γ : Cycle) (θ : Angle) :
    diskCycleCost s γ (z q θ) = (q^2/(s^2-1)) * cycleCost s q γ.1 γ.2 θ := by
  let w := z q θ
  have hw : w ≠ 0 := z_ne_zero hq θ
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hgap : (s : ℂ)^2 - 1 ≠ 0 := by
    exact_mod_cast (show s^2 - 1 ≠ 0 by nlinarith)
  have hws : star w ≠ 0 := by simpa using hw
  have hqC : (q : ℂ) = w * star w := (z_mul_star q hq.le θ).symm
  have hc : ((q^2/(s^2-1) : ℝ) : ℂ) * star (nagIterateCoefficient (s : ℂ) w) =
      - (star w - (alpha s : ℂ))^2 * w^2 := by
    unfold nagIterateCoefficient alpha
    have hr (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
    simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one,
      star_div₀, star_neg, star_mul', star_sub, star_pow, star_one, hr]
    rw [hqC]
    field_simp
  rw [diskCycleCost, cycleCost, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  let i := γ.2 k
  let j := γ.2 (k+1)
  change diskEdgeCost s i j w = q^2/(s^2-1) *
    (star (nagIterateCoefficient (s : ℂ) w) * w^i * ((star w)^i - (star w)^j)).re
  let c : ℝ := q^2/(s^2-1)
  calc
    diskEdgeCost s i j w =
        ((- (star w - (alpha s : ℂ))^2 * w^2) * w^i * ((star w)^i - (star w)^j)).re := by
      unfold diskEdgeCost
      rw [pow_add, ← Complex.neg_re]
      congr 1
      ring
    _ = c * (star (nagIterateCoefficient (s : ℂ) w) * w^i *
        ((star w)^i - (star w)^j)).re := by
      rw [← hc]
      simp only [mul_assoc, Complex.re_ofReal_mul, c]

theorem continuous_diskObjective (s : ℝ) : Continuous (diskObjective s) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨radiusSq, continuous_radiusSq s⟩ : C(Disk s, ℝ))

theorem continuous_diskMoment (s : ℝ) (γ : Cycle) : Continuous (diskMoment s γ) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, (continuous_diskCycleCost s γ).comp continuous_subtype_val⟩ : C(Disk s, ℝ))

end NAGPaper

end

end Lemmata.NesterovExactRate
