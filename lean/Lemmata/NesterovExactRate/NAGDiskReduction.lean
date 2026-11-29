module

public import Lemmata.NesterovExactRate.NAGDiskMeasures
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Proposition 3.2: the exact equivalence on each nonzero circle and the
common-circle reduction of the independent disk optimization problem. -/
noncomputable section
open MeasureTheory Filter NAGRelative
namespace NAGPaper

private def anglePoint (s q : ℝ) (hq : 0 ≤ q) (hcap : q ≤ alpha s) (θ : Angle) : Disk s :=
  ⟨z q θ, (norm_z_sq q hq θ).le.trans hcap⟩

private theorem continuous_anglePoint (s q : ℝ) (hq : 0 ≤ q) (hcap : q ≤ alpha s) :
    Continuous (anglePoint s q hq hcap) := (continuous_z q).subtype_mk _

/-- Lift an angular probability to its circle, without requiring finite support. -/
@[no_expose] def liftToDisk (s q : ℝ) (hq : 0 ≤ q) (hcap : q ≤ alpha s) (ν : ProbabilityMeasure Angle) :
    ProbabilityMeasure (Disk s) := ν.map (anglePoint s q hq hcap)

theorem lift_onCircle (s q : ℝ) (hq : 0 ≤ q) (hcap : q ≤ alpha s)
    (ν : ProbabilityMeasure Angle) : OnCircle s q (liftToDisk s q hq hcap ν) := by
  have hm := (continuous_anglePoint s q hq hcap).measurable.aemeasurable (μ := (ν : Measure Angle))
  apply (onCircle_iff_ae s q _).mpr
  rw [liftToDisk, ProbabilityMeasure.toMeasure_map, ae_map_iff hm
    ((isClosed_eq (continuous_radiusSq s) continuous_const).measurableSet)]
  exact ae_of_all _ (norm_z_sq q hq)

theorem lifted_cycle_moment (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (hcap : q ≤ alpha s)
    (ν : ProbabilityMeasure Angle) (γ : Cycle) :
    diskMoment s γ (liftToDisk s q hq.le hcap ν) = (q^2/(s^2-1)) * cycleMoment s q γ ν := by
  have hf : Continuous (fun w : Disk s ↦ diskCycleCost s γ (w : ℂ)) :=
    (continuous_diskCycleCost s γ).comp continuous_subtype_val
  have hm := (continuous_anglePoint s q hq.le hcap).measurable.aemeasurable (μ := (ν : Measure Angle))
  rw [diskMoment, liftToDisk, ProbabilityMeasure.toMeasure_map,
    integral_map hm hf.aestronglyMeasurable]
  change (∫ θ, diskCycleCost s γ (z q θ) ∂(ν : Measure Angle)) = _
  simp_rw [diskCycleCost_on_angle s q hs hq γ]
  exact integral_const_mul _ _

/-- The measured angle is in `[0,π]`. The absolute value folds the lower
half-plane by conjugation; it is also defined on the real axis and at zero. -/
def foldAngle (w : ℂ) : Angle := ⟨|w.arg|, abs_nonneg _, Complex.abs_arg_le_pi w⟩

theorem measurable_foldAngle : Measurable foldAngle := Complex.measurable_arg.abs.subtype_mk

/-- The polar reconstruction is the original point or its conjugate. -/
theorem foldAngle_reconstruct (q : ℝ) (w : ℂ) (hw : ‖w‖^2 = q) :
    z q (foldAngle w) = w ∨ z q (foldAngle w) = star w := by
  rw [← hw]
  have hp := Complex.norm_mul_exp_arg_mul_I w
  simp only [z, foldAngle, Real.sqrt_sq (norm_nonneg w)]
  by_cases harg : 0 ≤ w.arg
  · left
    rw [abs_of_nonneg harg, mul_comm Complex.I]
    exact hp
  · right
    rw [abs_of_neg (lt_of_not_ge harg)]
    have hI : Complex.I * (↑(-w.arg) : ℂ) = star ((w.arg : ℂ) * Complex.I) := by
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
      ring
    rw [hI]
    have he (v : ℂ) : Complex.exp (star v) = star (Complex.exp v) := Complex.exp_conj (x := v)
    rw [he]
    have hnorm : star (‖w‖ : ℂ) = (‖w‖ : ℂ) := Complex.conj_ofReal _
    simpa only [star_mul', hnorm] using congrArg star hp

/-- Push the disk probability to the half-circle angle space. -/
def foldToAngles (s : ℝ) (μ : ProbabilityMeasure (Disk s)) : ProbabilityMeasure Angle :=
  μ.map (foldAngle ∘ Subtype.val)

theorem folded_cycle_moment (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (hq1 : q < 1)
    (μ : ProbabilityMeasure (Disk s)) (hμ : OnCircle s q μ) (γ : Cycle) :
    diskMoment s γ μ = (q^2/(s^2-1)) * cycleMoment s q γ (foldToAngles s μ) := by
  have hm : AEMeasurable (foldAngle ∘ (Subtype.val : Disk s → ℂ)) (μ : Measure (Disk s)) :=
    (measurable_foldAngle.comp measurable_subtype_coe).aemeasurable
  rw [diskMoment, cycleMoment, foldToAngles, ProbabilityMeasure.toMeasure_map,
    integral_map hm (continuous_cycleCost s q hs hq hq1 γ).aestronglyMeasurable, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(onCircle_iff_ae s q μ).mp hμ] with w hw
  rcases foldAngle_reconstruct q (w : ℂ) hw with h | h
  · rw [← h]
    exact diskCycleCost_on_angle s q hs hq γ _
  · calc
      diskCycleCost s γ (w : ℂ) = diskCycleCost s γ (star (w : ℂ)) :=
        (diskCycleCost_star s γ _).symm
      _ = _ := h ▸ diskCycleCost_on_angle s q hs hq γ _

/-- The fixed-factor equivalence is for circle-supported disk measures, not
arbitrary mixtures of radii. It does not exclude the quadratic factor. -/
theorem feasible_iff_disk_onCircle (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (hq1 : q < 1) :
    Feasible s q ↔ ∃ μ : ProbabilityMeasure (Disk s), DiskFeasible s μ ∧ OnCircle s q μ := by
  have hscale : 0 < q^2/(s^2-1) := div_pos (sq_pos_of_pos hq) (by nlinarith)
  constructor
  · intro hf
    have hcap : q ≤ alpha s := feasible_factor_le_classical s q hs hf
    obtain ⟨ν, φ, hφ⟩ := hf.2.2
    refine ⟨liftToDisk s q hq.le hcap ν, ?_, lift_onCircle s q hq.le hcap ν⟩
    intro γ
    rw [lifted_cycle_moment s q hs hq hcap ν γ]
    exact mul_nonneg hscale.le (allLags_nonnegative_cycles s q hs hq hq1 ν φ hφ γ)
  · rintro ⟨μ, hμ, hC⟩
    refine ⟨hq, hq1, foldToAngles s μ, (all_cycles_iff_all_lags s q hs hq hq1 _).mp ?_⟩
    intro n v
    have hn := hμ ⟨n,v⟩
    rw [folded_cycle_moment s q hs hq hq1 μ hC ⟨n,v⟩] at hn
    exact nonneg_of_mul_nonneg_right hn hscale

private theorem maximizing_objective_pos (s : ℝ) (hs : 1 < s) (μ : ProbabilityMeasure (Disk s))
    (hmax : ∀ η : ProbabilityMeasure (Disk s), DiskFeasible s η → diskObjective s η ≤ diskObjective s μ) :
    0 < diskObjective s μ := by
  obtain ⟨η, hη, hJ⟩ := disk_quadratic_feasible s hs.le
  exact (sq_pos_of_pos (alpha_pos hs)).trans_le (hJ ▸ hmax η hη)

/-- Identification of the disk LP value and the independently defined all-lag
optimum. The proof uses only measure feasibility, not either worst-case rate. -/
theorem diskOptimum_eq_qStar (s : ℝ) (hs : 1 ≤ s) : diskOptimum s = qStar s := by
  rcases hs.eq_or_lt with h | h
  · subst s
    simp
  obtain ⟨μ, hμ, hmax⟩ := disk_maximum_exists s h.le
  have hpos := maximizing_objective_pos s h μ hmax
  have hlt := (diskObjective_le_alpha s μ).trans_lt (alpha_lt_one (zero_lt_one.trans h))
  have hC := maximizing_onCircle s μ hμ hpos hmax
  have hfeas := (feasible_iff_disk_onCircle s _ h hpos hlt).mpr ⟨μ,hμ,hC⟩
  have hopt := (variational_optimum_attained s h).1
  obtain ⟨η, hη, hηC⟩ := (feasible_iff_disk_onCircle s _ h hopt.1 hopt.2.1).mp hopt
  rw [diskOptimum_eq_of_max hμ hmax]
  exact le_antisymm (feasible_le_qStar s _ h hfeas) (objective_of_onCircle hηC ▸ hmax η hη)

/-- Proposition 3.2 in the NAG paper: the disk maximum exists, every
maximizer is on the common circle, fixed-radius feasibility is equivalent,
and the value is the angular maximum with the classical bracket. -/
theorem common_circle_reduction (s : ℝ) (hs : 1 < s) :
    (∃ μ : ProbabilityMeasure (Disk s), DiskFeasible s μ ∧ diskObjective s μ = diskOptimum s) ∧
    (∀ μ : ProbabilityMeasure (Disk s), DiskFeasible s μ → diskObjective s μ ≤ diskOptimum s) ∧
    (∀ μ : ProbabilityMeasure (Disk s), DiskFeasible s μ → diskObjective s μ = diskOptimum s →
      OnCircle s (diskOptimum s) μ) ∧
    (∀ q : ℝ, 0 < q → q < 1 →
      (Feasible s q ↔ ∃ μ : ProbabilityMeasure (Disk s), DiskFeasible s μ ∧ OnCircle s q μ)) ∧
    diskOptimum s = qStar s ∧ Feasible s (diskOptimum s) ∧
    (∀ q : ℝ, Feasible s q → q ≤ diskOptimum s) ∧
    qZero s ≤ diskOptimum s ∧ diskOptimum s ≤ alpha s := by
  obtain ⟨μ, hμ, hmax⟩ := disk_maximum_exists s hs.le
  have hval := diskOptimum_eq_of_max hμ hmax
  have hupper (η : ProbabilityMeasure (Disk s)) (hη : DiskFeasible s η) :
      diskObjective s η ≤ diskOptimum s := hval ▸ hmax η hη
  refine ⟨⟨μ,hμ,hval.symm⟩, hupper, ?_, fun q hq hq1 ↦ feasible_iff_disk_onCircle s q hs hq hq1,
    diskOptimum_eq_qStar s hs.le, ?_⟩
  · intro η hη hJ
    rw [← hJ]
    have hmaxη : ∀ ν : ProbabilityMeasure (Disk s), DiskFeasible s ν →
        diskObjective s ν ≤ diskObjective s η := fun ν hν ↦ hJ ▸ hupper ν hν
    exact maximizing_onCircle s η hη (maximizing_objective_pos s hs η hmaxη) hmaxη
  · rw [diskOptimum_eq_qStar s hs.le]
    exact variational_optimum_attained s hs

end NAGPaper

end

end Lemmata.NesterovExactRate
