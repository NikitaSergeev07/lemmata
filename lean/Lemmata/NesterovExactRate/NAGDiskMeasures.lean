module

public import Lemmata.NesterovExactRate.NAGDisk
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Attainment and radial reweighting for the fixed NAG disk. All statements
are for arbitrary probability measures on the disk, not just finite mixtures. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace NAGPaper

private theorem disk_integrable {s : ℝ} (μ : ProbabilityMeasure (Disk s))
    {f : Disk s → ℝ} (hf : Continuous f) : Integrable f (μ : Measure (Disk s)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem onCircle_iff_ae (s q : ℝ) (μ : ProbabilityMeasure (Disk s)) :
    OnCircle s q μ ↔ ∀ᵐ w ∂(μ : Measure (Disk s)), radiusSq w = q := by
  constructor
  · intro h
    filter_upwards [(μ : Measure (Disk s)).support_mem_ae] with w hw
    exact h hw
  · exact Measure.support_subset_of_isClosed (isClosed_eq (continuous_radiusSq s) continuous_const)

theorem objective_of_onCircle {s q : ℝ} {μ : ProbabilityMeasure (Disk s)}
    (h : OnCircle s q μ) : diskObjective s μ = q := by
  rw [diskObjective, integral_congr_ae ((onCircle_iff_ae s q μ).mp h)]
  simp

theorem diskObjective_nonneg (s : ℝ) (μ : ProbabilityMeasure (Disk s)) :
    0 ≤ diskObjective s μ := integral_nonneg (fun w ↦ radiusSq_nonneg w)

theorem diskObjective_le_alpha (s : ℝ) (μ : ProbabilityMeasure (Disk s)) :
    diskObjective s μ ≤ alpha s := by
  simpa [diskObjective] using integral_mono (disk_integrable μ (continuous_radiusSq s))
    (integrable_const (alpha s)) (fun w ↦ radiusSq_le_alpha w)

/-- The quadratic benchmark supplies a feasible disk atom, including `s = 1`. -/
theorem disk_quadratic_feasible (s : ℝ) (hs : 1 ≤ s) :
    ∃ μ : ProbabilityMeasure (Disk s), DiskFeasible s μ ∧ diskObjective s μ = (alpha s)^2 := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ha : 0 ≤ alpha s := sub_nonneg.mpr ((div_le_one hs0).mpr hs)
  let w : Disk s := ⟨(alpha s : ℂ), by
    rw [Complex.norm_real, Real.norm_of_nonneg ha, pow_two]
    exact mul_le_of_le_one_right ha (alpha_lt_one hs0).le⟩
  let μ : ProbabilityMeasure (Disk s) := ⟨Measure.dirac w, Measure.dirac.isProbabilityMeasure⟩
  refine ⟨μ, fun γ ↦ ?_, ?_⟩
  · simp [diskMoment, μ, w]
  · simp [diskObjective, radiusSq, μ, w, Real.norm_of_nonneg ha]

theorem isClosed_diskFeasible (s : ℝ) :
    IsClosed {μ : ProbabilityMeasure (Disk s) | DiskFeasible s μ} := by
  rw [show {μ : ProbabilityMeasure (Disk s) | DiskFeasible s μ} =
    ⋂ γ : NAGRelative.Cycle, {μ : ProbabilityMeasure (Disk s) | 0 ≤ diskMoment s γ μ} from by
      ext μ
      simp [DiskFeasible]]
  exact isClosed_iInter (fun γ ↦ isClosed_le continuous_const (continuous_diskMoment s γ))

/-- Weak compactness gives a maximizing probability measure on the actual disk. -/
theorem disk_maximum_exists (s : ℝ) (hs : 1 ≤ s) :
    ∃ μ : ProbabilityMeasure (Disk s), DiskFeasible s μ ∧
      ∀ η : ProbabilityMeasure (Disk s), DiskFeasible s η → diskObjective s η ≤ diskObjective s μ := by
  obtain ⟨ν, hν, _⟩ := disk_quadratic_feasible s hs
  obtain ⟨μ, hμ, hmax⟩ := (isClosed_diskFeasible s).isCompact.exists_isMaxOn
    ⟨ν, hν⟩ (continuous_diskObjective s).continuousOn
  exact ⟨μ, hμ, fun _ hη ↦ hmax hη⟩

theorem diskOptimum_eq_of_max {s : ℝ} {μ : ProbabilityMeasure (Disk s)}
    (hμ : DiskFeasible s μ)
    (hmax : ∀ η : ProbabilityMeasure (Disk s), DiskFeasible s η → diskObjective s η ≤ diskObjective s μ) :
    diskOptimum s = diskObjective s μ := by
  have hm : diskObjective s μ ∈
      {q | ∃ η : ProbabilityMeasure (Disk s), DiskFeasible s η ∧ diskObjective s η = q} :=
    ⟨μ, hμ, rfl⟩
  have hb : ∀ q ∈ {q | ∃ η : ProbabilityMeasure (Disk s), DiskFeasible s η ∧ diskObjective s η = q},
      q ≤ diskObjective s μ := by
    rintro _ ⟨η, hη, rfl⟩
    exact hmax η hη
  exact le_antisymm (csSup_le ⟨_, hm⟩ hb) (le_csSup ⟨_, hb⟩ hm)

@[simp] theorem diskOptimum_one : diskOptimum 1 = 0 := by
  obtain ⟨μ, hμ, hmax⟩ := disk_maximum_exists 1 le_rfl
  rw [diskOptimum_eq_of_max hμ hmax]
  refine le_antisymm ?_ (diskObjective_nonneg 1 μ)
  simpa [alpha] using diskObjective_le_alpha 1 μ

private def tiltDensity (s : ℝ) (μ : ProbabilityMeasure (Disk s)) (w : Disk s) : ℝ :=
  radiusSq w / diskObjective s μ

private theorem continuous_tiltDensity (s : ℝ) (μ : ProbabilityMeasure (Disk s)) :
    Continuous (tiltDensity s μ) := (continuous_radiusSq s).div_const _

private theorem tiltDensity_nonneg {s : ℝ} {μ : ProbabilityMeasure (Disk s)}
    (hm : 0 < diskObjective s μ) (w : Disk s) : 0 ≤ tiltDensity s μ w :=
  div_nonneg (radiusSq_nonneg w) hm.le

/-- Probability measure with density `|w|²/J(μ)` relative to `μ`. -/
@[no_expose] def radiusTilt (s : ℝ) (μ : ProbabilityMeasure (Disk s)) (hm : 0 < diskObjective s μ) :
    ProbabilityMeasure (Disk s) := by
  refine ⟨(μ : Measure (Disk s)).withDensity (fun w ↦ ENNReal.ofReal (tiltDensity s μ w)), ⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (disk_integrable μ (continuous_tiltDensity s μ))
      (ae_of_all _ fun w ↦ tiltDensity_nonneg hm w)]
  unfold tiltDensity
  rw [integral_div]
  change ENNReal.ofReal (diskObjective s μ / diskObjective s μ) = 1
  rw [div_self hm.ne', ENNReal.ofReal_one]

theorem integral_radiusTilt (s : ℝ) (μ : ProbabilityMeasure (Disk s)) (hm : 0 < diskObjective s μ)
    (f : Disk s → ℝ) :
    (∫ w, f w ∂(radiusTilt s μ hm : Measure (Disk s))) =
      (∫ w, radiusSq w * f w ∂(μ : Measure (Disk s))) / diskObjective s μ := by
  change (∫ w, f w ∂(μ : Measure (Disk s)).withDensity (fun w ↦ ENNReal.ofReal (tiltDensity s μ w))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (continuous_tiltDensity s μ).measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with w
  rw [ENNReal.toReal_ofReal (tiltDensity_nonneg hm w), smul_eq_mul]
  unfold tiltDensity
  ring

def radialVariance (s : ℝ) (μ : ProbabilityMeasure (Disk s)) : ℝ :=
  ∫ w, (radiusSq w - diskObjective s μ)^2 ∂(μ : Measure (Disk s))

theorem radialVariance_eq (s : ℝ) (μ : ProbabilityMeasure (Disk s)) :
    radialVariance s μ = (∫ w, (radiusSq w)^2 ∂(μ : Measure (Disk s))) - (diskObjective s μ)^2 := by
  let m := diskObjective s μ
  let p : Disk s → ℝ := fun w ↦ (radiusSq w)^2
  let l : Disk s → ℝ := fun w ↦ (2*m)*radiusSq w
  have hp : Integrable p (μ : Measure (Disk s)) :=
    disk_integrable μ ((continuous_radiusSq s).pow 2)
  have hl : Integrable l (μ : Measure (Disk s)) :=
    disk_integrable μ (continuous_const.mul (continuous_radiusSq s))
  have h : radialVariance s μ = ∫ w, (p-l) w + m^2 ∂(μ : Measure (Disk s)) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun w ↦ by dsimp [p, l, m]; ring)
  rw [h, integral_add (hp.sub hl) (integrable_const (m^2))]
  simp only [Pi.sub_apply, integral_sub hp hl, l, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  change (∫ w, (radiusSq w)^2 ∂(μ : Measure (Disk s))) - 2*m*m + m^2 = _
  ring

/-- Appendix B.2 radial reweighting: the shifted-cycle costs prove feasibility,
and the improvement is the variance divided by the original positive mean. -/
theorem radial_reweighting (s : ℝ) (μ : ProbabilityMeasure (Disk s))
    (hμ : DiskFeasible s μ) (hm : 0 < diskObjective s μ) :
    DiskFeasible s (radiusTilt s μ hm) ∧
      diskObjective s (radiusTilt s μ hm) - diskObjective s μ = radialVariance s μ / diskObjective s μ := by
  constructor
  · intro γ
    unfold diskMoment
    rw [integral_radiusTilt]
    have hid (w : Disk s) : radiusSq w * diskCycleCost s γ (w : ℂ) =
        diskCycleCost s (shiftCycle γ 1) (w : ℂ) := by
      simpa [radiusSq] using (diskCycleCost_shift s γ 1 (w : ℂ)).symm
    simp_rw [hid]
    exact div_nonneg (hμ (shiftCycle γ 1)) hm.le
  · have hJ : diskObjective s (radiusTilt s μ hm) =
        (∫ w, (radiusSq w)^2 ∂(μ : Measure (Disk s))) / diskObjective s μ := by
      change (∫ w, radiusSq w ∂(radiusTilt s μ hm : Measure (Disk s))) = _
      rw [integral_radiusTilt]
      simp [pow_two]
    rw [hJ, radialVariance_eq]
    field_simp

/-- Every positive-mean maximizer is supported on its common circle. This
proof does not assume that arbitrary feasible measures use only one radius. -/
theorem maximizing_onCircle (s : ℝ) (μ : ProbabilityMeasure (Disk s))
    (hμ : DiskFeasible s μ) (hm : 0 < diskObjective s μ)
    (hmax : ∀ η : ProbabilityMeasure (Disk s), DiskFeasible s η → diskObjective s η ≤ diskObjective s μ) :
    OnCircle s (diskObjective s μ) μ := by
  obtain ⟨hη, hdiff⟩ := radial_reweighting s μ hμ hm
  have hvar : radialVariance s μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg (fun _ ↦ sq_nonneg _))
    have hz := sub_nonpos.mpr (hmax _ hη)
    rw [hdiff] at hz
    simpa using (div_le_iff₀ hm).mp hz
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (disk_integrable μ (((continuous_radiusSq s).sub continuous_const).pow 2))).mp hvar
  apply (onCircle_iff_ae s _ μ).mpr
  filter_upwards [hae] with w hw
  have hzero : (radiusSq w - diskObjective s μ)^2 = 0 := hw
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)

end NAGPaper

end

end Lemmata.NesterovExactRate
