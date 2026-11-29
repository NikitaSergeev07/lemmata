module

public import Lemmata.NesterovExactRate.NAGRelativeAnalyticBounds
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! A complex radial extension used only to estimate real q derivatives.
It agrees exactly with the frozen family at w = sqrt q. A uniform disk in w
stays away from zero and keeps both phase arguments strictly inside the unit
circle, without changing the given phase strip or imposing a cycle cutoff. -/
noncomputable section
open scoped BigOperators Topology
namespace NAGRelative
open FocusedLower

def radialPhase (w ζ : ℂ) : ℂ := w * Complex.exp (Complex.I * ζ)
def radialCycleA (w : ℂ) (γ : Cycle) (ζ : ℂ) : ℂ :=
  ∑ k : Fin (γ.1+1), radialPhase w ζ^(γ.2 k) *
    (radialPhase w (-ζ)^(γ.2 (k+1)) - radialPhase w (-ζ)^(γ.2 k))
def radialCycle (s : ℝ) (γ : Cycle) (ζ w : ℂ) : ℂ :=
  -(nagIterateCoefficient (s : ℂ) (radialPhase w (-ζ)) * radialCycleA w γ ζ +
    nagIterateCoefficient (s : ℂ) (radialPhase w ζ) * radialCycleA w γ (-ζ)) / 2

theorem radialCycle_sqrt (s q : ℝ) (γ : Cycle) (ζ : ℂ) :
    radialCycle s γ ζ (Real.sqrt q : ℂ) = complexCycle s q γ ζ := rfl

theorem norm_radialPhase (w ζ : ℂ) :
    ‖radialPhase w ζ‖ = ‖w‖ * Real.exp (-ζ.im) := by
  simp [radialPhase, Complex.norm_exp]

theorem radialCycle_differentiableAt (s : ℝ) (hs : 1 < s) (γ : Cycle) (ζ w : ℂ)
    (hw : w ≠ 0) : DifferentiableAt ℂ (radialCycle s γ ζ) w := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hd (η : ℂ) : DifferentiableAt ℂ
      (fun v ↦ nagIterateCoefficient (s : ℂ) (radialPhase v η)) w := by
    unfold nagIterateCoefficient radialPhase
    apply DifferentiableAt.div
    · fun_prop
    · fun_prop
    · exact mul_ne_zero (pow_ne_zero _ hs0)
        (pow_ne_zero _ (mul_ne_zero hw (Complex.exp_ne_zero _)))
  have ha (η : ℂ) : Differentiable ℂ (fun v ↦ radialCycleA v γ η) := by
    unfold radialCycleA radialPhase
    fun_prop
  exact (((hd (-ζ)).mul (ha ζ w)).add ((hd ζ).mul (ha (-ζ) w))).neg.div_const 2

/-- The same geometric-series argument works for arbitrary complex radii. -/
theorem radialCycleA_uniform_bound (w ζ : ℂ) (γ : Cycle)
    (hinj : Function.Injective γ.2) (R : ℝ) (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hp : ‖radialPhase w ζ‖ ≤ R) (hm : ‖radialPhase w (-ζ)‖ ≤ R) :
    ‖radialCycleA w γ ζ‖ ≤ 2/(1-R) := by
  have he (i j : ℕ) : ‖radialPhase w ζ^i *
      (radialPhase w (-ζ)^j-radialPhase w (-ζ)^i)‖ ≤ 2*R^i := by
    have hi := pow_le_one₀ (norm_nonneg (radialPhase w (-ζ))) (hm.trans hR1.le) (n := i)
    have hj := pow_le_one₀ (norm_nonneg (radialPhase w (-ζ))) (hm.trans hR1.le) (n := j)
    calc
      _ ≤ ‖radialPhase w ζ‖^i * (‖radialPhase w (-ζ)‖^j + ‖radialPhase w (-ζ)‖^i) := by
        rw [norm_mul, norm_pow]
        gcongr
        simpa only [norm_pow] using norm_sub_le
          (radialPhase w (-ζ)^j) (radialPhase w (-ζ)^i)
      _ ≤ R^i * 2 := by gcongr; linarith
      _ = _ := mul_comm _ _
  calc
    _ ≤ ∑ k : Fin (γ.1+1), ‖radialPhase w ζ^(γ.2 k) *
        (radialPhase w (-ζ)^(γ.2 (k+1))-radialPhase w (-ζ)^(γ.2 k))‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin (γ.1+1), 2*R^(γ.2 k) := Finset.sum_le_sum (fun k _ ↦ he _ _)
    _ = 2 * ∑ k : Fin (γ.1+1), R^(γ.2 k) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2*(1/(1-R)) := mul_le_mul_of_nonneg_left
      (injective_geometric_sum_le γ.2 hinj R hR0 hR1) (by norm_num)
    _ = _ := by ring

theorem radialCycle_uniform_bound (s : ℝ) (γ : Cycle) (ζ w : ℂ)
    (hinj : Function.Injective γ.2) (R C : ℝ) (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hC : 0 ≤ C) (hp : ‖radialPhase w ζ‖ ≤ R) (hm : ‖radialPhase w (-ζ)‖ ≤ R)
    (hdp : ‖nagIterateCoefficient (s : ℂ) (radialPhase w ζ)‖ ≤ C)
    (hdm : ‖nagIterateCoefficient (s : ℂ) (radialPhase w (-ζ))‖ ≤ C) :
    ‖radialCycle s γ ζ w‖ ≤ 2*C/(1-R) := by
  have hap := radialCycleA_uniform_bound w ζ γ hinj R hR0 hR1 hp hm
  have ham := radialCycleA_uniform_bound w (-ζ) γ hinj R hR0 hR1 hm (by simpa using hp)
  unfold radialCycle
  rw [norm_div, norm_neg, Complex.norm_ofNat]
  calc
    _ ≤ (‖nagIterateCoefficient (s : ℂ) (radialPhase w (-ζ))‖ * ‖radialCycleA w γ ζ‖ +
        ‖nagIterateCoefficient (s : ℂ) (radialPhase w ζ)‖ * ‖radialCycleA w γ (-ζ)‖) / 2 := by
      gcongr
      simpa only [norm_mul] using norm_add_le
        (nagIterateCoefficient (s : ℂ) (radialPhase w (-ζ)) * radialCycleA w γ ζ)
        (nagIterateCoefficient (s : ℂ) (radialPhase w ζ) * radialCycleA w γ (-ζ))
    _ ≤ (C*(2/(1-R))+C*(2/(1-R)))/2 := by gcongr
    _ = _ := by ring

/-- A uniform CLOSED disk at every sqrt q, including both interval endpoints.
Only positivity of lo and the strict outer-radius margin are required here. -/
theorem radial_tube_exists (lo hi δ : ℝ) (hlo : 0 < lo) (_hlh : lo ≤ hi)
    (_hδ : 0 < δ) (hout : Real.sqrt hi * Real.exp δ < 1) :
    ∃ ε a R : ℝ, 0 < ε ∧ 0 < a ∧ 0 ≤ R ∧ R < 1 ∧
      ∀ q ∈ Set.Icc lo hi, ∀ w ∈ Metric.closedBall (Real.sqrt q : ℂ) ε,
        w ≠ 0 ∧ ∀ ζ ∈ strip δ,
          a ≤ ‖radialPhase w ζ‖ ∧ ‖radialPhase w ζ‖ ≤ R := by
  let E := Real.exp δ
  let r := Real.sqrt hi * E
  let ε := min (Real.sqrt lo / 2) ((1-r)/(2*E))
  let a := (Real.sqrt lo / 2) * Real.exp (-δ)
  let R := (1+r)/2
  have hE : 0 < E := Real.exp_pos _
  have hr0 : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) hE.le
  have hr1 : r < 1 := hout
  have he : 0 < ε := lt_min (by positivity) (div_pos (sub_pos.mpr hr1) (by positivity))
  have he1 : ε ≤ Real.sqrt lo / 2 := min_le_left _ _
  have he2 : ε * E ≤ (1-r)/2 := by
    have hh := (le_div_iff₀ (show 0 < 2*E by positivity)).mp (min_le_right
      (Real.sqrt lo / 2) ((1-r)/(2*E)))
    nlinarith
  refine ⟨ε, a, R, he, by positivity, by dsimp [R]; positivity,
    by dsimp [R]; linarith, ?_⟩
  intro q hq w hw
  have hq0 : 0 < q := hlo.trans_le hq.1
  have hwsub : ‖w-(Real.sqrt q : ℂ)‖ ≤ ε := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  have hcenter : ‖(Real.sqrt q : ℂ)‖ = Real.sqrt q := by simp
  have hloq := Real.sqrt_le_sqrt hq.1
  have hqhi := Real.sqrt_le_sqrt hq.2
  have hwlo : Real.sqrt lo/2 ≤ ‖w‖ := by
    have hh := norm_sub_norm_le (Real.sqrt q : ℂ) w
    rw [hcenter, norm_sub_rev] at hh
    linarith
  have hwhi : ‖w‖ ≤ Real.sqrt hi + ε := by
    have hh := norm_sub_norm_le w (Real.sqrt q : ℂ)
    rw [hcenter] at hh
    linarith
  refine ⟨norm_pos_iff.mp ((half_pos (Real.sqrt_pos.mpr hlo)).trans_le hwlo), ?_⟩
  intro ζ hζ
  have hab := abs_lt.mp (show |ζ.im| < δ from hζ)
  rw [norm_radialPhase]
  constructor
  · exact mul_le_mul hwlo (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (norm_nonneg _)
  · calc
      _ ≤ (Real.sqrt hi+ε)*E := mul_le_mul hwhi (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_pos _).le (by positivity)
      _ ≤ R := by dsimp [R, r] at *; nlinarith

/-- Cauchy's derivative estimate is applied to the raw radial extension, NOT to
an assumed complex extension of the real-part normalizer. -/
theorem raw_cycle_uniform_q_derivative (s lo hi δ : ℝ) (hs : 1 < s)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hδ : 0 < δ)
    (hout : Real.sqrt hi * Real.exp δ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q ∈ Set.Icc lo hi, ∀ γ : Cycle, SimpleAtZero γ →
      ∀ ζ ∈ strip δ, ∃ D : ℂ,
        HasDerivAt (fun p : ℝ ↦ complexCycle s p γ ζ) D q ∧ ‖D‖ ≤ K := by
  obtain ⟨ε, a, R, he, ha, hR0, hR1, htube⟩ := radial_tube_exists lo hi δ hlo hlh hδ hout
  obtain ⟨C, hC, hcoef⟩ := coefficient_annulus_bounded s a R hs ha
  let B := 2*C/(1-R)
  have hB : 0 ≤ B := div_nonneg (by positivity) (sub_pos.mpr hR1).le
  let K := (1/(2*Real.sqrt lo)) * (B/ε)
  refine ⟨K, by positivity, ?_⟩
  intro q hq γ hγ ζ hζ
  let F := radialCycle s γ ζ
  have hq0 : 0 < q := hlo.trans_le hq.1
  have hb (w : ℂ) (hw : w ∈ Metric.closedBall (Real.sqrt q : ℂ) ε) : ‖F w‖ ≤ B := by
    have hp := (htube q hq w hw).2 ζ hζ
    have hm := (htube q hq w hw).2 (-ζ) (by simpa [strip] using hζ)
    exact radialCycle_uniform_bound s γ ζ w hγ.2.1 R C hR0 hR1 hC hp.2 hm.2
      (hcoef _ hp.1 hp.2) (hcoef _ hm.1 hm.2)
  have hd : DifferentiableOn ℂ F (Metric.closedBall (Real.sqrt q : ℂ) ε) :=
    fun w hw ↦ (radialCycle_differentiableAt s hs γ ζ w (htube q hq w hw).1).differentiableWithinAt
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le he
    (hd.diffContOnCl_ball (Set.Subset.refl _)) (fun w hw ↦ hb w (Metric.sphere_subset_closedBall hw))
  have hder := (radialCycle_differentiableAt s hs γ ζ (Real.sqrt q : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq0).ne')).hasDerivAt
  refine ⟨(1/(2*Real.sqrt q)) • deriv F (Real.sqrt q : ℂ), ?_, ?_⟩
  · simpa only [F, Function.comp_def, radialCycle_sqrt] using
      hder.comp_ofReal.scomp q (Real.hasDerivAt_sqrt hq0.ne')
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    change (1/(2*Real.sqrt q))*‖deriv F (Real.sqrt q : ℂ)‖ ≤
      (1/(2*Real.sqrt lo))*(B/ε)
    gcongr
    exact hq.1

end NAGRelative

end

end Lemmata.NesterovExactRate
