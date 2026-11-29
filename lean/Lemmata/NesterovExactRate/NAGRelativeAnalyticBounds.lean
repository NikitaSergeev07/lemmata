module

public import Lemmata.NesterovExactRate.NAGRelativeCycleNormalization

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Uniform common-strip bounds for all zero-anchored simple cycles, without
any cutoff on cycle length, lag, or largest vertex. -/
noncomputable section
open scoped BigOperators Topology
namespace NAGRelative
open FocusedLower

/-- Injectivity, not a bound on the largest index, controls the geometric sum. -/
theorem injective_geometric_sum_le {ι : Type*} [Fintype ι] (v : ι → ℕ)
    (hv : Function.Injective v) (R : ℝ) (hR0 : 0 ≤ R) (hR1 : R < 1) :
    (∑ i, R^(v i)) ≤ 1/(1-R) := by
  classical
  have hs := summable_geometric_of_lt_one hR0 hR1
  calc
    _ = ∑ j ∈ Finset.univ.image v, R^j := by
      rw [Finset.sum_image (fun _ _ _ _ he ↦ hv he)]
    _ ≤ ∑' j : ℕ, R^j := hs.sum_le_tsum _ (fun _ _ ↦ pow_nonneg hR0 _)
    _ = _ := by simpa only [one_div] using tsum_geometric_of_lt_one hR0 hR1

/-- A coarse geometric bound is enough; no derivative or maximum-lag bound is assumed. -/
theorem cycleA_uniform_bound (q R : ℝ) (hR0 : 0 ≤ R) (hR1 : R < 1)
    (γ : Cycle) (hinj : Function.Injective γ.2) (ζ : ℂ)
    (hp : ‖phaseZ q ζ‖ ≤ R) (hm : ‖phaseZ q (-ζ)‖ ≤ R) :
    ‖cycleA q γ ζ‖ ≤ 2/(1-R) := by
  have he (i j : ℕ) : ‖phaseZ q ζ^i * (phaseZ q (-ζ)^j-phaseZ q (-ζ)^i)‖ ≤
      2*R^i := by
    have hi := pow_le_one₀ (norm_nonneg (phaseZ q (-ζ))) (hm.trans hR1.le) (n := i)
    have hj := pow_le_one₀ (norm_nonneg (phaseZ q (-ζ))) (hm.trans hR1.le) (n := j)
    calc
      _ ≤ ‖phaseZ q ζ‖^i * (‖phaseZ q (-ζ)‖^j + ‖phaseZ q (-ζ)‖^i) := by
        rw [norm_mul, norm_pow]
        gcongr
        simpa only [norm_pow] using norm_sub_le (phaseZ q (-ζ)^j) (phaseZ q (-ζ)^i)
      _ ≤ R^i * 2 := by gcongr; linarith
      _ = _ := mul_comm _ _
  calc
    _ ≤ ∑ k : Fin (γ.1+1), ‖phaseZ q ζ^(γ.2 k) *
        (phaseZ q (-ζ)^(γ.2 (k+1))-phaseZ q (-ζ)^(γ.2 k))‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin (γ.1+1), 2*R^(γ.2 k) := Finset.sum_le_sum (fun k _ ↦ he _ _)
    _ = 2 * ∑ k : Fin (γ.1+1), R^(γ.2 k) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2*(1/(1-R)) := mul_le_mul_of_nonneg_left (injective_geometric_sum_le γ.2 hinj R hR0 hR1)
      (by norm_num)
    _ = _ := by ring

/-- Compact annular control of the coefficient, away from its denominator at zero. -/
theorem coefficient_annulus_bounded (s a R : ℝ) (hs : 1 < s) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, a ≤ ‖w‖ → ‖w‖ ≤ R →
      ‖nagIterateCoefficient (s : ℂ) w‖ ≤ C := by
  let K : Set ℂ := Metric.closedBall 0 R ∩ {w : ℂ | a ≤ ‖w‖}
  have hk : IsCompact K := (isCompact_closedBall 0 R).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hc : ContinuousOn (fun w : ℂ ↦ ‖nagIterateCoefficient (s : ℂ) w‖) K := by
    apply ContinuousOn.norm
    unfold nagIterateCoefficient
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro w hw
      exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by linarith)))
        (pow_ne_zero _ (norm_pos_iff.mp (ha.trans_le hw.2)))
  obtain ⟨C, hC⟩ := hk.bddAbove_image hc
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro w hl hu
  apply (hC ?_).trans (le_max_left C 0)
  exact ⟨w, ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hu, hl⟩, rfl⟩

theorem phaseZ_strip_bounds (lo hi δ q : ℝ) (hq : q ∈ Set.Icc lo hi)
    (ζ : ℂ) (hζ : ζ ∈ strip δ) :
    Real.sqrt lo * Real.exp (-δ) ≤ ‖phaseZ q ζ‖ ∧
      ‖phaseZ q ζ‖ ≤ Real.sqrt hi * Real.exp δ := by
  have hab := abs_lt.mp (show |ζ.im| < δ from hζ)
  rw [norm_phaseZ]
  exact ⟨mul_le_mul (Real.sqrt_le_sqrt hq.1) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (Real.sqrt_nonneg _),
    mul_le_mul (Real.sqrt_le_sqrt hq.2) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (Real.sqrt_nonneg _)⟩

theorem complexCycle_uniform_bound (s q R C : ℝ) (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hC : 0 ≤ C) (γ : Cycle) (hinj : Function.Injective γ.2) (ζ : ℂ)
    (hp : ‖phaseZ q ζ‖ ≤ R) (hm : ‖phaseZ q (-ζ)‖ ≤ R)
    (hdp : ‖nagIterateCoefficient (s : ℂ) (phaseZ q ζ)‖ ≤ C)
    (hdm : ‖nagIterateCoefficient (s : ℂ) (phaseZ q (-ζ))‖ ≤ C) :
    ‖complexCycle s q γ ζ‖ ≤ 2*C/(1-R) := by
  have hap := cycleA_uniform_bound q R hR0 hR1 γ hinj ζ hp hm
  have ham := cycleA_uniform_bound q R hR0 hR1 γ hinj (-ζ) hm (by simpa using hp)
  unfold complexCycle
  rw [norm_div, norm_neg, Complex.norm_ofNat]
  calc
    _ ≤ (‖nagIterateCoefficient (s : ℂ) (phaseZ q (-ζ))‖ * ‖cycleA q γ ζ‖ +
        ‖nagIterateCoefficient (s : ℂ) (phaseZ q ζ)‖ * ‖cycleA q γ (-ζ)‖) / 2 := by
      gcongr
      simpa only [norm_mul] using norm_add_le
        (nagIterateCoefficient (s : ℂ) (phaseZ q (-ζ)) * cycleA q γ ζ)
        (nagIterateCoefficient (s : ℂ) (phaseZ q ζ) * cycleA q γ (-ζ))
    _ ≤ (C*(2/(1-R))+C*(2/(1-R)))/2 := by gcongr
    _ = _ := by ring

theorem normalizedCycle_zero (s q : ℝ) (γ : Cycle) (hn : normalizer s q γ ≠ 0) :
    normalizedCycle s q γ 0 = -1 := by
  have he := complexCycle_real_restriction s q γ ⟨0, le_rfl, Real.pi_pos.le⟩
  change complexCycle s q γ 0 = _ at he
  have hz : complexCycle s q γ 0 = -(normalizer s q γ : ℂ) := by
    simp only [normalizer, he, Complex.ofReal_re, Complex.ofReal_neg, neg_neg]
  unfold normalizedCycle
  rw [hz]
  simp [Complex.ofReal_ne_zero.mpr hn]

/-- The frozen common-strip contract, with constants BEFORE the q and cycle quantifiers. -/
theorem normalized_cycle_common_strip : FocusedLower.NormalizedCycleCommonStrip := by
  intro s lo hi hs hlo hlh hhi
  obtain ⟨δ, hδ⟩ := stripGeometry_exists s lo hi hs hlo hlh hhi
  obtain ⟨d0, hd0, hnorm⟩ := normalizer_uniform_lower s lo hi hs hlo hlh hhi
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < 1-1/s := sub_pos.mpr ((div_lt_one hs0).mpr hs)
  have hlo0 : 0 < lo := (sq_pos_of_pos hr0).trans hlo
  let a := Real.sqrt lo * Real.exp (-δ)
  let R := Real.sqrt hi * Real.exp δ
  have ha : 0 < a := hr0.trans hδ.2.1
  have hR0 : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hR1 : R < 1 := hδ.2.2
  obtain ⟨C, hC, hcoef⟩ := coefficient_annulus_bounded s a R hs ha
  let M := (2*C/(1-R))/d0
  have hraw0 : 0 ≤ 2*C/(1-R) := div_nonneg (by positivity) (sub_pos.mpr hR1).le
  refine ⟨δ, d0, M, ⟨hδ, hd0, div_nonneg hraw0 hd0.le, ?_⟩, ?_⟩
  · intro q hq γ hγ
    have hqn : qZero s < q := hlo.trans_le hq.1
    have hq0 : 0 < q := hlo0.trans_le hq.1
    have hq1 : q < 1 := hq.2.trans_lt hhi
    have hdn : 0 < normalizer s q γ := hd0.trans_le (hnorm q hq γ hγ)
    refine ⟨hnorm q hq γ hγ, (normalizer_anchor_lower s q hs hqn hq1 γ hγ).2,
      normalizedCycle_zero s q γ hdn.ne',
      (normalizedCycle_differentiable s q hs hq0 γ).differentiableOn, ?_,
      complexCycle_real_restriction s q γ⟩
    intro ζ hζ
    have hp := phaseZ_strip_bounds lo hi δ q hq ζ hζ
    have hm := phaseZ_strip_bounds lo hi δ q hq (-ζ) (by simpa [strip] using hζ)
    have hb := complexCycle_uniform_bound s q R C hR0 hR1 hC γ hγ.2.1 ζ hp.2 hm.2
      (hcoef _ hp.1 hp.2) (hcoef _ hm.1 hm.2)
    change ‖complexCycle s q γ ζ / (normalizer s q γ : ℂ)‖ ≤ (2*C/(1-R))/d0
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdn]
    gcongr
    exact hnorm q hq γ hγ
  · obtain ⟨ho, hc, hr⟩ := strip_geometry_topology (δ/2) (by linarith [hδ.1])
    exact ⟨ho, hc, fun θ ↦ hr θ.val⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
