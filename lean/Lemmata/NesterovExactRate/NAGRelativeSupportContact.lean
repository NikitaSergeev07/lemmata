module

public import Lemmata.NesterovExactRate.NAGRelativeAnalyticBounds
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Contact with a universally fixed optimal measure. The limiting separator is
an explicit input of the frozen contract; its EXISTENCE is not established here. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace NAGRelative
open FocusedLower

theorem normalizedCycle_real_part (s q : ℝ) (γ : Cycle) (θ : Angle) :
    (normalizedCycle s q γ (θ.val : ℂ)).re = cycleCost s q γ.1 γ.2 θ / normalizer s q γ := by
  simp only [normalizedCycle, complexCycle_real_restriction, ← Complex.ofReal_div, Complex.ofReal_re]

theorem continuous_mixture_on_angle (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (W : CycleMixture) :
    Continuous (fun θ : Angle ↦ mixture s q W (θ.val : ℂ)) := by
  unfold mixture
  exact continuous_finsetSum _ (fun j _ ↦ continuous_const.mul
    ((normalizedCycle_differentiable s q hs hq (W.cycles j)).continuous.comp
      (Complex.continuous_ofReal.comp continuous_subtype_val)))

theorem normalizedCycle_integral_nonneg (s q : ℝ) (hs : 1 < s) (hq0 : qZero s < q)
    (hq1 : q < 1) (ν : ProbabilityMeasure Angle) (φ : ℝ) (hl : allLags s q ν φ)
    (γ : Cycle) (hγ : SimpleAtZero γ) :
    0 ≤ ∫ θ : Angle, (normalizedCycle s q γ (θ.val : ℂ)).re ∂(ν : Measure Angle) := by
  have hs0 : 0 < s := by linarith
  have hq : 0 < q := (sq_pos_of_pos (sub_pos.mpr ((div_lt_one hs0).mpr hs))).trans hq0
  simp_rw [normalizedCycle_real_part]
  rw [integral_div]
  exact div_nonneg (allLags_nonnegative_cycles s q hs hq hq1 ν φ hl γ)
    (normalizer_anchor_lower s q hs hq0 hq1 γ hγ).1.le

theorem mixture_integral_nonneg (s q : ℝ) (hs : 1 < s) (hq0 : qZero s < q)
    (hq1 : q < 1) (ν : ProbabilityMeasure Angle) (φ : ℝ) (hl : allLags s q ν φ)
    (W : CycleMixture) (hW : ConvexCycles W) :
    0 ≤ ∫ θ : Angle, (mixture s q W (θ.val : ℂ)).re ∂(ν : Measure Angle) := by
  have hs0 : 0 < s := by linarith
  have hq : 0 < q := (sq_pos_of_pos (sub_pos.mpr ((div_lt_one hs0).mpr hs))).trans hq0
  have hc (j : Fin W.count) : Continuous (fun θ : Angle ↦
      (normalizedCycle s q (W.cycles j) (θ.val : ℂ)).re) :=
    Complex.continuous_re.comp ((normalizedCycle_differentiable s q hs hq (W.cycles j)).continuous.comp
      (Complex.continuous_ofReal.comp continuous_subtype_val))
  simp only [mixture, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [integral_finsetSum _ (fun j _ ↦ ((hc j).integrable_of_hasCompactSupport
    (μ := (ν : Measure Angle)) (HasCompactSupport.of_compactSpace _)).const_mul (W.weight j))]
  apply Finset.sum_nonneg
  intro j _
  rw [integral_const_mul]
  exact mul_nonneg (hW.2.1 j) (normalizedCycle_integral_nonneg s q hs hq0 hq1 ν φ hl _ (hW.1 j))

/-- Nonpositive real-valued continuous functions with nonnegative integral vanish
on support, not just almost everywhere. The zero-imaginary-part premise matters. -/
theorem continuous_nonpos_integral_contact (ν : ProbabilityMeasure Angle) (f : Angle → ℂ)
    (hc : Continuous f) (him : ∀ θ, (f θ).im = 0) (hre : ∀ θ, (f θ).re ≤ 0)
    (hi : 0 ≤ ∫ θ, (f θ).re ∂(ν : Measure Angle)) :
    Integrable (fun θ ↦ (f θ).re) (ν : Measure Angle) ∧
    (∫ θ, (f θ).re ∂(ν : Measure Angle)) = 0 ∧
    (ν : Measure Angle).support ⊆ {θ | f θ = 0} ∧ ∀ᵐ θ ∂(ν : Measure Angle), f θ = 0 := by
  have hfi : Integrable (fun θ ↦ (f θ).re) (ν : Measure Angle) :=
    (Complex.continuous_re.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ θ, (f θ).re ∂(ν : Measure Angle)) = 0 := le_antisymm (integral_nonpos hre) hi
  have hneg : ∀ᵐ θ ∂(ν : Measure Angle), -(f θ).re = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun θ ↦ neg_nonneg.mpr (hre θ)) hfi.neg).mp
      (by rw [integral_neg, he, neg_zero])
  have hae : ∀ᵐ θ ∂(ν : Measure Angle), f θ = 0 := hneg.mono (fun θ h ↦
    Complex.ext (by simpa using neg_eq_zero.mp h) (by simpa using him θ))
  exact ⟨hfi, he, Measure.support_subset_of_isClosed (isClosed_eq hc continuous_const) hae, hae⟩

/-- The frozen contact contract: neither the measure nor the sequence is reselected. -/
theorem optimal_support_contact : FocusedLower.OptimalSupportContact := by
  intro s lo hi δ d0 M hs hlo hlstar hstarhi hhi hB ν φ hl W sub Φ hSL
  obtain ⟨hconv, _, _, hhol, _, huniform, _, hsign⟩ := hSL
  have hs0 : 0 < s := by linarith
  have hq0 : qZero s < qStar s := hlo.trans hlstar
  have hq : 0 < qStar s := (sq_pos_of_pos (sub_pos.mpr ((div_lt_one hs0).mpr hs))).trans hq0
  have hq1 : qStar s < 1 := hstarhi.trans hhi
  have hc : Continuous (fun θ : Angle ↦ Φ (θ.val : ℂ)) :=
    hhol.continuousOn.comp_continuous (Complex.continuous_ofReal.comp continuous_subtype_val)
      (fun θ ↦ by simpa [strip] using (half_pos hB.1.1))
  let F (n : ℕ) : C(Angle, ℝ) := ⟨fun θ ↦ (mixture s (qStar s) (W (sub n)) (θ.val : ℂ)).re,
    Complex.continuous_re.comp (continuous_mixture_on_angle s (qStar s) hs hq _)⟩
  let G : C(Angle, ℝ) := ⟨fun θ ↦ (Φ (θ.val : ℂ)).re, Complex.continuous_re.comp hc⟩
  have ht : Tendsto F atTop (nhds G) := by
    apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [huniform ε hε] with n hn
    intro θ
    rw [dist_comm]
    have hb := Complex.abs_re_le_norm (mixture s (qStar s) (W (sub n)) (θ.val : ℂ) - Φ (θ.val : ℂ))
    simpa only [F, G, ContinuousMap.coe_mk, Real.dist_eq, ← Complex.sub_re] using hb.trans_lt (hn θ)
  have hint := continuous_probability_integral.continuousAt.tendsto.comp
    (ht.prodMk_nhds (tendsto_const_nhds (x := ν)))
  apply continuous_nonpos_integral_contact ν _ hc (fun θ ↦ (hsign θ).1) (fun θ ↦ (hsign θ).2)
  exact ge_of_tendsto hint (Eventually.of_forall (fun n ↦
    mixture_integral_nonneg s (qStar s) hs hq0 hq1 ν φ hl (W (sub n)) (hconv (sub n))))

/-- Conditional finite-zero-set deduction. This uses the nonzero holomorphic
limit, and does NOT construct a SeparatorLimit or an optimal finite measure. -/
theorem separatorLimit_finite_zero_set (s hi δ : ℝ) (hδ : 0 < δ)
    (W : ℕ → CycleMixture) (sub : ℕ → ℕ) (Φ : ℂ → ℂ) (hSL : SeparatorLimit s hi δ W sub Φ) :
    {θ : Angle | Φ (θ.val : ℂ) = 0}.Finite := by
  obtain ⟨_, _, _, hhol, _, _, hzero, _⟩ := hSL
  obtain ⟨ho, hconn, hreal⟩ := strip_geometry_topology (δ/2) (half_pos hδ)
  have hA := hhol.analyticOnNhd ho
  have hn : ∀ᶠ ζ in codiscreteWithin (strip (δ/2)), Φ ζ ≠ 0 := by
    apply (hA.eqOn_zero_or_eventually_ne_zero_of_preconnected hconn.isPreconnected).resolve_left
    intro he
    have hz := he (hreal 0)
    simp [hzero] at hz
  let e (θ : Angle) : ℂ := (θ.val : ℂ)
  have hec : Continuous e := Complex.continuous_ofReal.comp continuous_subtype_val
  have hei : Function.Injective e := Complex.ofReal_injective.comp Subtype.val_injective
  have hk : IsCompact (Set.range e) := isCompact_range hec
  have hs : Set.range e ⊆ strip (δ/2) := by rintro _ ⟨θ, rfl⟩; exact hreal θ.val
  have hf := hk.finite_sdiff_of_mem_codiscreteWithin (Filter.codiscreteWithin_mono hs hn)
  have hp := hf.preimage hei.injOn
  simpa [e, Set.preimage, Set.mem_range_self] using hp

/-- The finite-concentration output needed by real spectral atomization, conditional
on the still-unconstructed separator limit and for the SAME fixed optimal measure. -/
theorem optimal_finite_concentration_of_separator_limit
    (s lo hi δ d0 M : ℝ) (hs : 1 < s) (hlo : qZero s < lo) (hlstar : lo < qStar s)
    (hstarhi : qStar s < hi) (hhi : hi < 1) (hB : CycleBounds s lo hi δ d0 M)
    (ν : ProbabilityMeasure Angle) (φ : ℝ) (hl : allLags s (qStar s) ν φ)
    (W : ℕ → CycleMixture) (sub : ℕ → ℕ) (Φ : ℂ → ℂ) (hSL : SeparatorLimit s hi δ W sub Φ) :
    (ν : Measure Angle).support.Finite ∧ ∃ N : ℕ, ∃ θ : Fin N → Angle,
      ∀ᵐ x ∂(ν : Measure Angle), x ∈ Set.range θ := by
  have hc := optimal_support_contact s lo hi δ d0 M hs hlo hlstar hstarhi hhi hB ν φ hl W sub Φ hSL
  have hz := separatorLimit_finite_zero_set s hi δ hB.1.1 W sub Φ hSL
  refine ⟨hz.subset hc.2.2.1, ?_⟩
  let Z : Set Angle := {θ | Φ (θ.val : ℂ) = 0}
  let _ : Fintype Z := hz.fintype
  refine ⟨Fintype.card Z, fun k ↦ ((Fintype.equivFin Z).symm k).val, ?_⟩
  filter_upwards [hc.2.2.2] with θ hθ
  exact ⟨(Fintype.equivFin Z) ⟨θ, hθ⟩, by simp⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
