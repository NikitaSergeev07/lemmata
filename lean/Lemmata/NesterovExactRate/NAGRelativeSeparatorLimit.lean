module

public import Lemmata.NesterovExactRate.NAGRelativeHolomorphicCompactness
public import Lemmata.NesterovExactRate.NAGRelativeSeparatorSequence

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The exact saved separator-limit contract. The original mixture sequence and
its coefficients are retained, the subsequence is strictly increasing, and the
limit is nonzero by its value at zero. No extraction premise or classical input
field is added. -/
noncomputable section
open Filter
open scoped Topology
namespace NAGRelative
open FocusedLower

/-- Local uniform convergence on the half-strip controls the ENTIRE compact angle interval. -/
theorem half_strip_limit_uniform_on_angles (δ : ℝ) (hδ : 0 < δ)
    (F : ℕ → ℂ → ℂ) (Φ : ℂ → ℂ)
    (hlim : TendstoLocallyUniformlyOn F Φ atTop (strip (δ/2))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : Angle,
      ‖F n (θ.val : ℂ)-Φ (θ.val : ℂ)‖ < ε := by
  let e (θ : Angle) : ℂ := (θ.val : ℂ)
  have he : Continuous e := Complex.continuous_ofReal.comp continuous_subtype_val
  have hk : IsCompact (Set.range e) := isCompact_range he
  obtain ⟨ho, _, hreal⟩ := strip_geometry_topology (δ/2) (by positivity)
  have hsub : Set.range e ⊆ strip (δ/2) := by
    rintro _ ⟨θ, rfl⟩
    exact hreal θ.val
  have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hlim _ hsub hk
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with n hn
  intro θ
  simpa only [dist_eq_norm, norm_sub_rev] using hn (e θ) (Set.mem_range_self θ)

/-- All fields of the frozen contract, with precisely its original hypotheses. -/
theorem normalized_separator_nonzero_limit : FocusedLower.NormalizedSeparatorNonzeroLimit := by
  intro s lo hi δ d0 M L hs hlo hl hh hhi hB hQ
  obtain ⟨W, hW, hsep, hprop, _⟩ := actual_separator_sequence_bounds s lo hi δ d0 M L
    hs hlo hl hh hhi hB hQ
  obtain ⟨sub, hsub, Φ, hhol, hlim⟩ := bounded_holomorphic_strip_subsequence δ M hB.1.1 hB.2.2.1
    (fun n ζ ↦ mixture s (qStar s) (W n) ζ) (fun n ↦ (hprop n).1)
    (fun n ↦ (hprop n).2.1)
  refine ⟨(fun n ↦ trialQ_bounds s lo hi hl hh n), trialQ_tendsto s hi,
    W, sub, Φ, hW, hsep, hsub, hhol, hlim,
    half_strip_limit_uniform_on_angles δ hB.1.1 _ Φ hlim, ?_, ?_⟩
  · have hz : (0 : ℂ) ∈ strip (δ/2) := by simp [strip]; linarith [hB.1.1]
    have ht : Tendsto (fun _ : ℕ ↦ (-1 : ℂ)) atTop (nhds (Φ 0)) := by
      simpa only [(hprop _).2.2.1] using hlim.tendsto_at hz
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro θ
    have hθ : (θ.val : ℂ) ∈ strip (δ/2) := by simp [strip]; linarith [hB.1.1]
    have ht := hlim.tendsto_at hθ
    have him : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds (Φ (θ.val : ℂ)).im) := by
      simpa only [Function.comp_def, (hprop _).2.2.2 θ |>.1] using
        Complex.continuous_im.continuousAt.tendsto.comp ht
    refine ⟨tendsto_nhds_unique him tendsto_const_nhds, ?_⟩
    have he : Tendsto (fun n : ℕ ↦ L*(hi-qStar s)/((sub n : ℝ)+2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 2
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hsub.tendsto_atTop))
    exact le_of_tendsto_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht) he
      (Eventually.of_forall (fun n ↦ ((hprop (sub n)).2.2.2 θ).2))

end NAGRelative

end

end Lemmata.NesterovExactRate
