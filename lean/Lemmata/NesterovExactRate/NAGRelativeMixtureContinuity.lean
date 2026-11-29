module

public import Lemmata.NesterovExactRate.NAGRelativeQDerivative

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Consequences of q control for IDENTICAL convex coefficients at trial and
optimal factors. These lemmas do not construct separating mixtures or extract
a holomorphic subsequential limit. -/
noncomputable section
open Filter
open scoped BigOperators Topology
namespace NAGRelative
open FocusedLower

/-- Convex coefficients preserve the same uniform q-Lipschitz constant. -/
theorem mixture_q_lipschitz (s lo hi δ L q p : ℝ) (hQ : QControl s lo hi δ L)
    (hq : q ∈ Set.Icc lo hi) (hp : p ∈ Set.Icc lo hi)
    (W : CycleMixture) (hW : ConvexCycles W) (ζ : ℂ) (hζ : ζ ∈ strip (δ/2)) :
    ‖mixture s q W ζ - mixture s p W ζ‖ ≤ L*|q-p| := by
  have hw (j : Fin W.count) : ‖(W.weight j : ℂ)‖ = W.weight j := by
    simp [abs_of_nonneg (hW.2.1 j)]
  unfold mixture
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin W.count, ‖(W.weight j : ℂ) *
        (normalizedCycle s q (W.cycles j) ζ-normalizedCycle s p (W.cycles j) ζ)‖ := by
      simp only [← mul_sub]
      exact norm_sum_le _ _
    _ = ∑ j : Fin W.count, W.weight j *
        ‖normalizedCycle s q (W.cycles j) ζ-normalizedCycle s p (W.cycles j) ζ‖ := by
      simp only [norm_mul, hw]
    _ ≤ ∑ j : Fin W.count, W.weight j * (L*|q-p|) := Finset.sum_le_sum (fun j _ ↦
      mul_le_mul_of_nonneg_left (hQ.2.2 q hq p hp _ (hW.1 j) ζ hζ) (hW.2.1 j))
    _ = _ := by rw [← Finset.sum_mul, hW.2.2, one_mul]

/-- The prescribed trial factors approach from above, inside the fixed interval. -/
theorem trialQ_bounds (s lo hi : ℝ) (hl : lo < qStar s) (hh : qStar s < hi) (n : ℕ) :
    qStar s < trialQ s hi n ∧ trialQ s hi n ∈ Set.Icc lo hi := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : 0 < (n : ℝ)+2 := by positivity
  have hp : 0 < (hi-qStar s)/((n : ℝ)+2) := div_pos (sub_pos.mpr hh) hd
  have hb : (hi-qStar s)/((n : ℝ)+2) ≤ hi-qStar s := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (sub_pos.mpr hh).le hn]
  exact ⟨by dsimp [trialQ]; linarith, by constructor <;> dsimp [trialQ] <;> linarith⟩

theorem trialQ_tendsto (s hi : ℝ) : Tendsto (trialQ s hi) atTop (nhds (qStar s)) := by
  have ht : Tendsto (fun n : ℕ ↦ (hi-qStar s)/((n : ℝ)+2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 2 (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa only [trialQ, Nat.cast_add, Nat.cast_ofNat, add_zero] using!
    tendsto_const_nhds.add ht

/-- Same coefficients at the two factors: no point-dependent witness reselection. -/
theorem mixture_trial_error (s lo hi δ L : ℝ) (hl : lo < qStar s) (hh : qStar s < hi)
    (hQ : QControl s lo hi δ L) (n : ℕ) (W : CycleMixture) (hW : ConvexCycles W)
    (ζ : ℂ) (hζ : ζ ∈ strip (δ/2)) :
    ‖mixture s (trialQ s hi n) W ζ-mixture s (qStar s) W ζ‖ ≤
      L*(hi-qStar s)/((n : ℝ)+2) := by
  have htrial := trialQ_bounds s lo hi hl hh n
  have h := mixture_q_lipschitz s lo hi δ L (trialQ s hi n) (qStar s) hQ
    htrial.2 ⟨hl.le, hh.le⟩ W hW ζ hζ
  have hp : 0 < (hi-qStar s)/((n : ℝ)+2) := div_pos (sub_pos.mpr hh) (by positivity)
  simpa only [trialQ, add_sub_cancel_left, abs_of_pos hp, ← mul_div_assoc] using h

/-- The transfer error tends uniformly to zero on the whole half-strip, even
when the finite convex mixture and its number of cycles vary with n. -/
theorem same_mixture_trial_difference_tendsto (s lo hi δ L : ℝ)
    (hl : lo < qStar s) (hh : qStar s < hi) (hQ : QControl s lo hi δ L)
    (W : ℕ → CycleMixture) (hW : ∀ n, ConvexCycles (W n)) :
    TendstoUniformlyOn
      (fun n ζ ↦ mixture s (trialQ s hi n) (W n) ζ - mixture s (qStar s) (W n) ζ)
      (fun _ ↦ 0) atTop (strip (δ/2)) := by
  have ht : Tendsto (fun n : ℕ ↦ L*(hi-qStar s)/((n : ℝ)+2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 2 (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro ζ hζ
  simpa only [dist_zero_left] using
    (mixture_trial_error s lo hi δ L hl hh hQ n (W n) (hW n) ζ hζ).trans_lt hn

end NAGRelative

end

end Lemmata.NesterovExactRate
