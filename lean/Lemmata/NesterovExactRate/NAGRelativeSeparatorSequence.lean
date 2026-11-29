module

public import Lemmata.NesterovExactRate.NAGRelativeSeparatorMixtures

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The ACTUAL separating sequence has common holomorphic bounds, a fixed
nonzero anchor, and an optimal-factor sign defect tending uniformly to zero.
Holomorphic subsequence extraction is still required for SeparatorLimit. -/
noncomputable section
open Filter
open scoped BigOperators Topology
namespace NAGRelative
open FocusedLower

/-- Convex mixtures inherit the common full-strip bounds and their real restriction. -/
theorem mixture_common_bounds (s lo hi δ d0 M q : ℝ) (hB : CycleBounds s lo hi δ d0 M)
    (hq : q ∈ Set.Icc lo hi) (W : CycleMixture) (hW : ConvexCycles W) :
    DifferentiableOn ℂ (mixture s q W) (strip δ) ∧
    (∀ ζ ∈ strip δ, ‖mixture s q W ζ‖ ≤ M) ∧ mixture s q W 0 = -1 ∧
    ∀ θ : Angle, (mixture s q W (θ.val : ℂ)).im = 0 := by
  have hb (j : Fin W.count) := hB.2.2.2 q hq (W.cycles j) (hW.1 j)
  have hw (j : Fin W.count) : ‖(W.weight j : ℂ)‖ = W.weight j := by
    simp [abs_of_nonneg (hW.2.1 j)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold mixture
    exact DifferentiableOn.fun_sum (fun j _ ↦ ((hb j).2.2.2.1).const_mul (W.weight j : ℂ))
  · intro ζ hζ
    calc
      _ ≤ ∑ j : Fin W.count, ‖(W.weight j : ℂ) * normalizedCycle s q (W.cycles j) ζ‖ :=
        norm_sum_le _ _
      _ = ∑ j : Fin W.count, W.weight j * ‖normalizedCycle s q (W.cycles j) ζ‖ := by
        simp only [norm_mul, hw]
      _ ≤ ∑ j : Fin W.count, W.weight j * M := Finset.sum_le_sum (fun j _ ↦
        mul_le_mul_of_nonneg_left ((hb j).2.2.2.2.1 ζ hζ) (hW.2.1 j))
      _ = M := by rw [← Finset.sum_mul, hW.2.2, one_mul]
  · simp only [mixture, (hb _).2.2.1, mul_neg_one, Finset.sum_neg_distrib,
      ← Complex.ofReal_sum, hW.2.2, Complex.ofReal_one]
  · intro θ
    simp only [mixture, normalizedCycle, complexCycle_real_restriction,
      ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_im]

/-- Strict negativity at the trial factor yields a controlled optimal-factor defect. -/
theorem mixture_optimal_sign_defect (s lo hi δ L : ℝ) (hl : lo < qStar s)
    (hh : qStar s < hi) (hδ : 0 < δ) (hQ : QControl s lo hi δ L)
    (n : ℕ) (W : CycleMixture) (hW : ConvexCycles W)
    (hsep : ∀ θ : Angle, (mixture s (trialQ s hi n) W (θ.val : ℂ)).re < 0) (θ : Angle) :
    (mixture s (qStar s) W (θ.val : ℂ)).re ≤ L*(hi-qStar s)/((n : ℝ)+2) := by
  have hζ : (θ.val : ℂ) ∈ strip (δ/2) := by simp [strip]; linarith
  have h := mixture_trial_error s lo hi δ L hl hh hQ n W hW _ hζ
  have hr := (Complex.re_le_norm
    (mixture s (qStar s) W (θ.val : ℂ)-mixture s (trialQ s hi n) W (θ.val : ℂ))).trans
      (by simpa only [norm_sub_rev] using h)
  simp only [Complex.sub_re] at hr
  linarith [hsep θ]

/-- Construct the sequence with the analytic inputs needed for the still-open
normal-family step. In particular, W is not an existence premise here. -/
theorem actual_separator_sequence_bounds (s lo hi δ d0 M L : ℝ) (hs : 1 < s)
    (hlo : qZero s < lo) (hl : lo < qStar s) (hh : qStar s < hi) (hhi : hi < 1)
    (hB : CycleBounds s lo hi δ d0 M) (hQ : QControl s lo hi δ L) :
    ∃ W : ℕ → CycleMixture, (∀ n, ConvexCycles (W n)) ∧
      (∀ n, ∀ θ : Angle, (mixture s (trialQ s hi n) (W n) (θ.val : ℂ)).re < 0) ∧
      (∀ n, DifferentiableOn ℂ (mixture s (qStar s) (W n)) (strip δ) ∧
        (∀ ζ ∈ strip δ, ‖mixture s (qStar s) (W n) ζ‖ ≤ M) ∧
        mixture s (qStar s) (W n) 0 = -1 ∧
        ∀ θ : Angle, (mixture s (qStar s) (W n) (θ.val : ℂ)).im = 0 ∧
          (mixture s (qStar s) (W n) (θ.val : ℂ)).re ≤ L*(hi-qStar s)/((n : ℝ)+2)) ∧
      TendstoUniformlyOn
        (fun n ζ ↦ mixture s (trialQ s hi n) (W n) ζ-mixture s (qStar s) (W n) ζ)
        (fun _ ↦ 0) atTop (strip (δ/2)) := by
  obtain ⟨W, hW, hsep⟩ := trial_convex_cycle_separators s lo hi hs hlo hl hh hhi
  refine ⟨W, hW, hsep, ?_, same_mixture_trial_difference_tendsto s lo hi δ L hl hh hQ W hW⟩
  intro n
  obtain ⟨hhol, hbound, hzero, hreal⟩ := mixture_common_bounds s lo hi δ d0 M (qStar s)
    hB ⟨hl.le, hh.le⟩ (W n) (hW n)
  exact ⟨hhol, hbound, hzero, fun θ ↦ ⟨hreal θ,
    mixture_optimal_sign_defect s lo hi δ L hl hh hB.1.1 hQ n (W n) (hW n) (hsep n) θ⟩⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
