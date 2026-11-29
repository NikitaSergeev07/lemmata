module

public import Lemmata.NesterovExactRate.NAGRelativeSimpleCycles
public import Lemmata.NesterovExactRate.NAGRelativeMixtureContinuity
public import Lemmata.NesterovExactRate.NAGRelativeSupportContact

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Actual D03 separators are decomposed and normalized into finite convex
mixtures. Their weights are selected once at each trial factor. No limiting
holomorphic function or subsequence is assumed or constructed in this module. -/
noncomputable section
open scoped BigOperators Topology
namespace NAGRelative
open FocusedLower

theorem list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ k : Fin l.length, f (l.get k) := by
  calc
    _ = ((List.ofFn l.get).map f).sum := by rw [List.ofFn_get]
    _ = (List.ofFn (fun k ↦ f (l.get k))).sum := by
      simp only [List.map_ofFn, Function.comp_def]
    _ = _ := List.sum_ofFn

/-- Flatten the ACTUAL finite D03 separator, including every shift coefficient. -/
theorem infeasible_has_simple_strict_separator (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hq1 : q < 1) (hbad : ¬ Feasible s q) :
    ∃ N : ℕ, ∃ c : Fin N → Cycle, ∃ w : Fin N → ℝ,
      (∀ j, SimpleAtZero (c j)) ∧ (∀ j, 0 ≤ w j) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ θ : Angle,
        (∑ j : Fin N, w j * cycleCost s q (c j).1 (c j).2 θ) ≤ -ε := by
  classical
  obtain ⟨N, len, v, w, hw, ε, hε, hsep⟩ :=
    infeasible_has_finite_strict_separator s q hs hq hq1 hbad
  choose D hD he using fun j : Fin N ↦ cycle_shifted_simple_decomposition ⟨len j, v j⟩
  let I := (j : Fin N) × Fin (D j).length
  let c : I → Cycle := fun i ↦ ((D i.1).get i.2).2
  let a : I → ℝ := fun i ↦ w i.1 * q^((D i.1).get i.2).1
  have hc (i : I) : SimpleAtZero (c i) := hD i.1 _ (List.get_mem _ _)
  have ha (i : I) : 0 ≤ a i := mul_nonneg (hw _) (pow_nonneg hq.le _)
  have hsum (θ : Angle) :
      (∑ i : I, a i * cycleCost s q (c i).1 (c i).2 θ) =
        ∑ j : Fin N, w j * cycleCost s q (len j) (v j) θ := by
    dsimp [I, a, c]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j s q hq.le θ, list_map_sum_eq_fin_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    exact mul_assoc _ _ _
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, (fun j ↦ c (e.symm j)), (fun j ↦ a (e.symm j)),
    (fun j ↦ hc _), (fun j ↦ ha _), ε, hε, ?_⟩
  intro θ
  have h := (hsum θ).trans_le (hsep θ)
  convert h using 1
  exact Fintype.sum_equiv e.symm _ _ (fun j ↦ rfl)

theorem cycleCost_zero_eq_neg_normalizer (s q : ℝ) (γ : Cycle) :
    cycleCost s q γ.1 γ.2 ⟨0, le_rfl, Real.pi_pos.le⟩ = -normalizer s q γ := by
  have h := complexCycle_real_restriction s q γ ⟨0, le_rfl, Real.pi_pos.le⟩
  change complexCycle s q γ 0 = _ at h
  unfold normalizer
  rw [h]
  simp

/-- Explicit normalization, with no angle-dependent coefficient selection. -/
def normalizeCycleMixture (s q : ℝ) {N : ℕ} (c : Fin N → Cycle) (w : Fin N → ℝ) :
    CycleMixture where
  count := N
  cycles := c
  weight j := (w j * normalizer s q (c j)) / ∑ k, w k * normalizer s q (c k)

theorem separator_normalizer_pos (s q : ℝ) {N : ℕ} (c : Fin N → Cycle) (w : Fin N → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (hsep : ∀ θ : Angle, (∑ j, w j * cycleCost s q (c j).1 (c j).2 θ) ≤ -ε) :
    0 < ∑ j, w j * normalizer s q (c j) := by
  have h := hsep ⟨0, le_rfl, Real.pi_pos.le⟩
  simp only [cycleCost_zero_eq_neg_normalizer, mul_neg, Finset.sum_neg_distrib] at h
  linarith

theorem normalizeCycleMixture_convex (s q : ℝ) {N : ℕ} (c : Fin N → Cycle) (w : Fin N → ℝ)
    (hc : ∀ j, SimpleAtZero (c j)) (hw : ∀ j, 0 ≤ w j)
    (hd : ∀ j, 0 < normalizer s q (c j)) (hS : 0 < ∑ j, w j * normalizer s q (c j)) :
    ConvexCycles (normalizeCycleMixture s q c w) := by
  refine ⟨hc, (fun j ↦ div_nonneg (mul_nonneg (hw j) (hd j).le) hS.le), ?_⟩
  change (∑ j, (w j * normalizer s q (c j)) / _) = 1
  rw [← Finset.sum_div, div_self hS.ne']

/-- The normalized real separator is exactly the original divided by its positive mass. -/
theorem normalizeCycleMixture_real (s q : ℝ) {N : ℕ} (c : Fin N → Cycle) (w : Fin N → ℝ)
    (hd : ∀ j, normalizer s q (c j) ≠ 0) (θ : Angle) :
    (mixture s q (normalizeCycleMixture s q c w) (θ.val : ℂ)).re =
      (∑ j, w j * cycleCost s q (c j).1 (c j).2 θ) /
        (∑ j, w j * normalizer s q (c j)) := by
  simp only [mixture, normalizeCycleMixture, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, normalizedCycle_real_part]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  field_simp [hd j]

/-- A genuine strict convex separator at every infeasible strict-gap factor. -/
theorem infeasible_has_convex_cycle_separator (s q : ℝ) (hs : 1 < s)
    (hq0 : qZero s < q) (hq1 : q < 1) (hbad : ¬ Feasible s q) :
    ∃ W : CycleMixture, ConvexCycles W ∧ ∃ η : ℝ, 0 < η ∧
      ∀ θ : Angle, (mixture s q W (θ.val : ℂ)).re ≤ -η := by
  have hq : 0 < q := (sq_nonneg (1-1/s)).trans_lt hq0
  obtain ⟨N, c, w, hc, hw, ε, hε, hsep⟩ :=
    infeasible_has_simple_strict_separator s q hs hq hq1 hbad
  have hd (j : Fin N) := (normalizer_anchor_lower s q hs hq0 hq1 (c j) (hc j)).1
  have hS := separator_normalizer_pos s q c w ε hε hsep
  refine ⟨normalizeCycleMixture s q c w,
    normalizeCycleMixture_convex s q c w hc hw hd hS, ε / _, div_pos hε hS, ?_⟩
  intro θ
  rw [normalizeCycleMixture_real s q c w (fun j ↦ (hd j).ne') θ, ← neg_div]
  exact div_le_div_of_nonneg_right (hsep θ) hS.le

/-- Uses the independently defined supremum, not a constructed separator optimum. -/
theorem infeasible_above_qStar (s q : ℝ) (hs : 1 < s) (hq : qStar s < q) :
    ¬ Feasible s q := by
  intro hf
  have hb : BddAbove {p : ℝ | Feasible s p} := ⟨1, fun p hp ↦ hp.2.1.le⟩
  have hle : q ≤ qStar s := by
    rw [qStar, ite_eq_right (by linarith)]
    exact le_csSup hb hf
  exact (not_lt_of_ge hle) hq

/-- Actual trial separating mixtures, selected once for each n and all angles at once.
This supplies the first two fields of SeparatorLimit, but NOT its limit/extraction. -/
theorem trial_convex_cycle_separators (s lo hi : ℝ) (hs : 1 < s) (hlo : qZero s < lo)
    (hl : lo < qStar s) (hh : qStar s < hi) (hhi : hi < 1) :
    ∃ W : ℕ → CycleMixture, (∀ n, ConvexCycles (W n)) ∧
      ∀ n, ∀ θ : Angle, (mixture s (trialQ s hi n) (W n) (θ.val : ℂ)).re < 0 := by
  have hex (n : ℕ) := infeasible_has_convex_cycle_separator s (trialQ s hi n) hs
    (hlo.trans (hl.trans (trialQ_bounds s lo hi hl hh n).1))
    ((trialQ_bounds s lo hi hl hh n).2.2.trans_lt hhi)
    (infeasible_above_qStar s _ hs (trialQ_bounds s lo hi hl hh n).1)
  choose W hW η hη hsep using hex
  exact ⟨W, hW, fun n θ ↦ (hsep n θ).trans_lt (neg_neg_of_pos (hη n))⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
