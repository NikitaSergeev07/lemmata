module

public import Lemmata.BPCG.Proof
public import Lemmata.FrankWolfe.Proof.DualBound

@[expose] public section

/-!
# Lazified BPCG (Theorem 3.6, case (B))

A gap step certifies `h_t ≤ Φ_t` and halves `Φ`. A local pairwise step that does not drop a vertex
gains at least `Φ_t²/(2 L D²)`, a Frank–Wolfe step at least `Φ_t²/(2 J² L D²)`. The dual-bound
accounting of the core (`dualBound_sublinear_rate`, with `Q = 8 J² L D²`) turns these outcomes into
the rate.
-/

namespace Lemmata.BPCG

open Lemmata.FrankWolfe Lemmata.AwayStepFW

namespace Proof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem lazy_bpcg_run_inv {V : Finset E} {f : E → ℝ} {J : ℝ} {x : ℕ → E} {S : ℕ → Finset E}
    {lam : ℕ → E → ℝ} {Φ : ℕ → ℝ} (h : IsLazyBPCGRun V f J x S lam Φ) :
    ∀ t, IsWeightedState V (x t) (S t) (lam t) := by
  obtain ⟨hx0, hS0, hlam0, hsteps⟩ := h
  intro t
  induction t with
  | zero => rw [hS0, hlam0]; exact isWeightedState_singleton hx0
  | succ t ih =>
    obtain ⟨a, ha, -, s, hs, -, hstep⟩ := hsteps t
    unfold IsLazyBPCGStep at hstep
    split_ifs at hstep with hsel
    · obtain ⟨⟨γ, hγ, -, hx', hlam', hS'⟩, -⟩ := hstep
      rw [hx', hlam', hS']
      exact ih.local_step ha hs hγ
    · obtain ⟨w, hw, -, hrest⟩ := hstep
      split_ifs at hrest with hfw
      · obtain ⟨⟨γ, hγ, -, hx', hlam', hS'⟩, -⟩ := hrest
        rw [hx', hlam', hS']
        exact ih.fw_step hw hγ
      · obtain ⟨hx', hS', hlam', -⟩ := hrest
        rw [hx', hS', hlam']
        exact ih

universe u

/-- **The outcomes of an iteration of lazified BPCG.** Along a run, the iterates stay in
`conv V` and the primal gap does not increase. If `L D² > 0`, every iteration is a gap step, a
drop step, or a step that gains at least `Φ_t²/(2 J² L D²)`. A gap step certifies
`h_t ≤ Φ_t` and comes with an away vertex `a` of the active set and a Frank–Wolfe vertex `w`
whose pairwise gap is at most `2 Φ_t`. -/
theorem lazy_bpcg_outcomes {V : Finset E} {f : E → ℝ} {L : NNReal} {J : ℝ} {x : ℕ → E}
    {S : ℕ → Finset E} {lam : ℕ → E → ℝ} {Φ : ℕ → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsm : IsSmooth f L) (hJ : 1 ≤ J) (hrun : IsLazyBPCGRun V f J x S lam Φ) {xStar : E}
    (hxs : xStar ∈ minimizers (convexHull ℝ (↑V : Set E)) f)
    (hΦ0 : (f (x 0) - f xStar) / 2 ≤ Φ 0)
    (hΦ0' : Φ 0 ≤ L * Metric.diam (↑V : Set E) ^ 2 / 2) :
    (∀ t, x t ∈ convexHull ℝ (↑V : Set E)) ∧
    (∀ t, f (x (t + 1)) - f xStar ≤ f (x t) - f xStar) ∧
    (0 < L * Metric.diam (↑V : Set E) ^ 2 → ∀ t,
      (f (x t) - f xStar ≤ Φ t ∧
        (∃ a ∈ S t, (∀ u ∈ S t, fderiv ℝ f (x t) u ≤ fderiv ℝ f (x t) a) ∧
          ∃ w ∈ V, (∀ u ∈ V, fderiv ℝ f (x t) w ≤ fderiv ℝ f (x t) u) ∧
            fderiv ℝ f (x t) (a - w) ≤ 2 * Φ t) ∧
        x (t + 1) = x t ∧ S (t + 1) = S t ∧ Φ (t + 1) = Φ t / 2) ∨
      (f (x (t + 1)) - f xStar ≤ f (x t) - f xStar ∧ (S (t + 1)).card + 1 = (S t).card ∧
        Φ (t + 1) = Φ t) ∨
      (f (x (t + 1)) - f xStar ≤ f (x t) - f xStar -
          Φ t ^ 2 / (2 * J ^ 2 * (L * Metric.diam (↑V : Set E) ^ 2)) ∧
        (S (t + 1)).card ≤ (S t).card + 1 ∧ Φ (t + 1) = Φ t)) := by
  classical
  set D := Metric.diam (↑V : Set E) with hD
  set P := convexHull ℝ (↑V : Set E) with hP
  set h : ℕ → ℝ := fun t => f (x t) - f xStar with hh
  have hJ0 : 0 < J := by linarith
  have inv := lazy_bpcg_run_inv hrun
  have hxP : ∀ t, x t ∈ P := fun t =>
    (inv t).mem_hull
  have hPc : IsCompact P := V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hh0 : ∀ t, 0 ≤ h t := fun t => by simp only [hh]; linarith [hxs.2 _ (hxP t)]
  have hdist : ∀ y ∈ P, ∀ z ∈ P, ‖y - z‖ ≤ D := fun y hy z hz => by
    rw [← dist_eq_norm, hD, ← convexHull_diam]
    exact Metric.dist_le_diam_of_mem hPc.isBounded hy hz
  have hgapw : ∀ t (w : E), (∀ u ∈ V, fderiv ℝ f (x t) w ≤ fderiv ℝ f (x t) u) →
      h t ≤ fderiv ℝ f (x t) (x t - w) := fun t w hwV => by
    have h1 := add_fderiv_le_of_convexOn hconv hsm.1 (x t) xStar
    have h2 := le_apply_of_mem_convexHull (fderiv ℝ f (x t)) hwV hxs.1
    simp only [hh]
    rw [map_sub] at h1 ⊢
    linarith
  -- each step: monotone, and `Φ` stays or halves
  have hbasic : ∀ t, h (t + 1) ≤ h t ∧ (Φ (t + 1) = Φ t ∨ Φ (t + 1) = Φ t / 2) := by
    intro t
    obtain ⟨a, ha, -, s, hs, -, hstep⟩ := hrun.2.2.2 t
    unfold IsLazyBPCGStep at hstep
    split_ifs at hstep with hsel
    · obtain ⟨⟨γ, hγ, hls, hx', -, -⟩, hΦ'⟩ := hstep
      refine ⟨?_, Or.inl hΦ'⟩
      have := hls 0 ⟨le_rfl, (inv t).nonneg a⟩
      simp only [hh, hx']; simp at this; linarith
    · obtain ⟨w, hw, -, hrest⟩ := hstep
      split_ifs at hrest with hfw
      · obtain ⟨⟨γ, hγ, hls, hx', -, -⟩, hΦ'⟩ := hrest
        refine ⟨?_, Or.inl hΦ'⟩
        have := hls 0 ⟨le_rfl, zero_le_one⟩
        simp only [hh, hx']; simp at this; linarith
      · obtain ⟨hx', -, -, hΦ'⟩ := hrest
        exact ⟨by simp only [hh, hx', le_refl], Or.inr hΦ'⟩
  have hmono : ∀ t, h (t + 1) ≤ h t := fun t => (hbasic t).1
  have hanti : Antitone h := antitone_nat_of_succ_le hmono
  have hΦb : ∀ t, 0 ≤ Φ t ∧ Φ t ≤ Φ 0 := by
    intro t
    induction t with
    | zero => exact ⟨by linarith [hh0 0], le_rfl⟩
    | succ t ih =>
      rcases (hbasic t).2 with hΦ' | hΦ'
      · rw [hΦ']; exact ih
      · rw [hΦ']; exact ⟨by linarith [ih.1], by linarith [ih.1, ih.2]⟩
  refine ⟨hxP, hmono, fun hKpos => ?_⟩
  have hLpos : 0 < (L : ℝ) := by
    rcases eq_or_lt_of_le (NNReal.coe_nonneg L) with h0 | h0
    · rw [← h0, zero_mul] at hKpos; exact absurd hKpos (lt_irrefl 0)
    · exact h0
  have hΦK : ∀ t, Φ t ≤ J * (L * D ^ 2) := fun t => by
    have h1 := (hΦb t).2
    have h2 : L * D ^ 2 ≤ J * (L * D ^ 2) := le_mul_of_one_le_left hKpos.le hJ
    linarith
  have hout : ∀ t, (h t ≤ Φ t ∧
        (∃ a ∈ S t, (∀ u ∈ S t, fderiv ℝ f (x t) u ≤ fderiv ℝ f (x t) a) ∧
          ∃ w ∈ V, (∀ u ∈ V, fderiv ℝ f (x t) w ≤ fderiv ℝ f (x t) u) ∧
            fderiv ℝ f (x t) (a - w) ≤ 2 * Φ t) ∧
        x (t + 1) = x t ∧ S (t + 1) = S t ∧ Φ (t + 1) = Φ t / 2) ∨
      (h (t + 1) ≤ h t ∧ (S (t + 1)).card + 1 = (S t).card ∧ Φ (t + 1) = Φ t) ∨
      (h (t + 1) ≤ h t - Φ t ^ 2 / (2 * J ^ 2 * (L * D ^ 2)) ∧
        (S (t + 1)).card ≤ (S t).card + 1 ∧ Φ (t + 1) = Φ t) := by
    intro t
    obtain ⟨a, ha, haS, s, hs, hsS, hstep⟩ := hrun.2.2.2 t
    have haP : a ∈ P := subset_convexHull ℝ _ (by exact_mod_cast (inv t).sub ha)
    have hsP : s ∈ P := subset_convexHull ℝ _ (by exact_mod_cast (inv t).sub hs)
    have hJ2 : (1 : ℝ) ≤ J ^ 2 := by nlinarith
    have hmono' : Φ t ^ 2 / (2 * J ^ 2 * (L * D ^ 2)) ≤ Φ t ^ 2 / (2 * (L * D ^ 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    unfold IsLazyBPCGStep at hstep
    split_ifs at hstep with hsel
    · obtain ⟨⟨γ, hγ, hls, hx', -, hS'⟩, hΦ'⟩ := hstep
      by_cases hdrop : γ = lam t a ∧ a ≠ s
      · right; left
        exact ⟨hmono t, by rw [hS', ite_eq_left hdrop]; exact Finset.card_erase_add_one ha, hΦ'⟩
      · right; right
        refine ⟨?_, by rw [hS', ite_eq_right hdrop]; omega, hΦ'⟩
        by_cases has : a = s
        · subst has
          have hΦ0t : Φ t = 0 := le_antisymm (by simpa using hsel) (hΦb t).1
          have e : h (t + 1) = h t := by simp only [hh, hx', sub_self, smul_zero, sub_zero]
          rw [hΦ0t, e]; simp
        · have hγlt : γ < lam t a := lt_of_le_of_ne hγ.2 (fun e => hdrop ⟨e, has⟩)
          have hray := ray_opt hconv hγlt hls hγ.1
          set G := fderiv ℝ f (x t) (a - s) with hG
          have hd : 0 < ‖a - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr has)
          have hdD : ‖a - s‖ ≤ D := hdist a haP s hsP
          have hc : 0 < (L : ℝ) * ‖a - s‖ ^ 2 := by positivity
          set σ := G / (L * ‖a - s‖ ^ 2) with hσ
          have hσ0 : 0 ≤ σ := div_nonneg ((hΦb t).1.trans hsel) hc.le
          have h1 := hray σ hσ0
          have h2 := quad_along hsm (x t) (a - s) σ
          rw [← hG] at h2
          have e : σ * G - σ ^ 2 * L / 2 * ‖a - s‖ ^ 2 = G ^ 2 / (2 * (L * ‖a - s‖ ^ 2)) := by
            rw [hσ]; field_simp; ring
          have hdD2 : (L : ℝ) * ‖a - s‖ ^ 2 ≤ L * D ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hdD 2) hLpos.le
          have h3 : Φ t ^ 2 / (2 * (L * D ^ 2)) ≤ G ^ 2 / (2 * (L * ‖a - s‖ ^ 2)) :=
            calc Φ t ^ 2 / (2 * (L * D ^ 2)) ≤ G ^ 2 / (2 * (L * D ^ 2)) :=
                  div_le_div_of_nonneg_right (pow_le_pow_left₀ (hΦb t).1 hsel 2) (by positivity)
              _ ≤ G ^ 2 / (2 * (L * ‖a - s‖ ^ 2)) :=
                  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
          simp only [hh, hx']
          linarith
    · obtain ⟨w, hw, hwV, hrest⟩ := hstep
      have hwP : w ∈ P := subset_convexHull ℝ _ (by exact_mod_cast hw)
      split_ifs at hrest with hfw
      · obtain ⟨⟨γ, hγ, hls, hx', -, hS'⟩, hΦ'⟩ := hrest
        right; right
        refine ⟨?_, by rw [hS']; split_ifs <;> simp [Finset.card_insert_le], hΦ'⟩
        set G := fderiv ℝ f (x t) (x t - w) with hG
        have hdD : ‖x t - w‖ ≤ D := hdist (x t) (hxP t) w hwP
        have hgain := gain_of_gap hJ0 (NNReal.coe_nonneg L) hKpos (norm_nonneg _) hdD (hΦb t).1
          (hΦK t) hfw (fun σ hσ => (hls σ hσ).trans (quad_along hsm (x t) (x t - w) σ))
        simp only [hh, hx']
        linarith
      · obtain ⟨hx', hS', -, hΦ'⟩ := hrest
        left
        push Not at hfw
        have h1 := hgapw t w hwV
        have h2 : Φ t / J ≤ Φ t := div_le_self (hΦb t).1 hJ
        have hsx := le_apply_of_mem_convexHull (V := S t) (fderiv ℝ f (x t)) hsS
          (inv t).mem_convexHull
        have hsel' : fderiv ℝ f (x t) (a - s) < Φ t := not_le.mp hsel
        have hgaw : fderiv ℝ f (x t) (a - w) ≤ 2 * Φ t := by
          rw [map_sub] at hsel' hfw ⊢; linarith
        exact ⟨by linarith, ⟨a, ha, haS, w, hw, hwV, hgaw⟩, hx', hS', hΦ'⟩
  exact hout

theorem lazy_convex_rate : LazyConvexRate.{u} := by
  intro E _ _ V f L J x S lam Φ hconv hsm hJ hrun xStar hxs hΦ0 hΦ0' ε hε t ht
  obtain ⟨hxP, hmono, hout⟩ := lazy_bpcg_outcomes hconv hsm hJ hrun hxs hΦ0 hΦ0'
  set D := Metric.diam (↑V : Set E) with hD
  set Q : ℝ := 8 * J ^ 2 * L * D ^ 2 with hQ
  have hJ0 : 0 < J := by linarith
  have inv := lazy_bpcg_run_inv hrun
  have hh0 : ∀ t, 0 ≤ f (x t) - f xStar := fun t => by linarith [hxs.2 _ (hxP t)]
  have hanti : Antitone (fun t => f (x t) - f xStar) := antitone_nat_of_succ_le hmono
  -- the degenerate case `L D² = 0`
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ L * D ^ 2) with hK0 | hKpos
  · have h1 : f (x 0) - f xStar ≤ 0 := by rw [← hK0] at hΦ0'; linarith
    have h2 : f (x t) - f xStar ≤ f (x 0) - f xStar := hanti (Nat.zero_le t)
    linarith
  specialize hout hKpos
  have hQpos : 0 < Q := by
    rw [hQ]; have := pow_pos hJ0 2
    nlinarith
  have hQ4 : ∀ a : ℝ, 4 * a / Q = a / (2 * J ^ 2 * (L * D ^ 2)) := fun a => by
    rw [hQ, show (8 : ℝ) * J ^ 2 * L * D ^ 2 = 4 * (2 * J ^ 2 * (L * D ^ 2)) by ring,
      mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  have hQ0 : 2 * (f (x 0) - f xStar) ≤ Q := by
    have h2 : (1 : ℝ) ≤ J ^ 2 := by nlinarith
    have h3 : L * D ^ 2 ≤ J ^ 2 * (L * D ^ 2) := le_mul_of_one_le_left hKpos.le h2
    rw [hQ]
    nlinarith
  -- the dual-bound accounting of the core, with the size of the active set as counter
  refine dualBound_sublinear_rate (h := fun t => f (x t) - f xStar) (c := fun t => (S t).card)
    (a := 1) hQpos hh0 (by linarith) hQ0 (fun t => ?_) (fun t => ?_) hε (by omega)
  · show (S 0).card ≤ (S t).card
    rw [hrun.2.1, Finset.card_singleton]
    exact (inv t).card_pos
  · rcases hout t with ⟨hc, -, hx', hS', hΦ'⟩ | ⟨h1, hc', hΦ'⟩ | ⟨h1, hc', hΦ'⟩
    · left
      exact ⟨hc, by rw [hx'], by rw [hS'], hΦ'⟩
    · right; left
      exact ⟨h1, by omega, hΦ'⟩
    · right; right
      exact ⟨by rw [hQ4]; exact h1, hc', hΦ'⟩

end Proof

end Lemmata.BPCG
