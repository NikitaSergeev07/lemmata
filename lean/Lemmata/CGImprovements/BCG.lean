module

public import Lemmata.CGImprovements.NEP
public import Lemmata.FrankWolfe.Proof.DualBound

@[expose] public section

/-!
# Blended conditional gradients (Theorem 3.42)

A simplex descent step gains at least `φ_t²/(L_S k)` and a Frank–Wolfe step at least
`φ_t²/(2 K² L D²)`, so every step that neither drops a vertex nor halves `φ` gains at least
`4 φ_t²/Q`. The dual-bound accounting of the core (`dualBound_sublinear_rate`) turns these outcomes
into the rate.
-/

namespace Lemmata.CGImprovements

open Lemmata.FrankWolfe

universe u

namespace Proof

/-- **The outcomes of an iteration of blended conditional gradients.** Along a run of
Algorithm 3.44, with `Q = max {8 K² L D², 4 L_S k}`: the iterates stay in `conv V`, the active sets
are nonempty, a certificate `f'(x_t)(x_t - z) ≤ φ_t` for all vertices bounds the primal gap by
`φ_t`, and every iteration is a negative answer (after the simplex descent criterion failed), a
drop step, or a step that gains at least `4 φ_t²/Q`. -/
theorem bcg_outcomes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Finset E}
    {f : E → ℝ} {L : NNReal} {LS K : ℝ} {k : ℕ} {x : ℕ → E} {S : ℕ → Finset E} {φ : ℕ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hsm : IsSmooth f L) (hK : 1 ≤ K) (hLS : 0 < LS)
    (hrun : IsBCGRun V f L LS K x S φ) (hk : ∀ t, (S t).card ≤ k) {xStar : E}
    (hxs : xStar ∈ minimizers (convexHull ℝ (↑V : Set E)) f)
    (hφ0 : (f (x 0) - f xStar) / 2 ≤ φ 0)
    (hφ0' : φ 0 ≤ L * Metric.diam (↑V : Set E) ^ 2 / 2) :
    0 < max (8 * K ^ 2 * L * Metric.diam (↑V : Set E) ^ 2) (4 * LS * k) ∧
    (∀ t, x t ∈ convexHull ℝ (↑V : Set E)) ∧ (∀ t, (S t).Nonempty) ∧
    (∀ t, (∀ z ∈ V, fderiv ℝ f (x t) (x t - z) ≤ φ t) → f (x t) - f xStar ≤ φ t) ∧
    ∀ t, ((∀ a ∈ S t, ∀ s ∈ S t, fderiv ℝ f (x t) (a - s) < φ t) ∧
        (∀ z ∈ V, fderiv ℝ f (x t) (x t - z) ≤ φ t) ∧ x (t + 1) = x t ∧
        S (t + 1) = S t ∧ φ (t + 1) = φ t / 2) ∨
      (f (x (t + 1)) - f xStar ≤ f (x t) - f xStar ∧ (S (t + 1)).card + 1 ≤ (S t).card ∧
        φ (t + 1) = φ t) ∨
      (f (x (t + 1)) - f xStar ≤ f (x t) - f xStar -
          4 * φ t ^ 2 / max (8 * K ^ 2 * L * Metric.diam (↑V : Set E) ^ 2) (4 * LS * k) ∧
        (S (t + 1)).card ≤ (S t).card + 1 ∧ φ (t + 1) = φ t) := by
  classical
  set D := Metric.diam (↑V : Set E) with hD
  set P := convexHull ℝ (↑V : Set E) with hP
  set Q : ℝ := max (8 * K ^ 2 * L * D ^ 2) (4 * LS * k) with hQ
  set h : ℕ → ℝ := fun t => f (x t) - f xStar with hh
  have hK0 : 0 < K := by linarith
  have hPc : IsCompact P := V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hxP : ∀ t, x t ∈ P := fun t =>
    convexHull_mono (by exact_mod_cast (hrun.2.2 t).1) (hrun.2.2 t).2.1
  have hSne : ∀ t, (S t).Nonempty := fun t => by
    rcases (S t).eq_empty_or_nonempty with h0 | h0
    · have := (hrun.2.2 t).2.1; rw [h0] at this; simp at this
    · exact h0
  have hk1 : 1 ≤ k := lt_of_lt_of_le (Finset.card_pos.mpr (hSne 0)) (hk 0)
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hQpos : 0 < Q :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hLS) (by linarith)) (le_max_right _ _)
  have hh0 : ∀ t, 0 ≤ h t := fun t => by simp only [hh]; linarith [hxs.2 _ (hxP t)]
  have hdist : ∀ y ∈ P, ∀ z ∈ P, ‖y - z‖ ≤ D := fun y hy z hz => by
    rw [← dist_eq_norm, hD, ← convexHull_diam]
    exact Metric.dist_le_diam_of_mem hPc.isBounded hy hz
  have hcertgap : ∀ t, (∀ z ∈ V, fderiv ℝ f (x t) (x t - z) ≤ φ t) → h t ≤ φ t := fun t hc => by
    obtain ⟨w, hwV, hwmin⟩ := V.exists_min_image (fderiv ℝ f (x t)) ⟨x 0, hrun.1⟩
    have h1 := add_fderiv_le_of_convexOn hconv hsm.1 (x t) xStar
    have h2 := le_apply_of_mem_convexHull (fderiv ℝ f (x t)) hwmin hxs.1
    have h3 := hc w hwV
    simp only [hh]
    rw [map_sub] at h1 h3
    linarith
  -- `φ` stays in `[0, φ₀]`
  have hφb : ∀ t, 0 ≤ φ t ∧ φ t ≤ φ 0 := by
    intro t
    induction t with
    | zero => exact ⟨by linarith [hh0 0], le_rfl⟩
    | succ t ih =>
      rcases (hrun.2.2 t).2.2 with ⟨-, -, -, hφ'⟩ |
          ⟨-, ⟨-, -, -, -, -, -, -, -, hφ'⟩ | ⟨-, -, -, hφ'⟩⟩
      · rw [hφ']; exact ih
      · rw [hφ']; exact ih
      · rw [hφ']; exact ⟨by linarith [ih.1], by linarith [ih.1, ih.2]⟩
  -- outcomes: negative, drop, or a good step gaining `h²/Q`
  have hout : ∀ t, ((∀ a ∈ S t, ∀ s ∈ S t, fderiv ℝ f (x t) (a - s) < φ t) ∧
        (∀ z ∈ V, fderiv ℝ f (x t) (x t - z) ≤ φ t) ∧ x (t + 1) = x t ∧
        S (t + 1) = S t ∧ φ (t + 1) = φ t / 2) ∨
      (h (t + 1) ≤ h t ∧ (S (t + 1)).card + 1 ≤ (S t).card ∧ φ (t + 1) = φ t) ∨
      (h (t + 1) * Q ≤ h t * Q - 4 * φ t ^ 2 ∧ (S (t + 1)).card ≤ (S t).card ∧
        φ (t + 1) = φ t) ∨
      (h (t + 1) * Q ≤ h t * Q - 4 * φ t ^ 2 ∧ (S (t + 1)).card ≤ (S t).card + 1 ∧
        φ (t + 1) = φ t) := by
    intro t
    rcases (hrun.2.2 t).2.2 with ⟨⟨a, ha, s, hs, hga⟩, hsub, hsido, hφ'⟩ |
        ⟨hbr, ⟨v, hv, hgv, γ, hγ, hx', hq, hS', hφ'⟩ | ⟨hcV, hx', hS', hφ'⟩⟩
    · rcases hsido with ⟨hle, hne⟩ | hdesc
      · right; left
        refine ⟨by simp only [hh]; linarith, ?_, hφ'⟩
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        omega
      · right; right; left
        refine ⟨?_, Finset.card_le_card hsub, hφ'⟩
        have hS0 : (0 : ℝ) < (S t).card := by exact_mod_cast Finset.card_pos.mpr (hSne t)
        have hSk : ((S t).card : ℝ) ≤ k := by exact_mod_cast hk t
        have h1 := hdesc a ha s hs
        have hφ0t := (hφb t).1
        have h2 : φ t ^ 2 ≤ fderiv ℝ f (x t) (a - s) ^ 2 := pow_le_pow_left₀ hφ0t hga 2
        have hΔ : 0 ≤ f (x t) - f (x (t + 1)) := by
          have h0 := hdesc a ha a ha
          rw [sub_self, map_zero] at h0
          by_contra hneg; push Not at hneg
          have : LS * (S t).card * (f (x t) - f (x (t + 1))) < 0 :=
            mul_neg_of_pos_of_neg (by positivity) hneg
          nlinarith
        have h3 : 4 * φ t ^ 2 ≤ (f (x t) - f (x (t + 1))) * Q := by
          have h4 : LS * (S t).card * (f (x t) - f (x (t + 1))) ≤
              LS * k * (f (x t) - f (x (t + 1))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSk hLS.le) hΔ
          have h5 : (4 * LS * k) * (f (x t) - f (x (t + 1))) ≤ Q * (f (x t) - f (x (t + 1))) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hΔ
          nlinarith
        simp only [hh]
        nlinarith
    · right; right; right
      refine ⟨?_, by rw [hS']; split_ifs <;> simp [Finset.card_insert_le], hφ'⟩
      -- the Frank–Wolfe step gains at least `φ²/(2 K² L D²)`
      rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ L * D ^ 2) with hK0' | hKpos
      · have hφz : φ t = 0 := by
          have := (hφb t).2; have := (hφb t).1; rw [← hK0'] at hφ0'; linarith
        have := hq 0 ⟨le_rfl, zero_le_one⟩
        simp only [hh, hφz]; simp at this; nlinarith
      · have hd : ‖v - x t‖ ≤ D :=
          hdist v (subset_convexHull ℝ _ (by exact_mod_cast hv)) (x t) (hxP t)
        have hφK : φ t ≤ K * (L * D ^ 2) := by
          have h1 := (hφb t).2
          have h2 : L * D ^ 2 ≤ K * (L * D ^ 2) := le_mul_of_one_le_left hKpos.le hK
          linarith
        have hgain := gain_of_gap hK0 (NNReal.coe_nonneg L) hKpos (norm_nonneg _) hd (hφb t).1 hφK
          hgv.le hq
        have hprog : φ t ^ 2 / (2 * K ^ 2 * (L * D ^ 2)) ≤ f (x t) - f (x (t + 1)) := by linarith
        have h3 : 4 * φ t ^ 2 ≤ (f (x t) - f (x (t + 1))) * Q := by
          have h4 := mul_le_mul_of_nonneg_left hprog
            (by positivity : (0 : ℝ) ≤ 8 * K ^ 2 * L * D ^ 2)
          have e : 8 * K ^ 2 * L * D ^ 2 * (φ t ^ 2 / (2 * K ^ 2 * (L * D ^ 2))) = 4 * φ t ^ 2 := by
            rw [show (8 : ℝ) * K ^ 2 * L * D ^ 2 = 4 * (2 * K ^ 2 * (L * D ^ 2)) by ring, mul_assoc,
              mul_div_cancel₀ _ (mul_pos (mul_pos (by norm_num) (pow_pos hK0 2)) hKpos).ne']
          rw [e] at h4
          have h5 : (8 * K ^ 2 * L * D ^ 2) * (f (x t) - f (x (t + 1))) ≤
              Q * (f (x t) - f (x (t + 1))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hprog,
              (by positivity : (0 : ℝ) ≤ φ t ^ 2 / (2 * K ^ 2 * (L * D ^ 2)))])
          linarith
        simp only [hh]
        nlinarith
    · left
      exact ⟨hbr, hcV, hx', hS', hφ'⟩
  have hdivQ : ∀ {a b c : ℝ}, a * Q ≤ b * Q - c → a ≤ b - c / Q := fun {a b c} hle => by
    have h3 : c / Q ≤ b - a := by
      rw [div_le_iff₀ hQpos]; linarith
    linarith
  refine ⟨hQpos, hxP, hSne, hcertgap, fun t => ?_⟩
  rcases hout t with ⟨hbr, hcV, hx', hS', hφ'⟩ | ⟨h1, hc, hφ'⟩ | ⟨h1, hc, hφ'⟩ | ⟨h1, hc, hφ'⟩
  · left
    exact ⟨hbr, hcV, hx', hS', hφ'⟩
  · right; left
    exact ⟨h1, hc, hφ'⟩
  · right; right
    exact ⟨hdivQ h1, by omega, hφ'⟩
  · right; right
    exact ⟨hdivQ h1, hc, hφ'⟩

theorem bcg_rate : BCGRate.{u} := by
  intro E _ _ V f L LS K k x S φ hconv hsm hK hLS hrun hk xStar hxs hφ0 hφ0' ε hε t ht
  obtain ⟨hQpos, hxP, hSne, hcertgap, hout⟩ := bcg_outcomes hconv hsm hK hLS hrun hk hxs hφ0 hφ0'
  set D := Metric.diam (↑V : Set E) with hD
  set Q : ℝ := max (8 * K ^ 2 * L * D ^ 2) (4 * LS * k) with hQ
  have hh0 : ∀ t, 0 ≤ f (x t) - f xStar := fun t => by linarith [hxs.2 _ (hxP t)]
  have hQ0 : 2 * (f (x 0) - f xStar) ≤ Q := by
    have h2 : (1 : ℝ) ≤ K ^ 2 := by nlinarith
    have h3 : L * D ^ 2 ≤ K ^ 2 * (L * D ^ 2) := le_mul_of_one_le_left (by positivity) h2
    have h4 : 8 * K ^ 2 * L * D ^ 2 ≤ Q := le_max_left _ _
    nlinarith
  -- the dual-bound accounting of the core, with the size of the active set as counter
  refine dualBound_sublinear_rate (h := fun t => f (x t) - f xStar) (c := fun t => (S t).card)
    (a := 1) hQpos hh0 (by linarith) hQ0 (fun t => ?_) (fun t => ?_) hε (by omega)
  · show (S 0).card ≤ (S t).card
    rw [hrun.2.1, Finset.card_singleton]
    exact Finset.card_pos.mpr (hSne t)
  · rcases hout t with ⟨-, hcV, hx', hS', hφ'⟩ | h2 | h3
    · left
      exact ⟨hcertgap t hcV, by rw [hx'], by rw [hS'], hφ'⟩
    · right; left
      exact h2
    · right; right
      exact h3

end Proof

end Lemmata.CGImprovements
