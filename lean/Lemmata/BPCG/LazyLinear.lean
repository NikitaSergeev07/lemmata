module

public import Lemmata.BPCG.Lazy

@[expose] public section

/-!
# Lazified BPCG for strongly convex objectives (Theorem 3.6, case (A))

At a gap step `f'(x)(a - w) < 2 Φ`, so geometric strong convexity gives `μ δ² h ≤ 2 Φ²`, and
`μ δ² h ≤ 8 Φ²` after the halving. Steps that do not drop a vertex gain at least
`Φ²/(2 J² L D²)`: a constant before the first gap step, and at least `μ δ² h/(16 J² L D²)` after it.
The dual-bound accounting of the core (`dualBound_linear_rate`, with `Q = 8 J² L D²`) turns these
outcomes into the rate.
-/

namespace Lemmata.BPCG

open Lemmata.FrankWolfe Lemmata.AwayStepFW

namespace Proof

universe u

theorem lazy_linear_rate : LazyLinearRate.{u} := by
  intro E _ _ V f L μ δ J x S lam Φ hμ hδ hsc hconv hsm hstrong hJ hrun xStar hxs hΦ0 hΦ0' ε hε t
    ht
  obtain ⟨hxP, hmono, hout⟩ := lazy_bpcg_outcomes hconv hsm hJ hrun hxs hΦ0 hΦ0'
  set D := Metric.diam (↑V : Set E) with hD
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
  set Q : ℝ := 8 * J ^ 2 * (L * D ^ 2) with hQ
  have hQpos : 0 < Q := mul_pos (mul_pos (by norm_num) (pow_pos hJ0 2)) hKpos
  have hQ4 : ∀ a : ℝ, 4 * a / Q = a / (2 * J ^ 2 * (L * D ^ 2)) := fun a => by
    rw [hQ, show (8 : ℝ) * J ^ 2 * (L * D ^ 2) = 4 * (2 * J ^ 2 * (L * D ^ 2)) by ring,
      mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  have eA : Q / (2 * Φ 0) = 4 * J ^ 2 * L * D ^ 2 / Φ 0 := by rw [hQ]; ring
  have eB : 2 * Q / (μ * δ ^ 2) = 16 * J ^ 2 * L * D ^ 2 / (μ * δ ^ 2) := by rw [hQ]; ring
  -- the dual-bound accounting of the core, with the size of the active set as counter
  refine dualBound_linear_rate (h := fun t => f (x t) - f xStar) (c := fun t => (S t).card)
    (a := 1) (m := μ * δ ^ 2) hQpos (by positivity) hh0 (by linarith) (fun t => ?_)
    (fun t => ?_) hε (by rw [eA, eB]; omega)
  · show (S 0).card ≤ (S t).card
    rw [hrun.2.1, Finset.card_singleton]
    exact (inv t).card_pos
  · rcases hout t with ⟨hc, ⟨a, ha, haS, w, hw, hwV, hgaw⟩, hx', hS', hΦ'⟩ | ⟨h1, hc', hΦ'⟩ |
        ⟨h1, hc', hΦ'⟩
    · left
      refine ⟨hc, ?_, by rw [hx'], by rw [hS'], hΦ'⟩
      -- geometric strong convexity at the away vertex `a` and the Frank–Wolfe vertex `w`
      have hax := (inv t).apply_le (fderiv ℝ f (x t)) haS
      have hwx := le_apply_of_mem_convexHull (fderiv ℝ f (x t)) hwV (hxP t)
      have hgaw0 : 0 ≤ fderiv ℝ f (x t) (a - w) := by rw [map_sub]; linarith
      have hgeo := Lemmata.AwayStepFW.Proof.geometric_strong_convexity V f μ δ hμ hδ hsc hstrong
        xStar hxs (S t) (inv t).sub (x t) (inv t).mem_convexHull a ha haS w hw hwV
      have h5 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * μ * δ ^ 2)).mp hgeo
      have h6 := pow_le_pow_left₀ hgaw0 hgaw 2
      have h7 : (2 * Φ t) ^ 2 = 4 * Φ t ^ 2 := by ring
      linarith
    · right; left
      exact ⟨h1, by omega, hΦ'⟩
    · right; right
      exact ⟨by rw [hQ4]; exact h1, hc', hΦ'⟩

end Proof

end Lemmata.BPCG
