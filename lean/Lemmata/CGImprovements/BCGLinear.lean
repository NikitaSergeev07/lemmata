module

public import Lemmata.CGImprovements.BCG

@[expose] public section

/-!
# Blended conditional gradients for strongly convex objectives (Theorem 3.42)

At a negative answer of the weak separation oracle the simplex descent criterion failed too, so
`f'(x)(a - w) < 2 φ` and geometric strong convexity gives `μ δ² h ≤ 2 φ²`; after the halving
`μ δ² h ≤ 8 φ²`. Steps that do not drop a vertex gain at least `4 φ²/Q`. The dual-bound accounting
of the core (`dualBound_linear_rate`) turns these outcomes into the rate.
-/

namespace Lemmata.CGImprovements

open Lemmata.FrankWolfe

universe u

namespace Proof

theorem bcg_linear_rate : BCGLinearRate.{u} := by
  intro E _ _ V f L μ δ LS K k x S φ hμ hδ hsc hconv hsm hstrong hK hLS hrun hk xStar hxs hφ0 hφ0'
    ε hε t ht
  classical
  obtain ⟨hQpos, hxP, hSne, hcertgap, hout⟩ := bcg_outcomes hconv hsm hK hLS hrun hk hxs hφ0 hφ0'
  set D := Metric.diam (↑V : Set E) with hD
  set Q : ℝ := max (8 * K ^ 2 * L * D ^ 2) (4 * LS * k) with hQ
  have hh0 : ∀ t, 0 ≤ f (x t) - f xStar := fun t => by linarith [hxs.2 _ (hxP t)]
  -- at a negative answer, geometric strong convexity gives `μ δ² h ≤ 2 φ²`
  have hneg : ∀ t, (∀ a ∈ S t, ∀ s ∈ S t, fderiv ℝ f (x t) (a - s) < φ t) →
      (∀ z ∈ V, fderiv ℝ f (x t) (x t - z) ≤ φ t) →
      μ * δ ^ 2 * (f (x t) - f xStar) ≤ 2 * φ t ^ 2 := by
    intro t hbr hcV
    set g := fderiv ℝ f (x t) with hg
    obtain ⟨a, ha, haS⟩ := (S t).exists_max_image g (hSne t)
    obtain ⟨s, hs, hsS⟩ := (S t).exists_min_image g (hSne t)
    obtain ⟨w, hw, hwV⟩ := V.exists_min_image g ⟨x 0, hrun.1⟩
    have hgeo := Lemmata.AwayStepFW.Proof.geometric_strong_convexity V f μ δ hμ hδ hsc hstrong
      xStar hxs (S t) (hrun.2.2 t).1 (x t) (hrun.2.2 t).2.1 a ha haS w hw hwV
    have hsx : g s ≤ g (x t) := le_apply_of_mem_convexHull (V := S t) g hsS
      (hrun.2.2 t).2.1
    have hax : g (x t) ≤ g a := by
      have := le_apply_of_mem_convexHull (V := S t) (-g)
        (fun u hu => by simp only [neg_apply, neg_le_neg_iff]; exact haS u hu)
        (hrun.2.2 t).2.1
      simpa using this
    have hwx : g w ≤ g (x t) := le_apply_of_mem_convexHull g hwV (hxP t)
    have h1 := hbr a ha s hs
    have h2 := hcV w hw
    have hgaw : g (a - w) ≤ 2 * φ t := by rw [map_sub] at h1 h2 ⊢; linarith
    have hgaw0 : 0 ≤ g (a - w) := by rw [map_sub]; linarith
    have h5 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * μ * δ ^ 2)).mp hgeo
    have h6 := pow_le_pow_left₀ hgaw0 hgaw 2
    have h7 : (2 * φ t) ^ 2 = 4 * φ t ^ 2 := by ring
    linarith
  -- the dual-bound accounting of the core, with the size of the active set as counter
  refine dualBound_linear_rate (h := fun t => f (x t) - f xStar) (c := fun t => (S t).card)
    (a := 1) (m := μ * δ ^ 2) hQpos (by positivity) hh0 (by linarith) (fun t => ?_)
    (fun t => ?_) hε (by omega)
  · show (S 0).card ≤ (S t).card
    rw [hrun.2.1, Finset.card_singleton]
    exact Finset.card_pos.mpr (hSne t)
  · rcases hout t with ⟨hbr, hcV, hx', hS', hφ'⟩ | h2 | h3
    · left
      exact ⟨hcertgap t hcV, hneg t hbr hcV, by rw [hx'], by rw [hS'], hφ'⟩
    · right; left
      exact h2
    · right; right
      exact h3

end Proof

end Lemmata.CGImprovements
