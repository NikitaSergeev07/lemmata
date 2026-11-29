module

public import Lemmata.CGImprovements.Proof
public import Lemmata.FrankWolfe.Proof.DualBound

@[expose] public section

/-!
# Lazy conditional gradients (Theorem 3.15)

A negative oracle answer certifies `h_t ≤ φ_t` and halves `φ`. A positive answer gains at least
`φ_t²/(2 K² L D²)`. The dual-bound accounting of the core (`dualBound_sublinear_rate`, with
`Q = 8 K² L D²` and no active set) turns these two outcomes into the rate.
-/

namespace Lemmata.CGImprovements

open Lemmata.FrankWolfe

universe u

namespace Proof

theorem lazy_rate : LazyRate.{u} := by
  intro E _ _ C f L K x φ hC hCc hconv hsm hK hrun xStar hxs hφ0 hφ0' ε hε t ht
  set D := Metric.diam C with hD
  set Q : ℝ := 8 * K ^ 2 * L * D ^ 2 with hQ
  set h : ℕ → ℝ := fun t => f (x t) - f xStar with hh
  have hbdd := hC.isBounded
  have hxC : ∀ t, x t ∈ C := by
    intro t
    induction t with
    | zero => exact hrun.1
    | succ t ih =>
      rcases hrun.2 t with ⟨v, hv, -, γ, hγ, hx', -, -⟩ | ⟨-, hx', -⟩
      · rw [hx']; exact hCc.add_smul_sub_mem ih hv hγ
      · rw [hx']; exact ih
  have hh0 : ∀ t, 0 ≤ h t := fun t => by simp only [hh]; linarith [hxs.2 _ (hxC t)]
  have hgap : ∀ t, h t ≤ fderiv ℝ f (x t) (x t - xStar) := fun t => by
    have := add_fderiv_le_of_convexOn hconv hsm.1 (x t) xStar
    simp only [hh]; rw [map_sub] at this ⊢; linarith
  have hmono : ∀ t, h (t + 1) ≤ h t := fun t => by
    rcases hrun.2 t with ⟨v, hv, -, γ, hγ, hx', hq, -⟩ | ⟨-, hx', -⟩
    · have := hq 0 ⟨le_rfl, zero_le_one⟩
      simp only [hh]; simp at this; linarith
    · simp only [hh, hx', le_refl]
  have hφb : ∀ t, 0 ≤ φ t ∧ φ t ≤ φ 0 := by
    intro t
    induction t with
    | zero => exact ⟨by linarith [hh0 0], le_rfl⟩
    | succ t ih =>
      rcases hrun.2 t with ⟨-, -, -, -, -, -, -, hφ'⟩ | ⟨-, -, hφ'⟩
      · rw [hφ']; exact ih
      · rw [hφ']; constructor <;> linarith [ih.1, ih.2]
  have hanti : Antitone h := antitone_nat_of_succ_le hmono
  have h0 : h 0 ≤ 2 * φ 0 := by simp only [hh]; linarith
  -- the degenerate case `L D² = 0`
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ L * D ^ 2) with hK0 | hKpos
  · have := hanti (Nat.zero_le t)
    have : h t ≤ 0 := by linarith
    simp only [hh] at this
    linarith
  have hK1 : (0 : ℝ) < K := by linarith
  have hQpos : 0 < Q := by
    rw [hQ]; have : (0 : ℝ) < K ^ 2 := by positivity
    nlinarith
  have hQ4 : ∀ a : ℝ, 4 * a / Q = a / (2 * K ^ 2 * (L * D ^ 2)) := fun a => by
    rw [hQ, show (8 : ℝ) * K ^ 2 * L * D ^ 2 = 4 * (2 * K ^ 2 * (L * D ^ 2)) by ring,
      mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  have hQ0 : 2 * h 0 ≤ Q := by
    have h2 : (1 : ℝ) ≤ K ^ 2 := by nlinarith
    have h3 : L * D ^ 2 ≤ K ^ 2 * (L * D ^ 2) := le_mul_of_one_le_left hKpos.le h2
    rw [hQ]
    nlinarith
  -- the outcomes of a step: a negative answer, or a positive one gaining `φ²/(2 K² L D²)`
  have key : h t ≤ ε := by
    refine dualBound_sublinear_rate (c := fun _ => 0) (a := 0) hQpos hh0 h0 hQ0 (fun _ => le_rfl)
      (fun t => ?_) hε (by simpa using ht)
    rcases hrun.2 t with ⟨v, hv, hgv, γ, hγ, hx', hq, hφ'⟩ | ⟨hcert, hx', hφ'⟩
    · right; right
      refine ⟨?_, le_rfl, hφ'⟩
      have hd : ‖v - x t‖ ≤ D := norm_sub_le_diam hbdd hv (hxC t)
      have hφK : φ t ≤ K * (L * D ^ 2) := by
        have := (hφb t).2
        nlinarith
      have hgain := gain_of_gap hK1 (NNReal.coe_nonneg L) hKpos (norm_nonneg _) hd (hφb t).1 hφK
        hgv.le hq
      rw [hQ4]
      simp only [hh]
      linarith
    · left
      have h1 := hcert xStar hxs.1
      have h2 := hgap t
      exact ⟨by linarith, by simp only [hh, hx'], le_rfl, hφ'⟩
  simpa [hh] using key

end Proof

end Lemmata.CGImprovements
