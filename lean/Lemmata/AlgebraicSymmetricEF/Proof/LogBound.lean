module

public import Lemmata.AlgebraicSymmetricEF.Defs

@[expose] public section

/-!
# The logarithmic bound

In an LP factorization `M = T U + μ 𝟙ᵀ` with `r` terms, the zeros of the column `j` are
determined by the set of the indices `k` with `U k j > 0`. So a matrix with LP rank at most `r`
has at most `2^r` columns with pairwise different zero patterns, and a set with an extension
with `r` inequalities has at most `2^r` points with pairwise different sets of tight
inequalities.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations

variable {I J : Type*}

/-- **The logarithmic bound.** A matrix of LP rank at most `r` has at most `2^r` columns with
pairwise different zero patterns. -/
theorem card_le_two_pow_of_lpRank (M : Matrix I J ℝ) (C : Finset J) (r : ℕ)
    (hC : ∀ j ∈ C, ∀ j' ∈ C, (∀ i, M i j = 0 ↔ M i j' = 0) → j = j')
    (hr : lpRank M ≤ r) : C.card ≤ 2 ^ r := by
  classical
  obtain ⟨T, U, μ, hT, hU, hμ, hM⟩ := lpRank_le_iff.mp hr
  have key : ∀ i j, M i j = 0 ↔
      μ i = 0 ∧ ∀ k ∈ Finset.univ.filter (fun k : Fin r => 0 < U k j), T i k = 0 := by
    intro i j
    rw [hM i j]
    have hnn : ∀ k ∈ (Finset.univ : Finset (Fin r)), 0 ≤ T i k * U k j := fun k _ =>
      mul_nonneg (hT i k) (hU k j)
    have hsum := Finset.sum_nonneg hnn
    constructor
    · intro h
      have h1 : μ i = 0 := by linarith [hμ i]
      have h2 : ∑ k, T i k * U k j = 0 := by linarith [hμ i]
      refine ⟨h1, fun k hk => ?_⟩
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h2 k (Finset.mem_univ k)
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact h4
      · exact absurd h4 (Finset.mem_filter.mp hk).2.ne'
    · rintro ⟨h1, h2⟩
      rw [h1, add_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : 0 < U k j
      · rw [h2 k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩), zero_mul]
      · have h3 : U k j = 0 := le_antisymm (not_lt.mp hk) (hU k j)
        rw [h3, mul_zero]
  have hinj : Set.InjOn (fun j : J => Finset.univ.filter fun k : Fin r => 0 < U k j)
      (C : Set J) := by
    intro j hj j' hj' h
    refine hC j hj j' hj' fun i => ?_
    rw [key i j, key i j']
    simp only at h
    rw [h]
  have h1 := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Finset (Fin r)))) _
    (fun _ _ => Finset.mem_univ _) hinj
  rwa [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h1

/-- **The number of vertices.** If a set has an extension with `r` inequalities, then it has
at most `2^r` points with pairwise different sets of tight inequalities, for any family of
inequalities that are valid for the set. -/
theorem card_le_two_pow_of_xc {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E)
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E) (C : Finset J) (r : ℕ) (hv : ∀ j, v j ∈ K)
    (hh : ∀ i, ∀ x ∈ K, 0 ≤ h i x)
    (hC : ∀ j ∈ C, ∀ j' ∈ C, (∀ i, h i (v j) = 0 ↔ h i (v j') = 0) → j = j')
    (hr : xc K ≤ r) : C.card ≤ 2 ^ r :=
  card_le_two_pow_of_lpRank (slackMatrix h v) C r hC
    ((slack_lower_bound_lp K h v hv hh).trans hr)

end Lemmata.AlgebraicSymmetricEF.Proof
