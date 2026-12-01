module

public import Lemmata.MatchingSchemes.Proof.Rank

@[expose] public section

/-!
# The formulation complexity of the matching problem on odd sets

The slack matrix of the approximation problem `Matching*_ε` is the matrix `S^{+ε}`: the slack of
the objective function of the complete graph on an odd set `U` at a perfect matching depends
only on the number of crossing edges. By the factorization theorem the formulation complexity is
the nonnegative rank of the slack matrix, up to one.
-/

namespace Lemmata.MatchingSchemes

open Finset Lemmata.ExtendedFormulations
open scoped Matrix

variable {V : Type*} [DecidableEq V]

/-- The edges inside `U` and the crossing edges account for the vertices of `U`. -/
theorem insideEdges_eq (μ : V → V) (U : Finset V) :
    insideEdges μ U = ((U.card : ℝ) - crossing μ U) / 2 := by
  have h := Finset.card_filter_add_card_filter_not (s := U) (fun v => μ v ∈ U)
  have h2 : ((U.filter fun v => μ v ∈ U).card : ℝ) =
      (U.card : ℝ) - ((U.filter fun v => μ v ∉ U).card : ℝ) := by
    rw [← h]
    push_cast
    ring
  unfold insideEdges crossing
  rw [h2]

/-- **The slack depends on the crossing edges only.** -/
theorem slack_eq (ε : ℝ) (μ : V → V) (U : Finset V) :
    ((U.card : ℝ) - 1 + ε) / 2 - insideEdges μ U = ((crossing μ U : ℝ) - 1 + ε) / 2 := by
  rw [insideEdges_eq]
  ring

/-- A perfect matching has at most `(|U| - 1) / 2` edges inside a set `U` of odd size. -/
theorem insideEdges_le {μ : V → V} (hμ : IsPerfectMatching μ) {U : Finset V} (hU : Odd U.card) :
    insideEdges μ U ≤ ((U.card : ℝ) - 1) / 2 := by
  rw [insideEdges_eq]
  have h : (1 : ℝ) ≤ crossing μ U := by exact_mod_cast one_le_crossing hμ hU
  linarith

/-- The entries of the slack matrix are nonnegative. -/
theorem matchingSlack_nonneg {ε : ℝ} (hε : 0 ≤ ε) (μ : {μ : V → V // IsPerfectMatching μ})
    (U : {U : Finset V // Odd U.card}) : 0 ≤ matchingSlack V ε μ U := by
  have h : (1 : ℝ) ≤ crossing μ.1 U.1 := by exact_mod_cast one_le_crossing μ.2 U.2
  unfold matchingSlack
  linarith

/-- Every objective function satisfies the soundness guarantee. -/
theorem isSoundInstance_oddSet (U : {U : Finset V // Odd U.card}) :
    IsSoundInstance 1
      (fun (U : {U : Finset V // Odd U.card}) (μ : {μ : V → V // IsPerfectMatching μ}) =>
        insideEdges μ.1 U.1)
      (fun U => ((U.1.card : ℝ) - 1) / 2) U := fun μ => by
  simpa using insideEdges_le μ.2 U.2

/-- The slack matrix of the problem contains the matrix `S^{+ε}`. -/
theorem matchingSlack_eq_problemSlack (ε : ℝ) :
    matchingSlack V ε = (problemSlack 1
      (fun (U : {U : Finset V // Odd U.card}) (μ : {μ : V → V // IsPerfectMatching μ}) =>
        insideEdges μ.1 U.1)
      (fun U => ((U.1.card : ℝ) - 1 + ε) / 2)
      (fun U => ((U.1.card : ℝ) - 1) / 2))ᵀ.submatrix id
        (fun U => ⟨U, isSoundInstance_oddSet U⟩) := by
  funext μ U
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, problemSlack, matchingSlack, id]
  rw [one_mul, slack_eq]

/-- **Formulations give factorizations.** An LP formulation of `Matching*_ε` with `r`
inequalities gives a nonnegative factorization of `S^{+ε}` with `r + 1` terms. -/
theorem nonnegRank_matchingSlack_le_fc (ε : ℝ) (r : ℕ) (h : fcMatchingOddSets V ε ≤ r) :
    nonnegRank (matchingSlack V ε) ≤ (r + 1 : ℕ) := by
  unfold fcMatchingOddSets at h
  rw [(problem_factorization (1 : ℝ) one_ne_zero _ _ _).1] at h
  have h2 := (lpRank_bounds (problemSlack 1
    (fun (U : {U : Finset V // Odd U.card}) (μ : {μ : V → V // IsPerfectMatching μ}) =>
      insideEdges μ.1 U.1)
    (fun U => ((U.1.card : ℝ) - 1 + ε) / 2) (fun U => ((U.1.card : ℝ) - 1) / 2))).2
  have h3 := h2.trans (add_le_add_left h 1)
  rw [matchingSlack_eq_problemSlack ε]
  refine ((rank_submatrix _ _ _).1).trans ((nonnegRank_transpose _).le.trans ?_)
  push_cast
  exact h3

/-- **The trivial formulation.** The formulation complexity of `Matching*_ε` is at most the
number of sets of vertices. -/
theorem fcMatchingOddSets_le [Fintype V] {ε : ℝ} (hε : 0 ≤ ε) :
    fcMatchingOddSets V ε ≤ 2 ^ Fintype.card V := by
  classical
  unfold fcMatchingOddSets
  rw [(problem_factorization (1 : ℝ) one_ne_zero _ _ _).1]
  set M := problemSlack 1
    (fun (U : {U : Finset V // Odd U.card}) (μ : {μ : V → V // IsPerfectMatching μ}) =>
      insideEdges μ.1 U.1)
    (fun U => ((U.1.card : ℝ) - 1 + ε) / 2) (fun U => ((U.1.card : ℝ) - 1) / 2) with hM
  have hM0 : ∀ i j, 0 ≤ M i j := by
    intro U μ
    have h := matchingSlack_nonneg hε μ U.1
    simp only [hM, problemSlack, one_mul]
    rw [slack_eq]
    exact h
  have h1 := (lpRank_bounds M).1
  have h2 := (nonnegRank_le_card M hM0).1
  refine h1.trans (h2.trans ?_)
  have h3 : Fintype.card {f : {U : Finset V // Odd U.card} // IsSoundInstance 1
      (fun (U : {U : Finset V // Odd U.card}) (μ : {μ : V → V // IsPerfectMatching μ}) =>
        insideEdges μ.1 U.1)
      (fun U => ((U.1.card : ℝ) - 1) / 2) f} ≤ 2 ^ Fintype.card V := by
    refine le_trans (Fintype.card_le_of_injective (fun f => f.1.1)
      (fun f g h => Subtype.ext (Subtype.ext h))) ?_
    rw [Fintype.card_finset]
  exact_mod_cast h3

universe u

/-- **The formulation complexity of `Matching*_ε`.** For every `0 ≤ ε < 1` there is a constant
`c > 0` such that, for all sufficiently large vertex sets with an even number `n` of elements,
every LP formulation of `Matching*_ε` has at least `2 ^ (c n) - 1` inequalities. -/
theorem fcMatchingOddSets_ge {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V],
      Even (Fintype.card V) → n₀ ≤ Fintype.card V →
        ∀ r : ℕ, fcMatchingOddSets V ε ≤ r → (2 : ℝ) ^ (c * Fintype.card V) ≤ r + 1 := by
  obtain ⟨c, hc, n₀, h⟩ := nonnegRank_matchingSlack_ge.{u} hε0 hε1
  refine ⟨c, hc, n₀, fun V _ _ hV hn r hr => ?_⟩
  have h2 := h V hV hn (r + 1) (nonnegRank_matchingSlack_le_fc ε r hr)
  push_cast at h2
  exact h2

end Lemmata.MatchingSchemes
