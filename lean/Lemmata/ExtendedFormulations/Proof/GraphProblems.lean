module

public import Lemmata.ExtendedFormulations.Defs.GraphProblems
public import Lemmata.ExtendedFormulations.Proof.Problem

@[expose] public section

/-!
# The vertex cover problem and the independent set problem of a graph

The optimum of an instance is attained on a finite graph, and the formulation complexities do
not increase with the approximation factor.
-/

namespace Lemmata.ExtendedFormulations

open Finset

section Optimum

variable {V : Type*} [DecidableEq V]

theorem vertexCoverOpt_nonneg (G : SimpleGraph V) (W : Finset V) : 0 ≤ vertexCoverOpt G W :=
  Real.iInf_nonneg fun _ => Nat.cast_nonneg _

theorem independentSetOpt_nonneg (G : SimpleGraph V) (W : Finset V) :
    0 ≤ independentSetOpt G W :=
  Real.iSup_nonneg fun _ => Nat.cast_nonneg _

/-- The optimum is at most the cost of every vertex cover. -/
theorem vertexCoverOpt_le (G : SimpleGraph V) (W : Finset V)
    (U : {U : Finset V // IsVertexCover G U}) : vertexCoverOpt G W ≤ ((U.1 ∩ W).card : ℝ) :=
  ciInf_le ⟨0, by
    rintro _ ⟨U, rfl⟩
    exact Nat.cast_nonneg _⟩ U

/-- The value of every independent set is at most the optimum. -/
theorem le_independentSetOpt (G : SimpleGraph V) (W : Finset V)
    (I : {I : Finset V // IsIndependentSet G I}) :
    ((I.1 ∩ W).card : ℝ) ≤ independentSetOpt G W :=
  le_ciSup (f := fun I : {I : Finset V // IsIndependentSet G I} => ((I.1 ∩ W).card : ℝ))
    ⟨W.card, by
      rintro _ ⟨I, rfl⟩
      change ((I.1 ∩ W).card : ℝ) ≤ W.card
      exact_mod_cast card_le_card inter_subset_right⟩ I

/-- Some vertex cover attains the optimum. -/
theorem exists_vertexCover_eq [Fintype V] (G : SimpleGraph V) (W : Finset V) :
    ∃ U : Finset V, IsVertexCover G U ∧ ((U ∩ W).card : ℝ) = vertexCoverOpt G W := by
  have : Nonempty {U : Finset V // IsVertexCover G U} :=
    ⟨⟨univ, fun a _ _ => Or.inl (mem_univ a)⟩⟩
  obtain ⟨U, hU⟩ := exists_eq_ciInf_of_finite
    (f := fun U : {U : Finset V // IsVertexCover G U} => ((U.1 ∩ W).card : ℝ))
  exact ⟨U.1, U.2, hU⟩

/-- Some independent set attains the optimum. -/
theorem exists_independentSet_eq [Fintype V] (G : SimpleGraph V) (W : Finset V) :
    ∃ I : Finset V, IsIndependentSet G I ∧ ((I ∩ W).card : ℝ) = independentSetOpt G W := by
  have : Nonempty {I : Finset V // IsIndependentSet G I} :=
    ⟨⟨∅, fun a ha => absurd ha (notMem_empty a)⟩⟩
  obtain ⟨I, hI⟩ := exists_eq_ciSup_of_finite
    (f := fun I : {I : Finset V // IsIndependentSet G I} => ((I.1 ∩ W).card : ℝ))
  exact ⟨I.1, I.2, hI⟩

/-- **Larger factors are easier, for vertex cover.** -/
theorem fcVertexCover_anti (G : SimpleGraph V) {ρ ρ' : ℝ} (hρ : 0 < ρ) (h : ρ ≤ ρ') :
    fcVertexCover G ρ' ≤ fcVertexCover G ρ := by
  unfold fcVertexCover
  refine (Proof.fc_mono (τ := (-1 : ℝ)) (by norm_num) _ _ _ _ _ (fun W => ?_) fun W => le_rfl).1
  have h1 : vertexCoverOpt G W / ρ' ≤ vertexCoverOpt G W / ρ :=
    div_le_div_of_nonneg_left (vertexCoverOpt_nonneg G W) hρ h
  linarith

/-- **Larger factors are easier, for independent set.** -/
theorem fcIndependentSet_anti (G : SimpleGraph V) {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    fcIndependentSet G ρ' ≤ fcIndependentSet G ρ := by
  unfold fcIndependentSet
  refine (Proof.fc_mono (τ := (1 : ℝ)) one_ne_zero _ _ _ _ _ (fun W => ?_) fun W => le_rfl).1
  have h1 := mul_le_mul_of_nonneg_right h (independentSetOpt_nonneg G W)
  linarith

end Optimum

end Lemmata.ExtendedFormulations
