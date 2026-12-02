module

public import Lemmata.SpanningTreeSymmetricEF.ApproximationUpper

@[expose] public section


/-! Actual forest subset inequalities, without a polytope-membership assumption. -/
namespace Lemmata.SpanningTreeSymmetricEF.GraphSubsetBounds
open scoped BigOperators
open SimpleGraph ApproximationUpper Approximation
open Lemmata.ExtendedFormulations (graphIncidence acyclic_subset_card)
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The unit objective on all internal unordered pairs of U (diagonal harmless). -/
def subsetCost (U : Finset V) (e : Sym2 V) : ℝ := if e ∈ U.sym2 then 1 else 0

omit [Fintype V] in
theorem subsetCost_nonneg (U : Finset V) (e : Sym2 V) : 0 ≤ subsetCost U e := by
  unfold subsetCost
  split_ifs <;> norm_num

theorem objective_subsetCost (U : Finset V) (x : Sym2 V → ℝ) :
    objective (subsetCost U) x = ∑ e ∈ U.sym2, x e := by
  classical
  unfold objective subsetCost
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intro e _; rfl

/-- In particular this gives the triangle objective bound for every actual tree. -/
theorem tree_subset_objective {G : SimpleGraph V} (hG : G.IsTree)
    (U : Finset V) (hU : U.Nonempty) :
    objective (subsetCost U) (graphIncidence G) ≤ (U.card : ℝ) - 1 := by
  classical
  rw [objective_subsetCost]
  have he : (∑ e ∈ U.sym2, graphIncidence G e) =
      ((G.edgeFinset ∩ U.sym2).card : ℝ) := by
    simp only [graphIncidence]
    rw [← Finset.sum_filter]
    have hf : U.sym2.filter (fun e => e ∈ G.edgeSet) = G.edgeFinset ∩ U.sym2 := by
      ext e; simp [and_comm]
    rw [hf]
    simp
  rw [he]
  have hh : ((G.edgeFinset ∩ U.sym2).card : ℝ) + 1 ≤ U.card := by
    exact_mod_cast acyclic_subset_card hG.isAcyclic U hU
  linarith
end
end Lemmata.SpanningTreeSymmetricEF.GraphSubsetBounds
