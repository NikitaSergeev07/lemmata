module

public import Lemmata.VertexCoverLP.Proof.Greedy
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# A small linear program for independent set

A greedy colouring of a graph on `n` vertices gives a linear program with `3 n + 1` inequalities
that approximates independent set within the factor `2 √n`: a variable for every vertex, a
variable for every colour class that bounds the variables of its vertices, and one inequality
that bounds the sum of the variables of the colour classes.
-/

namespace Lemmata.VertexCoverLP

open Finset Lemmata.ExtendedFormulations

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The variables of the linear program: one for every vertex and one for every colour. -/
abbrev GreedyVar (V : Type*) [Fintype V] := V ⊕ Fin (Fintype.card V)

/-- A coordinate, as a linear function. -/
def coordL (a : GreedyVar V) : (GreedyVar V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj a

omit [DecidableEq V] in
theorem coordL_apply (a : GreedyVar V) (x : GreedyVar V → ℝ) : coordL a x = x a := rfl

/-- The colours that are used by the greedy colouring. -/
noncomputable def usedColors : Finset (Fin (Fintype.card V)) :=
  univ.filter fun j => (colorClass G j).Nonempty

/-- The inequalities of the linear program, as functions that are nonnegative on the feasible
region: `x v ≥ 0`, `x v ≤ y (colour of v)`, `y j ≤ 1`, and `∑ y j ≤ 2 √n` over the used
colours. -/
noncomputable def greedyConstraint :
    V ⊕ V ⊕ Fin (Fintype.card V) ⊕ Unit → (GreedyVar V → ℝ) →ᵃ[ℝ] ℝ
  | Sum.inl v => (coordL (Sum.inl v)).toAffineMap
  | Sum.inr (Sum.inl v) => (coordL (Sum.inr (colorOf G v)) - coordL (Sum.inl v)).toAffineMap
  | Sum.inr (Sum.inr (Sum.inl j)) =>
      AffineMap.const ℝ (GreedyVar V → ℝ) 1 - (coordL (Sum.inr j)).toAffineMap
  | Sum.inr (Sum.inr (Sum.inr _)) =>
      AffineMap.const ℝ (GreedyVar V → ℝ) (2 * √(Fintype.card V)) -
        (∑ j ∈ usedColors G, coordL (Sum.inr j)).toAffineMap

/-- The point of an independent set: the indicator of its vertices and of the colour classes it
meets. -/
noncomputable def greedyPoint (I : Finset V) : GreedyVar V → ℝ := by
  classical
  exact Sum.elim (fun v => if v ∈ I then 1 else 0)
    (fun j => if (I ∩ colorClass G j).Nonempty then 1 else 0)

/-- The objective function of the instance `W`: the sum of the variables of the vertices of
`W`. -/
noncomputable def greedyObjective (W : Finset V) : (GreedyVar V → ℝ) →ᵃ[ℝ] ℝ :=
  (∑ v ∈ W, coordL (Sum.inl v)).toAffineMap

/-- **The linear program of a greedy colouring** is an LP formulation of independent set with
approximation factor `2 √n`. -/
theorem isLPFormulationOf_greedy :
    IsLPFormulationOf 1
      (fun (W : Finset V) (I : {I : Finset V // IsIndependentSet G I}) => ((I.1 ∩ W).card : ℝ))
      (fun W => 2 * √(Fintype.card V) * independentSetOpt G W) (fun W => independentSetOpt G W)
      (⊤ : AffineSubspace ℝ (GreedyVar V → ℝ)) (greedyConstraint G)
      (fun I => greedyPoint G I.1) greedyObjective := by
  classical
  refine ⟨fun I => ⟨AffineSubspace.mem_top _ _ _, fun k => ?_⟩,
    fun W _ => ⟨fun I => ?_, fun x hx => ?_⟩⟩
  · -- the points are feasible
    rcases k with v | v | j | u
    · simp only [greedyConstraint, LinearMap.coe_toAffineMap, coordL_apply, greedyPoint,
        Sum.elim_inl]
      split_ifs <;> norm_num
    · simp only [greedyConstraint, LinearMap.coe_toAffineMap, LinearMap.sub_apply, coordL_apply,
        greedyPoint, Sum.elim_inl, Sum.elim_inr]
      by_cases hv : v ∈ I.1
      · have hne : (I.1 ∩ colorClass G (colorOf G v)).Nonempty :=
          ⟨v, mem_inter.mpr ⟨hv, mem_colorClass_colorOf G v⟩⟩
        simp [hv, hne]
      · simp only [hv, ↓reduceIte, sub_zero]
        split_ifs <;> norm_num
    · simp only [greedyConstraint, AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply,
        LinearMap.coe_toAffineMap, coordL_apply, greedyPoint, Sum.elim_inr]
      split_ifs <;> norm_num
    · simp only [greedyConstraint, AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply,
        LinearMap.coe_toAffineMap, LinearMap.sum_apply, coordL_apply, greedyPoint, Sum.elim_inr]
      rw [Finset.sum_boole, sub_nonneg]
      refine le_trans ?_ (card_meeting_le G I.2)
      exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
  · -- the objective functions take the right values
    simp only [greedyObjective, LinearMap.coe_toAffineMap, LinearMap.sum_apply, coordL_apply,
      greedyPoint, Sum.elim_inl]
    rw [Finset.sum_boole, filter_mem_eq_inter, inter_comm]
  · -- the guarantee
    have h1 : ∀ v, 0 ≤ x (Sum.inl v) := fun v => by
      simpa [greedyConstraint, coordL_apply] using hx.2 (Sum.inl v)
    have h2 : ∀ v, x (Sum.inl v) ≤ x (Sum.inr (colorOf G v)) := fun v => by
      have := hx.2 (Sum.inr (Sum.inl v))
      simpa [greedyConstraint, coordL_apply] using this
    have h4 : ∑ j ∈ usedColors G, x (Sum.inr j) ≤ 2 * √(Fintype.card V) := by
      have := hx.2 (Sum.inr (Sum.inr (Sum.inr ())))
      simpa [greedyConstraint, coordL_apply, LinearMap.sum_apply] using this
    have hopt := independentSetOpt_nonneg G W
    have hfib : ∀ j : Fin (Fintype.card V), ∑ v ∈ W.filter (fun v => colorOf G v = j),
        x (Sum.inr (colorOf G v)) ≤
        if j ∈ usedColors G then independentSetOpt G W * x (Sum.inr j) else 0 := by
      intro j
      have e1 : ∑ v ∈ W.filter (fun v => colorOf G v = j), x (Sum.inr (colorOf G v)) =
          ((W.filter fun v => colorOf G v = j).card : ℝ) * x (Sum.inr j) := by
        rw [Finset.sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], Finset.sum_const,
          nsmul_eq_mul]
      rw [e1]
      by_cases hj : j ∈ usedColors G
      · rw [ite_eq_left hj]
        obtain ⟨v, hv⟩ := (mem_filter.mp hj).2
        have hcv : colorOf G v = j := (mem_colorClass_iff G v j).mp hv
        have hxj : 0 ≤ x (Sum.inr j) := by
          have := h2 v
          rw [hcv] at this
          exact (h1 v).trans this
        refine mul_le_mul_of_nonneg_right ?_ hxj
        have e2 : (W.filter fun v => colorOf G v = j) = colorClass G j ∩ W := by
          ext v
          rw [mem_filter, mem_inter, mem_colorClass_iff, and_comm]
        rw [e2]
        exact le_independentSetOpt G W ⟨colorClass G j, isIndependentSet_colorClass G j⟩
      · rw [ite_eq_right hj]
        have e2 : (W.filter fun v => colorOf G v = j) = ∅ := by
          rw [filter_eq_empty_iff]
          intro v _ hcv
          exact hj (mem_filter.mpr ⟨mem_univ _, ⟨v, (mem_colorClass_iff G v j).mpr hcv⟩⟩)
        rw [e2, card_empty, Nat.cast_zero, zero_mul]
    have h5 : ∑ v ∈ W, x (Sum.inl v) ≤ independentSetOpt G W * (2 * √(Fintype.card V)) := by
      calc ∑ v ∈ W, x (Sum.inl v) ≤ ∑ v ∈ W, x (Sum.inr (colorOf G v)) :=
            Finset.sum_le_sum fun v _ => h2 v
        _ = ∑ j, ∑ v ∈ W.filter (fun v => colorOf G v = j), x (Sum.inr (colorOf G v)) :=
            (Finset.sum_fiberwise W (colorOf G) fun v => x (Sum.inr (colorOf G v))).symm
        _ ≤ ∑ j, if j ∈ usedColors G then independentSetOpt G W * x (Sum.inr j) else 0 :=
            Finset.sum_le_sum fun j _ => hfib j
        _ = independentSetOpt G W * ∑ j ∈ usedColors G, x (Sum.inr j) := by
            rw [Finset.sum_ite_mem, univ_inter, Finset.mul_sum]
        _ ≤ independentSetOpt G W * (2 * √(Fintype.card V)) :=
            mul_le_mul_of_nonneg_left h4 hopt
    simp only [greedyObjective, LinearMap.coe_toAffineMap, LinearMap.sum_apply, coordL_apply,
      one_mul]
    linarith

/-- **A linear program of linear size for independent set.** On every graph with `n` vertices,
independent set has a linear programming relaxation with `3 n + 1` inequalities and
approximation factor `2 √n`. -/
theorem fcIndependentSet_le :
    fcIndependentSet G (2 * √(Fintype.card V)) ≤ (3 * Fintype.card V + 1 : ℕ) := by
  have h := (fcLP_spec (1 : ℝ) one_ne_zero _ _ _).2 _ _ _ _ (isLPFormulationOf_greedy G)
  have e : Fintype.card (V ⊕ V ⊕ Fin (Fintype.card V) ⊕ Unit) = 3 * Fintype.card V + 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    ring
  rw [e] at h
  exact h

end Lemmata.VertexCoverLP
