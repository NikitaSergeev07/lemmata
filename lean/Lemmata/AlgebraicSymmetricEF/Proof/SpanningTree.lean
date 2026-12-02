module

public import Lemmata.AlgebraicSymmetricEF.Proof.Cardinality

@[expose] public section

/-!
# The spanning tree polytope

A spanning tree has at most `j - 1` edges inside the first `j` points, with equality for the
path `0, 1, …, n - 1`. After an exchange for `j ≥ 2`, the point `j` of the path lies among the
first `j` points and has no neighbour there, so the path has at most `j - 2` edges inside the
first `j` points. For `j = 1` there is no edge inside the first point and the face is the whole
polytope, so only `j = 2, …, n - 1` are used.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations Equiv Equiv.Perm SimpleGraph

variable {n : ℕ}

theorem treeAction_apply (g : alternatingGroup (Fin n)) (x : Sym2 (Fin n) → ℝ)
    (e : Sym2 (Fin n)) :
    treeAction n g x e = x (e.map ((g : Perm (Fin n)).symm)) := rfl

/-- The affine function `x ↦ (j - 1) - ∑ x_e` over the pairs `e` of the first `j` points. -/
noncomputable def subFn (n j : ℕ) : (Sym2 (Fin n) → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ ((j : ℝ) - 1) -
    (∑ e ∈ (seg n j).sym2,
      (LinearMap.proj e : (Sym2 (Fin n) → ℝ) →ₗ[ℝ] ℝ)).toAffineMap

theorem subFn_apply (j : ℕ) (x : Sym2 (Fin n) → ℝ) :
    subFn n j x = (j : ℝ) - 1 - ∑ e ∈ (seg n j).sym2, x e := by
  simp [subFn]

/-- The value at the incidence vector of a graph. -/
theorem subFn_graphIncidence (j : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    subFn n j (graphIncidence G) =
      (j : ℝ) - 1 - ((G.edgeFinset ∩ (seg n j).sym2).card : ℝ) := by
  have h : ∀ e, graphIncidence G e = if e ∈ G.edgeFinset then (1 : ℝ) else 0 := by
    intro e
    unfold graphIncidence
    by_cases he : e ∈ G.edgeSet
    · simp [he]
    · simp [he]
  rw [subFn_apply]
  congr 1
  simp only [h]
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]

/-- The points of the spanning tree polytope satisfy the subtour inequality of the first `j`
points. -/
theorem subFn_nonneg {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) {x : Sym2 (Fin n) → ℝ}
    (hx : x ∈ spanningTreePolytope (Fin n)) : 0 ≤ subFn n j x := by
  have hne : (seg n j).Nonempty := Finset.card_pos.mp (by rw [card_seg hjn]; omega)
  have h := (spanningTreePolytope_valid hx).2.2.1 (seg n j) hne
  rw [card_seg hjn] at h
  rw [subFn_apply]
  linarith

/-- The function is invariant under the even permutations that keep the first `j` points. -/
theorem subFn_smul {j : ℕ} {h : alternatingGroup (Fin n)} (hh : h ∈ segmentGroup n j)
    (x : Sym2 (Fin n) → ℝ) : subFn n j (treeAction n h x) = subFn n j x := by
  rw [subFn_apply, subFn_apply]
  congr 1
  have hinv := (segmentGroup n j).inv_mem hh
  refine Finset.sum_bij' (fun e _ => e.map ((h : Perm (Fin n)).symm))
    (fun e _ => e.map (h : Perm (Fin n))) (fun e he => ?_) (fun e he => ?_) (fun e _ => ?_)
    (fun e _ => ?_) (fun e _ => ?_)
  · rw [Finset.mem_sym2_iff] at he ⊢
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.mp ha
    exact mem_seg.mpr ((hinv b).mpr (mem_seg.mp (he b hb)))
  · rw [Finset.mem_sym2_iff] at he ⊢
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.mp ha
    exact mem_seg.mpr ((hh b).mpr (mem_seg.mp (he b hb)))
  · rw [Sym2.map_map]
    simp
  · rw [Sym2.map_map]
    simp
  · rw [treeAction_apply]

/-- The path `0, 1, …, n - 1` is a spanning tree. -/
theorem isTree_path (hn : 1 ≤ n) : (pathGraph n).IsTree :=
  isTree_pathGraph.mpr (by omega)

/-- Adjacency in the path after a relabelling. -/
theorem path_comap_adj (ζ : Perm (Fin n)) (a b : Fin n) :
    ((pathGraph n).comap ⇑ζ.symm).Adj a b ↔
      ((ζ⁻¹ a : Fin n) : ℕ) + 1 = (ζ⁻¹ b : Fin n) ∨
        ((ζ⁻¹ b : Fin n) : ℕ) + 1 = (ζ⁻¹ a : Fin n) := by
  rw [comap_adj, pathGraph_adj]
  rfl

/-- The path `0, 1, …, n - 1` has `j - 1` edges inside the first `j` points. -/
theorem subFn_path {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    subFn n j (graphIncidence (pathGraph n)) = 0 := by
  classical
  have hn : 1 ≤ n := by omega
  rw [subFn_graphIncidence]
  have hne : (seg n j).Nonempty := Finset.card_pos.mp (by rw [card_seg hjn]; omega)
  have h1 := acyclic_subset_card (isTree_path hn).isAcyclic (seg n j) hne
  rw [card_seg hjn] at h1
  -- the `j - 1` edges `{t, t + 1}`
  have h2 : (seg n (j - 1)).card ≤
      ((pathGraph n).edgeFinset ∩ (seg n j).sym2).card := by
    refine Finset.card_le_card_of_injOn
      (fun t : Fin n => if h : (t : ℕ) + 1 < n then s(t, ⟨(t : ℕ) + 1, h⟩) else s(t, t))
      (fun t ht => ?_) (fun t ht t' ht' htt' => ?_)
    · have ht' : (t : ℕ) < j - 1 := mem_seg.mp ht
      have h3 : (t : ℕ) + 1 < n := by omega
      beta_reduce
      rw [dite_eq_left h3, Finset.mem_coe, Finset.mem_inter, mem_edgeFinset, mem_edgeSet,
        pathGraph_adj, Finset.mk_mem_sym2_iff, mem_seg, mem_seg]
      exact ⟨Or.inl rfl, by omega, by simp only; omega⟩
    · have h3 : (t : ℕ) < j - 1 := mem_seg.mp ht
      have h4 : (t' : ℕ) < j - 1 := mem_seg.mp ht'
      have h5 : (t : ℕ) + 1 < n := by omega
      have h6 : (t' : ℕ) + 1 < n := by omega
      simp only [dite_eq_left h5, dite_eq_left h6] at htt'
      rcases Sym2.eq_iff.mp htt' with h7 | h7
      · exact h7.1
      · have h8 := congrArg Fin.val h7.1
        have h9 := congrArg Fin.val h7.2
        simp only at h8 h9
        omega
  rw [card_seg (by omega)] at h2
  have h3 : (((pathGraph n).edgeFinset ∩ (seg n j).sym2).card : ℝ) =
      (j : ℝ) - 1 := by
    have h4 : ((pathGraph n).edgeFinset ∩ (seg n j).sym2).card = j - 1 := by
      have h5 : ((pathGraph n).edgeFinset ∩ (seg n j).sym2).card + 1 ≤ j := by
        convert h1
      omega
    rw [h4, Nat.cast_sub hj1, Nat.cast_one]
  rw [h3]
  ring

/-- After an exchange for `j ≥ 2`, the path has at most `j - 2` edges inside the first `j`
points. -/
theorem subFn_exchange {j : ℕ} (hj2 : 2 ≤ j) (hjn : j < n) {ζ : alternatingGroup (Fin n)}
    (hζ : IsExchange ζ j) :
    1 ≤ subFn n j (treeAction n ζ (graphIncidence (pathGraph n))) := by
  classical
  have hn : 1 ≤ n := by omega
  have h1 : treeAction n ζ (graphIncidence (pathGraph n)) =
      graphIncidence ((pathGraph n).comap ⇑(ζ : Perm (Fin n)).symm) :=
    (graphIncidence_comap (ζ : Perm (Fin n)) (pathGraph n)).symm
  rw [h1, subFn_graphIncidence]
  set G' := (pathGraph n).comap ⇑(ζ : Perm (Fin n)).symm with hG'
  -- the point that has no neighbour among the first `j` points
  set b₀ : Fin n := (ζ : Perm (Fin n)) ⟨j, hjn⟩ with hb₀
  have hb₀U : b₀ ∈ seg n j := mem_seg.mpr ((hζ ⟨j, hjn⟩).mpr (Or.inr rfl))
  have hsub : G'.edgeFinset ∩ (seg n j).sym2 ⊆ G'.edgeFinset ∩ ((seg n j).erase b₀).sym2 := by
    intro e he
    rw [Finset.mem_inter] at he ⊢
    refine ⟨he.1, ?_⟩
    obtain ⟨he1, he2⟩ := he
    induction e using Sym2.inductionOn with
    | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet, hG', path_comap_adj] at he1
        rw [Finset.mk_mem_sym2_iff, mem_seg, mem_seg] at he2
        rw [Finset.mk_mem_sym2_iff, Finset.mem_erase, Finset.mem_erase, mem_seg, mem_seg]
        -- the positions of `a` and `b` on the path
        set a' : Fin n := (ζ : Perm (Fin n))⁻¹ a with ha'
        set b' : Fin n := (ζ : Perm (Fin n))⁻¹ b with hb'
        have hζa : (ζ : Perm (Fin n)) a' = a := by simp [ha']
        have hζb : (ζ : Perm (Fin n)) b' = b := by simp [hb']
        have hxa := hζ a'
        have hxb := hζ b'
        rw [hζa] at hxa
        rw [hζb] at hxb
        have ha1 := hxa.mp he2.1
        have hb1 := hxb.mp he2.2
        have hane : a ≠ b₀ := fun h => by
          have h2 : a' = ⟨j, hjn⟩ := (ζ : Perm (Fin n)).injective (by rw [hζa, h, hb₀])
          have h3 : (a' : ℕ) = j := by rw [h2]
          omega
        have hbne : b ≠ b₀ := fun h => by
          have h2 : b' = ⟨j, hjn⟩ := (ζ : Perm (Fin n)).injective (by rw [hζb, h, hb₀])
          have h3 : (b' : ℕ) = j := by rw [h2]
          omega
        exact ⟨⟨hane, he2.1⟩, ⟨hbne, he2.2⟩⟩
  have hne : ((seg n j).erase b₀).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hb₀U, card_seg hjn.le]
    omega)
  have h2 := acyclic_subset_card
    (isTree_comap (isTree_path hn) (ζ : Perm (Fin n)).symm).isAcyclic
    ((seg n j).erase b₀) hne
  rw [Finset.card_erase_of_mem hb₀U, card_seg hjn.le] at h2
  have h3 : (G'.edgeFinset ∩ (seg n j).sym2).card + 2 ≤ j := by
    have h4 := Finset.card_le_card hsub
    have h5 : (G'.edgeFinset ∩ ((seg n j).erase b₀).sym2).card + 1 ≤ j - 1 := by
      convert h2
    omega
  have h4 : ((G'.edgeFinset ∩ (seg n j).sym2).card : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast h3
  linarith

variable {F κ : Type*} [AddCommGroup F] [Module ℝ F] [Fintype κ]
  [MulAction (alternatingGroup (Fin n)) κ] {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ}
  {π : F →ᵃ[ℝ] (Sym2 (Fin n) → ℝ)} {ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)}

/-- **The spanning tree polytope.** For `n ≥ 10`, a symmetric extension of the spanning tree
polytope of the complete graph for the alternating group, acting on the vertices, has at least
`n (n - 2) / 2` inequalities. -/
theorem treePolytope_bound (hn : 10 ≤ n)
    (hsym : IsSymmetricExtension (alternatingGroup (Fin n)) (spanningTreePolytope (Fin n)) L s π ρ
      (treeAction n)) :
    n * (n - 2) ≤ 2 * Fintype.card κ := by
  have hexch : ∀ j ∈ Finset.Ico 2 n, ∃ ζ : alternatingGroup (Fin n), IsExchange ζ j :=
    fun j hj => exists_isExchange (by omega) (by have := (Finset.mem_Ico.mp hj).1; omega)
      (Finset.mem_Ico.mp hj).2
  choose! ζ hζ using hexch
  have hv : graphIncidence (pathGraph n) ∈ spanningTreePolytope (Fin n) :=
    graphIncidence_mem_spanningTreePolytope (isTree_path (by omega))
  have h := quadratic_lower_bound_faces hn hsym (Finset.Ico 2 n)
    (fun j hj => ⟨by have := (Finset.mem_Ico.mp hj).1; omega, (Finset.mem_Ico.mp hj).2⟩)
    (fun j => segmentGroup n j) ζ (fun j => subFn n j)
    (fun _ => graphIncidence (pathGraph n))
    (fun j _ => hasSegmentOrbits_segmentGroup (by omega) j) hζ
    (fun j hj x hx => subFn_nonneg (by have := (Finset.mem_Ico.mp hj).1; omega)
      (Finset.mem_Ico.mp hj).2.le hx)
    (fun j _ h hh x _ hx => by rw [subFn_smul hh, hx])
    (fun _ _ => hv)
    (fun _ _ i hi => subFn_path (by have := (Finset.mem_Ico.mp hi).1; omega)
      (Finset.mem_Ico.mp hi).2.le)
    (fun j hj => by
      have h1 := subFn_exchange (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 (hζ j hj)
      intro hcon
      rw [hcon] at h1
      norm_num at h1)
  rwa [Nat.card_Ico] at h

end Lemmata.AlgebraicSymmetricEF.Proof
