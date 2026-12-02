module

public import Lemmata.AlgebraicSymmetricEF.Proof.Permutahedron

@[expose] public section

/-!
# The cardinality indicating polytope

A vertex `(x, e_k)` of the cardinality indicating polytope has at most `min (k, j)` ones among
its first `j` coordinates, with equality for the vector with ones in the first `k` places. An
exchange for `j` moves one of the `j` ones of the vertex for `k = j` out of the first `j` places.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations Equiv Equiv.Perm

variable {n : ℕ}

/-- The first `j` points, as a finite set. -/
def seg (n j : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (i : ℕ) < j

theorem mem_seg {j : ℕ} {i : Fin n} : i ∈ seg n j ↔ (i : ℕ) < j := by
  simp [seg]

theorem card_seg {j : ℕ} (hj : j ≤ n) : (seg n j).card = j := by
  have h1 := sum_seg hj (M := ℕ) (fun _ => 1)
  simpa [seg] using h1

theorem cardAction_apply (g : alternatingGroup (Fin n)) (x : Fin n → ℝ)
    (z : Fin (n + 1) → ℝ) :
    cardAction n g (x, z) = (coordAction (alternatingGroup (Fin n)) (Fin n) g x, z) := rfl

/-- The affine function `(x, z) ↦ ∑ₘ min (m, j) zₘ - (x₁ + ⋯ + x_j)`. -/
noncomputable def cardFn (n j : ℕ) : ((Fin n → ℝ) × (Fin (n + 1) → ℝ)) →ᵃ[ℝ] ℝ :=
  ((∑ m : Fin (n + 1), ((min (m : ℕ) j : ℕ) : ℝ) •
        (LinearMap.proj m : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ)) ∘ₗ LinearMap.snd ℝ _ _ -
      (∑ i ∈ seg n j, (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)) ∘ₗ
        LinearMap.fst ℝ _ _).toAffineMap

theorem cardFn_apply (j : ℕ) (x : Fin n → ℝ) (z : Fin (n + 1) → ℝ) :
    cardFn n j (x, z) =
      ∑ m : Fin (n + 1), ((min (m : ℕ) j : ℕ) : ℝ) * z m - ∑ i ∈ seg n j, x i := by
  simp [cardFn]

/-- The value at a vertex. -/
theorem cardFn_cardVertex (j : ℕ) (S : Finset (Fin n)) :
    cardFn n j (cardVertex S) = ((min S.card j : ℕ) : ℝ) - ((seg n j ∩ S).card : ℝ) := by
  classical
  have hS : S.card < n + 1 := by
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  unfold cardVertex
  rw [cardFn_apply]
  congr 1
  · rw [Finset.sum_eq_single (⟨S.card, hS⟩ : Fin (n + 1))]
    · simp
    · intro m _ hm
      have h1 : (m : ℕ) ≠ S.card := fun h => hm (Fin.ext h)
      simp [h1]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem cardFn_nonneg (j : ℕ) {y : (Fin n → ℝ) × (Fin (n + 1) → ℝ)}
    (hy : y ∈ cardPolytope n) : 0 ≤ cardFn n j y := by
  classical
  have hconv : Convex ℝ {y : (Fin n → ℝ) × (Fin (n + 1) → ℝ) | 0 ≤ cardFn n j y} :=
    (convex_Ici 0).affine_preimage (cardFn n j)
  have hsub : Set.range (cardVertex (n := n)) ⊆
      {y : (Fin n → ℝ) × (Fin (n + 1) → ℝ) | 0 ≤ cardFn n j y} := by
    rintro _ ⟨S, rfl⟩
    change 0 ≤ cardFn n j (cardVertex S)
    rw [cardFn_cardVertex, sub_nonneg, Nat.cast_le]
    refine le_min (Finset.card_le_card Finset.inter_subset_right) ?_
    refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
    have h1 : (seg n j).card ≤ (Finset.range j).card :=
      Finset.card_le_card_of_injOn (fun i : Fin n => (i : ℕ))
        (fun i hi => Finset.mem_range.mpr (mem_seg.mp hi)) (fun i _ i' _ h => Fin.ext h)
    simpa using h1
  exact convexHull_min hsub hconv hy

theorem cardFn_smul {j : ℕ} {h : alternatingGroup (Fin n)} (hh : h ∈ segmentGroup n j)
    (y : (Fin n → ℝ) × (Fin (n + 1) → ℝ)) : cardFn n j (cardAction n h y) = cardFn n j y := by
  obtain ⟨x, z⟩ := y
  rw [cardAction_apply, cardFn_apply, cardFn_apply]
  congr 1
  have hinv := (segmentGroup n j).inv_mem hh
  refine Finset.sum_equiv ((h⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) (fun i => ?_)
    (fun i _ => ?_)
  · rw [mem_seg, mem_seg]
    exact (hinv i).symm
  · rw [coordAction_apply]
    rfl

/-- The vertex with ones in the first `k` places lies in all the faces. -/
theorem cardFn_seg {j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) :
    cardFn n j (cardVertex (seg n k)) = 0 := by
  classical
  rw [cardFn_cardVertex, sub_eq_zero, Nat.cast_inj, card_seg hk]
  have h1 : seg n j ∩ seg n k = seg n (min k j) := by
    ext i
    simp only [Finset.mem_inter, mem_seg]
    omega
  rw [h1, card_seg (by omega)]

/-- An exchange for `j` moves the vertex with ones in the first `j` places out of the face. -/
theorem cardFn_exchange {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) {ζ : alternatingGroup (Fin n)}
    (hζ : IsExchange ζ j) : cardFn n j (cardAction n ζ (cardVertex (seg n j))) = 1 := by
  classical
  have hS : (seg n j).card = j := card_seg hjn.le
  unfold cardVertex
  rw [cardAction_apply, cardFn_apply]
  have h1 : ∑ m : Fin (n + 1), ((min (m : ℕ) j : ℕ) : ℝ) *
      (if (m : ℕ) = (seg n j).card then (1 : ℝ) else 0) = j := by
    rw [hS, Finset.sum_eq_single (⟨j, by omega⟩ : Fin (n + 1))]
    · simp
    · intro m _ hm
      have h2 : (m : ℕ) ≠ j := fun h => hm (Fin.ext h)
      simp [h2]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : ∑ i ∈ seg n j, coordAction (alternatingGroup (Fin n)) (Fin n) ζ
      (fun i => if i ∈ seg n j then (1 : ℝ) else 0) i = ((seg n (j - 1)).card : ℝ) := by
    have h3 : ∑ i ∈ seg n j, coordAction (alternatingGroup (Fin n)) (Fin n) ζ
        (fun i => if i ∈ seg n j then (1 : ℝ) else 0) i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) + 1 < j ∨ (i : ℕ) = j),
          (if i ∈ seg n j then (1 : ℝ) else 0) := by
      refine Finset.sum_equiv ((ζ⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) (fun i => ?_)
        (fun i _ => ?_)
      · simp only [mem_seg, Finset.mem_filter, Finset.mem_univ, true_and]
        have h4 := hζ (((ζ⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) i)
        have h5 : (ζ : Perm (Fin n)) (((ζ⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) i) = i := by
          simp
        rw [h5] at h4
        exact h4
      · rw [coordAction_apply]
        rfl
    rw [h3, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext i
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, mem_seg]
    omega
  rw [h1, h2, card_seg (by omega), Nat.cast_sub hj1, Nat.cast_one]
  ring

variable {F κ : Type*} [AddCommGroup F] [Module ℝ F] [Fintype κ]
  [MulAction (alternatingGroup (Fin n)) κ] {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ}
  {π : F →ᵃ[ℝ] ((Fin n → ℝ) × (Fin (n + 1) → ℝ))}
  {ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)}

/-- **The cardinality indicating polytope.** For `n ≥ 10`, a symmetric extension of the
cardinality indicating polytope for the alternating group, which permutes the first `n`
coordinates, has at least `n (n - 1) / 2` inequalities. -/
theorem cardPolytope_bound (hn : 10 ≤ n)
    (hsym : IsSymmetricExtension (alternatingGroup (Fin n)) (cardPolytope n) L s π ρ
      (cardAction n)) :
    n * (n - 1) ≤ 2 * Fintype.card κ := by
  have hexch : ∀ j ∈ Finset.Ico 1 n, ∃ ζ : alternatingGroup (Fin n), IsExchange ζ j :=
    fun j hj => exists_isExchange (by omega) (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  choose! ζ hζ using hexch
  have h := quadratic_lower_bound_faces hn hsym (Finset.Ico 1 n)
    (fun j hj => Finset.mem_Ico.mp hj) (fun j => segmentGroup n j) ζ (fun j => cardFn n j)
    (fun j => cardVertex (seg n j)) (fun j _ => hasSegmentOrbits_segmentGroup (by omega) j) hζ
    (fun j _ y hy => cardFn_nonneg j hy)
    (fun j _ h hh y _ hy => by rw [cardFn_smul hh, hy])
    (fun j _ => subset_convexHull ℝ _ ⟨seg n j, rfl⟩)
    (fun j hj i hi => cardFn_seg (Finset.mem_Ico.mp hi).2.le (Finset.mem_Ico.mp hj).2.le)
    (fun j hj => by
      rw [cardFn_exchange (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 (hζ j hj)]
      exact one_ne_zero)
  rwa [Nat.card_Ico] at h

end Lemmata.AlgebraicSymmetricEF.Proof
