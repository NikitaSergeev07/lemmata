module

public import Lemmata.AlgebraicSymmetricEF.Proof.Quadratic
public import Lemmata.AlgebraicSymmetricEF.Proof.Canonical

@[expose] public section

/-!
# The permutahedron

The sum of the first `j` coordinates is at least `1 + ⋯ + j` on the permutahedron, with equality
at `(1, 2, …, n)`. These `n - 1` faces, the groups of the even permutations that keep the first
`j` points, and arbitrary exchanges satisfy the conditions of the quadratic lower bound.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations Equiv Equiv.Perm

variable {n : ℕ}

/-- The sum of the numbers `0, …, |S| - 1` is at most the sum of the elements of `S`. -/
theorem sum_range_card_le (S : Finset ℕ) : ∑ m ∈ Finset.range S.card, m ≤ ∑ x ∈ S, x := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
      have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
      have hcard : S.card ≤ a := by
        have h1 : S ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (ha x hx)
        simpa using Finset.card_le_card h1
      rw [Finset.card_insert_of_notMem haS, Finset.sum_range_succ, Finset.sum_insert haS]
      omega

/-- A sum over the first `j` points is a sum over the numbers below `j`. -/
theorem sum_seg {j : ℕ} (hj : j ≤ n) {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), g i = ∑ m ∈ Finset.range j, g m := by
  refine Finset.sum_bij (fun i _ => (i : ℕ)) (fun i hi => ?_) (fun i _ i' _ h => Fin.ext h)
    (fun m hm => ?_) (fun _ _ => rfl)
  · exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · have hm' := Finset.mem_range.mp hm
    exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩

/-- The affine function `x ↦ x₁ + ⋯ + x_j - (1 + ⋯ + j)`. -/
noncomputable def faceFn (n j : ℕ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j),
      (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)).toAffineMap -
    AffineMap.const ℝ _ (∑ m ∈ Finset.range j, ((m : ℝ) + 1))

theorem faceFn_apply (j : ℕ) (x : Fin n → ℝ) :
    faceFn n j x = ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), x i -
      ∑ m ∈ Finset.range j, ((m : ℝ) + 1) := by
  simp [faceFn]

/-- The function is nonnegative at the vertices. -/
theorem faceFn_permVertex_nonneg {j : ℕ} (hj : j ≤ n) (σ : Perm (Fin n)) :
    0 ≤ faceFn n j (permVertex σ) := by
  classical
  rw [faceFn_apply, sub_nonneg]
  set seg := Finset.univ.filter (fun i : Fin n => (i : ℕ) < j) with hseg
  have hcard : seg.card = j := by
    have h1 := sum_seg hj (M := ℕ) (fun _ => 1)
    simpa using h1
  have hinj : Set.InjOn (fun i : Fin n => ((σ i : Fin n) : ℕ)) seg := fun i _ i' _ h =>
    σ.injective (Fin.ext h)
  have h2 := sum_range_card_le (seg.image fun i : Fin n => ((σ i : Fin n) : ℕ))
  rw [Finset.card_image_of_injOn hinj, hcard, Finset.sum_image hinj] at h2
  have h3 : ∑ m ∈ Finset.range j, ((m : ℝ) + 1) = ((∑ m ∈ Finset.range j, m : ℕ) : ℝ) + j := by
    rw [Finset.sum_add_distrib, Nat.cast_sum]
    simp
  have h4 : ∑ i ∈ seg, permVertex σ i = ((∑ i ∈ seg, ((σ i : Fin n) : ℕ) : ℕ) : ℝ) + j := by
    simp only [permVertex]
    rw [Finset.sum_add_distrib, Nat.cast_sum]
    simp [hcard]
  rw [h3, h4]
  have h5 : ((∑ m ∈ Finset.range j, m : ℕ) : ℝ) ≤ ((∑ i ∈ seg, ((σ i : Fin n) : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast h2
  linarith

/-- The function is nonnegative on the permutahedron. -/
theorem faceFn_nonneg {j : ℕ} (hj : j ≤ n) {x : Fin n → ℝ} (hx : x ∈ permutahedron n) :
    0 ≤ faceFn n j x := by
  have hconv : Convex ℝ {x : Fin n → ℝ | 0 ≤ faceFn n j x} :=
    (convex_Ici 0).affine_preimage (faceFn n j)
  have hsub : Set.range (permVertex (n := n)) ⊆ {x : Fin n → ℝ | 0 ≤ faceFn n j x} := by
    rintro _ ⟨σ, rfl⟩
    exact faceFn_permVertex_nonneg hj σ
  exact convexHull_min hsub hconv hx

/-- The function vanishes at `(1, 2, …, n)`. -/
theorem faceFn_permVertex_one {j : ℕ} (hj : j ≤ n) : faceFn n j (permVertex 1) = 0 := by
  rw [faceFn_apply, sub_eq_zero]
  have h1 := sum_seg hj (M := ℝ) (fun m => (m : ℝ) + 1)
  rw [← h1]
  rfl

/-- The function is invariant under the even permutations that keep the first `j` points. -/
theorem faceFn_smul {j : ℕ} {h : alternatingGroup (Fin n)} (hh : h ∈ segmentGroup n j)
    (x : Fin n → ℝ) :
    faceFn n j (coordAction (alternatingGroup (Fin n)) (Fin n) h x) = faceFn n j x := by
  rw [faceFn_apply, faceFn_apply]
  congr 1
  have hinv := (segmentGroup n j).inv_mem hh
  refine Finset.sum_equiv ((h⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) (fun i => ?_)
    (fun i _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hinv i).symm
  · rw [coordAction_apply]
    rfl

/-- An exchange moves `(1, 2, …, n)` out of the face. -/
theorem faceFn_exchange {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) {ζ : alternatingGroup (Fin n)}
    (hζ : IsExchange ζ j) :
    faceFn n j (coordAction (alternatingGroup (Fin n)) (Fin n) ζ (permVertex 1)) = 1 := by
  classical
  rw [faceFn_apply]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j),
      coordAction (alternatingGroup (Fin n)) (Fin n) ζ (permVertex 1) i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) + 1 < j ∨ (i : ℕ) = j),
        (((i : ℕ) : ℝ) + 1) := by
    refine Finset.sum_equiv ((ζ⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) (fun i => ?_)
      (fun i _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h2 := hζ (((ζ⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) i)
      have h3 : (ζ : Perm (Fin n)) (((ζ⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) i) = i := by
        simp
      rw [h3] at h2
      exact h2
    · rw [coordAction_apply]
      rfl
  have h2 : Finset.univ.filter (fun i : Fin n => (i : ℕ) + 1 < j ∨ (i : ℕ) = j) =
      Finset.univ.filter (fun i : Fin n => (i : ℕ) < j - 1) ∪ {⟨j, hjn⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  have h3 : Disjoint (Finset.univ.filter (fun i : Fin n => (i : ℕ) < j - 1))
      ({⟨j, hjn⟩} : Finset (Fin n)) := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have h4 := sum_seg (n := n) (j := j - 1) (by omega) (M := ℝ) (fun m => (m : ℝ) + 1)
  have h5 : ∑ m ∈ Finset.range j, ((m : ℝ) + 1) =
      ∑ m ∈ Finset.range (j - 1), ((m : ℝ) + 1) + (((j - 1 : ℕ) : ℝ) + 1) := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Finset.sum_range_succ]
    simp
  rw [h1, h2, Finset.sum_union h3, Finset.sum_singleton, h4, h5]
  have h6 : (((j - 1 : ℕ) : ℝ)) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub hj1, Nat.cast_one]
  rw [h6]
  ring

variable {F κ : Type*} [AddCommGroup F] [Module ℝ F] [Fintype κ]
  [MulAction (alternatingGroup (Fin n)) κ] {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ}
  {π : F →ᵃ[ℝ] (Fin n → ℝ)} {ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)}

/-- **The permutahedron.** For `n ≥ 10`, a symmetric extension of the permutahedron for the
alternating group, acting by permutations of the coordinates, has at least `n (n - 1) / 2`
inequalities. -/
theorem permutahedron_bound (hn : 10 ≤ n)
    (hsym : IsSymmetricExtension (alternatingGroup (Fin n)) (permutahedron n) L s π ρ
      (coordAction (alternatingGroup (Fin n)) (Fin n))) :
    n * (n - 1) ≤ 2 * Fintype.card κ := by
  have hexch : ∀ j ∈ Finset.Ico 1 n, ∃ ζ : alternatingGroup (Fin n), IsExchange ζ j :=
    fun j hj => exists_isExchange (by omega) (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  choose! ζ hζ using hexch
  have h := quadratic_lower_bound_faces hn hsym (Finset.Ico 1 n)
    (fun j hj => Finset.mem_Ico.mp hj) (fun j => segmentGroup n j) ζ (fun j => faceFn n j)
    (fun _ => permVertex 1) (fun j _ => hasSegmentOrbits_segmentGroup (by omega) j) hζ
    (fun j hj x hx => faceFn_nonneg (Finset.mem_Ico.mp hj).2.le hx)
    (fun j _ h hh x _ hx => by rw [faceFn_smul hh, hx])
    (fun _ _ => subset_convexHull ℝ _ ⟨1, rfl⟩)
    (fun _ _ i hi => faceFn_permVertex_one (Finset.mem_Ico.mp hi).2.le)
    (fun j hj => by
      rw [faceFn_exchange (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 (hζ j hj)]
      exact one_ne_zero)
  rwa [Nat.card_Ico] at h

end Lemmata.AlgebraicSymmetricEF.Proof
