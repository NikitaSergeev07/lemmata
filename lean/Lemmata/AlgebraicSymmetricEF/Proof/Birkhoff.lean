module

public import Lemmata.AlgebraicSymmetricEF.Proof.Permutahedron

@[expose] public section

/-!
# The Birkhoff polytope

For `1 ≤ j < n`, the sum of the first `j` entries of row `j + 1` is nonnegative on the Birkhoff
polytope and vanishes at the identity matrix. An exchange for `j`, acting on the columns, moves
the one of this row into the first `j` columns.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations Equiv Equiv.Perm

variable {n : ℕ}

theorem colAction_apply (g : alternatingGroup (Fin n)) (x : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n) :
    colAction n g x r c = x r (((g⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) c) := rfl

/-- The affine function `x ↦ x_{j+1,1} + ⋯ + x_{j+1,j}`, for the row with the index `r`. -/
noncomputable def rowFn (n j : ℕ) (r : Fin n) : Matrix (Fin n) (Fin n) ℝ →ᵃ[ℝ] ℝ :=
  (∑ c ∈ Finset.univ.filter (fun c : Fin n => (c : ℕ) < j),
    Matrix.entryLinearMap ℝ ℝ r c).toAffineMap

theorem rowFn_apply (j : ℕ) (r : Fin n) (x : Matrix (Fin n) (Fin n) ℝ) :
    rowFn n j r x = ∑ c ∈ Finset.univ.filter (fun c : Fin n => (c : ℕ) < j), x r c := by
  simp [rowFn]

theorem rowFn_nonneg (j : ℕ) (r : Fin n) {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : x ∈ birkhoff n) : 0 ≤ rowFn n j r x := by
  have hconv : Convex ℝ {x : Matrix (Fin n) (Fin n) ℝ | 0 ≤ rowFn n j r x} :=
    (convex_Ici 0).affine_preimage (rowFn n j r)
  have hsub : Set.range (permMatrix (n := n)) ⊆
      {x : Matrix (Fin n) (Fin n) ℝ | 0 ≤ rowFn n j r x} := by
    rintro _ ⟨σ, rfl⟩
    change 0 ≤ rowFn n j r (permMatrix σ)
    rw [rowFn_apply]
    refine Finset.sum_nonneg fun c _ => ?_
    unfold permMatrix
    split_ifs <;> norm_num
  exact convexHull_min hsub hconv hx

theorem rowFn_smul {j : ℕ} (r : Fin n) {h : alternatingGroup (Fin n)}
    (hh : h ∈ segmentGroup n j) (x : Matrix (Fin n) (Fin n) ℝ) :
    rowFn n j r (colAction n h x) = rowFn n j r x := by
  rw [rowFn_apply, rowFn_apply]
  have hinv := (segmentGroup n j).inv_mem hh
  refine Finset.sum_equiv ((h⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) (fun c => ?_)
    (fun c _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hinv c).symm
  · rw [colAction_apply]

/-- The identity matrix has zeros in the first `j` entries of the row with the index `j`. -/
theorem rowFn_one {j : ℕ} (hjn : j < n) : rowFn n j ⟨j, hjn⟩ (permMatrix 1) = 0 := by
  rw [rowFn_apply]
  refine Finset.sum_eq_zero fun c hc => ?_
  have hc' : (c : ℕ) < j := (Finset.mem_filter.mp hc).2
  have hne : (⟨j, hjn⟩ : Fin n) ≠ c := fun h => by
    have h1 := congrArg Fin.val h
    simp only at h1
    omega
  simp [permMatrix, hne]

/-- An exchange moves the one of the row with the index `j` into the first `j` columns. -/
theorem rowFn_exchange {j : ℕ} (hjn : j < n) {ζ : alternatingGroup (Fin n)}
    (hζ : IsExchange ζ j) : rowFn n j ⟨j, hjn⟩ (colAction n ζ (permMatrix 1)) = 1 := by
  classical
  rw [rowFn_apply]
  set c₀ : Fin n := (ζ : Perm (Fin n)) ⟨j, hjn⟩ with hc₀
  have hc₀j : (c₀ : ℕ) < j := (hζ ⟨j, hjn⟩).mpr (Or.inr rfl)
  have hterm : ∀ c : Fin n, colAction n ζ (permMatrix 1) ⟨j, hjn⟩ c = if c = c₀ then 1 else 0 := by
    intro c
    rw [colAction_apply]
    have hiff : (1 : Perm (Fin n)) ⟨j, hjn⟩ =
        ((ζ⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) c ↔ c = c₀ := by
      rw [hc₀, Perm.one_apply]
      constructor
      · intro h
        rw [h]
        simp
      · intro h
        rw [h]
        simp
    simp only [permMatrix, hiff]
  rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_ite_eq']
  simp [hc₀j]

variable {F κ : Type*} [AddCommGroup F] [Module ℝ F] [Fintype κ]
  [MulAction (alternatingGroup (Fin n)) κ] {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ}
  {π : F →ᵃ[ℝ] Matrix (Fin n) (Fin n) ℝ} {ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)}

/-- **The Birkhoff polytope.** For `n ≥ 10`, a symmetric extension of the Birkhoff polytope
for the alternating group, acting by permutations of the columns, has at least `n (n - 1) / 2`
inequalities. -/
theorem birkhoff_bound (hn : 10 ≤ n)
    (hsym : IsSymmetricExtension (alternatingGroup (Fin n)) (birkhoff n) L s π ρ
      (colAction n)) :
    n * (n - 1) ≤ 2 * Fintype.card κ := by
  have hexch : ∀ j ∈ Finset.Ico 1 n, ∃ ζ : alternatingGroup (Fin n), IsExchange ζ j :=
    fun j hj => exists_isExchange (by omega) (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  choose! ζ hζ using hexch
  let f : ℕ → Matrix (Fin n) (Fin n) ℝ →ᵃ[ℝ] ℝ := fun j =>
    if h : j < n then rowFn n j ⟨j, h⟩ else 0
  have hf : ∀ j, ∀ h : j < n, f j = rowFn n j ⟨j, h⟩ := fun j h => dite_eq_left h
  have h := quadratic_lower_bound_faces hn hsym (Finset.Ico 1 n)
    (fun j hj => Finset.mem_Ico.mp hj) (fun j => segmentGroup n j) ζ f
    (fun _ => permMatrix 1) (fun j _ => hasSegmentOrbits_segmentGroup (by omega) j) hζ
    (fun j hj x hx => by
      rw [hf j (Finset.mem_Ico.mp hj).2]
      exact rowFn_nonneg j _ hx)
    (fun j hj h hh x _ hx => by
      rw [hf j (Finset.mem_Ico.mp hj).2] at hx ⊢
      rw [rowFn_smul _ hh, hx])
    (fun _ _ => subset_convexHull ℝ _ ⟨1, rfl⟩)
    (fun _ _ i hi => by
      rw [hf i (Finset.mem_Ico.mp hi).2]
      exact rowFn_one _)
    (fun j hj => by
      rw [hf j (Finset.mem_Ico.mp hj).2, rowFn_exchange _ (hζ j hj)]
      exact one_ne_zero)
  rwa [Nat.card_Ico] at h

end Lemmata.AlgebraicSymmetricEF.Proof
