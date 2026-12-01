module

public import Lemmata.XCLowerBounds.Proof.Correlation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Semidefinite factorizations of entrywise squares

If `N = t uᵀ` for vectors `t i` and `u j` of length `r`, the matrices `t i (t i)ᵀ` and
`u j (u j)ᵀ` are a PSD factorization of the entrywise square of `N`. This bounds the PSD rank of
the matrix `M` by `n + 1`, and the semidefinite extension complexity of a polytope with a 0/1
slack matrix by its dimension plus one.
-/

namespace Lemmata.XCLowerBounds

open Lemmata.ExtendedFormulations

/-- A matrix is the product of two matrices whose common size is its rank. -/
theorem exists_rank_factorization {I J : Type*} [Fintype J] (N : Matrix I J ℝ) :
    ∃ (t : I → Fin N.rank → ℝ) (u : J → Fin N.rank → ℝ), ∀ i j, N i j = ∑ k, t i k * u j k := by
  classical
  let R := LinearMap.range N.mulVecLin
  let b : Module.Basis (Fin (Module.finrank ℝ R)) ℝ R := Module.finBasis ℝ R
  have hcol : ∀ j, N.mulVecLin (Pi.single j 1) ∈ R := fun j => LinearMap.mem_range_self _ _
  have key : ∀ j, ∃ c : Fin (Module.finrank ℝ R) → ℝ,
      ∀ i, N i j = ∑ k, (b k : I → ℝ) i * c k := by
    intro j
    refine ⟨fun k => b.repr ⟨_, hcol j⟩ k, fun i => ?_⟩
    have h1 := congrArg (fun y : R => (y : I → ℝ) i) (b.sum_repr ⟨_, hcol j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h1
    have h3 : (N.mulVecLin (Pi.single j 1)) i = N i j := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      rfl
    rw [← h3, ← h1]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  choose c hc using key
  exact ⟨fun i k => (b k : I → ℝ) i, c, fun i j => hc j i⟩

/-- The PSD factorization of an entrywise square: the matrices `t i (t i)ᵀ` and
`u j (u j)ᵀ`. -/
theorem isPSDFactorization_square {I J κ : Type*} [Fintype κ] (M : Matrix I J ℝ)
    (t : I → κ → ℝ) (u : J → κ → ℝ) (h : ∀ i j, M i j = (∑ k, t i k * u j k) ^ 2) :
    IsPSDFactorization M (fun i => Matrix.vecMulVec (t i) (t i))
      (fun j => Matrix.vecMulVec (u j) (u j)) := by
  classical
  refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · simpa using Matrix.posSemidef_vecMulVec_self_star (t i)
  · simpa using Matrix.posSemidef_vecMulVec_self_star (u j)
  · rw [h, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul,
      sq]
    rfl

/-- The entries of the matrix `M` are the squares of the products of the vectors `(1, -a)` and
`(1, b)`. -/
theorem udisjMatrix_eq_sq {α : Type*} [DecidableEq α] [Fintype α] (a b : Finset α) :
    udisjMatrix α a b =
      (∑ k : Option α, (k.elim (1 : ℝ) fun i => if i ∈ a then -1 else 0) *
        k.elim (1 : ℝ) fun i => if i ∈ b then 1 else 0) ^ 2 := by
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, mul_one]
  have e : ∑ i : α, (if i ∈ a then (-1 : ℝ) else 0) * (if i ∈ b then 1 else 0) =
      -((a ∩ b).card : ℝ) := by
    rw [← sum_ite_mem_eq_card_inter, ← Finset.sum_neg_distrib,
      ← Finset.sum_subset (Finset.subset_univ a)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hb : i ∈ b <;> simp [hi, hb]
    · intro i _ hi
      simp [hi]
  rw [e]
  unfold udisjMatrix
  ring

namespace Proof

/-- **Entrywise squares.** If the entries of `M` are the squares of the entries of a matrix with
a factorization of size `r`, then the PSD rank of `M` is at most `r`. -/
theorem psdRank_square {I J κ : Type*} [Fintype κ] (M : Matrix I J ℝ) (t : I → κ → ℝ)
    (u : J → κ → ℝ) (h : ∀ i j, M i j = (∑ k, t i k * u j k) ^ 2) :
    psdRank M ≤ Fintype.card κ :=
  (psdRank_spec M).2 _ _ (isPSDFactorization_square M t u h)

/-- **Entrywise squares of a matrix of low rank.** -/
theorem psdRank_square_rank {I J : Type*} [Fintype J] (M N : Matrix I J ℝ)
    (h : ∀ i j, M i j = N i j ^ 2) : psdRank M ≤ N.rank := by
  obtain ⟨t, u, hN⟩ := exists_rank_factorization N
  have h1 := psdRank_square M t u fun i j => by rw [h, hN]
  rwa [Fintype.card_fin] at h1

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- **The PSD rank of the matrix `M`** is at most `n + 1`. -/
theorem psdRank_udisj : psdRank (udisjMatrix α) ≤ Fintype.card α + 1 := by
  have h := psdRank_square (udisjMatrix α) _ _ (udisjMatrix_eq_sq (α := α))
  rw [Fintype.card_option] at h
  exact_mod_cast h

/-- **Between the correlation polytope and its relaxation**, the semidefinite side. -/
theorem xcPSDPair_cor :
    xcPSDPair (corPolytope α) (corRelaxation α) ≤ Fintype.card α + 1 := by
  have h1 : xcPSDPair (corPolytope α) (corRelaxation α) = sdpRank (udisjMatrix α) := by
    rw [corRelaxation_eq, corPolytope, psd_sandwich_theorem, slackMatrix_cor]
  rw [h1]
  exact ((sdpRank_bounds _).1).trans psdRank_udisj

omit [DecidableEq α] [Fintype α] in
/-- **Polytopes with a 0/1 slack matrix.** -/
theorem xcPSD_zero_one {E I J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E)
    (hP : convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x})
    (h01 : ∀ i j, h i (v j) = 0 ∨ h i (v j) = 1) :
    xcPSD (convexHull ℝ (Set.range v)) ≤
      Module.finrank ℝ (vectorSpan ℝ (Set.range v)) + 1 := by
  classical
  rw [yannakakis_sdp h v hP]
  refine ((sdpRank_bounds _).1).trans ?_
  set W := vectorSpan ℝ (Set.range v) with hW
  set d := Module.finrank ℝ W with hd
  let b : Module.Basis (Fin d) ℝ W := Module.finBasis ℝ W
  have hsq : ∀ i j, slackMatrix h v i j = slackMatrix h v i j ^ 2 := by
    intro i j
    rcases h01 i j with h0 | h1
    · simp [slackMatrix, h0]
    · simp [slackMatrix, h1]
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨j₀⟩⟩
  · have h1 := psdRank_square (κ := Option (Fin d)) (slackMatrix h v) (fun _ _ => 0)
      (fun _ _ => 0) (fun i j => (hJ.false j).elim)
    rw [Fintype.card_option, Fintype.card_fin] at h1
    exact_mod_cast h1
  · have hmem : ∀ j, v j - v j₀ ∈ W := fun j =>
      vsub_mem_vectorSpan ℝ (Set.mem_range_self j) (Set.mem_range_self j₀)
    have key : ∀ j, ∃ c : Fin d → ℝ, v j - v j₀ = ∑ k, c k • (b k : E) := by
      intro j
      refine ⟨fun k => b.repr ⟨_, hmem j⟩ k, ?_⟩
      have h1 := congrArg (fun y : W => (y : E)) (b.sum_repr ⟨_, hmem j⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
      exact h1.symm
    choose c hc using key
    have h1 := psdRank_square (κ := Option (Fin d)) (slackMatrix h v)
      (fun i k => k.elim (h i (v j₀)) fun k => (h i).linear (b k))
      (fun j k => k.elim (1 : ℝ) (c j))
      (fun i j => by
        rw [hsq i j, Fintype.sum_option]
        congr 1
        simp only [Option.elim_none, Option.elim_some, mul_one]
        have e2 : ∑ k, (h i).linear (b k) * c j k = (h i).linear (v j - v j₀) := by
          rw [hc j, map_sum]
          exact Finset.sum_congr rfl fun k _ => by
            rw [map_smul, smul_eq_mul, mul_comm]
        rw [e2]
        change h i (v j) = _
        have e3 := (h i).linear_apply_vsub (v j) (v j₀)
        simp only [vsub_eq_sub] at e3
        rw [e3]
        ring)
    rw [Fintype.card_option, Fintype.card_fin] at h1
    exact_mod_cast h1

end Proof

end Lemmata.XCLowerBounds
