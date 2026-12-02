module

public import Lemmata.AlgebraicSymmetricEF.Defs

@[expose] public section

/-!
# The semidefinite version of the lower bound through affine combinations

Let a set `P` have a PSD extension, and let points of the spectrahedron be given over finitely
many points of `P`. For coefficients with sum one, if the matrices of the points, weighted by the
coefficients, add up to a positive semidefinite matrix over every block of a partition, then the
combination of the points of `P` with these coefficients lies in `P`.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations

variable {E F J κ β : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [Fintype J]

/-- An affine combination of points of an affine subspace lies in the subspace. -/
theorem sum_smul_mem_affineSubspace (L : AffineSubspace ℝ F) (c : J → ℝ) (x : J → F)
    (hc : ∑ j, c j = 1) (hx : ∀ j, x j ∈ L) : ∑ j, c j • x j ∈ L := by
  rw [← Finset.affineCombination_eq_linear_combination Finset.univ x c hc]
  have h1 := affineCombination_mem_affineSpan hc x
  have h2 : affineSpan ℝ (Set.range x) ≤ L := affineSpan_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact hx j)
  exact h2 h1

/-- **The semidefinite version of the lower bound through affine combinations.** -/
theorem sdp_certificate [DecidableEq β] (P : Set E) (L : AffineSubspace ℝ F)
    (G : F →ᵃ[ℝ] Matrix κ κ ℝ) (π : F →ᵃ[ℝ] E) (hext : IsPSDExtension P L G π) (sec : J → F)
    (hsec : ∀ j, sec j ∈ spectrahedron L G) (c : J → ℝ) (hc : ∑ j, c j = 1) (blocks : J → β)
    (hblocks : ∀ b,
      (∑ j ∈ Finset.univ.filter (fun j => blocks j = b), c j • G (sec j)).PosSemidef) :
    ∑ j, c j • π (sec j) ∈ P := by
  rw [← hext, ← affineMap_sum_smul π c sec hc]
  refine ⟨∑ j, c j • sec j, ⟨sum_smul_mem_affineSubspace L c sec hc fun j => (hsec j).1, ?_⟩,
    rfl⟩
  rw [affineMap_sum_smul G c sec hc,
    ← Finset.sum_fiberwise_of_maps_to (g := blocks) (t := Finset.univ.image blocks)
      (fun j _ => Finset.mem_image_of_mem blocks (Finset.mem_univ j))]
  exact Matrix.posSemidef_sum _ fun b _ => hblocks b

end Lemmata.AlgebraicSymmetricEF.Proof
