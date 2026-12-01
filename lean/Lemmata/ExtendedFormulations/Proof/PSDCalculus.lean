module

public import Lemmata.ExtendedFormulations.Proof.PSDExtension
public import Lemmata.ExtendedFormulations.Proof.Calculus

@[expose] public section

/-!
# Rules for the semidefinite extension complexity

Affine images, slices by affine subspaces, products and intersections of sets with PSD extensions
again have PSD extensions; the sizes add for products and intersections, through block diagonal
matrices.
-/

namespace Lemmata.ExtendedFormulations

open Matrix

variable {E E' F F' κ κ' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [AddCommGroup F] [Module ℝ F] [AddCommGroup F'] [Module ℝ F']

/-- The affine image of a set with a PSD extension. -/
theorem IsPSDExtension.image {S : Set E} {L : AffineSubspace ℝ F} {G : F →ᵃ[ℝ] Matrix κ κ ℝ}
    {π : F →ᵃ[ℝ] E} (h : IsPSDExtension S L G π) (g : E →ᵃ[ℝ] E') :
    IsPSDExtension (g '' S) L G (g.comp π) := by
  unfold IsPSDExtension at h ⊢
  rw [AffineMap.coe_comp, Set.image_comp, h]

/-- The slice of a set with a PSD extension by an affine subspace. -/
theorem IsPSDExtension.inter_affine {S : Set E} {L : AffineSubspace ℝ F}
    {G : F →ᵃ[ℝ] Matrix κ κ ℝ} {π : F →ᵃ[ℝ] E} (h : IsPSDExtension S L G π)
    (A : AffineSubspace ℝ E) : IsPSDExtension (S ∩ A) (L ⊓ A.comap π) G π := by
  have hp : spectrahedron (L ⊓ A.comap π) G = spectrahedron L G ∩ π ⁻¹' (A : Set E) := by
    ext x
    simp only [mem_spectrahedron, AffineSubspace.mem_inf_iff, AffineSubspace.mem_comap,
      Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe]
    tauto
  unfold IsPSDExtension at h ⊢
  rw [hp, Set.image_inter_preimage, h]

/-- The block diagonal matrix of a pair of matrices, as a linear map. -/
def blockLin (κ κ' : Type*) :
    (Matrix κ κ ℝ × Matrix κ' κ' ℝ) →ₗ[ℝ] Matrix (κ ⊕ κ') (κ ⊕ κ') ℝ where
  toFun X := Matrix.fromBlocks X.1 0 0 X.2
  map_add' X Y := by
    ext (i | i) (j | j) <;> simp
  map_smul' c X := by
    ext (i | i) (j | j) <;> simp

theorem blockLin_posSemidef [Fintype κ] [Fintype κ'] (X : Matrix κ κ ℝ × Matrix κ' κ' ℝ) :
    (blockLin κ κ' X).PosSemidef ↔ X.1.PosSemidef ∧ X.2.PosSemidef := by
  constructor
  · intro h
    have h1 := h.submatrix (Sum.inl : κ → κ ⊕ κ')
    have h2 := h.submatrix (Sum.inr : κ' → κ ⊕ κ')
    have e1 : (blockLin κ κ' X).submatrix (Sum.inl : κ → κ ⊕ κ') Sum.inl = X.1 := by
      ext i j
      simp [blockLin]
    have e2 : (blockLin κ κ' X).submatrix (Sum.inr : κ' → κ ⊕ κ') Sum.inr = X.2 := by
      ext i j
      simp [blockLin]
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨h1, h2⟩
  · intro h
    exact posSemidef_fromBlocks_diag h.1 h.2

/-- The product of two sets with PSD extensions, by block diagonal matrices. -/
theorem IsPSDExtension.prod [Fintype κ] [Fintype κ'] {S : Set E} {L : AffineSubspace ℝ F}
    {G : F →ᵃ[ℝ] Matrix κ κ ℝ} {π : F →ᵃ[ℝ] E} (h : IsPSDExtension S L G π) {S' : Set E'}
    {L' : AffineSubspace ℝ F'} {G' : F' →ᵃ[ℝ] Matrix κ' κ' ℝ} {π' : F' →ᵃ[ℝ] E'}
    (h' : IsPSDExtension S' L' G' π') :
    IsPSDExtension (S ×ˢ S') (L.prod L') ((blockLin κ κ').toAffineMap.comp (G.prodMap G'))
      (π.prodMap π') := by
  have hp : spectrahedron (L.prod L') ((blockLin κ κ').toAffineMap.comp (G.prodMap G')) =
      spectrahedron L G ×ˢ spectrahedron L' G' := by
    ext ⟨x, y⟩
    simp only [mem_spectrahedron, AffineSubspace.mem_prod, AffineMap.coe_comp,
      LinearMap.coe_toAffineMap, Function.comp_apply, AffineMap.prodMap_apply,
      blockLin_posSemidef, Set.mem_prod]
    tauto
  unfold IsPSDExtension at h h' ⊢
  rw [hp, AffineMap.coe_prodMap, Set.prodMap_image_prod, h, h']

namespace Proof

/-- **Affine images.** The semidefinite extension complexity does not increase under affine
maps. -/
theorem xcPSD_image_le (g : E →ᵃ[ℝ] E') (S : Set E) : xcPSD (g '' S) ≤ xcPSD S := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨d, L, G, π, hs⟩ := xcPSD_le_iff.mp hr
  exact xcPSD_le_iff.mpr ⟨d, L, G, _, hs.image g⟩

/-- **Slices.** The semidefinite extension complexity does not increase when a set is intersected
with an affine subspace. -/
theorem xcPSD_inter_affine_le (S : Set E) (A : AffineSubspace ℝ E) :
    xcPSD (S ∩ A) ≤ xcPSD S := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨d, L, G, π, hs⟩ := xcPSD_le_iff.mp hr
  exact xcPSD_le_iff.mpr ⟨d, _, G, π, hs.inter_affine A⟩

/-- **Products.** The semidefinite extension complexity of a product is at most the sum. -/
theorem xcPSD_prod_le (S : Set E) (S' : Set E') : xcPSD (S ×ˢ S') ≤ xcPSD S + xcPSD S' := by
  induction hx : xcPSD S using ENat.recTopCoe with
  | top => simp
  | coe r =>
    induction hy : xcPSD S' using ENat.recTopCoe with
    | top => simp
    | coe r' =>
      obtain ⟨d, L, G, π, hs⟩ := xcPSD_le_iff.mp hx.le
      obtain ⟨d', L', G', π', hs'⟩ := xcPSD_le_iff.mp hy.le
      simpa using (hs.prod hs').xcPSD_le

/-- **Intersections.** The semidefinite extension complexity of an intersection is at most the
sum. -/
theorem xcPSD_inter_le (S S' : Set E) : xcPSD (S ∩ S') ≤ xcPSD S + xcPSD S' := by
  let Δ : AffineSubspace ℝ (E × E) :=
    (Submodule.toAffineSubspace (⊥ : Submodule ℝ E)).comap
      ((AffineMap.fst : (E × E) →ᵃ[ℝ] E) - AffineMap.snd)
  have himg : S ∩ S' = (AffineMap.fst : (E × E) →ᵃ[ℝ] E) '' ((S ×ˢ S') ∩ Δ) := by
    ext x
    simp only [Set.mem_inter_iff, AffineMap.coe_fst, Set.mem_image, Set.mem_prod,
      SetLike.mem_coe, Prod.exists, exists_and_right, exists_eq_right, Δ,
      AffineSubspace.mem_comap, AffineMap.coe_sub, Pi.sub_apply, AffineMap.coe_snd,
      Submodule.mem_toAffineSubspace, Submodule.mem_bot, sub_eq_zero]
    constructor
    · rintro ⟨hP, hQ⟩
      exact ⟨x, ⟨hP, hQ⟩, rfl⟩
    · rintro ⟨y, ⟨hP, hQ⟩, rfl⟩
      exact ⟨hP, hQ⟩
  rw [himg]
  exact (xcPSD_image_le _ _).trans ((xcPSD_inter_affine_le _ _).trans (xcPSD_prod_le S S'))

end Proof

end Lemmata.ExtendedFormulations
