module

public import Lemmata.ExtendedFormulations.Proof.Extension
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-!
# Rules for the extension complexity

Affine images, slices by affine subspaces (in particular faces), intersections with halfspaces,
products and intersections of sets with extensions again have extensions, of the expected sizes.
The convex hull of `n` points has an extension with `n` inequalities, and a polyhedron with `m`
inequalities has one with `m` inequalities.
-/

namespace Lemmata.ExtendedFormulations

variable {E E' F F' I J κ κ' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E']
  [Module ℝ E'] [AddCommGroup F] [Module ℝ F] [AddCommGroup F'] [Module ℝ F']

/-- The affine image of a set with an extension. -/
theorem IsExtension.image {P : Set E} {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ}
    {π : F →ᵃ[ℝ] E} (h : IsExtension P L s π) (g : E →ᵃ[ℝ] E') :
    IsExtension (g '' P) L s (g.comp π) := by
  unfold IsExtension at h ⊢
  rw [AffineMap.coe_comp, Set.image_comp, h]

/-- The slice of a set with an extension by an affine subspace. -/
theorem IsExtension.inter_affine {P : Set E} {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ}
    {π : F →ᵃ[ℝ] E} (h : IsExtension P L s π) (A : AffineSubspace ℝ E) :
    IsExtension (P ∩ A) (L ⊓ A.comap π) s π := by
  have hp : polyhedron (L ⊓ A.comap π) s = polyhedron L s ∩ π ⁻¹' (A : Set E) := by
    ext x
    simp only [mem_polyhedron, AffineSubspace.mem_inf_iff, AffineSubspace.mem_comap,
      Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe]
    tauto
  unfold IsExtension at h ⊢
  rw [hp, Set.image_inter_preimage, h]

/-- The intersection of a set with an extension and a halfspace: one more inequality. -/
theorem IsExtension.inter_halfspace {P : Set E} {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ}
    {π : F →ᵃ[ℝ] E} (h : IsExtension P L s π) (g : E →ᵃ[ℝ] ℝ) :
    IsExtension (κ := κ ⊕ Unit) (P ∩ {x | 0 ≤ g x}) L (Sum.elim s fun _ => g.comp π) π := by
  have hp : polyhedron L (Sum.elim s fun _ : Unit => g.comp π) =
      polyhedron L s ∩ π ⁻¹' {x | 0 ≤ g x} := by
    ext x
    simp only [mem_polyhedron, Sum.forall, Sum.elim_inl, Sum.elim_inr, AffineMap.coe_comp,
      Function.comp_apply, forall_const, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩, fun hx => ⟨hx.1.1, hx.1.2, hx.2⟩⟩
  unfold IsExtension at h ⊢
  rw [hp, Set.image_inter_preimage, h]

/-- The product of two sets with extensions. -/
theorem IsExtension.prod {P : Set E} {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ}
    {π : F →ᵃ[ℝ] E} (h : IsExtension P L s π) {Q : Set E'} {L' : AffineSubspace ℝ F'}
    {s' : κ' → F' →ᵃ[ℝ] ℝ} {π' : F' →ᵃ[ℝ] E'} (h' : IsExtension Q L' s' π') :
    IsExtension (P ×ˢ Q) (L.prod L')
      (Sum.elim (fun k => (s k).comp AffineMap.fst) (fun k => (s' k).comp AffineMap.snd))
      (π.prodMap π') := by
  have hp : polyhedron (L.prod L') (Sum.elim (fun k => (s k).comp AffineMap.fst)
      (fun k => (s' k).comp (AffineMap.snd : (F × F') →ᵃ[ℝ] F'))) =
      polyhedron L s ×ˢ polyhedron L' s' := by
    ext ⟨x, y⟩
    simp only [mem_polyhedron, AffineSubspace.mem_prod, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      AffineMap.coe_comp, Function.comp_apply, AffineMap.coe_fst, AffineMap.coe_snd,
      Set.mem_prod]
    tauto
  unfold IsExtension at h h' ⊢
  rw [hp, AffineMap.coe_prodMap, Set.prodMap_image_prod, h, h']

namespace Proof

/-- **Affine images.** The extension complexity does not increase under affine maps. -/
theorem xc_image_le (g : E →ᵃ[ℝ] E') (P : Set E) : xc (g '' P) ≤ xc P := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨d, L, s, π, hs⟩ := xc_le_iff.mp hr
  exact xc_le_iff.mpr ⟨d, L, s, _, hs.image g⟩

/-- **Slices.** The extension complexity does not increase when a set is intersected with an
affine subspace. In particular the faces of a polytope have at most its extension complexity. -/
theorem xc_inter_affine_le (P : Set E) (A : AffineSubspace ℝ E) : xc (P ∩ A) ≤ xc P := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨d, L, s, π, hs⟩ := xc_le_iff.mp hr
  exact xc_le_iff.mpr ⟨d, _, s, π, hs.inter_affine A⟩

/-- **Halfspaces.** Intersecting with a halfspace costs at most one inequality. -/
theorem xc_inter_halfspace_le (P : Set E) (g : E →ᵃ[ℝ] ℝ) :
    xc (P ∩ {x | 0 ≤ g x}) ≤ xc P + 1 := by
  induction hx : xc P using ENat.recTopCoe with
  | top => simp
  | coe r =>
    obtain ⟨d, L, s, π, hs⟩ := xc_le_iff.mp hx.le
    simpa using (hs.inter_halfspace g).xc_le

/-- **Products.** The extension complexity of a product is at most the sum. -/
theorem xc_prod_le (P : Set E) (Q : Set E') : xc (P ×ˢ Q) ≤ xc P + xc Q := by
  induction hx : xc P using ENat.recTopCoe with
  | top => simp
  | coe r =>
    induction hy : xc Q using ENat.recTopCoe with
    | top => simp
    | coe r' =>
      obtain ⟨d, L, s, π, hs⟩ := xc_le_iff.mp hx.le
      obtain ⟨d', L', s', π', hs'⟩ := xc_le_iff.mp hy.le
      simpa using (hs.prod hs').xc_le

/-- **Intersections.** The extension complexity of an intersection is at most the sum. -/
theorem xc_inter_le (P Q : Set E) : xc (P ∩ Q) ≤ xc P + xc Q := by
  let Δ : AffineSubspace ℝ (E × E) :=
    (Submodule.toAffineSubspace (⊥ : Submodule ℝ E)).comap
      ((AffineMap.fst : (E × E) →ᵃ[ℝ] E) - AffineMap.snd)
  have himg : P ∩ Q = (AffineMap.fst : (E × E) →ᵃ[ℝ] E) '' ((P ×ˢ Q) ∩ Δ) := by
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
  exact (xc_image_le _ _).trans ((xc_inter_affine_le _ _).trans (xc_prod_le P Q))

/-- **Polyhedra.** A polyhedron given by `m` inequalities in a finite-dimensional space has
extension complexity at most `m`. -/
theorem xc_polyhedron_le [FiniteDimensional ℝ E] [Fintype I] (h : I → E →ᵃ[ℝ] ℝ) :
    xc {x | ∀ i, 0 ≤ h i x} ≤ Fintype.card I := by
  have hext : IsExtension {x | ∀ i, 0 ≤ h i x} ⊤ h (AffineMap.id ℝ E) := by
    ext x
    simp [mem_polyhedron]
  exact hext.xc_le

/-- **Convex hulls.** The convex hull of `n` points has extension complexity at most `n`: it is
the image of the simplex. -/
theorem xc_convexHull_le [Fintype J] (v : J → E) :
    xc (convexHull ℝ (Set.range v)) ≤ Fintype.card J := by
  classical
  let π : (J → ℝ) →ᵃ[ℝ] E :=
    (∑ j, (LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ).smulRight (v j)).toAffineMap
  have hπ : ∀ x : J → ℝ, π x = ∑ j, x j • v j := fun x => by
    simp [π, LinearMap.sum_apply]
  let L : AffineSubspace ℝ (J → ℝ) := zeroLocus fun _ : Unit => affineForm (fun _ : J => 1) (-1)
  have hL : ∀ x : J → ℝ, x ∈ L ↔ ∑ j, x j = 1 := fun x => by
    simp only [L, mem_zeroLocus, affineForm_apply, one_mul, forall_const]
    constructor <;> intro h <;> linarith
  have hext : IsExtension (convexHull ℝ (Set.range v)) L coord π := by
    have hconv : Convex ℝ (π '' polyhedron L coord) :=
      (convex_polyhedron L coord).affine_image π
    apply Set.Subset.antisymm
    · rintro _ ⟨x, ⟨hx1, hx0⟩, rfl⟩
      rw [hπ]
      exact (convex_convexHull ℝ _).sum_mem (fun j _ => hx0 j) ((hL x).mp hx1)
        (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)
    · refine convexHull_min ?_ hconv
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ⟨(hL _).mpr (by simp), fun k => ?_⟩, ?_⟩
      · rw [coord_apply]
        by_cases hk : k = j
        · simp [hk]
        · simp [Pi.single_eq_of_ne hk]
      · rw [hπ]
        simp [Pi.single_apply]
  exact hext.xc_le

/-- **Faces of a convex hull.** If the affine function `g` is nonnegative at the points `v j`, the
points of their convex hull where `g` vanishes form the convex hull of the points `v j` where `g`
vanishes. -/
theorem convexHull_inter_zero (v : J → E) (g : E →ᵃ[ℝ] ℝ) (hg : ∀ j, 0 ≤ g (v j)) :
    convexHull ℝ (Set.range v) ∩ {x | g x = 0} = convexHull ℝ (v '' {j | g (v j) = 0}) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hgx⟩
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨t, w, hw0, hw1, rfl⟩ := hx
    rw [Finset.affineCombination_eq_linear_combination t v w hw1] at hgx ⊢
    -- the value of `g` at the combination
    have hval : g (∑ j ∈ t, w j • v j) = ∑ j ∈ t, w j * g (v j) := by
      have hdec : ∀ y, g y = g.linear y + g 0 := fun y => by
        have := congrFun g.decomp y
        simpa using this
      rw [hdec, map_sum]
      have h1 : ∑ j ∈ t, w j * g (v j) = ∑ j ∈ t, w j * g.linear (v j) + (∑ j ∈ t, w j) * g 0 := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hdec (v j)]; ring
      rw [h1, hw1, one_mul]
      simp
    have hgx' : ∑ j ∈ t, w j * g (v j) = 0 := hval ▸ hgx
    have hterm : ∀ j ∈ t, w j * g (v j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hw0 j hj) (hg j)).mp hgx'
    have hsplit : ∑ j ∈ t, w j • v j = ∑ j ∈ t.filter (fun j => w j ≠ 0), w j • v j := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by by_cases h : w j = 0 <;> simp [h]
    have hsum : ∑ j ∈ t.filter (fun j => w j ≠ 0), w j = 1 := by
      rw [Finset.sum_filter, ← hw1]
      exact Finset.sum_congr rfl fun j _ => by by_cases h : w j = 0 <;> simp [h]
    rw [hsplit]
    refine (convex_convexHull ℝ _).sum_mem (fun j hj => hw0 j (Finset.mem_filter.mp hj).1) hsum
      (fun j hj => subset_convexHull ℝ _ ⟨j, ?_, rfl⟩)
    obtain ⟨hjt, hne⟩ := Finset.mem_filter.mp hj
    exact (mul_eq_zero.mp (hterm j hjt)).resolve_left hne
  · refine Set.subset_inter (convexHull_mono (Set.image_subset_range v _)) ?_
    have hconv : Convex ℝ {x | g x = 0} := by
      have : {x | g x = 0} = g ⁻¹' {0} := by ext x; simp
      rw [this]
      exact (convex_singleton 0).affine_preimage g
    refine convexHull_min ?_ hconv
    rintro _ ⟨j, hj, rfl⟩
    exact hj

end Proof

/-- The extension complexity of a pair does not increase when the outer set grows. -/
theorem xcPair_mono_right {P Q Q' : Set E} (h : Q ⊆ Q') : xcPair P Q' ≤ xcPair P Q :=
  le_iInf₂ fun K hK => iInf₂_le K ⟨hK.1, hK.2.trans h⟩

/-- The extension complexity of a pair does not increase when the inner set shrinks. -/
theorem xcPair_mono_left {P P' Q : Set E} (h : P' ⊆ P) : xcPair P' Q ≤ xcPair P Q :=
  le_iInf₂ fun K hK => iInf₂_le K ⟨h.trans hK.1, hK.2⟩

/-- A set between `P` and `Q` has extension complexity at least that of the pair. -/
theorem xcPair_le_xc {P Q K : Set E} (h1 : P ⊆ K) (h2 : K ⊆ Q) : xcPair P Q ≤ xc K :=
  iInf₂_le K ⟨h1, h2⟩

/-- The extension complexity of a pair does not increase under an affine map. -/
theorem xcPair_image_le (g : E →ᵃ[ℝ] E') (P Q : Set E) :
    xcPair (g '' P) (g '' Q) ≤ xcPair P Q :=
  le_iInf₂ fun K hK =>
    (iInf₂_le (g '' K) ⟨Set.image_mono hK.1, Set.image_mono hK.2⟩).trans (Proof.xc_image_le g K)

/-- **Faces and projections.** The image of an affine slice of a set under an affine map has at
most the extension complexity of the set. -/
theorem xc_image_face_le (P : Set E) (g : E →ᵃ[ℝ] ℝ) (π : E →ᵃ[ℝ] E') :
    xc (π '' (P ∩ {x | g x = 0})) ≤ xc P := by
  have e : P ∩ {x | g x = 0} = P ∩ (zeroLocus fun _ : Unit => g : Set E) := by
    ext x
    simp [mem_zeroLocus]
  rw [e]
  exact (Proof.xc_image_le π _).trans (Proof.xc_inter_affine_le P _)

end Lemmata.ExtendedFormulations
