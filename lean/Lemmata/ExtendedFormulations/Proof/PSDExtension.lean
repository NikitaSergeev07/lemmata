module

public import Lemmata.ExtendedFormulations.Proof.SDPFormulation
public import Lemmata.ExtendedFormulations.Proof.Sandwich

@[expose] public section

/-!
# PSD extensions and slack matrices

The semidefinite counterparts of the factorization theorem for pairs and of Yannakakis' theorem:
the semidefinite extension complexity of a pair is the SDP rank of the slack matrix, and for a
polytope with two distinct points it is the PSD rank.
-/

namespace Lemmata.ExtendedFormulations

open Matrix

variable {E F F' I J κ κ' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup F'] [Module ℝ F']

/-- The positive semidefinite matrices form a convex set. -/
theorem convex_posSemidef : Convex ℝ {X : Matrix κ κ ℝ | X.PosSemidef} := by
  intro X hX Y hY a b ha hb _
  exact ((hX : X.PosSemidef).smul ha).add ((hY : Y.PosSemidef).smul hb)

/-- A spectrahedron is convex. -/
theorem convex_spectrahedron (L : AffineSubspace ℝ F) (G : F →ᵃ[ℝ] Matrix κ κ ℝ) :
    Convex ℝ (spectrahedron L G) := by
  have h : spectrahedron L G = (L : Set F) ∩ G ⁻¹' {X : Matrix κ κ ℝ | X.PosSemidef} := by
    ext x
    simp [spectrahedron]
  rw [h]
  exact L.convex.inter (convex_posSemidef.affine_preimage G)

/-- A set with a PSD extension is convex. -/
theorem IsPSDExtension.convex {S : Set E} {L : AffineSubspace ℝ F} {G : F →ᵃ[ℝ] Matrix κ κ ℝ}
    {π : F →ᵃ[ℝ] E} (h : IsPSDExtension S L G π) : Convex ℝ S := by
  rw [← h]
  exact (convex_spectrahedron L G).affine_image π

/-- A PSD extension can be pulled back along a surjective affine map. -/
theorem IsPSDExtension.comp_surjective {S : Set E} {L : AffineSubspace ℝ F}
    {G : F →ᵃ[ℝ] Matrix κ κ ℝ} {π : F →ᵃ[ℝ] E} (h : IsPSDExtension S L G π) (ψ : F' →ᵃ[ℝ] F)
    (hψ : Function.Surjective ψ) :
    IsPSDExtension S (L.comap ψ) (G.comp ψ) (π.comp ψ) := by
  have hp : spectrahedron (L.comap ψ) (G.comp ψ) = ψ ⁻¹' spectrahedron L G := by
    ext x
    simp [spectrahedron, AffineSubspace.mem_comap]
  unfold IsPSDExtension at h ⊢
  rw [hp, AffineMap.coe_comp, Set.image_comp, Set.image_preimage_eq _ hψ, h]

/-- The matrices of a PSD extension can be transformed by a linear map that preserves and
reflects positive semidefiniteness. -/
theorem IsPSDExtension.map_matrix {S : Set E} {L : AffineSubspace ℝ F}
    {G : F →ᵃ[ℝ] Matrix κ κ ℝ} {π : F →ᵃ[ℝ] E} (h : IsPSDExtension S L G π)
    (c : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ' κ' ℝ) (hc : ∀ X, (c X).PosSemidef ↔ X.PosSemidef) :
    IsPSDExtension S L (c.toAffineMap.comp G) π := by
  have hp : spectrahedron L (c.toAffineMap.comp G) = spectrahedron L G := by
    ext x
    simp [spectrahedron, hc]
  unfold IsPSDExtension at h ⊢
  rw [hp, h]

/-- Padding a matrix with a zero block, as a linear map. -/
def padBlock (κ κ' : Type*) : Matrix κ κ ℝ →ₗ[ℝ] Matrix (κ ⊕ κ') (κ ⊕ κ') ℝ where
  toFun X := Matrix.fromBlocks X 0 0 0
  map_add' X Y := by
    ext (i | i) (j | j) <;> simp
  map_smul' c X := by
    ext (i | i) (j | j) <;> simp

theorem padBlock_posSemidef [Fintype κ] [Fintype κ'] (X : Matrix κ κ ℝ) :
    (padBlock κ κ' X).PosSemidef ↔ X.PosSemidef := by
  constructor
  · intro h
    have h' := h.submatrix (Sum.inl : κ → κ ⊕ κ')
    have e : (padBlock κ κ' X).submatrix (Sum.inl : κ → κ ⊕ κ') Sum.inl = X := by
      ext i j
      simp [padBlock]
    rwa [e] at h'
  · intro h
    exact posSemidef_fromBlocks_diag h Matrix.PosSemidef.zero

/-- Reindexing a matrix along a bijection, as a linear map. -/
def reindexLin (e : κ' ≃ κ) : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ' κ' ℝ where
  toFun X := X.submatrix e e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reindexLin_posSemidef (e : κ' ≃ κ) (X : Matrix κ κ ℝ) :
    (reindexLin e X).PosSemidef ↔ X.PosSemidef :=
  Matrix.posSemidef_submatrix_equiv e

/-- A PSD extension in a finite-dimensional space gives one in some `ℝ^d` of size `r`, for every
`r` at least its size. -/
theorem IsPSDExtension.hasPSDExtension [FiniteDimensional ℝ F] [Fintype κ] {S : Set E}
    {L : AffineSubspace ℝ F} {G : F →ᵃ[ℝ] Matrix κ κ ℝ} {π : F →ᵃ[ℝ] E}
    (h : IsPSDExtension S L G π) {r : ℕ} (hr : Fintype.card κ ≤ r) : HasPSDExtension S r := by
  have hcard : Fintype.card (κ ⊕ Fin (r - Fintype.card κ)) = r := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let e : Fin r ≃ κ ⊕ Fin (r - Fintype.card κ) := (Fintype.equivFinOfCardEq hcard).symm
  let φ : F ≃ₗ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) := (Module.finBasis ℝ F).equivFun
  have h1 := h.map_matrix (padBlock κ (Fin (r - Fintype.card κ))) padBlock_posSemidef
  have h2 := h1.map_matrix (reindexLin e) (reindexLin_posSemidef e)
  have h3 := h2.comp_surjective φ.symm.toAffineMap φ.symm.surjective
  exact ⟨_, _, _, _, h3⟩

/-- PSD extensions of larger size. -/
theorem HasPSDExtension.mono {S : Set E} {r r' : ℕ} (h : HasPSDExtension S r) (hr : r ≤ r') :
    HasPSDExtension S r' := by
  obtain ⟨d, L, G, π, hs⟩ := h
  exact hs.hasPSDExtension (by simpa using hr)

/-- The semidefinite extension complexity is at most `r` exactly when there is a PSD extension of
size `r`. -/
theorem xcPSD_le_iff {S : Set E} {r : ℕ} : xcPSD S ≤ r ↔ HasPSDExtension S r := by
  constructor
  · intro h
    by_contra hno
    have hlt : ∀ r' : ℕ, HasPSDExtension S r' → ((r + 1 : ℕ) : ℕ∞) ≤ r' := by
      intro r' hr'
      by_contra hle
      have hle' : r' ≤ r := by
        have : ¬ (r + 1 ≤ r') := fun h' => hle (by exact_mod_cast h')
        omega
      exact hno (hr'.mono hle')
    have h1 : ((r + 1 : ℕ) : ℕ∞) ≤ xcPSD S := le_iInf₂ hlt
    have h3 : r + 1 ≤ r := by exact_mod_cast h1.trans h
    omega
  · exact fun h => iInf₂_le r h

/-- A PSD extension bounds the semidefinite extension complexity by its size. -/
theorem IsPSDExtension.xcPSD_le [FiniteDimensional ℝ F] [Fintype κ] {S : Set E}
    {L : AffineSubspace ℝ F} {G : F →ᵃ[ℝ] Matrix κ κ ℝ} {π : F →ᵃ[ℝ] E}
    (h : IsPSDExtension S L G π) : xcPSD S ≤ Fintype.card κ :=
  xcPSD_le_iff.mpr (h.hasPSDExtension le_rfl)

/-- The semidefinite extension complexity of the pair `(S, S)` is that of `S`. -/
theorem xcPSDPair_self (S : Set E) : xcPSDPair S S = xcPSD S := by
  refine le_antisymm (iInf₂_le S ⟨subset_rfl, subset_rfl⟩) (le_iInf₂ fun K hK => ?_)
  rw [Set.Subset.antisymm hK.1 hK.2]

/-- The diagonal matrix of a vector, as a linear map. -/
def diagLin (κ : Type*) [DecidableEq κ] : (κ → ℝ) →ₗ[ℝ] Matrix κ κ ℝ where
  toFun d := Matrix.diagonal d
  map_add' d d' := (Matrix.diagonal_add d d').symm
  map_smul' c d := Matrix.diagonal_smul c d

/-- The affine map `x ↦ diagonal (s k x)`. -/
def diagPencil [DecidableEq κ] (s : κ → F →ᵃ[ℝ] ℝ) : F →ᵃ[ℝ] Matrix κ κ ℝ :=
  (diagLin κ).toAffineMap.comp (AffineMap.pi s)

theorem diagPencil_apply [DecidableEq κ] (s : κ → F →ᵃ[ℝ] ℝ) (x : F) :
    diagPencil s x = Matrix.diagonal (fun k => s k x) :=
  rfl

/-- A polyhedron is the spectrahedron of the diagonal matrices of its inequalities. -/
theorem spectrahedron_diagPencil [Fintype κ] [DecidableEq κ] (L : AffineSubspace ℝ F)
    (s : κ → F →ᵃ[ℝ] ℝ) : spectrahedron L (diagPencil s) = polyhedron L s := by
  ext x
  simp only [mem_spectrahedron, mem_polyhedron, diagPencil_apply,
    Matrix.posSemidef_diagonal_iff]

namespace Proof

variable [Fintype κ]

/-- **From a PSD extension to a factorization.** If the set `K` has a PSD extension of size `κ`,
contains the points `v j`, and the affine functions `h i` are nonnegative on it, then the slack
matrix has an SDP factorization of size `κ`. -/
theorem psd_extension_factorization {K : Set E} {L : AffineSubspace ℝ F}
    {G : F →ᵃ[ℝ] Matrix κ κ ℝ} {π : F →ᵃ[ℝ] E} (hK : IsPSDExtension K L G π)
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E) (hv : ∀ j, v j ∈ K) (hh : ∀ i, ∀ x ∈ K, 0 ≤ h i x) :
    ∃ (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ) (μ : I → ℝ),
      IsSDPFactorization (slackMatrix h v) A B μ := by
  have hlift : ∀ j, ∃ z ∈ spectrahedron L G, π z = v j := fun j => by
    have := hv j
    rw [← hK] at this
    exact this
  choose z hz hπ using hlift
  have hform : IsSDPFormulation (slackMatrix h v) L G z (fun i => (h i).comp π) :=
    ⟨hz, fun i x hx => hh i _ (hK ▸ Set.mem_image_of_mem π hx), fun i j => by
      simp [slackMatrix, hπ j]⟩
  obtain ⟨A, μ, hf⟩ := sdp_formulation_factorization _ L G z _ hform
  exact ⟨A, _, μ, hf⟩

/-- The equation `h i x = tr (A i * Y) + μ i` in the variables `(x, Y)`. -/
def psdLiftEq (h : I → E →ᵃ[ℝ] ℝ) (A : I → Matrix κ κ ℝ) (μ : I → ℝ) (i : I) :
    (E × Matrix κ κ ℝ) →ᵃ[ℝ] ℝ :=
  (h i).comp AffineMap.fst - (traceForm (A i) (μ i)).comp AffineMap.snd

/-- The semidefinite relaxation of a factorization is the image of a spectrahedron in
`E × Matrix κ κ ℝ` under the projection to `E`. -/
theorem isPSDExtension_psdRelaxation (h : I → E →ᵃ[ℝ] ℝ) (A : I → Matrix κ κ ℝ) (μ : I → ℝ) :
    IsPSDExtension (psdRelaxation h A μ) (zeroLocus (psdLiftEq h A μ))
      (AffineMap.snd : (E × Matrix κ κ ℝ) →ᵃ[ℝ] Matrix κ κ ℝ)
      (AffineMap.fst : (E × Matrix κ κ ℝ) →ᵃ[ℝ] E) := by
  ext x
  simp only [Set.mem_image, mem_spectrahedron, mem_zeroLocus, Prod.exists, psdLiftEq,
    AffineMap.coe_sub, Pi.sub_apply, AffineMap.coe_comp, Function.comp_apply, AffineMap.coe_snd,
    AffineMap.coe_fst, traceForm_apply, psdRelaxation, sub_eq_zero]
  constructor
  · rintro ⟨x', Y, ⟨hY, hp⟩, rfl⟩
    exact ⟨Y, hp, hY⟩
  · rintro ⟨Y, hp, hY⟩
    exact ⟨x, Y, ⟨hY, hp⟩, rfl⟩

/-- **From a factorization to a PSD extension.** An SDP factorization `(A, B, μ)` of the slack
matrix of the points `v j` and the functions `h i` defines the set `psdRelaxation h A μ`. It
contains all points `v j`, all functions `h i` are nonnegative on it, and it has a PSD extension
of the size of the factorization. -/
theorem psd_factorization_extension [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E)
    (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ) (μ : I → ℝ)
    (hf : IsSDPFactorization (slackMatrix h v) A B μ) :
    (∀ j, v j ∈ psdRelaxation h A μ) ∧ (∀ x ∈ psdRelaxation h A μ, ∀ i, 0 ≤ h i x) ∧
      HasPSDExtension (psdRelaxation h A μ) (Fintype.card κ) := by
  refine ⟨fun j => ⟨B j, hf.2.1 j, fun i => hf.2.2.2 i j⟩, ?_,
    (isPSDExtension_psdRelaxation h A μ).hasPSDExtension le_rfl⟩
  rintro x ⟨Y, hY, hy⟩ i
  rw [hy i]
  exact add_nonneg (trace_mul_nonneg (hf.1 i) hY) (hf.2.2.1 i)

/-- **The factorization theorem for pairs, semidefinite case.** For points `v j` and affine
functions `h i` in a finite-dimensional space, the semidefinite extension complexity of the pair
formed by the convex hull of the points and the set `{x | ∀ i, 0 ≤ h i x}` is the SDP rank of the
slack matrix. -/
theorem psd_sandwich [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E) :
    xcPSDPair (convexHull ℝ (Set.range v)) {x | ∀ i, 0 ≤ h i x} = sdpRank (slackMatrix h v) := by
  apply le_antisymm
  · refine enat_le_of_forall_nat fun r hr => ?_
    obtain ⟨A, B, μ, hf⟩ := sdpRank_le_iff.mp hr
    obtain ⟨hv, hh, hext⟩ := psd_factorization_extension h v A B μ hf
    obtain ⟨d, L, G, π, hs⟩ := id hext
    have hsub : convexHull ℝ (Set.range v) ⊆ psdRelaxation h A μ :=
      convexHull_min (by rintro _ ⟨j, rfl⟩; exact hv j) hs.convex
    refine (iInf₂_le (psdRelaxation h A μ) ⟨hsub, fun x hx => hh x hx⟩).trans ?_
    simpa using xcPSD_le_iff.mpr hext
  · refine le_iInf₂ fun K hK => enat_le_of_forall_nat fun r hr => ?_
    obtain ⟨d, L, G, π, hs⟩ := xcPSD_le_iff.mp hr
    obtain ⟨A, B, μ, hf⟩ := psd_extension_factorization hs h v
      (fun j => hK.1 (subset_convexHull ℝ _ ⟨j, rfl⟩)) (fun i x hx => hK.2 hx i)
    simpa using hf.sdpRank_le

/-- **Yannakakis' theorem, semidefinite case with the SDP rank.** If the convex hull of the points
`v j` is the set `{x | ∀ i, 0 ≤ h i x}`, its semidefinite extension complexity is the SDP rank of
the slack matrix. -/
theorem yannakakis_sdp [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E)
    (hP : convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x}) :
    xcPSD (convexHull ℝ (Set.range v)) = sdpRank (slackMatrix h v) := by
  rw [← psd_sandwich h v, ← hP, xcPSDPair_self]

/-- **The lower bound from a slack matrix, with the SDP rank.** If the set `K` contains the points
`v j` and the affine functions `h i` are nonnegative on it, then the SDP rank of the slack matrix
is at most the semidefinite extension complexity of `K`. -/
theorem sdpRank_slackMatrix_le_xcPSD {K : Set E} (h : I → E →ᵃ[ℝ] ℝ) (v : J → E)
    (hv : ∀ j, v j ∈ K) (hh : ∀ i, ∀ x ∈ K, 0 ≤ h i x) :
    sdpRank (slackMatrix h v) ≤ xcPSD K := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨d, L, G, π, hs⟩ := xcPSD_le_iff.mp hr
  obtain ⟨A, B, μ, hf⟩ := psd_extension_factorization hs h v hv hh
  simpa using hf.sdpRank_le

/-- **The lower bound from a slack matrix, semidefinite case.** For finitely many points `v j`,
two of them distinct, and affine functions `h i` that are nonnegative at these points, the PSD
rank of the slack matrix is at most the semidefinite extension complexity of the convex hull of
the points. -/
theorem psdRank_slackMatrix_le_xcPSD [Finite J] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E)
    (hh : ∀ i j, 0 ≤ h i (v j)) (hne : ∃ j₁ j₂, v j₁ ≠ v j₂) :
    psdRank (slackMatrix h v) ≤ xcPSD (convexHull ℝ (Set.range v)) := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨d, L, G, π, hs⟩ := xcPSD_le_iff.mp hr
  obtain ⟨j₁, j₂, hj⟩ := hne
  obtain ⟨u, hu⟩ : ∃ u : Module.Dual ℝ E, u (v j₁) ≠ u (v j₂) := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hj (sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun φ => by
      rw [map_sub, hcon φ, sub_self]))
  have : Nonempty J := ⟨j₁⟩
  obtain ⟨jmax, hmax⟩ := Finite.exists_max (fun j => u (v j))
  obtain ⟨jmin, hmin⟩ := Finite.exists_min (fun j => u (v j))
  have hlt : u (v jmin) < u (v jmax) := by
    rcases lt_or_gt_of_ne hu with h1 | h1
    · exact lt_of_le_of_lt (hmin j₁) (lt_of_lt_of_le h1 (hmax j₂))
    · exact lt_of_le_of_lt (hmin j₂) (lt_of_lt_of_le h1 (hmax j₁))
  let g : Bool → E →ᵃ[ℝ] ℝ := fun b =>
    bif b then AffineMap.const ℝ E (u (v jmax)) - u.toAffineMap
    else u.toAffineMap - AffineMap.const ℝ E (u (v jmin))
  let h' : I ⊕ Bool → E →ᵃ[ℝ] ℝ := Sum.elim h g
  have hval : ∀ i', ∀ x ∈ convexHull ℝ (Set.range v), 0 ≤ h' i' x := by
    intro i' x hx
    have hconv : Convex ℝ ((h' i') ⁻¹' Set.Ici 0) := (convex_Ici 0).affine_preimage (h' i')
    refine convexHull_min ?_ hconv hx
    rintro _ ⟨j, rfl⟩
    rcases i' with i | b
    · exact hh i j
    · cases b
      · simpa [h', g] using hmin j
      · simpa [h', g] using hmax j
  obtain ⟨A, B, μ, hf⟩ := psd_extension_factorization hs h' v
    (fun j => subset_convexHull ℝ _ ⟨j, rfl⟩) hval
  have hab := hf.absorb (i₁ := Sum.inr true) (i₂ := Sum.inr false)
    (c := u (v jmax) - u (v jmin)) (sub_pos.mpr hlt)
    (fun j => by simp [slackMatrix, h', g]) ⟨jmax, by simp [slackMatrix, h', g]⟩
    ⟨jmin, by simp [slackMatrix, h', g]⟩
  have hres : IsPSDFactorization (slackMatrix h v)
      (fun i => A (Sum.inl i) + (μ (Sum.inl i) / (u (v jmax) - u (v jmin))) •
        (A (Sum.inr true) + A (Sum.inr false))) B :=
    ⟨fun i => hab.1 _, hab.2.1, fun i j => hab.2.2 (Sum.inl i) j⟩
  simpa using hres.psdRank_le

/-- **Yannakakis' theorem, semidefinite case.** If the convex hull of finitely many points `v j`,
two of them distinct, is the set `{x | ∀ i, 0 ≤ h i x}`, its semidefinite extension complexity is
the PSD rank of the slack matrix. -/
theorem yannakakis_psd [FiniteDimensional ℝ E] [Finite J] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E)
    (hP : convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x}) (hne : ∃ j₁ j₂, v j₁ ≠ v j₂) :
    xcPSD (convexHull ℝ (Set.range v)) = psdRank (slackMatrix h v) := by
  apply le_antisymm
  · rw [yannakakis_sdp h v hP]
    exact sdpRank_le_psdRank _
  · refine psdRank_slackMatrix_le_xcPSD h v (fun i j => ?_) hne
    have hx : v j ∈ {x | ∀ i, 0 ≤ h i x} := hP ▸ subset_convexHull ℝ _ ⟨j, rfl⟩
    exact hx i

/-- **Linear and semidefinite extensions.** An extension with `r` inequalities is a PSD extension
of size `r`, by diagonal matrices: the semidefinite extension complexity is at most the extension
complexity. -/
theorem xcPSD_le_xc (S : Set E) : xcPSD S ≤ xc S := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨d, L, s, π, hs⟩ := xc_le_iff.mp hr
  have hext : IsPSDExtension S L (diagPencil s) π := by
    unfold IsPSDExtension
    rw [spectrahedron_diagPencil]
    exact hs
  exact xcPSD_le_iff.mpr ⟨d, L, _, π, hext⟩

end Proof

end Lemmata.ExtendedFormulations
