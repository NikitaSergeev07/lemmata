module

public import Lemmata.ExtendedFormulations.Defs.Extension
public import Lemmata.ExtendedFormulations.Proof.Formulation
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Lattice

@[expose] public section

/-!
# Extensions and slack matrices

The two halves of Yannakakis' factorization theorem in the form for pairs: a set with an
extension of size `r` between the points `v j` and the set `{x | ∀ i, 0 ≤ h i x}` gives an LP
factorization of size `r` of the slack matrix, and an LP factorization of size `r` gives such a
set. For a polytope with two distinct points the shift of the factorization is absorbed.
-/

namespace Lemmata.ExtendedFormulations

variable {E F F' I J κ κ' ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup F'] [Module ℝ F']

theorem mem_zeroLocus {g : ι → F →ᵃ[ℝ] ℝ} {x : F} : x ∈ zeroLocus g ↔ ∀ i, g i x = 0 :=
  Iff.rfl

/-- A polyhedron is convex. -/
theorem convex_polyhedron (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) :
    Convex ℝ (polyhedron L s) := by
  have h : polyhedron L s = (L : Set F) ∩ ⋂ k, (s k) ⁻¹' Set.Ici 0 := by
    ext x
    simp [polyhedron]
  rw [h]
  exact L.convex.inter (convex_iInter fun k => (convex_Ici 0).affine_preimage (s k))

/-- A set with an extension is convex. -/
theorem IsExtension.convex {P : Set E} {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ}
    {π : F →ᵃ[ℝ] E} (h : IsExtension P L s π) : Convex ℝ P := by
  rw [← h]
  exact (convex_polyhedron L s).affine_image π

/-- An extension can be pulled back along a surjective affine map. -/
theorem IsExtension.comp_surjective {P : Set E} {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ}
    {π : F →ᵃ[ℝ] E} (h : IsExtension P L s π) (ψ : F' →ᵃ[ℝ] F) (hψ : Function.Surjective ψ) :
    IsExtension P (L.comap ψ) (fun k => (s k).comp ψ) (π.comp ψ) := by
  have hp : polyhedron (L.comap ψ) (fun k => (s k).comp ψ) = ψ ⁻¹' polyhedron L s := by
    ext x
    simp [polyhedron, AffineSubspace.mem_comap]
  unfold IsExtension at h ⊢
  rw [hp, AffineMap.coe_comp, Set.image_comp, Set.image_preimage_eq _ hψ, h]

/-- The inequalities of an extension can be reindexed along a surjection. -/
theorem IsExtension.reindex {P : Set E} {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ}
    {π : F →ᵃ[ℝ] E} (h : IsExtension P L s π) (e : κ' → κ) (he : Function.Surjective e) :
    IsExtension P L (fun k => s (e k)) π := by
  have hp : polyhedron L (fun k => s (e k)) = polyhedron L s := by
    ext x
    simp only [mem_polyhedron]
    exact and_congr_right fun _ => ⟨fun hx k => by obtain ⟨k', rfl⟩ := he k; exact hx k',
      fun hx k => hx _⟩
  unfold IsExtension at h ⊢
  rw [hp, h]

/-- Trivial inequalities `0 ≤ 1` can be added to an extension. -/
theorem IsExtension.pad {P : Set E} {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ}
    {π : F →ᵃ[ℝ] E} (h : IsExtension P L s π) :
    IsExtension (κ := κ ⊕ κ') P L (Sum.elim s fun _ => AffineMap.const ℝ F 1) π := by
  have hp : polyhedron L (Sum.elim s fun _ : κ' => AffineMap.const ℝ F (1 : ℝ)) =
      polyhedron L s := by
    ext x
    simp only [mem_polyhedron, Sum.forall, Sum.elim_inl, Sum.elim_inr, AffineMap.const_apply,
      zero_le_one, implies_true, and_true]
  unfold IsExtension at h ⊢
  rw [hp, h]

/-- An extension in a finite-dimensional space with finitely many inequalities gives an extension
in some `ℝ^d` with `r` inequalities, for every `r` at least the number of its inequalities. -/
theorem IsExtension.hasExtension [FiniteDimensional ℝ F] [Fintype κ] {P : Set E}
    {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ} {π : F →ᵃ[ℝ] E} (h : IsExtension P L s π)
    {r : ℕ} (hr : Fintype.card κ ≤ r) : HasExtension P r := by
  have hcard : Fintype.card (κ ⊕ Fin (r - Fintype.card κ)) = r := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let e : Fin r ≃ κ ⊕ Fin (r - Fintype.card κ) := (Fintype.equivFinOfCardEq hcard).symm
  let φ : F ≃ₗ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) := (Module.finBasis ℝ F).equivFun
  have h1 := (h.pad (κ' := Fin (r - Fintype.card κ))).reindex e e.surjective
  have h2 := h1.comp_surjective φ.symm.toAffineMap φ.symm.surjective
  exact ⟨_, _, _, _, h2⟩

/-- Extensions with more inequalities. -/
theorem HasExtension.mono {P : Set E} {r r' : ℕ} (h : HasExtension P r) (hr : r ≤ r') :
    HasExtension P r' := by
  obtain ⟨d, L, s, π, hs⟩ := h
  exact hs.hasExtension (by simpa using hr)

/-- The extension complexity is at most `r` exactly when there is an extension with `r`
inequalities. -/
theorem xc_le_iff {P : Set E} {r : ℕ} : xc P ≤ r ↔ HasExtension P r := by
  constructor
  · intro h
    by_contra hno
    have hlt : ∀ r' : ℕ, HasExtension P r' → ((r + 1 : ℕ) : ℕ∞) ≤ r' := by
      intro r' hr'
      by_contra hle
      have hle' : r' ≤ r := by
        have : ¬ (r + 1 ≤ r') := fun h' => hle (by exact_mod_cast h')
        omega
      exact hno (hr'.mono hle')
    have h1 : ((r + 1 : ℕ) : ℕ∞) ≤ xc P := le_iInf₂ hlt
    have h3 : r + 1 ≤ r := by exact_mod_cast h1.trans h
    omega
  · exact fun h => iInf₂_le r h

/-- An extension bounds the extension complexity by its number of inequalities. -/
theorem IsExtension.xc_le [FiniteDimensional ℝ F] [Fintype κ] {P : Set E}
    {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ} {π : F →ᵃ[ℝ] E} (h : IsExtension P L s π) :
    xc P ≤ Fintype.card κ :=
  xc_le_iff.mpr (h.hasExtension le_rfl)

/-- The extension complexity of the pair `(P, P)` is that of `P`. -/
theorem xcPair_self (P : Set E) : xcPair P P = xc P := by
  refine le_antisymm (iInf₂_le P ⟨subset_rfl, subset_rfl⟩) (le_iInf₂ fun K hK => ?_)
  rw [Set.Subset.antisymm hK.1 hK.2]

namespace Proof

/-- **From an extension to a factorization.** If the set `K` has an extension with inequalities
indexed by `κ`, contains the points `v j`, and the affine functions `h i` are nonnegative on it,
then the slack matrix of the points and the functions has an LP factorization indexed by `κ`. -/
theorem extension_factorization [Fintype κ] {K : Set E} {L : AffineSubspace ℝ F}
    {s : κ → F →ᵃ[ℝ] ℝ} {π : F →ᵃ[ℝ] E} (hK : IsExtension K L s π) (h : I → E →ᵃ[ℝ] ℝ)
    (v : J → E) (hv : ∀ j, v j ∈ K) (hh : ∀ i, ∀ x ∈ K, 0 ≤ h i x) :
    ∃ (T : Matrix I κ ℝ) (U : Matrix κ J ℝ) (μ : I → ℝ),
      IsLPFactorization (slackMatrix h v) T U μ := by
  have hlift : ∀ j, ∃ z ∈ polyhedron L s, π z = v j := fun j => by
    have := hv j
    rw [← hK] at this
    exact this
  choose z hz hπ using hlift
  have hform : IsLPFormulation (slackMatrix h v) L s z (fun i => (h i).comp π) :=
    ⟨hz, fun i x hx => hh i _ (hK ▸ Set.mem_image_of_mem π hx), fun i j => by
      simp [slackMatrix, hπ j]⟩
  obtain ⟨T, μ, hf⟩ := formulation_factorization _ L s z _ hform
  exact ⟨T, _, μ, hf⟩

end Proof

end Lemmata.ExtendedFormulations
