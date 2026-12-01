module

public import Lemmata.ExtendedFormulations.Proof.Extension

@[expose] public section

/-!
# The factorization theorem for pairs, and Yannakakis' theorem

An LP factorization of the slack matrix of points `v j` and functions `h i` defines a set between
the convex hull of the points and `{x | ∀ i, 0 ≤ h i x}`, with an extension of the size of the
factorization. Together with the converse this computes the extension complexity of the pair as
the LP rank of the slack matrix. For a polytope with two distinct points, it equals the
nonnegative rank.
-/

namespace Lemmata.ExtendedFormulations

variable {E I J κ : Type*} [AddCommGroup E] [Module ℝ E]

theorem liftEq_apply [Fintype κ] (h : I → E →ᵃ[ℝ] ℝ) (T : Matrix I κ ℝ) (μ : I → ℝ) (i : I)
    (x : E) (y : κ → ℝ) : liftEq h T μ i (x, y) = h i x - (∑ k, T i k * y k + μ i) := by
  simp [liftEq, affineForm_apply]

/-- The relaxation of a factorization is the image of a polyhedron in `E × ℝ^κ` with one
inequality `0 ≤ y k` for each `k`, under the projection to `E`. -/
theorem isExtension_factorRelaxation [Fintype κ] (h : I → E →ᵃ[ℝ] ℝ) (T : Matrix I κ ℝ)
    (μ : I → ℝ) :
    IsExtension (factorRelaxation h T μ) (zeroLocus (liftEq h T μ))
      (fun k => (coord k).comp (AffineMap.snd : (E × (κ → ℝ)) →ᵃ[ℝ] (κ → ℝ)))
      (AffineMap.fst : (E × (κ → ℝ)) →ᵃ[ℝ] E) := by
  ext x
  simp only [Set.mem_image, mem_polyhedron, mem_zeroLocus, Prod.exists, liftEq_apply,
    AffineMap.coe_comp, Function.comp_apply, AffineMap.coe_snd, AffineMap.coe_fst, coord_apply,
    factorRelaxation, sub_eq_zero]
  constructor
  · rintro ⟨x', y, ⟨hy, hy0⟩, rfl⟩
    exact ⟨y, hy0, hy⟩
  · rintro ⟨y, hy0, hy⟩
    exact ⟨x, y, ⟨hy, hy0⟩, rfl⟩

namespace Proof

/-- **From a factorization to an extension.** An LP factorization `(T, U, μ)` of the slack matrix
of the points `v j` and the functions `h i` defines the set `factorRelaxation h T μ`. It contains
all points `v j`, all functions `h i` are nonnegative on it, and it has an extension with one
inequality for each index of the factorization. -/
theorem factorization_extension [Fintype κ] [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ)
    (v : J → E) (T : Matrix I κ ℝ) (U : Matrix κ J ℝ) (μ : I → ℝ)
    (hf : IsLPFactorization (slackMatrix h v) T U μ) :
    (∀ j, v j ∈ factorRelaxation h T μ) ∧ (∀ x ∈ factorRelaxation h T μ, ∀ i, 0 ≤ h i x) ∧
      HasExtension (factorRelaxation h T μ) (Fintype.card κ) := by
  refine ⟨fun j => ⟨fun k => U k j, fun k => hf.2.1 k j, fun i => hf.2.2.2 i j⟩, ?_,
    (isExtension_factorRelaxation h T μ).hasExtension le_rfl⟩
  rintro x ⟨y, hy0, hy⟩ i
  rw [hy i]
  exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hf.1 i k) (hy0 k)) (hf.2.2.1 i)

/-- **The factorization theorem for pairs.** For points `v j` and affine functions `h i` in a
finite-dimensional space, the extension complexity of the pair formed by the convex hull of the
points and the set `{x | ∀ i, 0 ≤ h i x}` is the LP rank of the slack matrix. -/
theorem sandwich [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E) :
    xcPair (convexHull ℝ (Set.range v)) {x | ∀ i, 0 ≤ h i x} = lpRank (slackMatrix h v) := by
  apply le_antisymm
  · refine enat_le_of_forall_nat fun r hr => ?_
    obtain ⟨T, U, μ, hf⟩ := lpRank_le_iff.mp hr
    obtain ⟨hv, hh, hext⟩ := factorization_extension h v T U μ hf
    obtain ⟨d, L, s, π, hs⟩ := id hext
    have hsub : convexHull ℝ (Set.range v) ⊆ factorRelaxation h T μ :=
      convexHull_min (by rintro _ ⟨j, rfl⟩; exact hv j) hs.convex
    refine (iInf₂_le (factorRelaxation h T μ) ⟨hsub, fun x hx => hh x hx⟩).trans ?_
    simpa using xc_le_iff.mpr hext
  · refine le_iInf₂ fun K hK => enat_le_of_forall_nat fun r hr => ?_
    obtain ⟨d, L, s, π, hs⟩ := xc_le_iff.mp hr
    obtain ⟨T, U, μ, hf⟩ := extension_factorization hs h v
      (fun j => hK.1 (subset_convexHull ℝ _ ⟨j, rfl⟩)) (fun i x hx => hK.2 hx i)
    simpa using hf.lpRank_le

/-- **Yannakakis' theorem, with the LP rank.** If the convex hull of the points `v j` is the set
`{x | ∀ i, 0 ≤ h i x}`, its extension complexity is the LP rank of the slack matrix. -/
theorem yannakakis_lp [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E)
    (hP : convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x}) :
    xc (convexHull ℝ (Set.range v)) = lpRank (slackMatrix h v) := by
  rw [← sandwich h v, ← hP, xcPair_self]

/-- **The lower bound from a slack matrix, with the LP rank.** If the set `K` contains the points
`v j` and the affine functions `h i` are nonnegative on it, then the LP rank of the slack matrix
is at most the extension complexity of `K`. -/
theorem lpRank_slackMatrix_le_xc {K : Set E} (h : I → E →ᵃ[ℝ] ℝ) (v : J → E)
    (hv : ∀ j, v j ∈ K) (hh : ∀ i, ∀ x ∈ K, 0 ≤ h i x) :
    lpRank (slackMatrix h v) ≤ xc K := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨d, L, s, π, hs⟩ := xc_le_iff.mp hr
  obtain ⟨T, U, μ, hf⟩ := extension_factorization hs h v hv hh
  simpa using hf.lpRank_le

/-- **The lower bound from a slack matrix.** For finitely many points `v j`, two of them
distinct, and affine functions `h i` that are nonnegative at these points, the nonnegative rank
of the slack matrix is at most the extension complexity of the convex hull of the points. -/
theorem nonnegRank_slackMatrix_le_xc [Finite J] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E)
    (hh : ∀ i j, 0 ≤ h i (v j)) (hne : ∃ j₁ j₂, v j₁ ≠ v j₂) :
    nonnegRank (slackMatrix h v) ≤ xc (convexHull ℝ (Set.range v)) := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨d, L, s, π, hs⟩ := xc_le_iff.mp hr
  obtain ⟨j₁, j₂, hj⟩ := hne
  -- a linear functional that is not constant on the points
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
  -- the two inequalities `u ≤ max` and `min ≤ u`, added to the system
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
  obtain ⟨T, U, μ, hf⟩ := extension_factorization hs h' v
    (fun j => subset_convexHull ℝ _ ⟨j, rfl⟩) hval
  have hab := hf.absorb (i₁ := Sum.inr true) (i₂ := Sum.inr false)
    (c := u (v jmax) - u (v jmin)) (sub_pos.mpr hlt)
    (fun j => by simp [slackMatrix, h', g]) ⟨jmax, by simp [slackMatrix, h', g]⟩
    ⟨jmin, by simp [slackMatrix, h', g]⟩
  have hres : IsNonnegFactorization (slackMatrix h v)
      (fun i k => T (Sum.inl i) k + μ (Sum.inl i) *
        ((T (Sum.inr true) k + T (Sum.inr false) k) / (u (v jmax) - u (v jmin)))) U :=
    ⟨fun i k => hab.1 _ k, hab.2.1, fun i j => hab.2.2 (Sum.inl i) j⟩
  simpa using hres.nonnegRank_le

/-- **Yannakakis' theorem.** If the convex hull of finitely many points `v j`, two of them
distinct, is the set `{x | ∀ i, 0 ≤ h i x}`, its extension complexity is the nonnegative rank of
the slack matrix. -/
theorem yannakakis_polytope [FiniteDimensional ℝ E] [Finite J] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E)
    (hP : convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x}) (hne : ∃ j₁ j₂, v j₁ ≠ v j₂) :
    xc (convexHull ℝ (Set.range v)) = nonnegRank (slackMatrix h v) := by
  apply le_antisymm
  · rw [yannakakis_lp h v hP]
    exact lpRank_le_nonnegRank _
  · refine nonnegRank_slackMatrix_le_xc h v (fun i j => ?_) hne
    have hx : v j ∈ {x | ∀ i, 0 ≤ h i x} := hP ▸ subset_convexHull ℝ _ ⟨j, rfl⟩
    exact hx i

end Proof

end Lemmata.ExtendedFormulations
