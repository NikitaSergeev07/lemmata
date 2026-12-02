module

public import Lemmata.ExtendedFormulations.Defs.Symmetric
public import Lemmata.ExtendedFormulations.Proof.Sandwich
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-!
# Symmetric formulations

Averaging over a finite group makes the left factor and the shift of an LP factorization
invariant once the matrix and the right factor are. So a symmetric LP formulation of a matrix is
the same as a symmetric LP factorization, and a symmetric extension of a set gives a symmetric
factorization of every invariant slack matrix. In a symmetric factorization the row of an index
`k` of the right factor is invariant under the stabilizer of `k`, whose index is at most the size
of the factorization. This gives the certificate of Braun and Pokutta against small symmetric
formulations.
-/

namespace Lemmata.ExtendedFormulations

variable {G I J κ E F : Type*} [Group G] [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
  [Module ℝ F]

section Matrix

variable [MulAction G I] [MulAction G J] [MulAction G κ]
variable {M : Matrix I J ℝ} {T : Matrix I κ ℝ} {U : Matrix κ J ℝ} {μ : I → ℝ}

/-- An invariant matrix, with the group element moved to the other side. -/
theorem IsInvariantMatrix.apply_smul (h : IsInvariantMatrix G M) (g : G) (i : I) (j : J) :
    M i (g • j) = M (g⁻¹ • i) j := by
  have := h g (g⁻¹ • i) j
  rwa [smul_inv_smul] at this

/-- The rows of an invariant matrix are invariant under the stabilizers of their indices. -/
theorem IsInvariantMatrix.apply_stabilizer (h : IsInvariantMatrix G M) (i : I) {g : G}
    (hg : g ∈ MulAction.stabilizer G i) (j : J) : M i (g • j) = M i j := by
  have := h g i j
  rwa [MulAction.mem_stabilizer_iff.mp hg] at this

/-- **Averaging.** If the matrix and the right factor of an LP factorization are invariant under
a finite group, then averaging the left factor and the shift over the group gives a symmetric
LP factorization with the same right factor. -/
theorem IsLPFactorization.average [Fintype G] [Fintype κ] (h : IsLPFactorization M T U μ)
    (hM : IsInvariantMatrix G M) (hU : IsInvariantMatrix G U) :
    IsSymmetricLPFactorization G M
      (fun i k => (Fintype.card G : ℝ)⁻¹ * ∑ g : G, T (g • i) (g • k)) U
      (fun i => (Fintype.card G : ℝ)⁻¹ * ∑ g : G, μ (g • i)) := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine ⟨⟨fun i k => ?_, h.2.1, fun i => ?_, fun i j => ?_⟩, fun a i k => ?_, hU,
    fun a i => ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr hG.le) (Finset.sum_nonneg fun g _ => h.1 _ _)
  · exact mul_nonneg (inv_nonneg.mpr hG.le) (Finset.sum_nonneg fun g _ => h.2.2.1 _)
  · have hg : ∀ g : G, ∑ k, T (g • i) (g • k) * U k j + μ (g • i) = M i j := by
      intro g
      have e : ∑ k, T (g • i) (g • k) * U k j = ∑ k, T (g • i) k * U k (g • j) := by
        rw [← Equiv.sum_comp (MulAction.toPerm g) fun k => T (g • i) k * U k (g • j)]
        exact Finset.sum_congr rfl fun k _ => by rw [MulAction.toPerm_apply, hU g k j]
      rw [e, ← h.2.2.2 (g • i) (g • j), hM g i j]
    have e2 : ∑ k, (Fintype.card G : ℝ)⁻¹ * (∑ g : G, T (g • i) (g • k)) * U k j +
        (Fintype.card G : ℝ)⁻¹ * ∑ g : G, μ (g • i) =
        (Fintype.card G : ℝ)⁻¹ * ∑ g : G, (∑ k, T (g • i) (g • k) * U k j + μ (g • i)) := by
      have e4 : ∑ k, (Fintype.card G : ℝ)⁻¹ * (∑ g : G, T (g • i) (g • k)) * U k j =
          (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ∑ k, T (g • i) (g • k) * U k j := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, Finset.sum_mul]
      rw [e4, Finset.sum_add_distrib, mul_add]
    have e3 : ∑ g : G, (∑ k, T (g • i) (g • k) * U k j + μ (g • i)) = ∑ _g : G, M i j :=
      Finset.sum_congr rfl fun g _ => hg g
    rw [e2, e3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hG.ne', one_mul]
  · change (Fintype.card G : ℝ)⁻¹ * ∑ g : G, T (g • a • i) (g • a • k) =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, T (g • i) (g • k)
    rw [← Equiv.sum_comp (Equiv.mulRight a) fun g : G => T (g • i) (g • k)]
    congr 1
    exact Finset.sum_congr rfl fun g _ => by rw [Equiv.coe_mulRight, mul_smul, mul_smul]
  · change (Fintype.card G : ℝ)⁻¹ * ∑ g : G, μ (g • a • i) =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, μ (g • i)
    rw [← Equiv.sum_comp (Equiv.mulRight a) fun g : G => μ (g • i)]
    congr 1
    exact Finset.sum_congr rfl fun g _ => by rw [Equiv.coe_mulRight, mul_smul]

/-- The matrix of a symmetric LP factorization is invariant. -/
theorem IsSymmetricLPFactorization.invariant [Fintype κ]
    (h : IsSymmetricLPFactorization G M T U μ) : IsInvariantMatrix G M := by
  intro g i j
  rw [h.1.2.2.2, h.1.2.2.2 i j, h.2.2.2 g i,
    ← Equiv.sum_comp (MulAction.toPerm g) fun k => T (g • i) k * U k (g • j)]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [MulAction.toPerm_apply, h.2.1 g i k, h.2.2.1 g k j]

end Matrix

/-- The action on coordinates, evaluated. -/
theorem coordAction_apply [MulAction G κ] (g : G) (y : κ → ℝ) (k : κ) :
    coordAction G κ g y k = y (g⁻¹ • k) := rfl

/-- An affine map commutes with a combination whose weights sum to one. -/
theorem affineMap_sum_smul {ι V W : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ᵃ[ℝ] W) (c : ι → ℝ) (x : ι → V)
    (hc : ∑ i, c i = 1) : f (∑ i, c i • x i) = ∑ i, c i • f (x i) := by
  have h : ∀ v, f v = f.linear v + f 0 := fun v => by
    have h0 := congrFun (AffineMap.decomp f) v
    simpa using h0
  have e : ∑ i, c i • f (x i) = ∑ i, c i • f.linear (x i) + ∑ i, c i • f 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [h (x i), smul_add]
  rw [h, map_sum, e, ← Finset.sum_smul, hc, one_smul]
  simp_rw [map_smul]

/-- An affine subspace contains the combinations of its points whose weights sum to one. -/
theorem affineSubspace_sum_smul_mem {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (L : AffineSubspace ℝ V) (c : ι → ℝ) (x : ι → V) (hc : ∑ i, c i = 1)
    (hx : ∀ i, x i ∈ L) : ∑ i, c i • x i ∈ L := by
  have h1 := affineCombination_mem_affineSpan (k := ℝ) hc x
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hc] at h1
  refine (affineSpan_le.mpr ?_ : affineSpan ℝ (Set.range x) ≤ L) h1
  rintro _ ⟨i, rfl⟩
  exact hx i

/-- **Equivariant sections.** Let a finite group act by affine maps on two spaces, let `Q` be a
convex set that is mapped into itself, and let `π` be an affine map that is compatible with the
actions on `Q`. Then every compatible family of points with preimages in `Q` has a compatible
family of preimages in `Q`. -/
theorem exists_equivariant_section [Fintype G] [MulAction G J] (Q : Set F) (hQ : Convex ℝ Q)
    (ρ : G →* (F ≃ᵃ[ℝ] F)) (η : G →* (E ≃ᵃ[ℝ] E)) (π : F →ᵃ[ℝ] E) (v : J → E)
    (hstable : ∀ g, ∀ x ∈ Q, ρ g x ∈ Q) (hπ : ∀ g, ∀ x ∈ Q, π (ρ g x) = η g (π x))
    (hv : ∀ (g : G) (j : J), v (g • j) = η g (v j)) (hpre : ∀ j, ∃ x ∈ Q, π x = v j) :
    ∃ p : J → F, (∀ j, p j ∈ Q) ∧ (∀ j, π (p j) = v j) ∧
      ∀ (g : G) (j : J), p (g • j) = ρ g (p j) := by
  choose u hu hπu using hpre
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hc : ∑ _g : G, (Fintype.card G : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hG.ne']
  refine ⟨fun j => ∑ g : G, (Fintype.card G : ℝ)⁻¹ • ρ g (u (g⁻¹ • j)), fun j => ?_, fun j => ?_,
    fun a j => ?_⟩
  · exact hQ.sum_mem (fun g _ => (inv_pos.mpr hG).le) hc fun g _ => hstable g _ (hu _)
  · rw [affineMap_sum_smul π _ _ hc]
    have e : ∀ g : G, π (ρ g (u (g⁻¹ • j))) = v j := fun g => by
      rw [hπ g _ (hu _), hπu, ← hv, smul_inv_smul]
    simp_rw [e]
    rw [← Finset.sum_smul, hc, one_smul]
  · have e1 := affineMap_sum_smul (ρ a).toAffineMap (fun _ : G => (Fintype.card G : ℝ)⁻¹)
      (fun g => ρ g (u (g⁻¹ • j))) hc
    change ∑ g : G, (Fintype.card G : ℝ)⁻¹ • ρ g (u (g⁻¹ • a • j)) =
      (ρ a).toAffineMap (∑ g : G, (Fintype.card G : ℝ)⁻¹ • ρ g (u (g⁻¹ • j)))
    rw [e1, ← Equiv.sum_comp (Equiv.mulLeft a)
      fun g : G => (Fintype.card G : ℝ)⁻¹ • ρ g (u (g⁻¹ • a • j))]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Equiv.coe_mulLeft, map_mul, mul_inv_rev, mul_smul, inv_smul_smul]
    rfl

/-- The polyhedron of a symmetric extension is mapped into itself. -/
theorem IsSymmetricExtension.polyhedron_stable [MulAction G κ] {P : Set E}
    {L : AffineSubspace ℝ F} {s : κ → F →ᵃ[ℝ] ℝ} {π : F →ᵃ[ℝ] E} {ρ : G →* (F ≃ᵃ[ℝ] F)}
    {η : G →* (E ≃ᵃ[ℝ] E)} (h : IsSymmetricExtension G P L s π ρ η) (g : G) (x : F)
    (hx : x ∈ polyhedron L s) : ρ g x ∈ polyhedron L s := by
  refine ⟨h.2.1 g x hx, fun k => ?_⟩
  have e := h.2.2.1 g (g⁻¹ • k) x hx
  rw [smul_inv_smul] at e
  rw [e]
  exact hx.2 _

/-- The value of an inequality of a symmetric extension at a moved point is the value of the
moved inequality at the point. -/
theorem IsSymmetricExtension.slack_smul [MulAction G κ] {P : Set E} {L : AffineSubspace ℝ F}
    {s : κ → F →ᵃ[ℝ] ℝ} {π : F →ᵃ[ℝ] E} {ρ : G →* (F ≃ᵃ[ℝ] F)} {η : G →* (E ≃ᵃ[ℝ] E)}
    (h : IsSymmetricExtension G P L s π ρ η) (g : G) (k : κ) {x : F}
    (hx : x ∈ polyhedron L s) : s k (ρ g x) = s (g⁻¹ • k) x := by
  have e := h.2.2.1 g (g⁻¹ • k) x hx
  rwa [smul_inv_smul] at e

/-- The set of a symmetric extension is mapped into itself by the group. -/
theorem IsSymmetricExtension.smul_mem [MulAction G κ] {P : Set E} {L : AffineSubspace ℝ F}
    {s : κ → F →ᵃ[ℝ] ℝ} {π : F →ᵃ[ℝ] E} {ρ : G →* (F ≃ᵃ[ℝ] F)} {η : G →* (E ≃ᵃ[ℝ] E)}
    (h : IsSymmetricExtension G P L s π ρ η) (g : G) {y : E} (hy : y ∈ P) : η g y ∈ P := by
  rw [← h.1] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨ρ g x, h.polyhedron_stable g x hx, h.2.2.2 g x hx⟩

/-- **Orbits and stabilizers.** In an action on a finite set, the stabilizer of a point has
index at most the number of points. -/
theorem stabilizer_index_le [MulAction G κ] [Fintype κ] (k : κ) :
    (MulAction.stabilizer G k).index ≤ Fintype.card κ := by
  rw [MulAction.index_stabilizer, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

/-- A sum of products is nonnegative if the first factor is nonnegative and constant on the
blocks of a partition and the second factor has nonnegative sums over the blocks. -/
theorem sum_mul_nonneg_of_blocks {β : Type*} [Fintype J] (u c : J → ℝ) (f : J → β)
    (hu : ∀ j, 0 ≤ u j) (hconst : ∀ j j', f j = f j' → u j = u j')
    (hsum : ∀ b, 0 ≤ ∑ j, (f ⁻¹' {b}).indicator c j) : 0 ≤ ∑ j, u j * c j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ.image f)
    fun j _ => Finset.mem_image_of_mem f (Finset.mem_univ j)]
  refine Finset.sum_nonneg fun b hb => ?_
  obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.mp hb
  have e : ∑ j ∈ Finset.univ.filter (fun j => f j = f j₀), u j * c j =
      u j₀ * ∑ j, (f ⁻¹' {f j₀}).indicator c j := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : f j = f j₀
    · rw [Set.indicator_of_mem (by simpa using h), hconst j j₀ h]
      simp [h]
    · rw [Set.indicator_of_notMem (by simpa using h)]
      simp [h]
  rw [e]
  exact mul_nonneg (hu j₀) (hsum _)

namespace Proof

variable [MulAction G I] [MulAction G J] [MulAction G κ]

/-- **From a symmetric formulation to a symmetric factorization.** A symmetric LP formulation
of `M` for a finite group gives a symmetric LP factorization of `M` whose right factor consists
of the slacks `s k (p j)` of the points. -/
theorem symmetric_formulation_factorization [Fintype G] [Fintype κ] (M : Matrix I J ℝ)
    (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) (p : J → F) (w : I → F →ᵃ[ℝ] ℝ)
    (ρ : G →* (F ≃ᵃ[ℝ] F)) (h : IsSymmetricLPFormulation G M L s p w ρ) :
    ∃ (T : Matrix I κ ℝ) (μ : I → ℝ),
      IsSymmetricLPFactorization G M T (fun k j => s k (p j)) μ := by
  obtain ⟨T, μ, hf⟩ := formulation_factorization M L s p w h.1
  have hU : IsInvariantMatrix G (fun k j => s k (p j) : Matrix κ J ℝ) := fun g k j => by
    change s (g • k) (p (g • j)) = s k (p j)
    rw [h.2.2.2.1 g j]
    exact h.2.2.1 g k _ (h.1.1 j)
  have hM : IsInvariantMatrix G M := fun g i j => by
    rw [← h.1.2.2 (g • i) (g • j), ← h.1.2.2 i j, h.2.2.2.1 g j]
    exact h.2.2.2.2 g i _ (h.1.1 j)
  exact ⟨_, _, hf.average hM hU⟩

/-- **From a symmetric factorization to a symmetric formulation.** A symmetric LP factorization
is a symmetric LP formulation over the nonnegative orthant, on which the group acts by permuting
the coordinates. -/
theorem symmetric_factorization_formulation [Fintype κ] (M : Matrix I J ℝ) (T : Matrix I κ ℝ)
    (U : Matrix κ J ℝ) (μ : I → ℝ) (h : IsSymmetricLPFactorization G M T U μ) :
    IsSymmetricLPFormulation G M ⊤ coord (fun j k => U k j)
      (fun i => affineForm (T i) (μ i)) (coordAction G κ) := by
  refine ⟨factorization_formulation M T U μ h.1, fun g x _ => AffineSubspace.mem_top ℝ _ _,
    fun g k x _ => ?_, fun g j => ?_, fun g i x _ => ?_⟩
  · rw [coord_apply, coord_apply, coordAction_apply, inv_smul_smul]
  · funext k
    rw [coordAction_apply]
    exact h.2.2.1.apply_smul g k j
  · rw [affineForm_apply, affineForm_apply, h.2.2.2 g i,
      ← Equiv.sum_comp (MulAction.toPerm g) fun k => T (g • i) k * coordAction G κ g x k]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MulAction.toPerm_apply, coordAction_apply, inv_smul_smul, h.2.1 g i k]

/-- **From a symmetric extension to a symmetric factorization.** Let the set `P` have a
symmetric extension for a finite group. For points `v j` of `P` and affine functions `h i` that
are nonnegative on `P`, both compatible with the action of the group, the slack matrix has a
symmetric LP factorization indexed by the inequalities of the extension. -/
theorem symmetric_extension_factorization [Fintype G] [Fintype κ] (P : Set E)
    (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) (π : F →ᵃ[ℝ] E) (ρ : G →* (F ≃ᵃ[ℝ] F))
    (η : G →* (E ≃ᵃ[ℝ] E)) (hext : IsSymmetricExtension G P L s π ρ η) (h : I → E →ᵃ[ℝ] ℝ)
    (v : J → E) (hv : ∀ j, v j ∈ P) (hh : ∀ i, ∀ x ∈ P, 0 ≤ h i x)
    (hvG : ∀ (g : G) (j : J), v (g • j) = η g (v j))
    (hhG : ∀ (g : G) (i : I), ∀ x ∈ P, h (g • i) (η g x) = h i x) :
    ∃ (T : Matrix I κ ℝ) (U : Matrix κ J ℝ) (μ : I → ℝ),
      IsSymmetricLPFactorization G (slackMatrix h v) T U μ := by
  have hpre : ∀ j, ∃ x ∈ polyhedron L s, π x = v j := fun j => by
    have hj := hv j
    rw [← hext.1] at hj
    exact hj
  obtain ⟨p, hp, hπp, hpG⟩ := exists_equivariant_section (polyhedron L s)
    (convex_polyhedron L s) ρ η π v (hext.polyhedron_stable) hext.2.2.2 hvG hpre
  have hP : ∀ x ∈ polyhedron L s, π x ∈ P := fun x hx => hext.1 ▸ Set.mem_image_of_mem π hx
  have hform : IsSymmetricLPFormulation G (slackMatrix h v) L s p (fun i => (h i).comp π) ρ :=
    ⟨⟨hp, fun i x hx => hh i _ (hP x hx), fun i j => by
        change h i (π (p j)) = h i (v j)
        rw [hπp j]⟩,
      hext.2.1, hext.2.2.1, hpG, fun g i x hx => by
        change h (g • i) (π (ρ g x)) = h i (π x)
        rw [hext.2.2.2 g x hx]
        exact hhG g i _ (hP x hx)⟩
  obtain ⟨T, μ, hf⟩ := symmetric_formulation_factorization _ L s p _ ρ hform
  exact ⟨T, _, μ, hf⟩

/-- **From a symmetric factorization to a symmetric extension.** Let `(T, U, μ)` be a symmetric
LP factorization of the slack matrix of points `v j` and affine functions `h i`, where the
functions are compatible with the action of the group. Then the extension of the set
`factorRelaxation h T μ` defined by the factorization is symmetric: the group acts on the lifted
space by its action on the space of the points and by permuting the coordinates. -/
theorem symmetric_factorization_extension [Fintype κ] (η : G →* (E ≃ᵃ[ℝ] E))
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E) (T : Matrix I κ ℝ) (U : Matrix κ J ℝ) (μ : I → ℝ)
    (hf : IsSymmetricLPFactorization G (slackMatrix h v) T U μ)
    (hhG : ∀ (g : G) (i : I) (x : E), h (g • i) (η g x) = h i x) :
    IsSymmetricExtension G (factorRelaxation h T μ) (zeroLocus (liftEq h T μ))
      (fun k => (coord k).comp (AffineMap.snd : (E × (κ → ℝ)) →ᵃ[ℝ] (κ → ℝ)))
      (AffineMap.fst : (E × (κ → ℝ)) →ᵃ[ℝ] E) (prodAction η (coordAction G κ)) η := by
  refine ⟨isExtension_factorRelaxation h T μ, fun g x hx => ?_, fun g k x _ => ?_,
    fun g x _ => rfl⟩
  · obtain ⟨x, y⟩ := x
    rw [mem_zeroLocus]
    intro i
    have hi := mem_zeroLocus.mp hx.1 (g⁻¹ • i)
    rw [liftEq_apply, sub_eq_zero] at hi
    change liftEq h T μ i (η g x, coordAction G κ g y) = 0
    rw [liftEq_apply, sub_eq_zero]
    have e1 : h i (η g x) = h (g⁻¹ • i) x := by
      have := hhG g (g⁻¹ • i) x
      rwa [smul_inv_smul] at this
    have e2 : μ (g⁻¹ • i) = μ i := by
      have := hf.2.2.2 g (g⁻¹ • i)
      rw [smul_inv_smul] at this
      exact this.symm
    rw [e1, hi, e2, ← Equiv.sum_comp (MulAction.toPerm g) fun k => T i k * coordAction G κ g y k]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MulAction.toPerm_apply, coordAction_apply, inv_smul_smul]
    have := hf.2.1 g (g⁻¹ • i) k
    rw [smul_inv_smul] at this
    rw [this]
  · obtain ⟨x, y⟩ := x
    change coordAction G κ g y (g • k) = y k
    rw [coordAction_apply, inv_smul_smul]

omit [MulAction G I] in
/-- **The certificate against symmetric factorizations.** Let `M = T U + μ 𝟙ᵀ` be an LP
factorization whose right factor is invariant under a group. Let `c` be a function on the
columns with sum one, and for every index `k` of the factorization let the columns be partitioned
into blocks that lie in orbits of the stabilizer of `k`, such that the sum of `c` over every
block is nonnegative. Then `M c` is entrywise nonnegative. -/
theorem symmetric_certificate_matrix [Fintype κ] [Fintype J] {β : Type*} (M : Matrix I J ℝ)
    (T : Matrix I κ ℝ) (U : Matrix κ J ℝ) (μ : I → ℝ) (hf : IsLPFactorization M T U μ)
    (hU : IsInvariantMatrix G U) (c : J → ℝ) (hc : ∑ j, c j = 1) (blocks : κ → J → β)
    (hblocks : ∀ k j j', blocks k j = blocks k j' →
      ∃ g ∈ MulAction.stabilizer G k, g • j = j')
    (hsum : ∀ k b, 0 ≤ ∑ j, (blocks k ⁻¹' {b}).indicator c j) (i : I) :
    0 ≤ ∑ j, M i j * c j := by
  have hk : ∀ k, 0 ≤ ∑ j, U k j * c j := fun k =>
    sum_mul_nonneg_of_blocks (U k) c (blocks k) (hf.2.1 k) (fun j j' hjj' => by
      obtain ⟨g, hg, rfl⟩ := hblocks k j j' hjj'
      exact (hU.apply_stabilizer k hg j).symm) (hsum k)
  have e : ∑ j, M i j * c j = ∑ k, T i k * ∑ j, U k j * c j + μ i := by
    have e1 : ∀ j, M i j * c j = ∑ k, T i k * (U k j * c j) + μ i * c j := fun j => by
      rw [hf.2.2.2 i j, add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_add_distrib, Finset.sum_comm,
      ← Finset.mul_sum, hc, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  rw [e]
  exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hf.1 i k) (hk k)) (hf.2.2.1 i)

/-- **The certificate against symmetric extensions.** Let the set `P` have a symmetric extension
for a finite group, and let `v j` be finitely many points of `P` that are permuted by the group.
Let `c` be a function on these points with sum one, and for every inequality `k` of the
extension let the points be partitioned into blocks that lie in orbits of the stabilizer of
`k`, such that the sum of `c` over every block is nonnegative. Then `∑ j, c j • v j ∈ P`. -/
theorem symmetric_certificate [Fintype G] [Fintype J] {β : Type*} (P : Set E)
    (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) (π : F →ᵃ[ℝ] E) (ρ : G →* (F ≃ᵃ[ℝ] F))
    (η : G →* (E ≃ᵃ[ℝ] E)) (hext : IsSymmetricExtension G P L s π ρ η) (v : J → E)
    (hv : ∀ j, v j ∈ P) (hvG : ∀ (g : G) (j : J), v (g • j) = η g (v j)) (c : J → ℝ)
    (hc : ∑ j, c j = 1) (blocks : κ → J → β)
    (hblocks : ∀ k j j', blocks k j = blocks k j' →
      ∃ g ∈ MulAction.stabilizer G k, g • j = j')
    (hsum : ∀ k b, 0 ≤ ∑ j, (blocks k ⁻¹' {b}).indicator c j) :
    ∑ j, c j • v j ∈ P := by
  have hpre : ∀ j, ∃ x ∈ polyhedron L s, π x = v j := fun j => by
    have hj := hv j
    rw [← hext.1] at hj
    exact hj
  obtain ⟨p, hp, hπp, hpG⟩ := exists_equivariant_section (polyhedron L s)
    (convex_polyhedron L s) ρ η π v (hext.polyhedron_stable) hext.2.2.2 hvG hpre
  have hx : ∑ j, c j • p j ∈ polyhedron L s := by
    refine ⟨affineSubspace_sum_smul_mem L c p hc fun j => (hp j).1, fun k => ?_⟩
    rw [affineMap_sum_smul (s k) c p hc]
    have h0 := sum_mul_nonneg_of_blocks (fun j => s k (p j)) c (blocks k) (fun j => (hp j).2 k)
      (fun j j' hjj' => by
        obtain ⟨g, hg, rfl⟩ := hblocks k j j' hjj'
        have e := hext.2.2.1 g k (p j) (hp j)
        rw [MulAction.mem_stabilizer_iff.mp hg] at e
        rw [hpG g j, e]) (hsum k)
    have e : ∑ j, c j • s k (p j) = ∑ j, s k (p j) * c j :=
      Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]
    rw [e]
    exact h0
  have e : π (∑ j, c j • p j) = ∑ j, c j • v j := by
    rw [affineMap_sum_smul π c p hc]
    exact Finset.sum_congr rfl fun j _ => by rw [hπp j]
  rw [← e, ← hext.1]
  exact Set.mem_image_of_mem π hx

end Proof

end Lemmata.ExtendedFormulations
