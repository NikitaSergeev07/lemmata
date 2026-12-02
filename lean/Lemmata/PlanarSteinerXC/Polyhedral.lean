module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Extension complexity

The extension complexity `xc P` is that of the entry `extended-formulations-core`. An
*LP extension* of a set `P ⊆ ℝ^ι` with `m` inequalities is a polyhedron
`{y ∈ ℝ^d | g(y) = 0 for finitely many affine g, ℓ_j(y) ≥ 0 for j < m}` together with an affine
map whose image is exactly `P`. Equations are free; only inequalities are counted. This is the
bundled form of an extension that the proofs of this entry transform, and `xc P ≤ m` exactly when
`P` has an LP extension with `m` inequalities.

We prove the two monotonicity properties used throughout: affine images and intersections with
affine hyperplanes cannot increase `xc`. We also prove the face lemma for convex hulls.
-/

@[expose] public section

set_option autoImplicit false

namespace Lemmata.PlanarSteinerXC

open Set

/-- An LP extension of `P ⊆ ℝ^ι` with `m` inequalities: finitely many affine equations (free),
`m` affine inequalities `ℓ_j(y) ≥ 0` on `ℝ^dim`, and an affine map onto `P`. -/
structure LPExtension.{u} {ι : Type u} (P : Set (ι → ℝ)) (m : ℕ) : Type u where
  /-- Dimension of the auxiliary space. -/
  dim : ℕ
  /-- Affine equations `g(y) = 0`; they are not counted. -/
  eqns : List ((Fin dim → ℝ) →ᵃ[ℝ] ℝ)
  /-- The `m` affine inequalities `ℓ_j(y) ≥ 0`. -/
  ineqs : Fin m → (Fin dim → ℝ) →ᵃ[ℝ] ℝ
  /-- The affine projection. -/
  proj : (Fin dim → ℝ) →ᵃ[ℝ] (ι → ℝ)
  /-- The projection of the polyhedron is exactly `P`. -/
  image_eq : proj '' {y | (∀ g ∈ eqns, g y = 0) ∧ ∀ j, 0 ≤ ineqs j y} = P

/-- Linear extension complexity: the extension complexity of the entry
`extended-formulations-core`, the fewest inequalities of a polyhedron (equations free) that has
`P` as an affine image; `⊤` if no such polyhedron exists. -/
noncomputable abbrev xc {ι : Type*} (P : Set (ι → ℝ)) : ℕ∞ :=
  ExtendedFormulations.xc P

variable {ι κ : Type*}

/-- An LP extension is an extension in the sense of the core: the equations cut out an affine
subspace. -/
theorem hasExtension_of_lpExtension {P : Set (ι → ℝ)} {m : ℕ} (E : LPExtension P m) :
    ExtendedFormulations.HasExtension P m := by
  refine ⟨E.dim, ExtendedFormulations.zeroLocus fun i : Fin E.eqns.length => E.eqns.get i,
    E.ineqs, E.proj, ?_⟩
  have e : ExtendedFormulations.polyhedron
      (ExtendedFormulations.zeroLocus fun i : Fin E.eqns.length => E.eqns.get i) E.ineqs =
      {y | (∀ g ∈ E.eqns, g y = 0) ∧ ∀ j, 0 ≤ E.ineqs j y} := by
    ext y
    rw [ExtendedFormulations.mem_polyhedron, ExtendedFormulations.mem_zeroLocus]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun g hg => ?_, h2⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem hg
      exact h1 i
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => h1 _ (List.get_mem _ _), h2⟩
  unfold ExtendedFormulations.IsExtension
  rw [e]
  exact E.image_eq

/-- An extension in the sense of the core gives an LP extension with the same number of
inequalities: a nonempty affine subspace is parametrized by a point and a basis of its
direction, and the empty one is described by an inconsistent equation. -/
theorem nonempty_lpExtension_of_hasExtension {P : Set (ι → ℝ)} {m : ℕ}
    (h : ExtendedFormulations.HasExtension P m) : Nonempty (LPExtension P m) := by
  obtain ⟨d, L, s, π, hext⟩ := h
  unfold ExtendedFormulations.IsExtension at hext
  by_cases hL : (L : Set (Fin d → ℝ)).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hL
    let b := Module.finBasis ℝ L.direction
    let lin : (Fin (Module.finrank ℝ L.direction) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      ∑ i, (LinearMap.proj i : (Fin (Module.finrank ℝ L.direction) → ℝ) →ₗ[ℝ] ℝ).smulRight
        (b i : Fin d → ℝ)
    have hlin : ∀ c, lin c = ∑ i, c i • (b i : Fin d → ℝ) := fun c => by
      simp [lin, LinearMap.sum_apply]
    let φ : (Fin (Module.finrank ℝ L.direction) → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
      lin.toAffineMap + AffineMap.const ℝ _ p₀
    have hφ : ∀ c, φ c = lin c + p₀ := fun c => rfl
    have hmem : ∀ c, φ c ∈ L := by
      intro c
      rw [hφ, hlin]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2) hp₀
    have hsurj : ∀ x ∈ L, ∃ c, φ c = x := by
      intro x hx
      have hdir : x - p₀ ∈ L.direction := AffineSubspace.vsub_mem_direction hx hp₀
      refine ⟨fun i => b.repr ⟨x - p₀, hdir⟩ i, ?_⟩
      have h1 := congrArg Subtype.val (b.sum_repr ⟨x - p₀, hdir⟩)
      rw [Submodule.coe_sum] at h1
      simp only [Submodule.coe_smul] at h1
      rw [hφ, hlin, h1]
      simp
    refine ⟨{
      dim := Module.finrank ℝ L.direction
      eqns := []
      ineqs := fun j => (s j).comp φ
      proj := π.comp φ
      image_eq := ?_ }⟩
    rw [← hext]
    ext x
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and, AffineMap.coe_comp,
      Function.comp_apply, mem_image, mem_ofPred_eq, ExtendedFormulations.mem_polyhedron]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨φ c, ⟨hmem c, hc⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hs⟩, rfl⟩
      obtain ⟨c, rfl⟩ := hsurj y hy
      exact ⟨c, hs, rfl⟩
  · have hP : P = ∅ := by
      rw [← hext, Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
      intro y hy
      exact hL ⟨y, ((ExtendedFormulations.mem_polyhedron).mp hy).1⟩
    refine ⟨{
      dim := 0
      eqns := [AffineMap.const ℝ _ 1]
      ineqs := fun _ => AffineMap.const ℝ _ 0
      proj := AffineMap.const ℝ _ 0
      image_eq := ?_ }⟩
    rw [hP]
    ext x
    simp

/-- **The extension complexity through LP extensions.** The extension complexity of `P` is at
most `m` exactly when `P` has an LP extension with `m` inequalities. -/
theorem xc_le_iff {P : Set (ι → ℝ)} {m : ℕ} : xc P ≤ m ↔ Nonempty (LPExtension P m) :=
  ⟨fun h => nonempty_lpExtension_of_hasExtension (ExtendedFormulations.xc_le_iff.mp h),
    fun ⟨E⟩ => ExtendedFormulations.xc_le_iff.mpr (hasExtension_of_lpExtension E)⟩

theorem xc_le_of_extension {P : Set (ι → ℝ)} {m : ℕ} (E : LPExtension P m) : xc P ≤ m :=
  xc_le_iff.mpr ⟨E⟩

/-- To compare extension complexities it suffices to transform extensions. -/
theorem xc_le_xc_of {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (h : ∀ m, LPExtension P m → Nonempty (LPExtension Q m)) : xc Q ≤ xc P := by
  refine ExtendedFormulations.enat_le_of_forall_nat fun m hm => ?_
  obtain ⟨E⟩ := xc_le_iff.mp hm
  obtain ⟨E'⟩ := h m E
  exact xc_le_of_extension E'

/-- Affine images cannot increase extension complexity. -/
theorem xc_image_le (f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)) (P : Set (ι → ℝ)) : xc (f '' P) ≤ xc P :=
  ExtendedFormulations.xc_image f P

theorem xc_le_of_image_eq (f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)) {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (h : f '' P = Q) : xc Q ≤ xc P :=
  h ▸ xc_image_le f P

/-- Intersecting with an affine hyperplane cannot increase extension complexity
(the hyperplane is added as a free equation). -/
theorem xc_inter_hyperplane_le (c : (ι → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ) (P : Set (ι → ℝ)) :
    xc (P ∩ {x | c x = δ}) ≤ xc P := by
  refine xc_le_xc_of fun m E => ⟨?_⟩
  obtain ⟨d, eqns, ineqs, proj, rfl⟩ := E
  let g : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    c.toAffineMap.comp proj - AffineMap.const ℝ (Fin d → ℝ) δ
  have hg : ∀ y, g y = c (proj y) - δ := fun y => by
    simp [g]
  exact
    { dim := d
      eqns := g :: eqns
      ineqs := ineqs
      proj := proj
      image_eq := by
        ext x
        simp only [List.mem_cons, forall_eq_or_imp, mem_image, mem_ofPred_eq, mem_inter_iff, hg,
          sub_eq_zero]
        constructor
        · rintro ⟨y, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
          exact ⟨⟨y, ⟨h2, h3⟩, rfl⟩, h1⟩
        · rintro ⟨⟨y, ⟨h2, h3⟩, rfl⟩, h1⟩
          exact ⟨y, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ }

/-- A linear functional on `ℝ^ι` that sums the coordinates in a finite set. -/
noncomputable def sumOver (B : Finset ι) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i ∈ B, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum]

@[simp] theorem sumOver_apply (B : Finset ι) (x : ι → ℝ) : sumOver B x = ∑ i ∈ B, x i := rfl

/-! ### Faces of convex hulls -/

/-- If `c ≤ δ` on `X`, then the hyperplane section `{c = δ}` of `conv X` is the convex hull of the
points of `X` on that hyperplane. -/
theorem convexHull_inter_hyperplane_of_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (c : E →ₗ[ℝ] ℝ) (δ : ℝ) (hX : ∀ x ∈ X, c x ≤ δ) :
    convexHull ℝ X ∩ {x | c x = δ} = convexHull ℝ (X ∩ {x | c x = δ}) := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hx, hcx⟩
    rw [convexHull_eq] at hx
    obtain ⟨κ, t, w, z, hw0, hw1, hz, rfl⟩ := hx
    simp only [mem_ofPred_eq] at hcx
    have hsum : t.centerMass w z = ∑ i ∈ t, w i • z i := Finset.centerMass_eq_of_sum_1 _ _ hw1
    -- the slack `δ - c (z i)` vanishes wherever the weight is positive
    have hslack : ∑ i ∈ t, w i * (δ - c (z i)) = 0 := by
      have : c (t.centerMass w z) = ∑ i ∈ t, w i * c (z i) := by
        rw [hsum, map_sum]; simp [map_smul, smul_eq_mul]
      rw [hcx] at this
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
      mul_nonneg (hw0 i hi) (sub_nonneg.mpr (hX _ (hz i hi))))).mp hslack
    rw [← Finset.centerMass_filter_ne_zero]
    apply Finset.centerMass_mem_convexHull
    · intro i hi
      exact hw0 i (Finset.mem_filter.mp hi).1
    · rw [Finset.sum_filter_ne_zero, hw1]; exact one_pos
    · intro i hi
      obtain ⟨hit, hwi⟩ := Finset.mem_filter.mp hi
      refine ⟨hz i hit, ?_⟩
      have := hterm i hit
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hwi
      · simp only [mem_ofPred_eq]; linarith
  · apply subset_inter
    · exact convexHull_mono inter_subset_left
    · apply convexHull_min inter_subset_right
      intro a ha b hb s t hs ht hst
      simp only [mem_ofPred_eq] at ha hb ⊢
      rw [map_add, map_smul, map_smul, ha, hb, smul_eq_mul, smul_eq_mul, ← add_mul, hst, one_mul]

/-- The `≥` version of `convexHull_inter_hyperplane_of_le`. -/
theorem convexHull_inter_hyperplane_of_ge {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (c : E →ₗ[ℝ] ℝ) (δ : ℝ) (hX : ∀ x ∈ X, δ ≤ c x) :
    convexHull ℝ X ∩ {x | c x = δ} = convexHull ℝ (X ∩ {x | c x = δ}) := by
  have h := convexHull_inter_hyperplane_of_le (X := X) (-c) (-δ)
    (fun x hx => by simpa using hX x hx)
  have hs : {x | (-c) x = -δ} = {x | c x = δ} := by
    ext x; simp [neg_inj]
  rwa [hs] at h

/-- The image of a convex hull under an affine map is the convex hull of the image. -/
theorem image_convexHull_eq {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (f : E →ᵃ[ℝ] F) (X : Set E) :
    f '' convexHull ℝ X = convexHull ℝ (f '' X) :=
  f.image_convexHull X

end Lemmata.PlanarSteinerXC
