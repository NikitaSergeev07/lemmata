module

public import Lemmata.PlanarSteinerXC.Polyhedral
public import Lemmata.ExtendedFormulations.Main

/-!
# Agreement with the core

The extension complexity of this entry is the extension complexity of the entry
`extended-formulations-core`. An LP extension here lives in some `ℝ^d` and lists finitely many
affine equations; an extension there is cut out of an affine subspace of some `ℝ^d`. The
equations define an affine subspace, and conversely a nonempty affine subspace is the image of
some `ℝ^e` under an affine map, along which the inequalities and the projection are pulled back.
-/

@[expose] public section

set_option autoImplicit false

namespace Lemmata.PlanarSteinerXC

open Set

variable {ι : Type*}

/-- An LP extension of this entry is an extension in the sense of the core. -/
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

/-- An extension in the sense of the core gives an LP extension of this entry with the same
number of inequalities. -/
theorem nonempty_lpExtension_of_hasExtension {P : Set (ι → ℝ)} {m : ℕ}
    (h : ExtendedFormulations.HasExtension P m) : Nonempty (LPExtension P m) := by
  obtain ⟨d, L, s, π, hext⟩ := h
  unfold ExtendedFormulations.IsExtension at hext
  by_cases hL : (L : Set (Fin d → ℝ)).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hL
    -- a parametrization of the affine subspace by a basis of its direction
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
  · -- the affine subspace is empty, so `P` is empty
    have hP : P = ∅ := by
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

/-- **Agreement with the core.** The extension complexity of this entry is the extension
complexity of the core. -/
theorem xc_eq_core (P : Set (ι → ℝ)) : xc P = ExtendedFormulations.xc P := by
  refine le_antisymm ?_ ?_
  · refine ExtendedFormulations.enat_le_of_forall_nat fun r hr => ?_
    obtain ⟨E⟩ := nonempty_lpExtension_of_hasExtension (ExtendedFormulations.xc_le_iff.mp hr)
    exact xc_le_of_extension E
  · refine le_iInf₂ fun m hm => ?_
    obtain ⟨E⟩ := hm
    exact ExtendedFormulations.xc_le_iff.mpr (hasExtension_of_lpExtension E)

end Lemmata.PlanarSteinerXC
