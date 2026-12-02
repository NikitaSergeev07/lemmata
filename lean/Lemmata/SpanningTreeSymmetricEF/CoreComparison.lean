module

public import Lemmata.SpanningTreeSymmetricEF.Models

@[expose] public section

/-!
# Symmetric LPs and the symmetric extensions of the core

The entry `extended-formulations-core` defines symmetric extensions with an action of the group
on the inequalities: the group permutes them. A `SymmetricLP` of this entry has no such action;
the group only maps the feasible set to itself. Every symmetric extension of the core, for the
symmetric group and its action on the edge space, is a `SymmetricLP` with the same inequalities.
Conversely, by the normal form of this entry, a `SymmetricLP` with a feasible point has the same
image as a symmetric extension of the core on a subset of its inequalities. So both notions give
the same sizes.
-/

namespace Lemmata.SpanningTreeSymmetricEF

open Lemmata.ExtendedFormulations (polyhedron IsExtension IsSymmetricExtension edgeAction
  spanningTreePolytope)

noncomputable section

variable {n : ℕ} {E J : Type*} [AddCommGroup E] [Module ℝ E]

/-- The image of an LP presentation is the image of the polyhedron of the core under the
projection. -/
theorem lpImage_eq_image {F : Type*} [AddCommGroup F] [Module ℝ F] (Q : AffineSubspace ℝ E)
    (a : J → E →ᵃ[ℝ] ℝ) (p : E →ᵃ[ℝ] F) : SignedLift.lpImage Q a p = p '' polyhedron Q a := by
  ext x
  constructor
  · rintro ⟨z, hz, hs, rfl⟩
    exact ⟨z, ⟨hz, hs⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hs⟩, rfl⟩
    exact ⟨z, hz, hs, rfl⟩

variable [Fintype J]

/-- A symmetric extension in the sense of the core, for the symmetric group and its action on
the edge space, as a symmetric LP of this entry: the action on the inequalities is forgotten. -/
def SymmetricLP.ofExtension [MulAction (Equiv.Perm (Fin n)) J] {P : Set (Sym2 (Fin n) → ℝ)}
    {Q : AffineSubspace ℝ E} {s : J → E →ᵃ[ℝ] ℝ} {π : E →ᵃ[ℝ] (Sym2 (Fin n) → ℝ)}
    {ρ : Equiv.Perm (Fin n) →* (E ≃ᵃ[ℝ] E)}
    (h : IsSymmetricExtension (Equiv.Perm (Fin n)) P Q s π ρ (edgeAction (Fin n))) :
    SymmetricLP n E J where
  slice := Q
  slack := s
  project := π
  action := ρ
  stable := fun g z hz => h.polyhedron_stable g z hz
  covariant := fun g z hz => h.2.2.2 g z hz

/-- The image of the symmetric LP of a symmetric extension is the set that is extended. -/
theorem SymmetricLP.ofExtension_image [MulAction (Equiv.Perm (Fin n)) J]
    {P : Set (Sym2 (Fin n) → ℝ)} {Q : AffineSubspace ℝ E} {s : J → E →ᵃ[ℝ] ℝ}
    {π : E →ᵃ[ℝ] (Sym2 (Fin n) → ℝ)} {ρ : Equiv.Perm (Fin n) →* (E ≃ᵃ[ℝ] E)}
    (h : IsSymmetricExtension (Equiv.Perm (Fin n)) P Q s π ρ (edgeAction (Fin n))) :
    (SymmetricLP.ofExtension h).image = P :=
  (lpImage_eq_image Q s π).trans h.1

/-- A symmetric LP is exact if and only if it is an extension of the spanning tree polytope in
the sense of the core. -/
theorem SymmetricLP.exact_iff_isExtension (L : SymmetricLP n E J) :
    L.Exact ↔ IsExtension (spanningTreePolytope (Fin n)) L.slice L.slack L.project := by
  unfold SymmetricLP.Exact SymmetricLP.image IsExtension
  rw [lpImage_eq_image]

/-- **The normal form in terms of the core.** A symmetric LP with a feasible point has the same
image as a symmetric extension in the sense of the core, whose inequalities are indexed by a
subset of the inequalities of the LP. -/
theorem SymmetricLP.exists_symmetric_extension (L : SymmetricLP n E J) (hne : L.image.Nonempty) :
    ∃ (rows : Finset J) (_ : MulAction (Equiv.Perm (Fin n)) rows)
      (Q : AffineSubspace ℝ (E × (rows → ℝ))) (s : rows → (E × (rows → ℝ)) →ᵃ[ℝ] ℝ)
      (π : (E × (rows → ℝ)) →ᵃ[ℝ] (Sym2 (Fin n) → ℝ))
      (ρ : Equiv.Perm (Fin n) →* ((E × (rows → ℝ)) ≃ᵃ[ℝ] (E × (rows → ℝ)))),
      IsSymmetricExtension (Equiv.Perm (Fin n)) L.image Q s π ρ (edgeAction (Fin n)) := by
  obtain ⟨x, z, hz, hs, -⟩ := hne
  obtain ⟨d⟩ := PolyhedralNormalForm.normalForm_exists L.slice L.slack L.project L.action
    ⟨z, hz, hs⟩ L.stable L.covariant
  let act : MulAction (Equiv.Perm (Fin n)) d.rows := MulAction.compHom d.rows d.rowAction
  refine ⟨d.rows, act, d.slice, PolyhedralNormalForm.coordinateSlack, d.projection,
    d.symmetry.rho, ?_, fun g y hy => d.symmetry.slice g y hy.1,
    fun g k y _ => d.symmetry.slacks g k y, fun g y _ => d.symmetry.projection g y⟩
  change d.projection '' polyhedron d.slice PolyhedralNormalForm.coordinateSlack = L.image
  rw [← lpImage_eq_image, d.image_eq]
  rfl

end

end Lemmata.SpanningTreeSymmetricEF
