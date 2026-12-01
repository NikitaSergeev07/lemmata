module

public import Lemmata.ExtendedFormulations.Defs.Extension
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.GroupTheory.GroupAction.Basic

@[expose] public section

/-!
# Symmetric factorizations, formulations and extensions

A group `G` acts on the rows and the columns of a matrix. A factorization is symmetric if `G`
also acts on its index set and all three factors are invariant. A formulation or an extension is
symmetric if `G` acts on its space by affine maps and on its inequalities, such that the
inequalities are permuted and the points, the functions or the projection are compatible with
the actions.
-/

namespace Lemmata.ExtendedFormulations

variable {G I J κ E F : Type*} [Group G] [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
  [Module ℝ F]

/-- The matrix `M` is **invariant** under the group `G` acting on its rows and columns:
`M (g • i) (g • j) = M i j`. -/
def IsInvariantMatrix (G : Type*) [Group G] [MulAction G I] [MulAction G J]
    (M : Matrix I J ℝ) : Prop :=
  ∀ (g : G) (i : I) (j : J), M (g • i) (g • j) = M i j

/-- A **symmetric LP factorization** of `M` for the group `G`, which acts on the rows, the
columns and the index set of the factorization: an LP factorization `M = T U + μ 𝟙ᵀ` in which
`T`, `U` and `μ` are invariant under `G`. -/
def IsSymmetricLPFactorization (G : Type*) [Group G] [MulAction G I] [MulAction G J]
    [MulAction G κ] [Fintype κ] (M : Matrix I J ℝ) (T : Matrix I κ ℝ) (U : Matrix κ J ℝ)
    (μ : I → ℝ) : Prop :=
  IsLPFactorization M T U μ ∧ IsInvariantMatrix G T ∧ IsInvariantMatrix G U ∧
    ∀ (g : G) (i : I), μ (g • i) = μ i

/-- A **symmetric LP formulation** of `M` for the group `G`, which acts on the rows and the
columns of `M`, on the inequalities, and on the space by the affine maps `ρ g`: an LP
formulation such that on the polyhedron the maps `ρ g` stay in the affine subspace and permute
the inequalities, `s (g • k) (ρ g x) = s k x`, the points satisfy `p (g • j) = ρ g (p j)`, and
the functions satisfy `w (g • i) (ρ g x) = w i x`. -/
def IsSymmetricLPFormulation (G : Type*) [Group G] [MulAction G I] [MulAction G J]
    [MulAction G κ] (M : Matrix I J ℝ) (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ)
    (p : J → F) (w : I → F →ᵃ[ℝ] ℝ) (ρ : G →* (F ≃ᵃ[ℝ] F)) : Prop :=
  IsLPFormulation M L s p w ∧
    (∀ g, ∀ x ∈ polyhedron L s, ρ g x ∈ L) ∧
    (∀ (g : G) (k : κ), ∀ x ∈ polyhedron L s, s (g • k) (ρ g x) = s k x) ∧
    (∀ (g : G) (j : J), p (g • j) = ρ g (p j)) ∧
    ∀ (g : G) (i : I), ∀ x ∈ polyhedron L s, w (g • i) (ρ g x) = w i x

/-- A **symmetric extension** of the set `P` for the group `G`, which acts on the space of `P`
by the affine maps `η g`, on the space of the extension by the affine maps `ρ g`, and on the
inequalities: an extension such that on the polyhedron the maps `ρ g` stay in the affine
subspace and permute the inequalities, and the projection satisfies `π (ρ g x) = η g (π x)`. -/
def IsSymmetricExtension (G : Type*) [Group G] [MulAction G κ] (P : Set E)
    (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) (π : F →ᵃ[ℝ] E) (ρ : G →* (F ≃ᵃ[ℝ] F))
    (η : G →* (E ≃ᵃ[ℝ] E)) : Prop :=
  IsExtension P L s π ∧
    (∀ g, ∀ x ∈ polyhedron L s, ρ g x ∈ L) ∧
    (∀ (g : G) (k : κ), ∀ x ∈ polyhedron L s, s (g • k) (ρ g x) = s k x) ∧
    ∀ g, ∀ x ∈ polyhedron L s, π (ρ g x) = η g (π x)

/-- The action of `G` on `κ → ℝ` by permuting the coordinates: `(g • y) k = y (g⁻¹ • k)`. -/
def coordAction (G κ : Type*) [Group G] [MulAction G κ] : G →* ((κ → ℝ) ≃ᵃ[ℝ] (κ → ℝ)) where
  toFun g := (LinearEquiv.funCongrLeft ℝ ℝ (MulAction.toPerm g⁻¹)).toAffineEquiv
  map_one' := by
    ext y k
    simp
  map_mul' g h := by
    ext y k
    simp [mul_smul]

/-- The action on a product of two spaces, by two actions on the factors. -/
def prodAction (η : G →* (E ≃ᵃ[ℝ] E)) (ρ : G →* (F ≃ᵃ[ℝ] F)) :
    G →* ((E × F) ≃ᵃ[ℝ] (E × F)) where
  toFun g := (η g).prodCongr (ρ g)
  map_one' := by
    ext x <;> simp
  map_mul' g h := by
    ext x <;> simp

end Lemmata.ExtendedFormulations
