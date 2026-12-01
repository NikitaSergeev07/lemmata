module

public import Lemmata.ExtendedFormulations.Defs.Rank
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# Polyhedra and LP formulations of a matrix

A polyhedron is cut out of an affine subspace by finitely many affine inequalities; the equations
of the subspace are free, and only the inequalities count. An LP formulation of a matrix realizes
its columns by points of a polyhedron and its rows by affine functions that are nonnegative on
the polyhedron.
-/

namespace Lemmata.ExtendedFormulations

variable {I J κ F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The **polyhedron** cut out of the affine subspace `L` by the inequalities `0 ≤ s k x`. -/
def polyhedron (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) : Set F :=
  {x | x ∈ L ∧ ∀ k, 0 ≤ s k x}

/-- An **LP formulation** of the matrix `M`: the points `p j` lie in the polyhedron
`polyhedron L s`, the affine functions `w i` are nonnegative on it, and `w i (p j) = M i j`. Its
size is the number of inequalities, the number of elements of `κ`. -/
def IsLPFormulation (M : Matrix I J ℝ) (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ)
    (p : J → F) (w : I → F →ᵃ[ℝ] ℝ) : Prop :=
  (∀ j, p j ∈ polyhedron L s) ∧ (∀ i, ∀ x ∈ polyhedron L s, 0 ≤ w i x) ∧
    ∀ i j, w i (p j) = M i j

/-- The `k`-th coordinate, as an affine function on `κ → ℝ`. -/
def coord (k : κ) : (κ → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj k : (κ → ℝ) →ₗ[ℝ] ℝ).toAffineMap

/-- The affine function `x ↦ ∑ k, c k * x k + c₀` on `κ → ℝ`. -/
def affineForm [Fintype κ] (c : κ → ℝ) (c₀ : ℝ) : (κ → ℝ) →ᵃ[ℝ] ℝ :=
  (∑ k, c k • (LinearMap.proj k : (κ → ℝ) →ₗ[ℝ] ℝ)).toAffineMap + AffineMap.const ℝ (κ → ℝ) c₀

end Lemmata.ExtendedFormulations
