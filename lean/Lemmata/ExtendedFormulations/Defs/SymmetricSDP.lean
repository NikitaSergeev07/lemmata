module

public import Lemmata.ExtendedFormulations.Defs.Symmetric
public import Lemmata.ExtendedFormulations.Defs.Problem

@[expose] public section

/-!
# Symmetric SDP formulations

A group `G` acts on the instances and the solutions of an optimization problem. An SDP
formulation of the problem is symmetric if `G` also acts on the space of the formulation by
affine maps and on the index set of its matrices, such that the matrix of a moved point is the
matrix of the point with rows and columns permuted, and the points and the functions are
compatible with the actions. This is the notion of Braun, Brown-Cohen, Huq, Pokutta,
Raghavendra, Roy, Weitz and Zink, who call it coordinate-symmetric.
-/

namespace Lemmata.ExtendedFormulations

variable {Inst Sol κ F : Type*} [AddCommGroup F] [Module ℝ F] [Fintype κ]

/-- A **symmetric SDP formulation of an optimization problem** for the group `G`, which acts on
the instances, on the solutions, on the index set `κ` of the matrices, and on the space by the
affine maps `ρ g`: an SDP formulation such that on the spectrahedron the maps `ρ g` stay in the
affine subspace and permute the rows and the columns of the matrix,
`P (ρ g x) (g • k) (g • l) = P x k l`, the points satisfy `p (g • t) = ρ g (p t)`, and the
functions of the instances that satisfy the soundness guarantee satisfy
`w (g • f) (ρ g x) = w f x`. -/
def IsSymmetricSDPFormulationOf (G : Type*) [Group G] [MulAction G Inst] [MulAction G Sol]
    [MulAction G κ] (τ : ℝ) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ) (L : AffineSubspace ℝ F)
    (P : F →ᵃ[ℝ] Matrix κ κ ℝ) (p : Sol → F) (w : Inst → F →ᵃ[ℝ] ℝ)
    (ρ : G →* (F ≃ᵃ[ℝ] F)) : Prop :=
  IsSDPFormulationOf τ val C Sd L P p w ∧
    (∀ g, ∀ x ∈ spectrahedron L P, ρ g x ∈ L) ∧
    (∀ (g : G) (k l : κ), ∀ x ∈ spectrahedron L P, P (ρ g x) (g • k) (g • l) = P x k l) ∧
    (∀ (g : G) (t : Sol), p (g • t) = ρ g (p t)) ∧
    ∀ (g : G) (f : Inst), IsSoundInstance τ val Sd f →
      ∀ x ∈ spectrahedron L P, w (g • f) (ρ g x) = w f x

end Lemmata.ExtendedFormulations
