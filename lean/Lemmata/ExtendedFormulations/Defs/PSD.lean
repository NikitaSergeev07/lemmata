module

public import Lemmata.ExtendedFormulations.Defs.Extension
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# Semidefinite factorizations, formulations and extensions

The semidefinite counterparts of the notions of the linear side. A factorization writes the
entries of a matrix as traces of products of positive semidefinite matrices of a fixed size; a
spectrahedron replaces the inequalities of a polyhedron by one condition, that an affine function
with values in the symmetric matrices of that size is positive semidefinite. Sizes are sizes of
these matrices.
-/

namespace Lemmata.ExtendedFormulations

variable {E F I J κ : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [Fintype κ]

/-- `A` and `B` form a **PSD factorization** of `M`: the matrices `A i` and `B j` are positive
semidefinite and `M i j = tr (A i * B j)`. The size of the factorization is the size of these
matrices, the number of elements of `κ`. -/
def IsPSDFactorization (M : Matrix I J ℝ) (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ) : Prop :=
  (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧ ∀ i j, M i j = (A i * B j).trace

/-- `A`, `B` and the shift `μ` form an **SDP factorization** of `M`: the matrices `A i` and `B j`
are positive semidefinite, `μ` is nonnegative and `M i j = tr (A i * B j) + μ i`. The shift does
not count towards the size. -/
def IsSDPFactorization (M : Matrix I J ℝ) (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ)
    (μ : I → ℝ) : Prop :=
  (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧ (∀ i, 0 ≤ μ i) ∧
    ∀ i j, M i j = (A i * B j).trace + μ i

/-- The **PSD rank** of `M`: the least size of a PSD factorization of `M`, and `⊤` if there is
none. -/
noncomputable def psdRank (M : Matrix I J ℝ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ∃ (A : I → Matrix (Fin r) (Fin r) ℝ) (B : J → Matrix (Fin r) (Fin r) ℝ),
    IsPSDFactorization M A B), (r : ℕ∞)

/-- The **SDP rank** of `M`: the least size of an SDP factorization of `M`, and `⊤` if there is
none. -/
noncomputable def sdpRank (M : Matrix I J ℝ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ∃ (A : I → Matrix (Fin r) (Fin r) ℝ) (B : J → Matrix (Fin r) (Fin r) ℝ)
    (μ : I → ℝ), IsSDPFactorization M A B μ), (r : ℕ∞)

/-- The **spectrahedron** cut out of the affine subspace `L` by the condition that the matrix
`P x` is positive semidefinite, for an affine map `P` into the matrices indexed by `κ`. -/
def spectrahedron (L : AffineSubspace ℝ F) (P : F →ᵃ[ℝ] Matrix κ κ ℝ) : Set F :=
  {x | x ∈ L ∧ (P x).PosSemidef}

/-- An **SDP formulation** of the matrix `M`: the points `p j` lie in the spectrahedron
`spectrahedron L P`, the affine functions `w i` are nonnegative on it, and `w i (p j) = M i j`.
Its size is the size of the matrices `P x`, the number of elements of `κ`. -/
def IsSDPFormulation (M : Matrix I J ℝ) (L : AffineSubspace ℝ F) (P : F →ᵃ[ℝ] Matrix κ κ ℝ)
    (p : J → F) (w : I → F →ᵃ[ℝ] ℝ) : Prop :=
  (∀ j, p j ∈ spectrahedron L P) ∧ (∀ i, ∀ x ∈ spectrahedron L P, 0 ≤ w i x) ∧
    ∀ i j, w i (p j) = M i j

/-- The spectrahedron `spectrahedron L P` with the affine map `π` is a **PSD extension** of the
set `S`: the image of the spectrahedron under `π` is `S`. Its size is the number of elements
of `κ`. -/
def IsPSDExtension (S : Set E) (L : AffineSubspace ℝ F) (P : F →ᵃ[ℝ] Matrix κ κ ℝ)
    (π : F →ᵃ[ℝ] E) : Prop :=
  π '' spectrahedron L P = S

/-- The set `S` has a PSD extension of size `r`, in some `ℝ^d`. -/
def HasPSDExtension (S : Set E) (r : ℕ) : Prop :=
  ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ)) (P : (Fin d → ℝ) →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ)
    (π : (Fin d → ℝ) →ᵃ[ℝ] E), IsPSDExtension S L P π

/-- The **semidefinite extension complexity** of the set `S`: the least size of a PSD extension
of `S`, and `⊤` if `S` has no PSD extension. -/
noncomputable def xcPSD (S : Set E) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasPSDExtension S r), (r : ℕ∞)

/-- The **semidefinite extension complexity of a pair** `S ⊆ Q`: the least semidefinite extension
complexity of a set `K` with `S ⊆ K ⊆ Q`. -/
noncomputable def xcPSDPair (S Q : Set E) : ℕ∞ :=
  ⨅ (K : Set E) (_ : S ⊆ K ∧ K ⊆ Q), xcPSD K

/-- The affine function `X ↦ tr (C * X) + c₀` on the matrices indexed by `κ`. -/
def traceForm (C : Matrix κ κ ℝ) (c₀ : ℝ) : Matrix κ κ ℝ →ᵃ[ℝ] ℝ :=
  ((Matrix.traceLinearMap κ ℝ ℝ).comp (LinearMap.mulLeft ℝ C)).toAffineMap +
    AffineMap.const ℝ (Matrix κ κ ℝ) c₀

/-- The **semidefinite relaxation defined by a factorization**: the set of all `x` for which some
positive semidefinite `Y` satisfies `h i x = tr (A i * Y) + μ i` for all `i`. -/
def psdRelaxation (h : I → E →ᵃ[ℝ] ℝ) (A : I → Matrix κ κ ℝ) (μ : I → ℝ) : Set E :=
  {x | ∃ Y : Matrix κ κ ℝ, Y.PosSemidef ∧ ∀ i, h i x = (A i * Y).trace + μ i}

end Lemmata.ExtendedFormulations
