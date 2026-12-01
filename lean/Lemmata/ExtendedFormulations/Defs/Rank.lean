module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Nonnegative factorizations and ranks

A matrix is a function of a row index in `I` and a column index in `J`; neither index type has to
be finite. Factorizations go through a finite index type `κ`, and ranks count its elements. A rank
is `⊤` when no factorization exists, for instance for a matrix with a negative entry.
-/

namespace Lemmata.ExtendedFormulations

variable {I J κ : Type*} [Fintype κ]

/-- `T` and `U` form a **nonnegative factorization** of `M`: both are entrywise nonnegative and
`M = T U`, that is, `M i j = ∑ k, T i k * U k j`. The number of elements of `κ` is the size of the
factorization. -/
def IsNonnegFactorization (M : Matrix I J ℝ) (T : Matrix I κ ℝ) (U : Matrix κ J ℝ) : Prop :=
  (∀ i k, 0 ≤ T i k) ∧ (∀ k j, 0 ≤ U k j) ∧ ∀ i j, M i j = ∑ k, T i k * U k j

/-- `T`, `U` and the shift `μ` form an **LP factorization** of `M`: they are entrywise
nonnegative and `M = T U + μ 𝟙ᵀ`, that is, `M i j = ∑ k, T i k * U k j + μ i`. The shift adds the
same nonnegative number to all entries of a row and does not count towards the size. -/
def IsLPFactorization (M : Matrix I J ℝ) (T : Matrix I κ ℝ) (U : Matrix κ J ℝ)
    (μ : I → ℝ) : Prop :=
  (∀ i k, 0 ≤ T i k) ∧ (∀ k j, 0 ≤ U k j) ∧ (∀ i, 0 ≤ μ i) ∧
    ∀ i j, M i j = ∑ k, T i k * U k j + μ i

/-- The **nonnegative rank** of `M`: the least size of a nonnegative factorization of `M`, and
`⊤` if there is none. -/
noncomputable def nonnegRank (M : Matrix I J ℝ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ∃ (T : Matrix I (Fin r) ℝ) (U : Matrix (Fin r) J ℝ),
    IsNonnegFactorization M T U), (r : ℕ∞)

/-- The **LP rank** of `M`: the least size of an LP factorization of `M`, and `⊤` if there is
none. -/
noncomputable def lpRank (M : Matrix I J ℝ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ∃ (T : Matrix I (Fin r) ℝ) (U : Matrix (Fin r) J ℝ) (μ : I → ℝ),
    IsLPFactorization M T U μ), (r : ℕ∞)

end Lemmata.ExtendedFormulations
