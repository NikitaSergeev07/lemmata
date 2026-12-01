module

public import Lemmata.ExtendedFormulations.Defs.Rank
public import Mathlib.Data.Set.Prod
public import Mathlib.Data.Set.Lattice.Indexed

@[expose] public section

/-!
# Supports, rectangle covers and fooling sets

The combinatorial shadow of a nonnegative factorization: the supports of its rank-one terms are
rectangles that lie in the support of the matrix and cover it.
-/

namespace Lemmata.ExtendedFormulations

variable {I J κ : Type*}

/-- The **support** of a matrix: the set of positions of its nonzero entries. -/
def support (M : Matrix I J ℝ) : Set (I × J) :=
  {p | M p.1 p.2 ≠ 0}

/-- The rectangles `A k ×ˢ B k` form a **rectangle cover** of the set `S` of positions: every
rectangle lies in `S`, and together they cover `S`. -/
def IsRectangleCover (S : Set (I × J)) (A : κ → Set I) (B : κ → Set J) : Prop :=
  (∀ k, A k ×ˢ B k ⊆ S) ∧ S ⊆ ⋃ k, A k ×ˢ B k

/-- The **rectangle covering number** of a set `S` of positions: the least number of rectangles
in a rectangle cover of `S`, and `⊤` if there is no finite cover. -/
noncomputable def rectangleCoverNumber (S : Set (I × J)) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ∃ (A : Fin r → Set I) (B : Fin r → Set J), IsRectangleCover S A B), (r : ℕ∞)

/-- `F` is a **fooling set** for the set `S` of positions: it is contained in `S`, and for two
different positions `(i, j)` and `(i', j')` of `F`, one of `(i, j')` and `(i', j)` is not
in `S`. -/
def IsFoolingSet (S F : Set (I × J)) : Prop :=
  F ⊆ S ∧ ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p.1, q.2) ∉ S ∨ (q.1, p.2) ∉ S

end Lemmata.ExtendedFormulations
