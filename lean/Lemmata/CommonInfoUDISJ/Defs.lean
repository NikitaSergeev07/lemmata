module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Common information and unique disjointness: definitions

The squared Hellinger distance of two distributions on a finite type, and the condition under
which the common information of matrices with the pattern of unique disjointness is bounded: a
fair coin for every element of the ground set, and the event that no element lies in the row set
when its coin shows heads and none lies in the column set when its coin shows tails.
-/

namespace Lemmata.CommonInfoUDISJ

/-- The **squared Hellinger distance** `1 - ∑ √(μ k * ν k)` of two distributions `μ` and `ν` on a
finite type. -/
noncomputable def hellingerSq {K : Type*} [Fintype K] (μ ν : K → ℝ) : ℝ :=
  1 - ∑ k, √(μ k * ν k)

/-- The **condition of unique disjointness**. Its values are the sets `c` of the elements whose
coin shows heads. Given the row set `a` and the column set `b`, the weight of `c` is one if no
element of `a` shows heads and no element of `b` shows tails, and zero otherwise. -/
def udisjCondition (α : Type*) [DecidableEq α] : Finset α → Matrix (Finset α) (Finset α) ℝ :=
  fun c a b => if Disjoint a c ∧ b ⊆ c then 1 else 0

/-- The **cube** `[-1, 1]^n`. -/
def cube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, |x i| ≤ 1}

/-- The **unit cube** `[0, 1]^n`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

end Lemmata.CommonInfoUDISJ
