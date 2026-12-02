module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-!
# Information-theoretic approximations of the nonnegative rank: definitions

The condition that the row set and the column set are disjoint, the disjointness matrix, tensor
powers of matrices and the entropy mass of a nonnegative vector.
-/

namespace Lemmata.InfoNonnegRank

/-- The **condition of disjointness**: the event that the row set `a` and the column set `b`
are disjoint. It has one value, with weight one at the disjoint pairs and zero elsewhere. -/
def disjointCondition (α : Type*) [DecidableEq α] : Unit → Matrix (Finset α) (Finset α) ℝ :=
  fun _ a b => if Disjoint a b then 1 else 0

/-- The **disjointness matrix**: rows and columns are the subsets of the ground set, and the
entry is `1` at the disjoint pairs and `0` elsewhere. -/
def disjMatrix (α : Type*) [DecidableEq α] : Matrix (Finset α) (Finset α) ℝ :=
  fun a b => if Disjoint a b then 1 else 0

/-- The **`n`-th tensor power** of a matrix: rows and columns are the `n`-tuples of rows and
columns, and the entry is the product of the entries of the components. -/
def tensorPower {I J : Type*} (M : Matrix I J ℝ) (n : ℕ) : Matrix (Fin n → I) (Fin n → J) ℝ :=
  fun a b => ∏ i, M (a i) (b i)

/-- The **entropy mass** of a nonnegative vector: the entropy of the normalized vector times the
total mass, `∑ -x i log (x i) + (∑ x i) log (∑ x i)`. -/
noncomputable def entropyMass {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (x i) - Real.negMulLog (∑ i, x i)

end Lemmata.InfoNonnegRank
