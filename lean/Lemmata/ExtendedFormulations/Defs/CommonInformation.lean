module

public import Lemmata.ExtendedFormulations.Defs.Information
public import Lemmata.ExtendedFormulations.Defs.Rank

@[expose] public section

/-!
# Seeds and common information

A nonnegative matrix `M` with finitely many rows and columns induces a distribution of a random
row `A` and a random column `B`. A nonnegative factorization `M = T U` adds a third random
variable `Π`, the index of the rank-one term, such that `A` and `B` are independent given `Π`:
it is a *seed*. A *condition* is a finite family of nonnegative weight matrices `ω z`; it stands
for a random variable or an event whose conditional probability given the row `a` and the column
`b` is `ω z a b`. The information of a seed given a condition is the conditional mutual
information of `(A, B)` and `Π`, and the common information of `M` is its infimum over all seeds.
-/

namespace Lemmata.ExtendedFormulations

variable {I J K Λ : Type*}

/-- The weight of the point `(z, a, b, π)` under the condition `ω` and the factorization
`(T, U)`: the product `ω z a b * (T a π * U π b)`. -/
def seedWeight (ω : Λ → Matrix I J ℝ) (T : Matrix I K ℝ) (U : Matrix K J ℝ)
    (x : Λ × I × J × K) : ℝ :=
  ω x.1 x.2.1 x.2.2.1 * (T x.2.1 x.2.2.2 * U x.2.2.2 x.2.2.1)

variable [Fintype I] [Fintype J] [Fintype Λ]

/-- The **seed distribution** of a factorization `(T, U)` under a condition `ω`: the distribution
on the points `(z, a, b, π)` proportional to `ω z a b * (T a π * U π b)`. Its coordinates are the
condition `Z`, the row `A`, the column `B` and the seed `Π`. -/
noncomputable def seedLaw [Fintype K] (ω : Λ → Matrix I J ℝ) (T : Matrix I K ℝ)
    (U : Matrix K J ℝ) (x : Λ × I × J × K) : ℝ :=
  seedWeight ω T U x / ∑ y, seedWeight ω T U y

/-- The **information of a seed** given a condition: the conditional mutual information
`I[A, B; Π | Z]` under the seed distribution. -/
noncomputable def seedInfo [Fintype K] (ω : Λ → Matrix I J ℝ) (T : Matrix I K ℝ)
    (U : Matrix K J ℝ) : ℝ :=
  condMutualInfo (seedLaw ω T U) (fun x => (x.2.1, x.2.2.1)) (fun x => x.2.2.2) fun x => x.1

/-- The **common information** of the matrix `M` given the condition `ω`: the infimum of the
information of the seeds, over all nonnegative factorizations of `M`. -/
noncomputable def commonInfoGiven (M : Matrix I J ℝ) (ω : Λ → Matrix I J ℝ) : ℝ :=
  sInf {v | ∃ (k : ℕ) (T : Matrix I (Fin k) ℝ) (U : Matrix (Fin k) J ℝ),
    IsNonnegFactorization M T U ∧ seedInfo ω T U = v}

omit [Fintype I] [Fintype J] [Fintype Λ] in
/-- The trivial condition: one value, with weight one everywhere. -/
def trivialCondition : Unit → Matrix I J ℝ :=
  fun _ _ _ => 1

omit [Fintype Λ] in
/-- The **common information** of the matrix `M`: the common information given the trivial
condition. -/
noncomputable def commonInfo (M : Matrix I J ℝ) : ℝ :=
  commonInfoGiven M trivialCondition

omit [Fintype Λ] in
/-- The **induced distribution** of the matrix `M`: the pair `(a, b)` has probability
`M a b / ∑ M`. -/
noncomputable def inducedLaw (M : Matrix I J ℝ) (x : I × J) : ℝ :=
  M x.1 x.2 / ∑ a, ∑ b, M a b

omit [Fintype I] [Fintype J] [Fintype Λ] in
/-- The **entropy mass** of a nonnegative vector: the entropy of the normalized vector times the
total mass, `∑ -x i log (x i) + (∑ x i) log (∑ x i)`. -/
noncomputable def entropyMass {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (x i) - Real.negMulLog (∑ i, x i)

end Lemmata.ExtendedFormulations
