module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Finite probability spaces and information

A finite probability space is a finite type with a probability distribution, a nonnegative
function of total mass one. Random variables are functions on it. Entropy is measured in nats.
The entropy of a random variable is the entropy of its law, and conditional entropy, mutual
information and conditional mutual information are combinations of entropies of tuples.
-/

namespace Lemmata.ExtendedFormulations

variable {Ω α β γ : Type*}

/-- A **probability distribution** on a finite type: a nonnegative function with sum one. -/
def IsDistribution [Fintype Ω] (P : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ P ω) ∧ ∑ ω, P ω = 1

/-- The **entropy** of a function `p` on a finite type, in nats: `∑ a, -p a * log (p a)`, with
`0 * log 0 = 0`. -/
noncomputable def entropy [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, Real.negMulLog (p a)

/-- The **law** of the random variable `X` under `P`: the value at `a` is the total mass of the
points `ω` with `X ω = a`. -/
noncomputable def law [Fintype Ω] (P : Ω → ℝ) (X : Ω → α) (a : α) : ℝ :=
  ∑ ω, (X ⁻¹' {a}).indicator P ω

/-- The **conditional entropy** `H[X | Z] = H[X, Z] - H[Z]`. -/
noncomputable def condEntropy [Fintype Ω] [Fintype α] [Fintype γ] (P : Ω → ℝ) (X : Ω → α)
    (Z : Ω → γ) : ℝ :=
  entropy (law P fun ω => (X ω, Z ω)) - entropy (law P Z)

/-- The **mutual information** `I[X; Y] = H[X] + H[Y] - H[X, Y]`. -/
noncomputable def mutualInfo [Fintype Ω] [Fintype α] [Fintype β] (P : Ω → ℝ) (X : Ω → α)
    (Y : Ω → β) : ℝ :=
  entropy (law P X) + entropy (law P Y) - entropy (law P fun ω => (X ω, Y ω))

/-- The **conditional mutual information**
`I[X; Y | Z] = H[X, Z] + H[Y, Z] - H[X, Y, Z] - H[Z]`. -/
noncomputable def condMutualInfo [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] (P : Ω → ℝ)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  entropy (law P fun ω => (X ω, Z ω)) + entropy (law P fun ω => (Y ω, Z ω)) -
    entropy (law P fun ω => (X ω, Y ω, Z ω)) - entropy (law P Z)

/-- The distribution `P` **conditioned on the event** `E`: the restriction of `P` to `E`, divided
by the mass of `E`. It is zero if `E` has mass zero. -/
noncomputable def condOn [Fintype Ω] (P : Ω → ℝ) (E : Set Ω) (ω : Ω) : ℝ :=
  E.indicator P ω / ∑ ω', E.indicator P ω'

end Lemmata.ExtendedFormulations
