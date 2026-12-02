module

public import Lemmata.ExtendedFormulations.Main

@[expose] public section

/-!
# Knapsack polytopes

The 0-1 knapsack polytope and the unbounded knapsack polytope of a single inequality
`∑ v, a v * x v ≤ b`.
-/

namespace Lemmata.KnapsackXC

/-- The **0-1 knapsack polytope** of the weights `a` and the capacity `b`: the convex hull of the
0/1 vectors `x` with `∑ v, a v * x v ≤ b`. -/
def knapsackPolytope {V : Type*} [Fintype V] (a : V → ℝ) (b : ℝ) : Set (V → ℝ) :=
  convexHull ℝ {x | (∀ v, x v = 0 ∨ x v = 1) ∧ ∑ v, a v * x v ≤ b}

/-- The **unbounded knapsack polytope** of the weights `a` and the capacity `b`: the convex hull
of the vectors `x` of natural numbers with `∑ v, a v * x v ≤ b`. -/
def unboundedKnapsack {V : Type*} [Fintype V] (a : V → ℝ) (b : ℝ) : Set (V → ℝ) :=
  convexHull ℝ {x | (∀ v, ∃ k : ℕ, x v = k) ∧ ∑ v, a v * x v ≤ b}

end Lemmata.KnapsackXC
