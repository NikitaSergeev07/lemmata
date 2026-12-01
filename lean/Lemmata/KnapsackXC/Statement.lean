module

public import Lemmata.KnapsackXC.Defs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

/-!
# Statements

The claims of the entry, as propositions about the knapsack polytopes of `Defs.lean`, the
correlation polytope of the entry `exponential-lower-bounds-polytopes` and the extension
complexity of the entry `extended-formulations-core`. The proofs are in `Main.lean`.
-/

namespace Lemmata.KnapsackXC

open Lemmata.ExtendedFormulations Lemmata.XCLowerBounds

universe u v

/-- **Weights without integer relations.** For every `m` there are `m` positive real numbers
such that the only integer combination that vanishes is the trivial one. With such weights, an
integer solution of the weighted sum of `m` equations with integer coefficients solves every
equation. -/
def AggregationWeights : Prop :=
  ∀ m : ℕ, ∃ w : Fin m → ℝ, (∀ c, 0 < w c) ∧
    ∀ d : Fin m → ℤ, ∑ c, w c * d c = 0 → ∀ c, d c = 0

/-- **The knapsack inequality is valid** for the 0-1 knapsack polytope and for the unbounded
knapsack polytope. So the points of the polytope where it is tight form a face. -/
def KnapsackValid : Prop :=
  ∀ {V : Type u} [Fintype V] (a : V → ℝ) (b : ℝ),
    (∀ x ∈ knapsackPolytope a b, ∑ v, a v * x v ≤ b) ∧
      ∀ x ∈ unboundedKnapsack a b, ∑ v, a v * x v ≤ b

/-- **A face of a knapsack polytope that projects onto the correlation polytope.** For every
`n ≥ 1` there are positive weights `a` and a positive capacity `b` for `(3 n ^ 2 + n) / 2` items
and a linear map `π` such that `π` maps the face `∑ v, a v * x v = b` of the 0-1 knapsack
polytope onto the correlation polytope of an `n`-element set, and likewise the face of the
unbounded knapsack polytope. -/
def KnapsackFaceCor : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ (V : Type) (_ : Fintype V) (a : V → ℝ) (b : ℝ)
    (π : (V → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
    2 * Fintype.card V = 3 * n ^ 2 + n ∧ (∀ v, 0 < a v) ∧ 0 < b ∧
      π '' (knapsackPolytope a b ∩ {x | ∑ v, a v * x v = b}) = corPolytope (Fin n) ∧
      π '' (unboundedKnapsack a b ∩ {x | ∑ v, a v * x v = b}) = corPolytope (Fin n)

/-- **Adding items.** If the weights `a'` extend the weights `a` along an embedding of the items
and are nonnegative, the extension complexity of the knapsack polytope of `a` is at most that of
`a'`, for the same capacity, in the 0-1 case and in the unbounded case. -/
def XcKnapsackMono : Prop :=
  ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] (f : V ↪ W) (a : V → ℝ) (a' : W → ℝ)
    (b : ℝ), (∀ v, a' (f v) = a v) → (∀ w, 0 ≤ a' w) →
      xc (knapsackPolytope a b) ≤ xc (knapsackPolytope a' b) ∧
        xc (unboundedKnapsack a b) ≤ xc (unboundedKnapsack a' b)

/-- **0-1 knapsack polytopes.** For every `N ≥ 2` there is a 0-1 knapsack polytope with `N`
items, positive weights and positive capacity whose extension complexity is at least
`(3/2) ^ ⌊√(N/2)⌋`. -/
def XcKnapsack : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ (a : Fin N → ℝ) (b : ℝ), (∀ i, 0 < a i) ∧ 0 < b ∧
    ∀ k : ℕ, (k : ℝ) < (3 / 2) ^ Nat.sqrt (N / 2) → (k : ℕ∞) < xc (knapsackPolytope a b)

/-- **Unbounded knapsack polytopes.** For every `N ≥ 2` there is an unbounded knapsack polytope
with `N` items, positive weights and positive capacity whose extension complexity is at least
`(3/2) ^ ⌊√(N/2)⌋`. -/
def XcUnboundedKnapsack : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ (a : Fin N → ℝ) (b : ℝ), (∀ i, 0 < a i) ∧ 0 < b ∧
    ∀ k : ℕ, (k : ℝ) < (3 / 2) ^ Nat.sqrt (N / 2) → (k : ℕ∞) < xc (unboundedKnapsack a b)

end Lemmata.KnapsackXC
