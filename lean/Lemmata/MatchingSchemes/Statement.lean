module

public import Lemmata.MatchingSchemes.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# The matching problem has no fully polynomial-size relaxation scheme: statements

The statements of the entry, as propositions. Entropies and mutual information are in nats.
-/

namespace Lemmata.MatchingSchemes

open Lemmata.ExtendedFormulations

universe u v

/-- **Mutual information and square roots.** The mutual information of the two coordinates of a
distribution on a product is at least the sum of the squared differences of the square roots of
the joint probabilities and of the products of the marginal probabilities. -/
def MutualInfoSqrt : Prop :=
  ∀ {X : Type u} {K : Type v} [Fintype X] [Fintype K] (P : X × K → ℝ), IsDistribution P →
    ∑ x, ∑ k, (√(P (x, k)) - √(law P Prod.fst x * law P Prod.snd k)) ^ 2 ≤
      mutualInfo P Prod.fst Prod.snd

/-- **Triples with two common elements.** A family of three-element subsets of a set with
`k ≥ 6` elements in which any two members have at least two common elements has at most `k - 2`
members. -/
def TwoIntersectingTriples : Prop :=
  ∀ {P : Type u} [Fintype P] [DecidableEq P], 6 ≤ Fintype.card P → ∀ F : Finset (Finset P),
    (∀ s ∈ F, s.card = 3) → (∀ s ∈ F, ∀ s' ∈ F, s' ≠ s → 2 ≤ (s ∩ s').card) →
      F.card ≤ Fintype.card P - 2

/-- **Parity of the crossing edges.** A set of vertices is crossed by an odd number of edges of a
perfect matching exactly when it has an odd number of elements. -/
def CrossingParity : Prop :=
  ∀ {V : Type u} [DecidableEq V] (μ : V → V), IsPerfectMatching μ → ∀ U : Finset V,
    (Odd (crossing μ U) ↔ Odd U.card)

/-- **The slack of an odd set.** A perfect matching has at most `(|U| - 1) / 2` edges inside a
set `U` of odd size, and the slack of the guarantee `(|U| - 1 + ε) / 2` depends only on the
number of crossing edges: it is `(|δ(U) ∩ M| - 1 + ε) / 2`. -/
def MatchingSlackEntries : Prop :=
  ∀ {V : Type u} [DecidableEq V] (ε : ℝ) (μ : V → V), IsPerfectMatching μ → ∀ U : Finset V,
    Odd U.card →
      insideEdges μ U ≤ ((U.card : ℝ) - 1) / 2 ∧
        ((U.card : ℝ) - 1 + ε) / 2 - insideEdges μ U = ((crossing μ U : ℝ) - 1 + ε) / 2

/-- **The nonnegative rank of the slack matrix.** For every `0 ≤ ε < 1` there are a constant
`c > 0` and a number `n₀` such that for every set `V` of vertices with an even number
`n ≥ n₀` of elements the slack matrix `S^{+ε}` has nonnegative rank at least `2 ^ (c n)`. -/
def MatchingSlackRank : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
    ∀ (V : Type u) [Fintype V] [DecidableEq V], Even (Fintype.card V) → n₀ ≤ Fintype.card V →
      ∀ k : ℕ, (k : ℝ) < 2 ^ (c * Fintype.card V) → (k : ℕ∞) < nonnegRank (matchingSlack V ε)

/-- **The formulation complexity of `Matching*_ε`, lower bound.** For every `0 ≤ ε < 1` there
are a constant `c > 0` and a number `n₀` such that for every set `V` of vertices with an even
number `n ≥ n₀` of elements every LP formulation of `Matching*_ε` has at least `2 ^ (c n) - 1`
inequalities. -/
def MatchingOddSetsLower : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
    ∀ (V : Type u) [Fintype V] [DecidableEq V], Even (Fintype.card V) → n₀ ≤ Fintype.card V →
      ∀ k : ℕ, (k : ℝ) + 1 < 2 ^ (c * Fintype.card V) → (k : ℕ∞) < fcMatchingOddSets V ε

/-- **The formulation complexity of `Matching*_ε`, upper bound.** For `ε ≥ 0` the problem
`Matching*_ε` on `n` vertices has an LP formulation with at most `2 ^ n` inequalities. -/
def MatchingOddSetsUpper : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (ε : ℝ), 0 ≤ ε →
    fcMatchingOddSets V ε ≤ 2 ^ Fintype.card V

end Lemmata.MatchingSchemes
