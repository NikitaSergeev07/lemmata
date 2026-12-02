module

public import Lemmata.MatchingSchemes.PerfectMatching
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

/-- **The matching number.** The matching number of a graph on finitely many vertices is the
largest value of the objective function of the graph over all matchings, and it is attained. -/
def MatchingNumberSpec : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    (∀ μ : V → V, IsMatching μ → matchingValue G μ ≤ matchingNumber G) ∧
      ∃ μ : V → V, IsMatching μ ∧ matchingValue G μ = matchingNumber G

/-- **The problem on odd sets is a subproblem.** For `0 ≤ ε < 1` and an even number `n` of
vertices, every LP formulation of the matching problem with approximation factor `1 - ε / n`
gives one of `Matching*_ε` of the same size. -/
def MatchingOddSetsSubproblem : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (ε : ℝ), 0 ≤ ε → ε < 1 →
    Even (Fintype.card V) → 0 < Fintype.card V →
      fcMatchingOddSets V ε ≤ fcMatching V (1 - ε / Fintype.card V)

/-- **The formulation complexity of the matching problem.** For every `0 ≤ ε < 1` there are a
constant `c > 0` and a number `n₀` such that for every set `V` of vertices with an even number
`n ≥ n₀` of elements every LP formulation of the matching problem with approximation factor
`1 - ε / n` has at least `2 ^ (c n) - 1` inequalities. -/
def MatchingProblemLower : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
    ∀ (V : Type u) [Fintype V], Even (Fintype.card V) → n₀ ≤ Fintype.card V →
      ∀ k : ℕ, (k : ℝ) + 1 < 2 ^ (c * Fintype.card V) →
        (k : ℕ∞) < fcMatching V (1 - ε / Fintype.card V)

/-- **No fully polynomial-size relaxation scheme.** For all numbers `C` and `d` there are a
number `n` of vertices and an `0 < ε < 1` such that every LP formulation of the matching problem
on `n` vertices with approximation factor `1 - ε` has more than `C (n + 1/ε)^d` inequalities. -/
def MatchingNoFPSRS : Prop :=
  ∀ C d : ℕ, ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ε < 1 ∧
    ∀ k : ℕ, (k : ℝ) ≤ C * (n + 1 / ε) ^ d → (k : ℕ∞) < fcMatching (Fin n) (1 - ε)

/-- **The extension complexity of the perfect matching polytope.** There are a constant `c > 0`
and a number `n₀` such that for every set `V` of vertices with an even number `n ≥ n₀` of
elements the perfect matching polytope has extension complexity at least `2 ^ (c n)`. -/
def XcPerfectMatchingPolytope : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V],
    Even (Fintype.card V) → n₀ ≤ Fintype.card V →
      ∀ k : ℕ, (k : ℝ) < 2 ^ (c * Fintype.card V) → (k : ℕ∞) < xc (perfectMatchingPolytope V)

/-- **The common information of the slack matrix.** Let `q ≥ 4` be even and `0 ≤ ε` with
`(1 - ε) (q + 3) > 4`. Then there is a constant `c > 0` such that for every `m` the common
information of the slack matrix `S^{+ε}` of the canonical instance with `m` blocks of `q`
positions, given the frame, the coins and the event that the pair is allowed, is at least
`c m`. -/
def MatchingCommonInfo : Prop :=
  ∀ (q : ℕ) (ε : ℝ), Even q → 3 ≤ q → 0 ≤ ε → 4 < (1 - ε) * ((q : ℝ) + 3) →
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ,
      c * m ≤ commonInfoGiven (matchingSlack (Pos m q × Bool) ε) (matchingCondition m q)

end Lemmata.MatchingSchemes
