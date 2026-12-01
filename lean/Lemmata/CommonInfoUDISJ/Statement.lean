module

public import Lemmata.CommonInfoUDISJ.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

/-!
# Common information and unique disjointness: statements

The statements of the entry, as propositions. Entropies and the common information are in nats,
so the bounds of the paper, which are in bits, appear with the factor `log 2`.
-/

namespace Lemmata.CommonInfoUDISJ

open Lemmata.ExtendedFormulations Lemmata.XCLowerBounds
open scoped Pointwise

universe u v w

/-! ### Entropy and Hellinger distance -/

/-- **Lin's inequality.** The entropy of a coin with bias `p`, in nats, is at most
`2 log 2 · √(p (1 - p))`. -/
def LinInequality : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → Real.binEntropy p ≤ 2 * Real.log 2 * √(p * (1 - p))

/-- **Entropy of a bit.** For a random bit `S` and a random variable `Y`, the conditional entropy
of `S` given `Y` is at most `2 log 2 · ∑ √(P[S = 0, Y = k] · P[S = 1, Y = k])`. -/
def EntropyHellinger : Prop :=
  ∀ {Ω : Type u} {K : Type v} [Fintype Ω] [Fintype K] (P : Ω → ℝ) (S : Ω → Bool) (Y : Ω → K),
    (∀ ω, 0 ≤ P ω) →
      condEntropy P S Y ≤ 2 * Real.log 2 *
        ∑ k, √(law P (fun ω => (S ω, Y ω)) (false, k) * law P (fun ω => (S ω, Y ω)) (true, k))

/-- **Mutual information and Hellinger distance.** For a uniform random bit `S` and a random
variable `Y`, the mutual information of `S` and `Y` is at least `log 2` times the squared
Hellinger distance of the conditional distributions of `Y` given `S = 0` and given `S = 1`. -/
def MutualInfoHellinger : Prop :=
  ∀ {Ω : Type u} {K : Type v} [Fintype Ω] [Fintype K] (P : Ω → ℝ) (S : Ω → Bool) (Y : Ω → K),
    IsDistribution P → law P S false = 1 / 2 →
      Real.log 2 * hellingerSq (law (condOn P (S ⁻¹' {false})) Y)
        (law (condOn P (S ⁻¹' {true})) Y) ≤ mutualInfo P S Y

/-- **Cut and paste.** Let `M = T U` be a nonnegative factorization. For rows `a₁`, `a₂` and
columns `b₁`, `b₂`, the sum over the terms `k` of the factorization of
`√(T a₁ k · U k b₁ · T a₂ k · U k b₂)` does not change when `b₁` and `b₂` are exchanged, and it
is at most `√(M a₁ b₂ · M a₂ b₁)`. If the entries `M a₁ b₁` and `M a₂ b₂` are positive, the
conditional distributions `k ↦ T a k · U k b / M a b` of the seed given `(a₁, b₁)` and given
`(a₂, b₂)` have squared Hellinger distance at least
`1 - √(M a₁ b₂ · M a₂ b₁ / (M a₁ b₁ · M a₂ b₂))`. -/
def CutAndPaste : Prop :=
  ∀ {I : Type u} {J : Type v} {K : Type w} [Fintype K] (M : Matrix I J ℝ) (T : Matrix I K ℝ)
    (U : Matrix K J ℝ), IsNonnegFactorization M T U → ∀ (a₁ a₂ : I) (b₁ b₂ : J),
      ∑ k, √(T a₁ k * U k b₁ * (T a₂ k * U k b₂)) =
          ∑ k, √(T a₁ k * U k b₂ * (T a₂ k * U k b₁)) ∧
        ∑ k, √(T a₁ k * U k b₁ * (T a₂ k * U k b₂)) ≤ √(M a₁ b₂ * M a₂ b₁) ∧
        (0 < M a₁ b₁ → 0 < M a₂ b₂ →
          1 - √(M a₁ b₂ * M a₂ b₁ / (M a₁ b₁ * M a₂ b₂)) ≤
            hellingerSq (fun k => T a₁ k * U k b₁ / M a₁ b₁)
              fun k => T a₂ k * U k b₂ / M a₂ b₂)

/-! ### Unique disjointness -/

/-- **Common information of unique disjointness.** Let `M` be a nonnegative matrix whose rows
and columns are the subsets of an `n`-element set, with entries `1` on disjoint pairs and `1 - ε`
on pairs with exactly one common element; the other entries are arbitrary. Then the common
information of `M` given the condition of unique disjointness is at least `log 2 · ε · n / 8`
nats, that is `ε n / 8` bits. -/
def CommonInfoGivenUDISJ : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (M : Matrix (Finset α) (Finset α) ℝ) (ε : ℝ),
    (∀ a b, 0 ≤ M a b) → (∀ a b, Disjoint a b → M a b = 1) →
    (∀ a b, (a ∩ b).card = 1 → M a b = 1 - ε) →
      Real.log 2 * ε * Fintype.card α / 8 ≤ commonInfoGiven M (udisjCondition α)

/-- **Nonnegative rank of shifted unique disjointness.** Let `M` be a nonnegative matrix whose
rows and columns are the subsets of an `n`-element set, with entries `ρ > 0` on disjoint pairs
and `ρ - 1` on pairs with exactly one common element. Then the nonnegative rank of `M` is at
least `2 ^ (n / (8 ρ))`: every natural number below this bound is below the rank. -/
def NonnegRankShiftedUDISJ : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (M : Matrix (Finset α) (Finset α) ℝ) (ρ : ℝ),
    0 < ρ → (∀ a b, 0 ≤ M a b) → (∀ a b, Disjoint a b → M a b = ρ) →
    (∀ a b, (a ∩ b).card = 1 → M a b = ρ - 1) →
      ∀ k : ℕ, (k : ℝ) < 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) → (k : ℕ∞) < nonnegRank M

/-- **Approximations of the correlation polytope.** For `ρ ≥ 1` and an `n`-element set, every
polyhedron between the correlation polytope and the dilate by `ρ` of its relaxation has extension
complexity at least `2 ^ (n / (8 ρ)) - 1`. -/
def XcCorDilate : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (ρ : ℝ), 1 ≤ ρ →
    ∀ k : ℕ, (k : ℝ) + 1 < 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) →
      (k : ℕ∞) < xcPair (corPolytope α) (ρ • corRelaxation α)

end Lemmata.CommonInfoUDISJ
