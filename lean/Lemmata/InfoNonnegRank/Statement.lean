module

public import Lemmata.InfoNonnegRank.EntropyMass
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Information-theoretic approximations of the nonnegative rank: statements

The statements of the entry, as propositions. Entropies and the common information are in nats.
-/

namespace Lemmata.InfoNonnegRank

open Lemmata.ExtendedFormulations
open scoped Kronecker

universe u v w x

/-- **External and internal information.** If the random variables `A` and `B` are conditionally
independent given `S`, then `I[A, B; S] = I[A; S | B] + I[B; S | A] + I[A; B]`. -/
def ExternalInternal : Prop :=
  ∀ {Ω : Type u} {α : Type v} {β : Type w} {κ : Type x} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype κ] (P : Ω → ℝ) (A : Ω → α) (B : Ω → β) (S : Ω → κ), (∀ ω, 0 ≤ P ω) →
    condMutualInfo P A B S = 0 →
      mutualInfo P (fun ω => (A ω, B ω)) S =
        condMutualInfo P A S B + condMutualInfo P B S A + mutualInfo P A B

/-- **Common information and tensoring.** For nonnegative matrices `M` and `N` that are not
zero, the common information of the Kronecker product is the sum of the common informations. -/
def CommonInfoKronecker : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} [Fintype I] [Fintype J] [Fintype I']
    [Fintype J'] (M : Matrix I J ℝ) (N : Matrix I' J' ℝ), (∀ a b, 0 ≤ M a b) →
    (∀ a b, 0 ≤ N a b) → 0 < ∑ a, ∑ b, M a b → 0 < ∑ a, ∑ b, N a b →
      commonInfo (M ⊗ₖ N) = commonInfo M + commonInfo N

/-- **Recoding disjoint sets.** Let `p` and `q` be nonnegative functions on the subsets of an
`n`-element set, the weights of two independent random sets, such that `p a * q b = 0` whenever
`a` and `b` have exactly one common element. Then at most `2 ^ n` disjoint pairs have positive
weight `p a * q b`, and the distribution on the disjoint pairs proportional to `p a * q b` has
entropy at most `n log 2`. -/
def RecodingDisjoint : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (p q : Finset α → ℝ), (∀ a, 0 ≤ p a) →
    (∀ b, 0 ≤ q b) → (∀ a b, (a ∩ b).card = 1 → p a * q b = 0) →
      (Finset.univ.filter fun t : Finset α × Finset α =>
          Disjoint t.1 t.2 ∧ p t.1 * q t.2 ≠ 0).card ≤ 2 ^ Fintype.card α ∧
        entropy (fun t : Finset α × Finset α =>
          (if Disjoint t.1 t.2 then p t.1 * q t.2 else 0) /
            ∑ s : Finset α × Finset α, if Disjoint s.1 s.2 then p s.1 * q s.2 else 0) ≤
          Fintype.card α * Real.log 2

/-- **Common information of unique disjointness given disjointness.** Let `M` be a nonnegative
matrix whose rows and columns are the subsets of an `n`-element set, with entries `1` at disjoint
pairs and `0` at pairs with exactly one common element. Then the common information of `M`
given that the row and the column are disjoint is at least `n log (3/2)`. -/
def CommonInfoGivenDisjoint : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (M : Matrix (Finset α) (Finset α) ℝ),
    (∀ a b, 0 ≤ M a b) → (∀ a b, Disjoint a b → M a b = 1) →
    (∀ a b, (a ∩ b).card = 1 → M a b = 0) →
      Fintype.card α * Real.log (3 / 2) ≤ commonInfoGiven M (disjointCondition α)

/-- **Nonnegative rank of the completions of unique disjointness.** Every nonnegative matrix on
the subsets of an `n`-element set with entries `1` at disjoint pairs and `0` at pairs with
exactly one common element has nonnegative rank at least `(3/2) ^ n`. -/
def NonnegRankCompletion : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (M : Matrix (Finset α) (Finset α) ℝ),
    (∀ a b, 0 ≤ M a b) → (∀ a b, Disjoint a b → M a b = 1) →
    (∀ a b, (a ∩ b).card = 1 → M a b = 0) →
      ∀ k : ℕ, (k : ℝ) < (3 / 2) ^ Fintype.card α → (k : ℕ∞) < nonnegRank M

/-! ### The dual approach -/

/-- **The information of a seed.** Let `M = T U` be a nonnegative factorization of a matrix that
is not zero, with column sums `t k` of `T` and row sums `u k` of `U`. Without condition, the
information of its seed is the entropy of the induced distribution of `M` minus
`(∑ k, (u k * G (T · k) + t k * G (U k ·))) / ∑ M`, where `G` is the entropy mass. The subtracted
term is the conditional entropy of the row and the column given the seed. -/
def SeedInfoFormula : Prop :=
  ∀ {I : Type u} {J : Type v} {K : Type w} [Fintype I] [Fintype J] [Fintype K]
    (M : Matrix I J ℝ) (T : Matrix I K ℝ) (U : Matrix K J ℝ), IsNonnegFactorization M T U →
    0 < ∑ a, ∑ b, M a b →
      seedInfo (trivialCondition (I := I) (J := J)) T U =
        entropy (inducedLaw M) -
          (∑ k, ((∑ b, U k b) * entropyMass (fun a => T a k) +
            (∑ a, T a k) * entropyMass fun b => U k b)) / ∑ a, ∑ b, M a b

/-- **The dual bound.** Let `M` be a nonnegative matrix that is not zero, `L` a real matrix of
the same format and `β` a number with `H[p] + H[q] - ∑ L a b * p a * q b ≤ β` for all
distributions `p` on the rows and `q` on the columns. Then
`H[M] - β - (∑ L a b * M a b) / ∑ M ≤ C[M]`. -/
def DualBound : Prop :=
  ∀ {I : Type u} {J : Type v} [Fintype I] [Fintype J] (M L : Matrix I J ℝ) (β : ℝ),
    (∀ a b, 0 ≤ M a b) → 0 < ∑ a, ∑ b, M a b →
    (∀ (p : I → ℝ) (q : J → ℝ), IsDistribution p → IsDistribution q →
      entropy p + entropy q - ∑ a, ∑ b, L a b * p a * q b ≤ β) →
      entropy (inducedLaw M) - β - (∑ a, ∑ b, L a b * M a b) / ∑ a, ∑ b, M a b ≤ commonInfo M

/-- **Common information of tensor powers.** For a nonnegative matrix `M` that is not zero, the
common information of the `n`-th tensor power is `n` times the common information of `M`. -/
def CommonInfoTensorPower : Prop :=
  ∀ {I : Type u} {J : Type v} [Fintype I] [Fintype J] (M : Matrix I J ℝ), (∀ a b, 0 ≤ M a b) →
    0 < ∑ a, ∑ b, M a b → ∀ n : ℕ, commonInfo (tensorPower M n) = n * commonInfo M

/-- **The common information of the disjointness matrix** of an `n`-element set is
`n · (2/3) log 2` nats, that is `2n/3` bits. -/
def CommonInfoDisjointness : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α],
    commonInfo (disjMatrix α) = Fintype.card α * (2 / 3 * Real.log 2)

end Lemmata.InfoNonnegRank
