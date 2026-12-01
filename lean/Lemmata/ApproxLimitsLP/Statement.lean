module

public import Lemmata.ApproxLimitsLP.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

/-!
# Approximation limits of linear programs: statements

The statements of the entry, as propositions. A `ρ`-approximate extended formulation of a pair
`P ⊆ Q` is a polyhedron between `P` and the dilate `ρ • Q`, so the statements are about the
extension complexity `xcPair P (ρ • Q)` of such pairs.
-/

namespace Lemmata.ApproxLimitsLP

open Lemmata.ExtendedFormulations Lemmata.XCLowerBounds
open scoped Pointwise

universe u v w

/-! ### The framework -/

/-- **Approximate extended formulations and the slack matrix.** Let `v j` be points of a
finite-dimensional space, `w i x ≤ b i` linear inequalities and `ρ > 0`. The dilate by `ρ` of
the polyhedron of the inequalities is the polyhedron of the inequalities `w i x ≤ ρ * b i`. The
extension complexity of the pair of the convex hull of the points and this dilate is the LP rank
of the matrix with the entries `b i - w i (v j) + (ρ - 1) * b i`, the slack matrix of the pair
with `(ρ - 1) * b i` added to row `i`; it is at most the nonnegative rank of this matrix and at
least the nonnegative rank minus one. -/
def DilateSlack : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (w : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (v : J → E) (ρ : ℝ), 0 < ρ →
      ρ • {x : E | ∀ i, w i x ≤ b i} = {x | ∀ i, w i x ≤ ρ * b i} ∧
      xcPair (convexHull ℝ (Set.range v)) (ρ • {x : E | ∀ i, w i x ≤ b i}) =
        lpRank (fun i j => b i - w i (v j) + (ρ - 1) * b i : Matrix I J ℝ) ∧
      xcPair (convexHull ℝ (Set.range v)) (ρ • {x : E | ∀ i, w i x ≤ b i}) ≤
        nonnegRank (fun i j => b i - w i (v j) + (ρ - 1) * b i : Matrix I J ℝ) ∧
      nonnegRank (fun i j => b i - w i (v j) + (ρ - 1) * b i : Matrix I J ℝ) ≤
        xcPair (convexHull ℝ (Set.range v)) (ρ • {x : E | ∀ i, w i x ≤ b i}) + 1

/-! ### Arbitrary objective functions -/

/-- **Dilates of the correlation polytope.** For every `ρ ≥ 0`, every polyhedron between the
correlation polytope of `n + 1` elements and its dilate by `ρ` has extension complexity at least
`(3/2) ^ n - 1`. -/
def XcCorSelfDilate : Prop :=
  ∀ {β : Type u} [Fintype β] [DecidableEq β] (ρ : ℝ), 0 ≤ ρ →
    ∀ k : ℕ, (k : ℝ) + 1 < (3 / 2) ^ Fintype.card β →
      (k : ℕ∞) < xcPair (corPolytope (Option β)) (ρ • corPolytope (Option β))

/-- **Dilates of the cut polytope.** For every `ρ ≥ 0`, every polyhedron between the cut polytope
of the complete graph on `n ≥ 2` vertices and its dilate by `ρ` has extension complexity at
least `(3/2) ^ (n - 2) - 1`. -/
def XcCutDilate : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (ρ : ℝ), 0 ≤ ρ → 2 ≤ Fintype.card V →
    ∀ k : ℕ, (k : ℝ) + 1 < (3 / 2) ^ (Fintype.card V - 2) →
      (k : ℕ∞) < xcPair (cutPolytope V) (ρ • cutPolytope V)

/-! ### The maximum clique problem -/

/-- **The encoding of the maximum clique problem.** For a graph `G` on a vertex set `S`, the
objective function `w^G` is at most the clique number at every vertex `b bᵀ` of the correlation
polytope, and it equals the clique number at the vertex of some clique of `G` inside `S`. -/
def CliqueEncoding : Prop :=
  ∀ {α : Type u} [DecidableEq α] (S : Finset α) (G : SimpleGraph α),
    (∀ b : Finset α, cliqueValue S G (corPoint b) ≤ cliqueNumOn S G) ∧
      ∃ b : Finset α, b ⊆ S ∧ G.IsClique (b : Set α) ∧
        cliqueValue S G (corPoint b) = cliqueNumOn S G

/-- **The outer polyhedron of the encoding.** It contains the correlation polytope and lies in
the relaxation of the correlation polytope. -/
def CliqueOuterSubset : Prop :=
  ∀ {α : Type u} [DecidableEq α],
    corPolytope α ⊆ cliqueOuter α ∧ cliqueOuter α ⊆ corRelaxation α

/-- **A small approximate extended formulation.** For a nonempty ground set of `n` elements the
unit box lies between the correlation polytope and the dilate by `n` of the outer polyhedron of
the encoding, and its extension complexity is at most `2 n²`. -/
def CliqueTrivialEF : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α],
    corPolytope α ⊆ unitBox α ∧ unitBox α ⊆ (Fintype.card α : ℝ) • cliqueOuter α ∧
      xc (unitBox α) ≤ 2 * (Fintype.card α : ℕ∞) ^ 2

/-- **Polyhedral inapproximability of the maximum clique problem.** For `ρ ≥ 1` and a ground set
of `n` elements, every polyhedron between the correlation polytope and the dilate by `ρ` of the
outer polyhedron of the encoding has extension complexity at least `2 ^ (n / (8 ρ)) - 1`. -/
def CliqueInapprox : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (ρ : ℝ), 1 ≤ ρ →
    ∀ k : ℕ, (k : ℝ) + 1 < 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) →
      (k : ℕ∞) < xcPair (corPolytope α) (ρ • cliqueOuter α)

/-! ### Semidefinite programs -/

/-- **A spectrahedron between the correlation polytope and its relaxation.** There is a set
between the correlation polytope of an `n`-element set and its relaxation that has a
semidefinite extension of size `n + 1`. -/
def SpectrahedronSandwich : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α],
    ∃ S : Set (Matrix α α ℝ), corPolytope α ⊆ S ∧ S ⊆ corRelaxation α ∧
      xcPSD S ≤ Fintype.card α + 1

/-- **Polyhedral inapproximability of semidefinite programs.** For an `n`-element set there is a
set `S` of matrices with a semidefinite extension of size `n + 1`, between the correlation
polytope and its relaxation, such that for every `ρ ≥ 1` every polyhedron between `S` and its
closed neighbourhood of radius `ρ - 1` in the entrywise `ℓ₁`-norm has extension complexity at
least `2 ^ (n / (8 ρ)) - 1`. -/
def SDPInapprox : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α],
    ∃ S : Set (Matrix α α ℝ), corPolytope α ⊆ S ∧ S ⊆ corRelaxation α ∧
      xcPSD S ≤ Fintype.card α + 1 ∧
      ∀ ρ : ℝ, 1 ≤ ρ → ∀ K : Set (Matrix α α ℝ), S ⊆ K → K ⊆ l1Neighbourhood S (ρ - 1) →
        ∀ k : ℕ, (k : ℝ) + 1 < 2 ^ ((Fintype.card α : ℝ) / (8 * ρ)) → (k : ℕ∞) < xc K

end Lemmata.ApproxLimitsLP
