module

public import Lemmata.VertexCoverLP.Graphs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# No small linear program approximates vertex cover within a factor 2 - ε: statements

The statements of the entry, as propositions.
-/

namespace Lemmata.VertexCoverLP

open Lemmata.ExtendedFormulations

universe u v w x

/-- **Reduction to a minimization problem.** Let the value of a maximization problem be
`μ - ζ f * cost`, where the cost is that of a minimization problem at the image of the instance
`f` and of the solution, with `ζ f ≥ 0`, and let `opt₂` be a lower bound on the costs. Assume
that the reduction is exact: every instance `f` whose values are at most `s` is mapped to an
instance with `ζ f * opt₂ ≥ μ - s`. Then a linear program for the minimization problem with
approximation factor `(μ - s) / (μ - c)` gives one of the same size for the maximization problem
with completeness `c` and soundness `s`. -/
def ReductionMaxMin : Prop :=
  ∀ {Inst₁ : Type u} {Sol₁ : Type v} {Inst₂ : Type w} {Sol₂ : Type x} (val₁ : Inst₁ → Sol₁ → ℝ)
    (val₂ : Inst₂ → Sol₂ → ℝ) (opt₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂) (sol : Sol₁ → Sol₂)
    (μ : ℝ) (ζ : Inst₁ → ℝ) (c s : ℝ), c < μ → s < μ → (∀ f, 0 ≤ ζ f) →
    (∀ g u, opt₂ g ≤ val₂ g u) → (∀ f t, val₁ f t = μ - ζ f * val₂ (inst f) (sol t)) →
    (∀ f, (∀ t, val₁ f t ≤ s) → μ - s ≤ ζ f * opt₂ (inst f)) →
      fcLP 1 val₁ (fun _ => c) (fun _ => s) ≤
        fcLP (-1) val₂ (fun g => opt₂ g / ((μ - s) / (μ - c))) opt₂

/-- **Reduction to a maximization problem.** Let the value of a maximization problem be
`ζ f * value - μ`, where the value is that of a second maximization problem at the image of the
instance `f` and of the solution, with `ζ f ≥ 0`, and let `opt₂` be an upper bound on the
values. Assume that the reduction is exact: every instance `f` whose values are at most `s` is
mapped to an instance with `ζ f * opt₂ ≤ μ + s`. Then a linear program for the second problem
with approximation factor `(μ + c) / (μ + s)` gives one of the same size for the first problem
with completeness `c` and soundness `s`. -/
def ReductionMaxMax : Prop :=
  ∀ {Inst₁ : Type u} {Sol₁ : Type v} {Inst₂ : Type w} {Sol₂ : Type x} (val₁ : Inst₁ → Sol₁ → ℝ)
    (val₂ : Inst₂ → Sol₂ → ℝ) (opt₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂) (sol : Sol₁ → Sol₂)
    (μ : ℝ) (ζ : Inst₁ → ℝ) (c s : ℝ), 0 ≤ μ + c → 0 < μ + s → (∀ f, 0 ≤ ζ f) →
    (∀ g u, val₂ g u ≤ opt₂ g) → (∀ f t, val₁ f t = ζ f * val₂ (inst f) (sol t) - μ) →
    (∀ f, (∀ t, val₁ f t ≤ s) → ζ f * opt₂ (inst f) ≤ μ + s) →
      fcLP 1 val₁ (fun _ => c) (fun _ => s) ≤
        fcLP 1 val₂ (fun g => (μ + c) / (μ + s) * opt₂ g) opt₂

/-- **The optima.** On a finite graph the optimum of a vertex cover instance is the least cost
of a vertex cover, and the optimum of an independent set instance is the largest value of an
independent set. -/
def OptimumSpec : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (W : Finset V),
    ((∀ U : Finset V, IsVertexCover G U → vertexCoverOpt G W ≤ ((U ∩ W).card : ℝ)) ∧
      ∃ U : Finset V, IsVertexCover G U ∧ ((U ∩ W).card : ℝ) = vertexCoverOpt G W) ∧
    ((∀ I : Finset V, IsIndependentSet G I → ((I ∩ W).card : ℝ) ≤ independentSetOpt G W) ∧
      ∃ I : Finset V, IsIndependentSet G I ∧ ((I ∩ W).card : ℝ) = independentSetOpt G W)

/-- **Larger factors are easier.** The formulation complexities of vertex cover and of
independent set do not increase with the approximation factor. -/
def FactorMonotone : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ρ ρ' : ℝ), ρ ≤ ρ' →
    (0 < ρ → fcVertexCover G ρ' ≤ fcVertexCover G ρ) ∧
      fcIndependentSet G ρ' ≤ fcIndependentSet G ρ

/-- **The size of the host graph.** The host graph `G*(n, k)` has `2 C(n, k) C(2^k, 2)`
vertices. -/
def HostGraphCard : Prop :=
  ∀ n k : ℕ, Fintype.card (HostVertex n k) = 2 * (n.choose k * (2 ^ k).choose 2)

/-- **From constraint satisfaction to vertex cover.** For `c, s < 2`, a linear program for
vertex cover on the host graph `G*(n, k)` with approximation factor `(2 - s) / (2 - c)` gives a
linear program of the same size for the one-free-bit constraint satisfaction problem with
completeness `c` and soundness `s`. -/
def VertexCoverFromOneFreeBit : Prop :=
  ∀ (n k : ℕ) (c s : ℝ), c < 2 → s < 2 →
    fcOneFreeBit n k c s ≤ fcVertexCover (hostGraph n k) ((2 - s) / (2 - c))

/-- **From constraint satisfaction to independent set.** For `c ≥ 0` and `s > 0`, a linear
program for independent set on the host graph `G*(n, k)` with approximation factor `c / s` gives
a linear program of the same size for the one-free-bit constraint satisfaction problem with
completeness `c` and soundness `s`. -/
def IndependentSetFromOneFreeBit : Prop :=
  ∀ (n k : ℕ) (c s : ℝ), 0 ≤ c → 0 < s →
    fcOneFreeBit n k c s ≤ fcIndependentSet (hostGraph n k) (c / s)

/-- **Hardness of vertex cover and independent set from hardness of constraint satisfaction.**
On the host graph `G*(n, k)`, every linear program that approximates vertex cover within
`2 - 3 ε`, and every linear program that approximates independent set within `1 / (2 ε)`, is at
least as large as the smallest linear program for the one-free-bit constraint satisfaction
problem with completeness `1 - ε` and soundness `ε`. -/
def VertexCoverHardness : Prop :=
  ∀ (n k : ℕ) (ε : ℝ),
    (0 ≤ ε → ε < 2 / 3 →
      fcOneFreeBit n k (1 - ε) ε ≤ fcVertexCover (hostGraph n k) (2 - 3 * ε)) ∧
    (0 < ε → ε ≤ 1 / 2 →
      fcOneFreeBit n k (1 - ε) ε ≤ fcIndependentSet (hostGraph n k) (1 / (2 * ε)))

/-- **Greedy colourings.** Every graph on `n` vertices has a proper colouring such that every
independent set meets `p` colour classes with `p² ≤ 2 n`. -/
def GreedyColoring : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ∃ c : V → Fin (Fintype.card V), (∀ v w, G.Adj v w → c v ≠ c w) ∧
      ∀ I : Finset V, IsIndependentSet G I → (I.image c).card ^ 2 ≤ 2 * Fintype.card V

/-- **A linear program of linear size for independent set.** On every graph with `n` vertices,
independent set has a linear programming relaxation with `3 n + 1` inequalities and
approximation factor `2 √n`. -/
def IndependentSetUpper : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    fcIndependentSet G (2 * √(Fintype.card V)) ≤ (3 * Fintype.card V + 1 : ℕ)

/-- **From not-equal constraint satisfaction to vertex cover in hypergraphs.** For an alphabet of
`q ≥ 1` letters and `c, s < 1`, a linear program for vertex cover in the host hypergraph
`H*(n, q, k)` with approximation factor `(1 - s) / (1 - c)` gives a linear program of the same
size for the not-equal constraint satisfaction problem with completeness `c` and soundness
`s`. -/
def HyperVertexCoverFromNotEqual : Prop :=
  ∀ (n q k : ℕ) (c s : ℝ), 0 < q → c < 1 → s < 1 →
    fcNotEqual n q k c s ≤ fcHyperVertexCover (hostHyperedges n q k) ((1 - s) / (1 - c))

/-- **Hardness of vertex cover in hypergraphs from hardness of constraint satisfaction.** In the
host hypergraph `H*(n, q, k)`, whose hyperedges have `q` vertices, every linear program that
approximates vertex cover within `q - (q² + q) ε` is at least as large as the smallest linear
program for the not-equal constraint satisfaction problem with completeness `1 - 1/q - ε` and
soundness `ε`. -/
def HyperVertexCoverHardness : Prop :=
  ∀ (n q k : ℕ) (ε : ℝ), 0 < q → 0 ≤ ε → ((q : ℝ) ^ 2 + q) * ε < q →
    fcNotEqual n q k (1 - 1 / q - ε) ε ≤
      fcHyperVertexCover (hostHyperedges n q k) (q - ((q : ℝ) ^ 2 + q) * ε)

end Lemmata.VertexCoverLP
