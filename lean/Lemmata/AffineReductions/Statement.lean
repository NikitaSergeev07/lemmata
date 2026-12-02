module

public import Lemmata.AffineReductions.Defs

@[expose] public section

/-!
# Affine reductions for LPs and SDPs: the statements

Simple reductions between optimization problems, the failure of the corollary on simple
reductions in its printed form, the reductions from MaxCUT to other constraint satisfaction
problems, the reductions from MaxCUT on graphs of bounded degree to vertex cover and
independent set on the conflict graph, and the lower bounds for independent sets in the uniform
model and for juntas.
-/

namespace Lemmata.AffineReductions

open Lemmata.ExtendedFormulations

universe u v w x

/-! ### Simple reductions -/

/-- **Simple reductions.** Let two optimization problems have signs `τ₁, τ₂ ≠ 0`, and let
`β` map the instances and `γ` the solutions of the first problem to those of the second, with
`val₂ (β f) (γ s) = α · val₁ f s + μ · |f|` and `|β f| = ν · |f|`, where `τ₁ τ₂ α > 0` and
`ν ≠ 0`. If `β` maps the instances that satisfy the first soundness guarantee to instances that
satisfy the second, then the LP and SDP formulation complexity of the first problem with
completeness guarantee `c₁ |f|` are at most those of the second problem with completeness
guarantee `(α c₁ + μ) / ν · |g|`. -/
def SimpleReduction : Prop :=
  ∀ {Inst₁ : Type u} {Sol₁ : Type v} {Inst₂ : Type w} {Sol₂ : Type x} (τ₁ τ₂ : ℝ),
    τ₁ ≠ 0 → τ₂ ≠ 0 → ∀ (val₁ : Inst₁ → Sol₁ → ℝ) (val₂ : Inst₂ → Sol₂ → ℝ)
    (size₁ : Inst₁ → ℝ) (size₂ : Inst₂ → ℝ) (β : Inst₁ → Inst₂) (γ : Sol₁ → Sol₂)
    (α μ ν c₁ : ℝ) (Sd₁ : Inst₁ → ℝ) (Sd₂ : Inst₂ → ℝ),
    0 < τ₁ * τ₂ * α → ν ≠ 0 →
    (∀ f s, val₂ (β f) (γ s) = α * val₁ f s + μ * size₁ f) →
    (∀ f, size₂ (β f) = ν * size₁ f) →
    (∀ f, IsSoundInstance τ₁ val₁ Sd₁ f → IsSoundInstance τ₂ val₂ Sd₂ (β f)) →
      fcLP τ₁ val₁ (fun f => c₁ * size₁ f) Sd₁ ≤
          fcLP τ₂ val₂ (fun g => (α * c₁ + μ) / ν * size₂ g) Sd₂ ∧
        fcSDP τ₁ val₁ (fun f => c₁ * size₁ f) Sd₁ ≤
          fcSDP τ₂ val₂ (fun g => (α * c₁ + μ) / ν * size₂ g) Sd₂

/-- **Exact simple reductions.** In the situation of `SimpleReduction`, let the first soundness
guarantee be `σ₁ |f|`, and let the reduction be exact: every solution `u` of the second problem
is dominated on the instances `β f` by the image of a solution of the first,
`τ₂ · val₂ (β f) u ≤ τ₂ · val₂ (β f) (γ s)`. Then the second soundness guarantee can be taken as
`(α σ₁ + μ) / ν · |g|`. -/
def SimpleReductionExact : Prop :=
  ∀ {Inst₁ : Type u} {Sol₁ : Type v} {Inst₂ : Type w} {Sol₂ : Type x} (τ₁ τ₂ : ℝ),
    τ₁ ≠ 0 → τ₂ ≠ 0 → ∀ (val₁ : Inst₁ → Sol₁ → ℝ) (val₂ : Inst₂ → Sol₂ → ℝ)
    (size₁ : Inst₁ → ℝ) (size₂ : Inst₂ → ℝ) (β : Inst₁ → Inst₂) (γ : Sol₁ → Sol₂)
    (α μ ν c₁ σ₁ : ℝ),
    0 < τ₁ * τ₂ * α → ν ≠ 0 →
    (∀ f s, val₂ (β f) (γ s) = α * val₁ f s + μ * size₁ f) →
    (∀ f, size₂ (β f) = ν * size₁ f) →
    (∀ f u, ∃ s, τ₂ * val₂ (β f) u ≤ τ₂ * val₂ (β f) (γ s)) →
      fcLP τ₁ val₁ (fun f => c₁ * size₁ f) (fun f => σ₁ * size₁ f) ≤
          fcLP τ₂ val₂ (fun g => (α * c₁ + μ) / ν * size₂ g)
            (fun g => (α * σ₁ + μ) / ν * size₂ g) ∧
        fcSDP τ₁ val₁ (fun f => c₁ * size₁ f) (fun f => σ₁ * size₁ f) ≤
          fcSDP τ₂ val₂ (fun g => (α * c₁ + μ) / ν * size₂ g)
            (fun g => (α * σ₁ + μ) / ν * size₂ g)

/-- **The corollary on simple reductions fails as printed.** There are two maximization problems
with the same four instances and four solutions, the identity maps as reduction, sizes
`|f| ≥ 0` and constants `α > 0`, `μ`, `τ₁` and `σ₂ ≥ 0` such that
`val₂ f s = α · val₁ f s + μ |f|`, the sizes in the second problem are `(|α| + μ) |f|`, and
`val₂ f s ≤ σ₂ |f|₂`, but the LP formulation complexity of the second problem with completeness
guarantee `(α τ₁ + μ) |f|₂` and soundness guarantee `σ₂ |f|₂` is smaller than that of the first
with completeness and soundness guarantee `τ₁ |f|`. -/
def PrintedCorollaryFails : Prop :=
  ∃ (val₁ val₂ : Fin 2 × Bool → (Fin 2 → Bool) → ℝ) (size₁ size₂ : Fin 2 × Bool → ℝ)
    (α μ τ₁ σ₂ : ℝ),
    0 < α ∧ (∀ f, 0 ≤ size₁ f) ∧ 0 ≤ σ₂ ∧
      (∀ f s, val₂ f s = α * val₁ f s + μ * size₁ f) ∧
      (∀ f, size₂ f = (|α| + μ) * size₁ f) ∧
      (∀ f s, val₂ f s ≤ σ₂ * size₂ f) ∧
      fcLP 1 val₂ (fun f => (α * τ₁ + μ) * size₂ f) (fun f => σ₂ * size₂ f) <
        fcLP 1 val₁ (fun f => τ₁ * size₁ f) (fun f => τ₁ * size₁ f)

/-! ### Reductions between constraint satisfaction problems -/

/-- **MaxCUT and Max-2-XOR.** MaxCUT is the subproblem of Max-2-XOR with the constraints
`x_i ⊕ x_j = 1`, so its formulation complexities are at most those of Max-2-XOR with the same
guarantees. -/
def MaxCutMaxXor : Prop :=
  ∀ (n : ℕ) (τ σ : ℝ),
    fcMax (cutHolds (n := n)) τ σ ≤ fcMax (xorHolds (n := n)) τ σ ∧
      fcMaxSDP (cutHolds (n := n)) τ σ ≤ fcMaxSDP (xorHolds (n := n)) τ σ

/-- **Max-2-CSP.** Max-2-XOR is a subproblem of Max-2-CSP, the problem with all constraints that
depend on at most two variables. -/
def MaxXorMaxBinary : Prop :=
  ∀ (n : ℕ) (τ σ : ℝ),
    fcMax (xorHolds (n := n)) τ σ ≤ fcMax (binaryHolds (n := n)) τ σ ∧
      fcMaxSDP (xorHolds (n := n)) τ σ ≤ fcMaxSDP (binaryHolds (n := n)) τ σ

/-- **Max-2-CONJSAT.** Max-2-XOR with guarantees `τ |L|` and `σ |L|` reduces to Max-2-CONJSAT
with guarantees `(τ / 2) |L|` and `(σ / 2) |L|`. -/
def MaxXorMaxConj : Prop :=
  ∀ (n : ℕ) (τ σ : ℝ),
    fcMax (xorHolds (n := n)) τ σ ≤ fcMax (conjHolds (n := n)) (τ / 2) (σ / 2) ∧
      fcMaxSDP (xorHolds (n := n)) τ σ ≤ fcMaxSDP (conjHolds (n := n)) (τ / 2) (σ / 2)

/-- **Max-`k`-SAT.** For `k ≥ 2`, MaxCUT with guarantees `τ |L|` and `σ |L|` reduces to
Max-`k`-SAT with guarantees `(1 + τ) / 2 · |L|` and `(1 + σ) / 2 · |L|`. -/
def MaxCutMaxSat : Prop :=
  ∀ (n k : ℕ) (τ σ : ℝ), 2 ≤ k →
    fcMax (cutHolds (n := n)) τ σ ≤
        fcMax (satHolds (n := n) (k := k)) ((1 + τ) / 2) ((1 + σ) / 2) ∧
      fcMaxSDP (cutHolds (n := n)) τ σ ≤
        fcMaxSDP (satHolds (n := n) (k := k)) ((1 + τ) / 2) ((1 + σ) / 2)

/-- **MaxDICUT.** MaxCUT with guarantees `τ |L|` and `σ |L|` reduces to MaxDICUT with guarantees
`(τ / 2) |L|` and `(σ / 2) |L|`. -/
def MaxCutMaxDicut : Prop :=
  ∀ (n : ℕ) (τ σ : ℝ),
    fcMax (cutHolds (n := n)) τ σ ≤ fcMax (dicutHolds (n := n)) (τ / 2) (σ / 2) ∧
      fcMaxSDP (cutHolds (n := n)) τ σ ≤ fcMaxSDP (dicutHolds (n := n)) (τ / 2) (σ / 2)

/-- **Min-2-CNF deletion.** MaxCUT with guarantees `τ |L|` and `σ |L|` reduces to the minimum
constraint satisfaction problem with the clauses of at most two literals, with guarantees
`(1 - τ) / 2 · |L|` and `(1 - σ) / 2 · |L|`. -/
def MaxCutMinCnf : Prop :=
  ∀ (n : ℕ) (τ σ : ℝ),
    fcMax (cutHolds (n := n)) τ σ ≤
        fcMin (satHolds (n := n) (k := 2)) ((1 - τ) / 2) ((1 - σ) / 2) ∧
      fcMaxSDP (cutHolds (n := n)) τ σ ≤
        fcMinSDP (satHolds (n := n) (k := 2)) ((1 - τ) / 2) ((1 - σ) / 2)

/-- **MinUnCUT.** MaxCUT with guarantees `τ |L|` and `σ |L|` reduces to the minimum constraint
satisfaction problem with the constraints `x_i ⊕ x_j = b`, with guarantees `(1 - τ) |L|` and
`(1 - σ) |L|`. -/
def MaxCutMinUncut : Prop :=
  ∀ (n : ℕ) (τ σ : ℝ),
    fcMax (cutHolds (n := n)) τ σ ≤ fcMin (xorHolds (n := n)) (1 - τ) (1 - σ) ∧
      fcMaxSDP (cutHolds (n := n)) τ σ ≤ fcMinSDP (xorHolds (n := n)) (1 - τ) (1 - σ)

/-! ### Vertex cover and independent set -/

/-- **The conflict graph.** The conflict graph of the constraints `x_i ⊕ x_j = 1` on `n`
variables has `n (n - 1)` vertices, two for every pair of variables. -/
def ConflictGraphCard : Prop :=
  ∀ n : ℕ, Fintype.card (Edge n × Bool) = n * (n - 1)

/-- **MaxCUT on graphs of bounded degree.** It is a subproblem of MaxCUT. -/
def MaxCutDegMaxCut : Prop :=
  ∀ (n Δ : ℕ) (τ σ : ℝ),
    fcMaxCutDeg n Δ τ σ ≤ fcMax (cutHolds (n := n)) τ σ ∧
      fcMaxCutDegSDP n Δ τ σ ≤ fcMaxSDP (cutHolds (n := n)) τ σ

/-- **Vertex cover.** MaxCUT on graphs with `n` vertices and maximum degree at most `Δ`, with
guarantees `τ |E|` and `σ |E|`, reduces to vertex cover on the induced subgraphs of maximum
degree at most `2Δ - 1` of the conflict graph, with guarantees `(1 - τ / 2) |W|` and
`(1 - σ / 2) |W|`. -/
def VertexCoverFromMaxCut : Prop :=
  ∀ (n Δ : ℕ) (τ σ : ℝ),
    fcMaxCutDeg n Δ τ σ ≤
        fcVertexCoverDeg (conflictGraph n) (2 * Δ - 1) (1 - τ / 2) (1 - σ / 2) ∧
      fcMaxCutDegSDP n Δ τ σ ≤
        fcVertexCoverDegSDP (conflictGraph n) (2 * Δ - 1) (1 - τ / 2) (1 - σ / 2)

/-- **Independent set.** MaxCUT on graphs with `n` vertices and maximum degree at most `Δ`, with
guarantees `τ |E|` and `σ |E|`, reduces to independent set on the induced subgraphs of maximum
degree at most `2Δ - 1` of the conflict graph, with guarantees `(τ / 2) |W|` and
`(σ / 2) |W|`. -/
def IndependentSetFromMaxCut : Prop :=
  ∀ (n Δ : ℕ) (τ σ : ℝ),
    fcMaxCutDeg n Δ τ σ ≤
        fcIndependentSetDeg (conflictGraph n) (2 * Δ - 1) (τ / 2) (σ / 2) ∧
      fcMaxCutDegSDP n Δ τ σ ≤
        fcIndependentSetDegSDP (conflictGraph n) (2 * Δ - 1) (τ / 2) (σ / 2)

/-! ### Lower bounds from unique disjointness -/

/-- **Rows with zeros.** If every row of a matrix has a zero entry, then its LP rank is its
nonnegative rank and its SDP rank is its PSD rank. -/
def RowZeros : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ), (∀ i, ∃ j, M i j = 0) →
    lpRank M = nonnegRank M ∧ sdpRank M = psdRank M

/-- **Independent sets in the uniform model.** For `0 < ρ ≤ 1`, every linear program for the
maximum independent set problem on the graphs with vertices among `n` given ones, in the uniform
model, with completeness guarantee `α(G) / ρ` and soundness guarantee `α(G)`, has at least
`2 ^ (n ρ / 8) - 1` inequalities. -/
def IndependentSetUniform : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
    ∀ k : ℕ, (k : ℝ) + 1 < 2 ^ ((n : ℝ) * ρ / 8) →
      (k : ℕ∞) < fcLP 1 (indepValue (n := n)) (fun G => indepOpt G / ρ) indepOpt

/-- **Juntas.** For `1 ≤ k ≤ n`, every linear program that maximizes the nonnegative `k`-juntas
on `n` Boolean variables exactly has at least `C(n, k) / 2 ^ k` inequalities. -/
def JuntaLowerBound : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
    ∀ m : ℕ, (m : ℝ) < (n.choose k : ℝ) / 2 ^ k →
      (m : ℕ∞) < fcLP 1 (fun (f : Junta n k) (s : Assignment n) => f.1 s) juntaMax juntaMax

end Lemmata.AffineReductions
