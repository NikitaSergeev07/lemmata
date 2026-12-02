module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# The polytopes of the entry

The matrix of the paper, the correlation polytope and the cut polytope are objects of the entry
`extended-formulations-core`; `Correlation.lean` gives them the names of this entry. The stable
set polytope of a graph lives in the space of functions on its vertices. The traveling salesman
polytope lives in the space of functions on the edges of a complete graph, which are the
unordered pairs of distinct vertices; this is also the space of the cut polytope.
-/

namespace Lemmata.XCLowerBounds

variable {α : Type*} [DecidableEq α]

/-- The **stable set polytope** `STAB(G)` of a graph `G`: the convex hull of the characteristic
vectors of the stable sets of `G`, the finite sets of pairwise nonadjacent vertices. -/
def stabPolytope {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Set (V → ℝ) :=
  convexHull ℝ
    {x | ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ x = fun v => if v ∈ S then 1 else 0}

/-- The **characteristic vector of the tour** of a permutation `σ` of the vertices: the function
on the edges of the complete graph that is one on the edges `{v, σ v}` and zero on the others. -/
noncomputable def tourVector {V : Type*} (σ : Equiv.Perm V) : {e : Sym2 V // ¬e.IsDiag} → ℝ :=
  Set.indicator {e | ∃ v, e.1 = s(v, σ v)} 1

/-- The **traveling salesman polytope** `TSP(n)` of the complete graph on an `n`-element vertex
set `V`: the convex hull of the characteristic vectors of the tours. A tour is given by a cyclic
permutation of all vertices, which maps every vertex to the next vertex of the tour. -/
def tspPolytope (V : Type*) : Set ({e : Sym2 V // ¬e.IsDiag} → ℝ) :=
  convexHull ℝ {x | ∃ σ : Equiv.Perm V, σ.IsCycleOn Set.univ ∧ x = tourVector σ}

/-- A **one-way quantum protocol** with messages of dimension `|κ|` for inputs `i` and `j`: on
input `i` the first party sends the state `ρ i`, a positive semidefinite matrix of trace one. On
input `j` the second party measures it with the matrices `E j θ`, which are positive semidefinite
and sum to the identity, and outputs the value `val j θ ≥ 0` of the outcome `θ`. The outcome `θ`
has probability `tr (E j θ * ρ i)`. Matrices are real. -/
def IsQuantumProtocol {I J κ Θ : Type*} [Fintype κ] [DecidableEq κ] [Fintype Θ]
    (ρ : I → Matrix κ κ ℝ) (E : J → Θ → Matrix κ κ ℝ) (val : J → Θ → ℝ) : Prop :=
  (∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1) ∧
    (∀ j, (∀ θ, (E j θ).PosSemidef) ∧ ∑ θ, E j θ = 1) ∧ ∀ j θ, 0 ≤ val j θ

/-- The protocol **computes the matrix `M` in expectation**: on the inputs `i` and `j` the
expected value of its output is `M i j`. -/
def ComputesInExpectation {I J κ Θ : Type*} [Fintype κ] [Fintype Θ] (M : Matrix I J ℝ)
    (ρ : I → Matrix κ κ ℝ) (E : J → Θ → Matrix κ κ ℝ) (val : J → Θ → ℝ) : Prop :=
  ∀ i j, M i j = ∑ θ, val j θ * (E j θ * ρ i).trace

end Lemmata.XCLowerBounds
