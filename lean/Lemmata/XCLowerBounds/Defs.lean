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
# The matrix of Fiorini et al. and the polytopes of the entry

Rows and columns of the matrix are the subsets of a finite set `α`; a subset stands for its
indicator vector, a 0/1 vector indexed by `α`. The correlation polytope is the convex hull of
the matrices `b bᵀ` over all 0/1 vectors `b`. The cut polytope lives in the space of functions
on the edges of a complete graph, which are the unordered pairs of distinct vertices, and the
stable set polytope of a graph in the space of functions on its vertices. The traveling salesman
polytope lives in the same space as the cut polytope.
-/

namespace Lemmata.XCLowerBounds

variable {α : Type*} [DecidableEq α]

/-- The matrix `M` of Fiorini, Massar, Pokutta, Tiwary and de Wolf: its rows and columns are the
finite subsets of `α`, and its entry at `(a, b)` is `(1 - |a ∩ b|)²`. For the indicator vectors
of the two sets this is `(1 - aᵀ b)²`. -/
def udisjMatrix (α : Type*) [DecidableEq α] : Matrix (Finset α) (Finset α) ℝ :=
  fun a b => (1 - ((a ∩ b).card : ℝ)) ^ 2

/-- The vertex `b bᵀ` of the correlation polytope, for the indicator vector of the set `b`: the
0/1 matrix with entry one at `(i, j)` exactly when `i` and `j` both lie in `b`. -/
def corPoint (b : Finset α) : Matrix α α ℝ :=
  fun i j => if i ∈ b ∧ j ∈ b then 1 else 0

/-- The **correlation polytope** `COR(n)` of an `n`-element set `α`: the convex hull of the
matrices `b bᵀ` over all 0/1 vectors `b`. -/
def corPolytope (α : Type*) [DecidableEq α] : Set (Matrix α α ℝ) :=
  convexHull ℝ (Set.range (corPoint (α := α)))

/-- The **relaxation of the correlation polytope** by the inequalities
`⟨2 diag(a) - a aᵀ, x⟩ ≤ 1`, one for every 0/1 vector `a`: written out, the inequality of the
set `a` is `2 ∑ i ∈ a, x i i - ∑ i ∈ a, ∑ j ∈ a, x i j ≤ 1`. -/
def corRelaxation (α : Type*) [DecidableEq α] : Set (Matrix α α ℝ) :=
  {x | ∀ a : Finset α, 2 * ∑ i ∈ a, x i i - ∑ i ∈ a, ∑ j ∈ a, x i j ≤ 1}

/-- The **cut vector** of a set `X` of vertices of the complete graph on `V`: the function on
the edges, the unordered pairs of distinct vertices, that is one on the edges with exactly one
end in `X` and zero on the others. -/
def cutVector {V : Type*} [DecidableEq V] (X : Finset V) : {e : Sym2 V // ¬e.IsDiag} → ℝ :=
  fun e => Sym2.lift ⟨fun u v => if (u ∈ X ↔ v ∈ X) then (0 : ℝ) else 1, fun u v => by
    simp only [iff_comm]⟩ e.1

/-- The **cut polytope** `CUT(n)` of the complete graph on an `n`-element vertex set `V`: the
convex hull of the cut vectors of all sets of vertices. -/
def cutPolytope (V : Type*) [DecidableEq V] : Set ({e : Sym2 V // ¬e.IsDiag} → ℝ) :=
  convexHull ℝ (Set.range (cutVector (V := V)))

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
