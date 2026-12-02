module

public import Lemmata.ExtendedFormulations.Defs.Extension
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Sym.Sym2

@[expose] public section

/-!
# Unique disjointness, the correlation polytope and the cut polytope

The matrix of unique disjointness in the form of Fiorini, Massar, Pokutta, Tiwary and de Wolf,
the correlation polytope with its relaxation by the inequalities whose slack matrix is this
matrix, and the cut polytope. Rows and columns of the matrix are the subsets of a finite set `α`;
a subset stands for its indicator vector. The cut polytope lives in the space of functions on the
edges of a complete graph, which are the unordered pairs of distinct vertices. These are the
objects from which most lower bounds on the size of extended formulations start.
-/

namespace Lemmata.ExtendedFormulations

variable {α : Type*} [DecidableEq α]

/-- The **matrix of unique disjointness**, in the form of Fiorini, Massar, Pokutta, Tiwary and
de Wolf: its rows and columns are the finite subsets of `α`, and its entry at `(a, b)` is
`(1 - |a ∩ b|)²`. For the indicator vectors of the two sets this is `(1 - aᵀ b)²`. The entry is
one for disjoint sets and zero for sets with exactly one common element. -/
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

end Lemmata.ExtendedFormulations
