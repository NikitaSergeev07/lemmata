module

public import Lemmata.XCLowerBounds.Defs

@[expose] public section

/-!
# The matrix of Fiorini et al., the correlation polytope and the cut polytope

The matrix `M` of the paper, the correlation polytope with its relaxation and the cut polytope
are defined in the entry `extended-formulations-core`, where other entries use them too. Here
they get the names under which this entry states its results. Rows and columns of the matrix are
the subsets of a finite set `α`; a subset stands for its indicator vector, a 0/1 vector indexed
by `α`.
-/

namespace Lemmata.XCLowerBounds

variable {α : Type*} [DecidableEq α]

/-- The matrix `M` of Fiorini, Massar, Pokutta, Tiwary and de Wolf: its rows and columns are the
finite subsets of `α`, and its entry at `(a, b)` is `(1 - |a ∩ b|)²`. For the indicator vectors
of the two sets this is `(1 - aᵀ b)²`. This is the matrix of unique disjointness of the entry
`extended-formulations-core`. -/
abbrev udisjMatrix (α : Type*) [DecidableEq α] : Matrix (Finset α) (Finset α) ℝ :=
  ExtendedFormulations.udisjMatrix α

/-- The vertex `b bᵀ` of the correlation polytope, for the indicator vector of the set `b`: the
0/1 matrix with entry one at `(i, j)` exactly when `i` and `j` both lie in `b`. It is defined in
the entry `extended-formulations-core`. -/
abbrev corPoint (b : Finset α) : Matrix α α ℝ :=
  ExtendedFormulations.corPoint b

/-- The **correlation polytope** `COR(n)` of an `n`-element set `α`: the convex hull of the
matrices `b bᵀ` over all 0/1 vectors `b`. It is defined in the entry
`extended-formulations-core`. -/
abbrev corPolytope (α : Type*) [DecidableEq α] : Set (Matrix α α ℝ) :=
  ExtendedFormulations.corPolytope α

/-- The **relaxation of the correlation polytope** by the inequalities
`⟨2 diag(a) - a aᵀ, x⟩ ≤ 1`, one for every 0/1 vector `a`. It is defined in the entry
`extended-formulations-core`. -/
abbrev corRelaxation (α : Type*) [DecidableEq α] : Set (Matrix α α ℝ) :=
  ExtendedFormulations.corRelaxation α

/-- The **cut vector** of a set `X` of vertices of the complete graph on `V`: the function on
the edges, the unordered pairs of distinct vertices, that is one on the edges with exactly one
end in `X` and zero on the others. It is defined in the entry `extended-formulations-core`. -/
abbrev cutVector {V : Type*} [DecidableEq V] (X : Finset V) : {e : Sym2 V // ¬e.IsDiag} → ℝ :=
  ExtendedFormulations.cutVector X

/-- The **cut polytope** `CUT(n)` of the complete graph on an `n`-element vertex set `V`: the
convex hull of the cut vectors of all sets of vertices. It is defined in the entry
`extended-formulations-core`. -/
abbrev cutPolytope (V : Type*) [DecidableEq V] : Set ({e : Sym2 V // ¬e.IsDiag} → ℝ) :=
  ExtendedFormulations.cutPolytope V

end Lemmata.XCLowerBounds
