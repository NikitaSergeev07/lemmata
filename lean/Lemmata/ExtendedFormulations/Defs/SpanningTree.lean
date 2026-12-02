module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Incidence vectors of graphs and the spanning tree polytope

The edge space of the complete graph on `V` is the space of the real vectors indexed by the
unordered pairs of vertices, including the pairs `{a, a}`. A graph has an incidence vector in
this space, the spanning tree polytope is the convex hull of the incidence vectors of the
spanning trees, and the permutations of the vertices act on the space.
-/

namespace Lemmata.ExtendedFormulations

variable {V : Type*}

/-- The **incidence vector** of a graph: the vector indexed by the unordered pairs of vertices
with entry `1` at the edges of the graph and `0` at all other pairs. -/
noncomputable def graphIncidence (G : SimpleGraph V) (e : Sym2 V) : ℝ := by
  classical
  exact if e ∈ G.edgeSet then 1 else 0

/-- The **spanning tree polytope** of the complete graph on `V`: the convex hull of the incidence
vectors of the spanning trees. -/
def spanningTreePolytope (V : Type*) : Set (Sym2 V → ℝ) :=
  convexHull ℝ (graphIncidence '' {T : SimpleGraph V | T.IsTree})

/-- A permutation `g` of the vertices as a linear map on the vectors indexed by the unordered
pairs: `(g • x) {a, b} = x {g⁻¹ a, g⁻¹ b}`. -/
def edgeRelabel (g : Equiv.Perm V) : (Sym2 V → ℝ) ≃ₗ[ℝ] (Sym2 V → ℝ) where
  toFun x e := x (e.map g.symm)
  invFun x e := x (e.map g)
  left_inv x := by
    funext e
    induction e using Sym2.inductionOn with | _ a b => simp
  right_inv x := by
    funext e
    induction e using Sym2.inductionOn with | _ a b => simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The **action on the edge space**: the permutations of the vertices act on the vectors indexed
by the unordered pairs, by `(g • x) {a, b} = x {g⁻¹ a, g⁻¹ b}`. -/
def edgeAction (V : Type*) : Equiv.Perm V →* ((Sym2 V → ℝ) ≃ᵃ[ℝ] (Sym2 V → ℝ)) where
  toFun g := (edgeRelabel g).toAffineEquiv
  map_one' := by
    ext x e
    induction e using Sym2.inductionOn with | _ a b => rfl
  map_mul' g h := by
    ext x e
    induction e using Sym2.inductionOn with | _ a b => rfl

end Lemmata.ExtendedFormulations
