module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Basic

@[expose] public section

/-!
# Vertex covers and independent sets

The feasible solutions of the vertex cover problem and of the independent set problem on a
graph, as finite sets of vertices. Several entries state their results for these two problems.
-/

namespace Lemmata.ExtendedFormulations

variable {V : Type*}

/-- A **vertex cover** of the graph `G`: a set of vertices that contains an endpoint of every
edge. -/
def IsVertexCover (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ a b, G.Adj a b → a ∈ U ∨ b ∈ U

/-- An **independent set** of the graph `G`: a set of vertices that contains no edge. -/
def IsIndependentSet (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ¬G.Adj a b

end Lemmata.ExtendedFormulations
