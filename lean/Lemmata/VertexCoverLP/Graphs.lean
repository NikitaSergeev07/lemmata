module

public import Lemmata.VertexCoverLP.Defs

@[expose] public section

/-!
# Vertex covers and independent sets, under the names of this entry

Vertex covers and independent sets of a graph, the optima of the two problems and their
formulation complexities are defined in the entry `extended-formulations-core`, where other
entries use them too. Here they get the names under which this entry states its results.
-/

namespace Lemmata.VertexCoverLP

variable {V : Type*}

/-- A **vertex cover** of the graph `G`: a set of vertices that contains an endpoint of every
edge. It is defined in the entry `extended-formulations-core`. -/
abbrev IsVertexCover (G : SimpleGraph V) (U : Finset V) : Prop :=
  ExtendedFormulations.IsVertexCover G U

/-- An **independent set** of the graph `G`: a set of vertices that contains no edge. It is
defined in the entry `extended-formulations-core`. -/
abbrev IsIndependentSet (G : SimpleGraph V) (I : Finset V) : Prop :=
  ExtendedFormulations.IsIndependentSet G I

/-- The optimum of the vertex cover instance of the induced subgraph on `W`: the least number of
vertices of `W` in a vertex cover of `G`. It is defined in the entry
`extended-formulations-core`. -/
noncomputable abbrev vertexCoverOpt [DecidableEq V] (G : SimpleGraph V) (W : Finset V) : ℝ :=
  ExtendedFormulations.vertexCoverOpt G W

/-- The optimum of the independent set instance of the induced subgraph on `W`: the largest
number of vertices of `W` in an independent set of `G`. It is defined in the entry
`extended-formulations-core`. -/
noncomputable abbrev independentSetOpt [DecidableEq V] (G : SimpleGraph V) (W : Finset V) : ℝ :=
  ExtendedFormulations.independentSetOpt G W

/-- The **formulation complexity** `fc₊(VertexCover(G), ρ)`: the feasible solutions are the
vertex covers `U` of `G`, there is an instance for every set `W` of vertices, with the cost
`|U ∩ W|`, and the value of the linear program for `W` is at least the optimum divided by
`ρ`. It is defined in the entry `extended-formulations-core`. -/
noncomputable abbrev fcVertexCover [DecidableEq V] (G : SimpleGraph V) (ρ : ℝ) : ℕ∞ :=
  ExtendedFormulations.fcVertexCover G ρ

/-- The **formulation complexity** `fc₊(IndependentSet(G), ρ)`: the feasible solutions are the
independent sets `I` of `G`, there is an instance for every set `W` of vertices, with the value
`|I ∩ W|`, and the value of the linear program for `W` is at most `ρ` times the optimum. It is
defined in the entry `extended-formulations-core`. -/
noncomputable abbrev fcIndependentSet [DecidableEq V] (G : SimpleGraph V) (ρ : ℝ) : ℕ∞ :=
  ExtendedFormulations.fcIndependentSet G ρ

end Lemmata.VertexCoverLP
