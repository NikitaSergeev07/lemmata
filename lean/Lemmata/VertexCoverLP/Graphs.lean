module

public import Lemmata.VertexCoverLP.Defs

@[expose] public section

/-!
# Vertex covers and independent sets, under the names of this entry

Vertex covers and independent sets of a graph are defined in the entry
`extended-formulations-core`, where other entries use them too. Here they get the names under
which this entry states its results.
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

end Lemmata.VertexCoverLP
