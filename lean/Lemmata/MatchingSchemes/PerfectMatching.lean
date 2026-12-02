module

public import Lemmata.MatchingSchemes.Defs

@[expose] public section

/-!
# Perfect matchings, under the names of this entry

Perfect matchings of a complete graph, the number of edges of a matching that cross a set and
the number of its edges inside a set are defined in the entry `extended-formulations-core`, where
other entries use them too. Here they get the names under which this entry states its results.
-/

namespace Lemmata.MatchingSchemes

variable {V : Type*}

/-- A **perfect matching** of the complete graph on `V`, given by the map that sends every vertex
to its partner: an involution without fixed points. The edges of the matching are the pairs
`{v, μ v}`. It is defined in the entry `extended-formulations-core`. -/
abbrev IsPerfectMatching (μ : V → V) : Prop :=
  ExtendedFormulations.IsPerfectMatching μ

/-- The number `|δ(U) ∩ M|` of **crossing edges**: the edges of the matching `μ` with exactly one
endpoint in `U`, counted by their endpoints in `U`. It is defined in the entry
`extended-formulations-core`. -/
abbrev crossing [DecidableEq V] (μ : V → V) (U : Finset V) : ℕ :=
  ExtendedFormulations.crossing μ U

/-- The number `|E[U] ∩ M|` of edges of the matching `μ` with both endpoints in `U`: the value of
the objective function of the complete graph on `U`. It is defined in the entry
`extended-formulations-core`. -/
noncomputable abbrev insideEdges [DecidableEq V] (μ : V → V) (U : Finset V) : ℝ :=
  ExtendedFormulations.insideEdges μ U

end Lemmata.MatchingSchemes
