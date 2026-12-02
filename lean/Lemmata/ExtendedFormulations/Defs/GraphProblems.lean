module

public import Lemmata.ExtendedFormulations.Defs.Graphs
public import Lemmata.ExtendedFormulations.Defs.Problem
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# The vertex cover problem and the independent set problem of a graph

The two problems on a fixed graph `G`, with one instance for every set `W` of vertices, which
stands for the induced subgraph on `W`: the feasible solutions are the vertex covers, or the
independent sets, of `G`, and the value of a solution is the number of its vertices in `W`.
The formulation complexity is taken with an approximation factor `ρ`.
-/

namespace Lemmata.ExtendedFormulations

variable {V : Type*}

/-- The optimum of the vertex cover instance of the induced subgraph on `W`: the least number of
vertices of `W` in a vertex cover of `G`. -/
noncomputable def vertexCoverOpt [DecidableEq V] (G : SimpleGraph V) (W : Finset V) : ℝ :=
  ⨅ U : {U : Finset V // IsVertexCover G U}, ((U.1 ∩ W).card : ℝ)

/-- The optimum of the independent set instance of the induced subgraph on `W`: the largest
number of vertices of `W` in an independent set of `G`. -/
noncomputable def independentSetOpt [DecidableEq V] (G : SimpleGraph V) (W : Finset V) : ℝ :=
  ⨆ I : {I : Finset V // IsIndependentSet G I}, ((I.1 ∩ W).card : ℝ)

/-- The **formulation complexity** `fc₊(VertexCover(G), ρ)`: the feasible solutions are the
vertex covers `U` of `G`, there is an instance for every set `W` of vertices, with the cost
`|U ∩ W|`, and the value of the linear program for `W` is at least the optimum divided by
`ρ`. -/
noncomputable def fcVertexCover [DecidableEq V] (G : SimpleGraph V) (ρ : ℝ) : ℕ∞ :=
  fcLP (-1)
    (fun (W : Finset V) (U : {U : Finset V // IsVertexCover G U}) => ((U.1 ∩ W).card : ℝ))
    (fun W => vertexCoverOpt G W / ρ) (fun W => vertexCoverOpt G W)

/-- The **formulation complexity** `fc₊(IndependentSet(G), ρ)`: the feasible solutions are the
independent sets `I` of `G`, there is an instance for every set `W` of vertices, with the value
`|I ∩ W|`, and the value of the linear program for `W` is at most `ρ` times the optimum. -/
noncomputable def fcIndependentSet [DecidableEq V] (G : SimpleGraph V) (ρ : ℝ) : ℕ∞ :=
  fcLP 1
    (fun (W : Finset V) (I : {I : Finset V // IsIndependentSet G I}) => ((I.1 ∩ W).card : ℝ))
    (fun W => ρ * independentSetOpt G W) (fun W => independentSetOpt G W)

end Lemmata.ExtendedFormulations
