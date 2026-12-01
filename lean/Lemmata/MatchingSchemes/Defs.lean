module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Nat.Even

@[expose] public section

/-!
# Perfect matchings and the slack matrix of the matching problem

A perfect matching of the complete graph on `V` is given by the map that sends every vertex to
its partner: an involution of `V` without fixed points. The slack matrix `S^{+ε}` of the matching
problem has a row for every perfect matching and a column for every set of vertices of odd size.
-/

namespace Lemmata.MatchingSchemes

variable {V : Type*}

/-- A **perfect matching** of the complete graph on `V`, given by the map that sends every vertex
to its partner: an involution without fixed points. The edges of the matching are the pairs
`{v, μ v}`. -/
def IsPerfectMatching (μ : V → V) : Prop :=
  (∀ v, μ (μ v) = v) ∧ ∀ v, μ v ≠ v

/-- The number `|δ(U) ∩ M|` of **crossing edges**: the edges of the matching `μ` with exactly one
endpoint in `U`, counted by their endpoints in `U`. -/
def crossing [DecidableEq V] (μ : V → V) (U : Finset V) : ℕ :=
  (U.filter fun v => μ v ∉ U).card

/-- The **slack matrix** `S^{+ε}` of the matching problem. Its rows are the perfect matchings
`μ`, its columns the sets `U` of odd size, and its entries are `(|δ(U) ∩ M| - 1 + ε) / 2`. -/
noncomputable def matchingSlack (V : Type*) [DecidableEq V] (ε : ℝ) :
    Matrix {μ : V → V // IsPerfectMatching μ} {U : Finset V // Odd U.card} ℝ :=
  fun μ U => ((crossing μ.1 U.1 : ℝ) - 1 + ε) / 2

/-- The number `|E[U] ∩ M|` of edges of the matching `μ` with both endpoints in `U`: the value of
the objective function of the complete graph on `U`. -/
noncomputable def insideEdges [DecidableEq V] (μ : V → V) (U : Finset V) : ℝ :=
  ((U.filter fun v => μ v ∈ U).card : ℝ) / 2

open Lemmata.ExtendedFormulations in
/-- The **formulation complexity** of the approximation problem `Matching*_ε`: the feasible
solutions are the perfect matchings, the objective functions are those of the complete graphs on
the sets `U` of odd size, with the value `|E[U] ∩ M|`, and the approximation guarantee is
`(|U| - 1 + ε) / 2`. -/
noncomputable def fcMatchingOddSets (V : Type*) [DecidableEq V] (ε : ℝ) : ℕ∞ :=
  fcLP 1
    (fun (U : {U : Finset V // Odd U.card}) (μ : {μ : V → V // IsPerfectMatching μ}) =>
      insideEdges μ.1 U.1)
    (fun U => ((U.1.card : ℝ) - 1 + ε) / 2) (fun U => ((U.1.card : ℝ) - 1) / 2)

end Lemmata.MatchingSchemes
