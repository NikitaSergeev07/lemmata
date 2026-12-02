module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Group.Nat.Even

@[expose] public section

/-!
# The slack matrix of the matching problem

Perfect matchings, the number of crossing edges and the number of edges inside a set are defined
in the entry `extended-formulations-core`; `PerfectMatching.lean` gives them the names of this
entry. The slack matrix `S^{+ε}` of the matching problem has a row for every perfect matching
and a column for every set of vertices of odd size.
-/

namespace Lemmata.MatchingSchemes

open Lemmata.ExtendedFormulations

variable {V : Type*}

/-- The **slack matrix** `S^{+ε}` of the matching problem. Its rows are the perfect matchings
`μ`, its columns the sets `U` of odd size, and its entries are `(|δ(U) ∩ M| - 1 + ε) / 2`. -/
noncomputable def matchingSlack (V : Type*) [DecidableEq V] (ε : ℝ) :
    Matrix {μ : V → V // IsPerfectMatching μ} {U : Finset V // Odd U.card} ℝ :=
  fun μ U => ((crossing μ.1 U.1 : ℝ) - 1 + ε) / 2

/-- The **formulation complexity** of the approximation problem `Matching*_ε`: the feasible
solutions are the perfect matchings, the objective functions are those of the complete graphs on
the sets `U` of odd size, with the value `|E[U] ∩ M|`, and the approximation guarantee is
`(|U| - 1 + ε) / 2`. -/
noncomputable def fcMatchingOddSets (V : Type*) [DecidableEq V] (ε : ℝ) : ℕ∞ :=
  fcLP 1
    (fun (U : {U : Finset V // Odd U.card}) (μ : {μ : V → V // IsPerfectMatching μ}) =>
      insideEdges μ.1 U.1)
    (fun U => ((U.1.card : ℝ) - 1 + ε) / 2) (fun U => ((U.1.card : ℝ) - 1) / 2)

/-- A **matching** of the complete graph on `V`, given by the map that sends every matched vertex
to its partner and fixes the other vertices: an involution. -/
def IsMatching (μ : V → V) : Prop :=
  ∀ v, μ (μ v) = v

/-- The value `f_G(M) = |M ∩ E(G)|` of the objective function of the graph `G` at the matching
`μ`: the number of edges of the matching that are edges of `G`, which is half the number of
vertices that are adjacent in `G` to their partner. -/
noncomputable def matchingValue (G : SimpleGraph V) (μ : V → V) : ℝ :=
  (Set.ncard {v | G.Adj v (μ v)} : ℝ) / 2

/-- The **matching number** of the graph `G`: the largest value `|M ∩ E(G)|` over the matchings
`M` of the complete graph on its vertices. -/
noncomputable def matchingNumber (G : SimpleGraph V) : ℝ :=
  ⨆ μ : {μ : V → V // IsMatching μ}, matchingValue G μ.1

/-- The **formulation complexity** `fc(Matching(n), ρ)` of the matching problem with
approximation factor `ρ`: the feasible solutions are the matchings of the complete graph on `V`,
the objective functions are those of all graphs `G` on `V`, with the value `|M ∩ E(G)|`, and the
approximation guarantee is the matching number of `G` divided by `ρ`. -/
noncomputable def fcMatching (V : Type*) (ρ : ℝ) : ℕ∞ :=
  fcLP 1 (fun (G : SimpleGraph V) (μ : {μ : V → V // IsMatching μ}) => matchingValue G μ.1)
    (fun G => matchingNumber G / ρ) (fun G => matchingNumber G)

/-- The adjacency matrix of the matching `μ`: the entry at `(a, b)` is `1` if `b` is the partner
of `a`, and `0` otherwise. -/
def matchingPoint [DecidableEq V] (μ : V → V) : Matrix V V ℝ :=
  fun a b => if μ a = b then 1 else 0

/-- The **perfect matching polytope** of the complete graph on `V`: the convex hull of the
adjacency matrices of the perfect matchings. -/
def perfectMatchingPolytope (V : Type*) [DecidableEq V] : Set (Matrix V V ℝ) :=
  convexHull ℝ {x | ∃ μ : V → V, IsPerfectMatching μ ∧ x = matchingPoint μ}

/-- The **positions** of the canonical instance: `m` blocks of `q` positions each and three
positions of the root. The vertices of the canonical instance are the pairs of a position and a
side, `false` for the side `C` and `true` for the side `D`. -/
abbrev Pos (m q : ℕ) := (Fin m × Fin q) ⊕ Fin 3

/-- The perfect matching `M_σ(t)` of the canonical instance in the frame `σ`: in the frame, a
vertex at the position `p` plays the role of the position `σ p`. The two vertices of a position
of the root are matched, and the block `i` carries the matching `t i`. -/
def frameMatching {m q : ℕ} (σ : Equiv.Perm (Pos m q)) (t : Fin m → Fin q × Bool → Fin q × Bool)
    (v : Pos m q × Bool) : Pos m q × Bool :=
  match σ v.1 with
  | Sum.inl (i, a) => (σ.symm (Sum.inl (i, (t i (a, v.2)).1)), (t i (a, v.2)).2)
  | Sum.inr _ => (v.1, !v.2)

/-- The set `U_σ(t')` of the canonical instance in the frame `σ`: the vertices on the side `C`
at the positions of the root and of the blocks `i` with `t' i = true`. -/
def frameSet {m q : ℕ} (σ : Equiv.Perm (Pos m q)) (t' : Fin m → Bool) :
    Finset (Pos m q × Bool) :=
  Finset.univ.filter fun v => v.2 = false ∧ (match σ v.1 with
    | Sum.inl (i, _) => t' i
    | Sum.inr _ => true) = true

open Classical in
/-- The **condition** of the matching problem: for a frame `σ` and coins `N`, the weight of a
pair of a perfect matching and an odd set is `1` if the pair is `(M_σ(t), U_σ(t'))` for perfect
matchings `t i` of the blocks and bits `t' i` that are allowed by the coins, and `0` otherwise.
The coin `N i = false` allows `t' i = false` only, and the coin `N i = true` allows only
matchings `t i` without edges between the two sides. -/
noncomputable def matchingCondition (m q : ℕ) :
    Equiv.Perm (Pos m q) × (Fin m → Bool) →
      Matrix {μ : Pos m q × Bool → Pos m q × Bool // IsPerfectMatching μ}
        {S : Finset (Pos m q × Bool) // Odd S.card} ℝ :=
  fun z μ S =>
    if ∃ (t : Fin m → Fin q × Bool → Fin q × Bool) (t' : Fin m → Bool),
        (∀ i, IsPerfectMatching (t i)) ∧ (∀ i, z.2 i = false → t' i = false) ∧
          (∀ i, z.2 i = true → ∀ v, (t i v).2 = v.2) ∧
            μ.1 = frameMatching z.1 t ∧ S.1 = frameSet z.1 t'
    then 1 else 0

end Lemmata.MatchingSchemes
