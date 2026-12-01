module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

@[expose] public section

/-!
# Vertex cover, independent set and one-free-bit constraint satisfaction problems

The optimization problems of the paper of Bazzi, Fiorini, Pokutta and Svensson, in the framework
of formulation complexity of the core: vertex cover and independent set on a fixed graph, with one
instance for every induced subgraph, and constraint satisfaction problems with predicates that
have exactly two accepting configurations.
-/

namespace Lemmata.VertexCoverLP

open Lemmata.ExtendedFormulations

variable {V : Type*}

/-- A **vertex cover** of the graph `G`: a set of vertices that contains an endpoint of every
edge. -/
def IsVertexCover (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ a b, G.Adj a b → a ∈ U ∨ b ∈ U

/-- An **independent set** of the graph `G`: a set of vertices that contains no edge. -/
def IsIndependentSet (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ¬G.Adj a b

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

/-- A **one-free-bit predicate** of arity `k` on `n` Boolean variables: a set of `k` variables
together with two different assignments of these variables, its accepting configurations. An
assignment of the `k` variables is given as an assignment of all variables that is `false`
outside the set. -/
abbrev OneFreeBit (n k : ℕ) :=
  {p : Finset (Fin n) × Finset (Fin n → Bool) //
    p.1.card = k ∧ p.2.card = 2 ∧ ∀ α ∈ p.2, ∀ i, i ∉ p.1 → α i = false}

instance instDecidableEqOneFreeBit (n k : ℕ) : DecidableEq (OneFreeBit n k) :=
  Subtype.instDecidableEq

instance instFintypeOneFreeBit (n k : ℕ) : Fintype (OneFreeBit n k) :=
  Subtype.fintype _

/-- The assignment `x` **satisfies** the predicate `P`: it agrees with one of the two accepting
configurations on the variables of `P`. -/
def Satisfies {n k : ℕ} (x : Fin n → Bool) (P : OneFreeBit n k) : Prop :=
  ∃ α ∈ P.1.2, ∀ i ∈ P.1.1, x i = α i

/-- The **value** of the assignment `x` for the set `C` of predicates: the fraction of the
predicates that `x` satisfies. -/
noncomputable def cspValue {n k : ℕ} (C : Finset (OneFreeBit n k)) (x : Fin n → Bool) : ℝ :=
  (Set.ncard {P | P ∈ C ∧ Satisfies x P} : ℝ) / C.card

/-- The **formulation complexity** `fc₊(1F-CSP(n, k), c, s)`: the feasible solutions are the
assignments of `n` Boolean variables, there is an instance for every nonempty set of
one-free-bit predicates of arity `k`, with the fraction of satisfied predicates as value, and
the value of the linear program is at most `c` for the instances with optimum at most `s`. -/
noncomputable def fcOneFreeBit (n k : ℕ) (c s : ℝ) : ℕ∞ :=
  fcLP 1
    (fun (C : {C : Finset (OneFreeBit n k) // C.Nonempty}) (x : Fin n → Bool) => cspValue C.1 x)
    (fun _ => c) (fun _ => s)

/-- The vertices of the **host graph** `G*(n, k)`: the pairs of a one-free-bit predicate and one
of its two accepting configurations. -/
abbrev HostVertex (n k : ℕ) := {v : OneFreeBit n k × (Fin n → Bool) // v.2 ∈ v.1.1.2}

instance instDecidableEqHostVertex (n k : ℕ) : DecidableEq (HostVertex n k) :=
  Subtype.instDecidableEq

instance instFintypeHostVertex (n k : ℕ) : Fintype (HostVertex n k) :=
  Subtype.fintype _

/-- The **host graph** `G*(n, k)`: two accepting configurations are adjacent if they are
incompatible, that is, if they assign different values to a common variable. -/
def hostGraph (n k : ℕ) : SimpleGraph (HostVertex n k) where
  Adj v w := ∃ i, i ∈ v.1.1.1.1 ∧ i ∈ w.1.1.1.1 ∧ v.1.2 i ≠ w.1.2 i
  symm := ⟨fun _ _ ⟨i, h1, h2, h3⟩ => ⟨i, h2, h1, h3.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, _, h3⟩ => h3 rfl⟩

end Lemmata.VertexCoverLP
