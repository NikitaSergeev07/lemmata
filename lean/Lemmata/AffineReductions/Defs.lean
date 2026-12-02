module

public import Lemmata.ExtendedFormulations.Main

@[expose] public section

/-!
# Constraint satisfaction problems

A constraint satisfaction problem is given by a family of constraints, Boolean functions of a
solution. Its instances are the finite sets of constraints (weights `0` and `1`), and the value
of an instance at a solution is the number of satisfied constraints, in the maximization
problem, or the number of unsatisfied constraints, in the minimization problem. The guarantees
are proportional to the number of constraints of the instance.
-/

namespace Lemmata.AffineReductions

open Lemmata.ExtendedFormulations

variable {Γ S : Type*} {n k : ℕ}

/-- The number of constraints of `L` that the solution `s` satisfies: the value of the instance
`L` of a **maximum constraint satisfaction problem**. -/
def satCount (holds : Γ → S → Bool) (L : Finset Γ) (s : S) : ℝ :=
  ((L.filter fun c => holds c s = true).card : ℝ)

/-- The number of constraints of `L` that the solution `s` violates: the value of the instance
`L` of a **minimum constraint satisfaction problem**. -/
def unsatCount (holds : Γ → S → Bool) (L : Finset Γ) (s : S) : ℝ :=
  ((L.filter fun c => holds c s = false).card : ℝ)

/-- The guarantee `τ |L|`, proportional to the number of constraints of the instance `L`. -/
def scaled (τ : ℝ) (L : Finset Γ) : ℝ :=
  τ * L.card

/-- The **LP formulation complexity** `fc(𝒫, τ, σ)` of the maximum constraint satisfaction
problem with the constraints `holds`, with completeness guarantee `τ |L|` and soundness guarantee
`σ |L|`. -/
noncomputable def fcMax (holds : Γ → S → Bool) (τ σ : ℝ) : ℕ∞ :=
  fcLP 1 (satCount holds) (scaled τ) (scaled σ)

/-- The **SDP formulation complexity** of the maximum constraint satisfaction problem with the
constraints `holds`, with completeness guarantee `τ |L|` and soundness guarantee `σ |L|`. -/
noncomputable def fcMaxSDP (holds : Γ → S → Bool) (τ σ : ℝ) : ℕ∞ :=
  fcSDP 1 (satCount holds) (scaled τ) (scaled σ)

/-- The **LP formulation complexity** of the minimum constraint satisfaction problem with the
constraints `holds`, with completeness guarantee `τ |L|` and soundness guarantee `σ |L|`. -/
noncomputable def fcMin (holds : Γ → S → Bool) (τ σ : ℝ) : ℕ∞ :=
  fcLP (-1) (unsatCount holds) (scaled τ) (scaled σ)

/-- The **SDP formulation complexity** of the minimum constraint satisfaction problem with the
constraints `holds`, with completeness guarantee `τ |L|` and soundness guarantee `σ |L|`. -/
noncomputable def fcMinSDP (holds : Γ → S → Bool) (τ σ : ℝ) : ℕ∞ :=
  fcSDP (-1) (unsatCount holds) (scaled τ) (scaled σ)

/-! ### Constraint families on Boolean variables -/

/-- An assignment of truth values to `n` Boolean variables. -/
abbrev Assignment (n : ℕ) := Fin n → Bool

/-- The edges of the complete graph on `n` vertices: the pairs `i < j`. A set of edges is a
simple graph on `n` vertices. -/
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- **MaxCUT.** The edge `{i, j}` is cut by the assignment `s` if `s i ≠ s j`. -/
def cutHolds (e : Edge n) (s : Assignment n) : Bool :=
  s e.1.1 != s e.1.2

/-- **Max-2-XOR.** The constraint `x_i ⊕ x_j = b`, for a pair `i < j` and a bit `b`. -/
def xorHolds (c : Edge n × Bool) (s : Assignment n) : Bool :=
  (s c.1.1.1 != s c.1.1.2) == c.2

/-- A literal: a variable `x_i`, written `(i, true)`, or its negation, written `(i, false)`. -/
abbrev Literal (n : ℕ) := Fin n × Bool

/-- The literal `l` is true under the assignment `s`. -/
def litHolds (l : Literal n) (s : Assignment n) : Bool :=
  s l.1 == l.2

/-- **Max-2-CONJSAT.** The conjunction of two literals. -/
def conjHolds (c : Literal n × Literal n) (s : Assignment n) : Bool :=
  litHolds c.1 s && litHolds c.2 s

/-- The clauses with at most `k` literals. -/
abbrev Clause (n k : ℕ) := {A : Finset (Literal n) // A.card ≤ k}

/-- **Max-`k`-SAT.** A clause, the disjunction of its literals, is satisfied if one of its
literals is true. -/
def satHolds (c : Clause n k) (s : Assignment n) : Bool :=
  decide (∃ l ∈ c.1, litHolds l s = true)

/-- The arcs of the complete directed graph on `n` vertices. -/
abbrev Arc (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- **MaxDICUT.** The arc `(i, j)` is cut by the assignment `s` if `s i` is false and `s j` is
true: the constraint `¬x_i ∧ x_j`. -/
def dicutHolds (a : Arc n) (s : Assignment n) : Bool :=
  !s a.1.1 && s a.1.2

/-- The constraint `C` **depends only on the variables in** `A`. -/
def DependsOn (C : Assignment n → Bool) (A : Finset (Fin n)) : Prop :=
  ∀ s t : Assignment n, (∀ i ∈ A, s i = t i) → C s = C t

/-- The constraints that depend on at most two variables. -/
abbrev BinaryConstraint (n : ℕ) :=
  {C : Assignment n → Bool // ∃ A : Finset (Fin n), A.card ≤ 2 ∧ DependsOn C A}

/-- **Max-2-CSP.** All constraints that depend on at most two variables. -/
def binaryHolds (C : BinaryConstraint n) (s : Assignment n) : Bool :=
  C.1 s

end Lemmata.AffineReductions
