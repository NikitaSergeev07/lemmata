module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Tactic

@[expose] public section

/-!
# Permutation groups: bases, invariant sets and three-cycles

The notions in which the theorems on subgroups of small index are stated. Groups are subgroups
of `Equiv.Perm α` for a finite type `α`.
-/

namespace Lemmata.SmallIndex

open Equiv Equiv.Perm

variable {α : Type*}

/-- The set `W` is **invariant** under the group `G`: every element of `G` maps `W` into
itself. -/
def IsInvariant (G : Subgroup (Perm α)) (W : Finset α) : Prop :=
  ∀ g ∈ G, ∀ x ∈ W, g x ∈ W

/-- The set `B` is a **base** of the group `G`: the identity is the only element of `G` that
fixes every point of `B`. -/
def IsBase (G : Subgroup (Perm α)) (B : Finset α) : Prop :=
  ∀ g ∈ G, (∀ x ∈ B, g x = x) → g = 1

/-- The permutation `g` **fixes** the set `W` **pointwise**. -/
def FixesPointwise (g : Perm α) (W : Finset α) : Prop :=
  ∀ x ∈ W, g x = x

/-- Two points are **linked** in the group `G` if they are equal or some three-cycle of `G`
moves both of them. -/
def Linked [Fintype α] [DecidableEq α] (G : Subgroup (Perm α)) (a b : α) : Prop :=
  a = b ∨ ∃ t ∈ G, t.IsThreeCycle ∧ t a ≠ a ∧ t b ≠ b

end Lemmata.SmallIndex
