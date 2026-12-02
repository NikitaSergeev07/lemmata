module

public import Lemmata.MatchingSchemes.Defs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Matchings: counting crossing edges

The general facts on perfect matchings, relabelling and parity among them, are in the entry
`extended-formulations-core`. This file counts the crossing edges of a set of one side.
-/

namespace Lemmata.MatchingSchemes

open Lemmata.ExtendedFormulations

variable {V W : Type*}

/-- The number of crossing edges of a set of the form `u × {false}`, counted in `u`. -/
theorem crossing_product_false {Q : Type*} [DecidableEq Q] (μ : Q × Bool → Q × Bool)
    (u : Finset Q) :
    crossing μ (u ×ˢ ({false} : Finset Bool)) =
      (u.filter fun p => ¬((μ (p, false)).1 ∈ u ∧ (μ (p, false)).2 = false)).card := by
  unfold crossing
  have e : (u ×ˢ ({false} : Finset Bool)).filter
      (fun v => μ v ∉ u ×ˢ ({false} : Finset Bool)) =
      (u.filter fun p => ¬((μ (p, false)).1 ∈ u ∧ (μ (p, false)).2 = false)).map
        ⟨fun p => (p, false), fun p p' h => (Prod.ext_iff.mp h).1⟩ := by
    ext ⟨p, c⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_map]
    constructor
    · rintro ⟨⟨hp, rfl⟩, h⟩
      exact ⟨p, ⟨hp, h⟩, rfl⟩
    · rintro ⟨p', ⟨hp', h⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      exact ⟨⟨hp', rfl⟩, h⟩
  rw [e, Finset.card_map]

end Lemmata.MatchingSchemes
