module

public import Lemmata.AverageCaseSTAB.Proof.Gadget

@[expose] public section

/-!
# Stable sets of the gadget

Let `ℓ = 2 q`. On a half path, a stable set has at most `q` vertices before the middle vertex,
and at most `q` vertices in all if it contains the vertex of the complete graph at which the half
path starts. The two middle vertices of a path are adjacent. So a stable set has at most
`2 q + 1` inner vertices on a path, and at most `2 q` if it contains both ends.

For a set `b` of vertices of the complete graph, the stable set `S(b)` contains `b`; on a half
path that starts in `b` the vertices at even distance from the start; and on a half path that
starts outside `b` the vertices at odd distance, except that of the two middle vertices of a
path with both ends outside `b` only one is taken.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

variable {t q : ℕ}

/-- The vertices of the instance of `a`: the vertices of `a` and the paths between them. -/
def InInst (a : Finset (Fin t)) : GadgetVertex t (2 * q) → Prop :=
  Sum.elim (fun i => i ∈ a) fun y => y.1.1.1 ∈ a ∧ y.1.1.2 ∈ a

/-- The middle vertices of the paths between the vertices of `a`. -/
def InMid (a : Finset (Fin t)) : GadgetVertex t (2 * q) → Prop :=
  Sum.elim (fun _ => False) fun y => (y.1.1.1 ∈ a ∧ y.1.1.2 ∈ a) ∧ (y.2 : ℕ) = 2 * q

/-- The half path of `p` keeps its middle vertex in `S(b)`: it starts outside `b`, and if the
other end is outside `b` too, it is the one that starts at the smaller vertex. -/
def Keeps (b : Finset (Fin t)) (p : OrdPair t) : Prop :=
  p.1.1 ∉ b ∧ ¬(p.1.2 ∉ b ∧ p.1.2 < p.1.1)

/-- The vertices of the stable set `S(b)`. -/
def InStab (b : Finset (Fin t)) : GadgetVertex t (2 * q) → Prop :=
  Sum.elim (fun i => i ∈ b) fun y =>
    if y.1.1.1 ∈ b then Odd (y.2 : ℕ)
    else Even (y.2 : ℕ) ∧ ((y.2 : ℕ) = 2 * q → Keeps b y.1)

instance (a : Finset (Fin t)) : DecidablePred (InInst (q := q) a) := fun x => by
  cases x <;> simp only [InInst, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

instance (a : Finset (Fin t)) : DecidablePred (InMid (q := q) a) := fun x => by
  cases x <;> simp only [InMid, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

instance (b : Finset (Fin t)) : DecidablePred (Keeps b) := fun p => by
  unfold Keeps
  infer_instance

instance (b : Finset (Fin t)) : DecidablePred (InStab (q := q) b) := fun x => by
  cases x <;> simp only [InStab, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

/-- Of the two half paths of a path, exactly one keeps its middle vertex, unless both ends are
in `b`. -/
theorem keeps_add_keeps (b : Finset (Fin t)) (p : OrdPair t) :
    (if Keeps b p then 1 else 0) + (if Keeps b p.swap then 1 else 0) +
      (if p.1.1 ∈ b ∧ p.1.2 ∈ b then 1 else 0) = 1 := by
  have hne := p.2
  unfold Keeps
  simp only [OrdPair.swap_fst, OrdPair.swap_snd]
  by_cases h1 : p.1.1 ∈ b <;> by_cases h2 : p.1.2 ∈ b
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · rcases lt_or_gt_of_ne hne with h | h
    · have h' : ¬p.1.2 < p.1.1 := not_lt.mpr h.le
      simp [h1, h2, h, h']
    · have h' : ¬p.1.1 < p.1.2 := not_lt.mpr h.le
      simp [h1, h2, h, h']

/-! ### The stable set of a set of vertices -/

/-- The number of vertices of `S(b)` on a half path. -/
theorem card_inStab_half (b : Finset (Fin t)) (p : OrdPair t) :
    (univ.filter fun s : Fin (2 * q + 1) => InStab b (Sum.inr (p, s))).card =
      q + if Keeps b p then 1 else 0 := by
  simp only [InStab, Sum.elim_inr]
  by_cases h1 : p.1.1 ∈ b
  · have hk : ¬Keeps b p := fun h => h.1 h1
    simp only [h1, ↓reduceIte, hk, add_zero]
    exact card_odd q
  · by_cases hk : Keeps b p
    · simp only [h1, ↓reduceIte, hk, implies_true, and_true]
      exact card_even q
    · simp only [h1, ↓reduceIte, hk, add_zero, imp_false]
      exact card_even_lt q

/-- Whether the middle vertex of a half path is in `S(b)`. -/
theorem inStab_mid_iff (b : Finset (Fin t)) (p : OrdPair t) (s : Fin (2 * q + 1))
    (hs : (s : ℕ) = 2 * q) : InStab b (Sum.inr (p, s)) ↔ Keeps b p := by
  simp only [InStab, Sum.elim_inr]
  have heven : Even (s : ℕ) := ⟨q, by omega⟩
  have hodd : ¬Odd (s : ℕ) := Nat.not_odd_iff_even.mpr heven
  by_cases h1 : p.1.1 ∈ b
  · have hk : ¬Keeps b p := fun h => h.1 h1
    simp [h1, hodd, hk]
  · simp [h1, hs]

/-- **The set `S(b)` is stable.** -/
theorem inStab_not_adj (b : Finset (Fin t)) {x y : GadgetVertex t (2 * q)} (hx : InStab b x)
    (hy : InStab b y) : ¬(gadget t (2 * q)).Adj x y := by
  have key : ∀ x y : GadgetVertex t (2 * q), InStab b x → InStab b y →
      ¬gadgetStep t (2 * q) x y := by
    intro x y hx hy hstep
    rcases x with i | ⟨p, s⟩ <;> rcases y with j | ⟨p', r⟩
    · exact hstep
    · obtain ⟨h1, h2⟩ := hstep
      simp only [InStab, Sum.elim_inl, Sum.elim_inr] at hx hy
      rw [h1] at hy
      simp only [hx, ↓reduceIte, h2] at hy
      exact absurd hy (by decide)
    · exact hstep
    · simp only [InStab, Sum.elim_inr] at hx hy
      rcases hstep with ⟨rfl, h2⟩ | ⟨h1, h2, h3, h4⟩
      · by_cases hb : p.1.1 ∈ b
        · simp only [hb, ↓reduceIte] at hx hy
          rw [← h2] at hy
          rcases hx with ⟨k, hk⟩
          rcases hy with ⟨k', hk'⟩
          omega
        · simp only [hb, ↓reduceIte] at hx hy
          rw [← h2] at hy
          rcases hx.1 with ⟨k, hk⟩
          rcases hy.1 with ⟨k', hk'⟩
          omega
      · have hodd3 : ¬Odd (s : ℕ) := Nat.not_odd_iff_even.mpr ⟨q, by omega⟩
        have hodd4 : ¬Odd (r : ℕ) := Nat.not_odd_iff_even.mpr ⟨q, by omega⟩
        by_cases hb : p.1.1 ∈ b
        · simp only [hb, ↓reduceIte] at hx
          exact hodd3 hx
        · by_cases hb' : p'.1.1 ∈ b
          · simp only [hb', ↓reduceIte] at hy
            exact hodd4 hy
          · simp only [hb, ↓reduceIte] at hx
            simp only [hb', ↓reduceIte] at hy
            have k1 := hx.2 h3
            have k2 := hy.2 h4
            unfold Keeps at k1 k2
            have e1 : ¬p.1.2 < p.1.1 := fun h => k1.2 ⟨by rw [h2]; exact hb', h⟩
            have e2 : ¬p.1.1 < p.1.2 := fun h =>
              k2.2 ⟨by rw [← h1]; exact hb, by rw [← h1, ← h2]; exact h⟩
            exact p.2 (le_antisymm (not_lt.mp e1) (not_lt.mp e2))
  intro hadj
  rw [gadget, SimpleGraph.fromRel_adj] at hadj
  rcases hadj.2 with h | h
  · exact key x y hx hy h
  · exact key y x hy hx h

end Lemmata.AverageCaseSTAB
