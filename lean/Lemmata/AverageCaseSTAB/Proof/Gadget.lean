module

public import Lemmata.AverageCaseSTAB.Defs
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The gadget graph

Adjacency in the gadget, the sets of vertices that the proof of the lower bound uses, and the
bookkeeping for counting vertices: a set of vertices of the gadget consists of vertices of the
complete graph and, for every ordered pair, of positions on a half path.
-/

namespace Lemmata.AverageCaseSTAB

open Finset

variable {t ℓ : ℕ}

/-- The ordered pair in the other direction. -/
def OrdPair.swap (p : OrdPair t) : OrdPair t :=
  ⟨(p.1.2, p.1.1), p.2.symm⟩

@[simp] theorem OrdPair.swap_fst (p : OrdPair t) : p.swap.1.1 = p.1.2 := rfl

@[simp] theorem OrdPair.swap_snd (p : OrdPair t) : p.swap.1.2 = p.1.1 := rfl

@[simp] theorem OrdPair.swap_swap (p : OrdPair t) : p.swap.swap = p := rfl

theorem OrdPair.swap_ne (p : OrdPair t) : p.swap ≠ p := fun h =>
  p.2 (congrArg (fun q : OrdPair t => q.1.2) h)

/-- A vertex of the complete graph is adjacent to the first vertex of each of its half paths. -/
theorem gadget_adj_start (p : OrdPair t) (s : Fin (ℓ + 1)) (hs : (s : ℕ) = 0) :
    (gadget t ℓ).Adj (Sum.inl p.1.1) (Sum.inr (p, s)) := by
  rw [gadget, SimpleGraph.fromRel_adj]
  exact ⟨Sum.inl_ne_inr, Or.inl ⟨rfl, hs⟩⟩

/-- Consecutive vertices of a half path are adjacent. -/
theorem gadget_adj_succ (p : OrdPair t) (s r : Fin (ℓ + 1)) (h : (s : ℕ) + 1 = r) :
    (gadget t ℓ).Adj (Sum.inr (p, s)) (Sum.inr (p, r)) := by
  rw [gadget, SimpleGraph.fromRel_adj]
  refine ⟨fun e => ?_, Or.inl (Or.inl ⟨rfl, h⟩)⟩
  have e' : s = r := congrArg Prod.snd (Sum.inr.inj e)
  rw [e'] at h
  omega

/-- The two middle vertices of a path are adjacent. -/
theorem gadget_adj_mid (p : OrdPair t) (s r : Fin (ℓ + 1)) (hs : (s : ℕ) = ℓ)
    (hr : (r : ℕ) = ℓ) : (gadget t ℓ).Adj (Sum.inr (p, s)) (Sum.inr (p.swap, r)) := by
  rw [gadget, SimpleGraph.fromRel_adj]
  refine ⟨fun e => ?_, Or.inl (Or.inr ⟨rfl, rfl, hs, hr⟩)⟩
  exact p.swap_ne (congrArg Prod.fst (Sum.inr.inj e)).symm

/-! ### Counting -/

/-- The number of vertices of the gadget with a property: those of the complete graph, and for
every ordered pair the positions on its half path. -/
theorem card_filter_gadget (P : GadgetVertex t ℓ → Prop) [DecidablePred P] :
    (univ.filter P).card = (univ.filter fun i : Fin t => P (Sum.inl i)).card +
      ∑ p : OrdPair t, (univ.filter fun s : Fin (ℓ + 1) => P (Sum.inr (p, s))).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]

/-- A sum over the ordered pairs, doubled, as a sum of the two directions. -/
theorem two_mul_sum_ordPair (f : OrdPair t → ℕ) :
    2 * ∑ p : OrdPair t, f p = ∑ p : OrdPair t, (f p + f p.swap) := by
  have h : ∑ p : OrdPair t, f p.swap = ∑ p : OrdPair t, f p :=
    Fintype.sum_equiv ⟨OrdPair.swap, OrdPair.swap, fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
  rw [Finset.sum_add_distrib, h]
  ring

/-- The number of ordered pairs of different elements of a set. -/
theorem card_ordPair_filter (a : Finset (Fin t)) :
    (univ.filter fun p : OrdPair t => p.1.1 ∈ a ∧ p.1.2 ∈ a).card = a.card * (a.card - 1) := by
  have h1 : (univ.filter fun p : OrdPair t => p.1.1 ∈ a ∧ p.1.2 ∈ a).card = a.offDiag.card := by
    refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p _ q _ h => Subtype.ext h)
      (fun q hq => ?_)
    · rw [Finset.mem_filter] at hp
      exact Finset.mem_offDiag.mpr ⟨hp.2.1, hp.2.2, p.2⟩
    · rw [Finset.mem_offDiag] at hq
      exact ⟨⟨q, hq.2.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1, hq.2.1⟩, rfl⟩
  rw [h1, Finset.offDiag_card, Nat.mul_sub_one]

/-! ### Positions of a given parity -/

/-- The number of odd positions on a half path. -/
theorem card_odd (q : ℕ) :
    (univ.filter fun s : Fin (2 * q + 1) => Odd (s : ℕ)).card = q := by
  have h : (univ.filter fun s : Fin (2 * q + 1) => Odd (s : ℕ)).card =
      (Finset.univ : Finset (Fin q)).card := by
    refine Finset.card_bij' (fun s hs => ⟨(s : ℕ) / 2, ?_⟩)
      (fun j _ => ⟨2 * (j : ℕ) + 1, by omega⟩) (fun _ _ => Finset.mem_univ _) (fun j _ => ?_)
      (fun s hs => ?_) (fun j _ => ?_)
    · have := s.2
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hs).2
      omega
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨j, rfl⟩⟩
    · obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hs).2
      ext
      simp only
      omega
    · ext
      simp only
      omega
  rw [h, Finset.card_univ, Fintype.card_fin]

/-- The number of even positions on a half path. -/
theorem card_even (q : ℕ) :
    (univ.filter fun s : Fin (2 * q + 1) => Even (s : ℕ)).card = q + 1 := by
  have h : (univ.filter fun s : Fin (2 * q + 1) => Even (s : ℕ)).card =
      (Finset.univ : Finset (Fin (q + 1))).card := by
    refine Finset.card_bij' (fun s _ => ⟨(s : ℕ) / 2, ?_⟩) (fun j _ => ⟨2 * (j : ℕ), by omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun j _ => ?_) (fun s hs => ?_) (fun j _ => ?_)
    · have := s.2
      omega
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨j, by show 2 * (j : ℕ) = j + j; omega⟩⟩
    · obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hs).2
      ext
      simp only
      omega
    · ext
      simp only
      omega
  rw [h, Finset.card_univ, Fintype.card_fin]

/-- The number of even positions other than the middle. -/
theorem card_even_lt (q : ℕ) :
    (univ.filter fun s : Fin (2 * q + 1) => Even (s : ℕ) ∧ (s : ℕ) ≠ 2 * q).card = q := by
  have h1 := card_even q
  have hsub : (univ.filter fun s : Fin (2 * q + 1) => Even (s : ℕ) ∧ (s : ℕ) ≠ 2 * q) =
      (univ.filter fun s : Fin (2 * q + 1) => Even (s : ℕ)).erase (Fin.last (2 * q)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨fun e => h3 (by rw [e]; rfl), h2⟩
    · rintro ⟨h2, h3⟩
      exact ⟨h3, fun e => h2 (Fin.ext e)⟩
  rw [hsub, Finset.card_erase_of_mem, h1]
  · rfl
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨q, by show 2 * q = q + q; omega⟩⟩

end Lemmata.AverageCaseSTAB
