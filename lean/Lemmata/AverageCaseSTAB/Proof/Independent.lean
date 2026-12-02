module

public import Lemmata.AverageCaseSTAB.Proof.Bounds

@[expose] public section

/-!
# Upper bounds for the stable sets of the gadget

A stable set has at most `q` vertices before the middle on a half path, since consecutive
positions are adjacent; at most `q` vertices on the whole half path if it contains the vertex at
which the half path starts; and at most one of the two middle vertices of a path. Summing over
the pairs inside a set `a` gives the upper bounds for the two instances of `a`.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

variable {t q : ℕ} {S : Finset (GadgetVertex t (2 * q))}

/-- The number of vertices of `S` on the half path of `p`. -/
def halfCount (S : Finset (GadgetVertex t (2 * q))) (p : OrdPair t) : ℕ :=
  (univ.filter fun s : Fin (2 * q + 1) => Sum.inr (p, s) ∈ S).card

/-- Whether the middle vertex of the half path of `p` is in `S`. -/
def midCount (S : Finset (GadgetVertex t (2 * q))) (p : OrdPair t) : ℕ :=
  if Sum.inr (p, Fin.last (2 * q)) ∈ S then 1 else 0

/-- A stable set has at most `q` vertices before the middle of a half path. -/
theorem card_half_lt_le (hS : IsIndependentSet (gadget t (2 * q)) S) (p : OrdPair t) :
    (univ.filter fun s : Fin (2 * q + 1) => Sum.inr (p, s) ∈ S ∧ (s : ℕ) < 2 * q).card ≤ q := by
  have h := Finset.card_le_card_of_injOn (s := univ.filter fun s : Fin (2 * q + 1) =>
    Sum.inr (p, s) ∈ S ∧ (s : ℕ) < 2 * q) (t := Finset.range q) (fun s => (s : ℕ) / 2)
    (fun s hs => by
      have h1 := (Finset.mem_filter.mp hs).2.2
      rw [Finset.mem_coe, Finset.mem_range]
      change (s : ℕ) / 2 < q
      omega)
    (fun s hs s' hs' e => by
      have h1 := (Finset.mem_filter.mp hs).2.1
      have h2 := (Finset.mem_filter.mp hs').2.1
      by_contra hne
      have hne' : (s : ℕ) ≠ s' := fun e' => hne (Fin.ext e')
      have e' : (s : ℕ) / 2 = (s' : ℕ) / 2 := e
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hS _ h1 _ h2 (gadget_adj_succ p s s' (by omega))
      · exact hS _ h2 _ h1 (gadget_adj_succ p s' s (by omega)))
  rwa [Finset.card_range] at h

/-- A stable set that contains the start of a half path has at most `q` vertices on it. -/
theorem halfCount_le_of_start (hS : IsIndependentSet (gadget t (2 * q)) S) (p : OrdPair t)
    (hp : Sum.inl p.1.1 ∈ S) : halfCount S p ≤ q := by
  have h := Finset.card_le_card_of_injOn (s := univ.filter fun s : Fin (2 * q + 1) =>
    Sum.inr (p, s) ∈ S) (t := Finset.range q) (fun s => ((s : ℕ) - 1) / 2)
    (fun s hs => by
      have h1 := (Finset.mem_filter.mp hs).2
      have h0 : (s : ℕ) ≠ 0 := fun e => hS _ hp _ h1 (gadget_adj_start p s e)
      have := s.2
      rw [Finset.mem_coe, Finset.mem_range]
      change ((s : ℕ) - 1) / 2 < q
      omega)
    (fun s hs s' hs' e => by
      have h1 := (Finset.mem_filter.mp hs).2
      have h2 := (Finset.mem_filter.mp hs').2
      have h0 : (s : ℕ) ≠ 0 := fun e => hS _ hp _ h1 (gadget_adj_start p s e)
      have h0' : (s' : ℕ) ≠ 0 := fun e => hS _ hp _ h2 (gadget_adj_start p s' e)
      by_contra hne
      have hne' : (s : ℕ) ≠ s' := fun e' => hne (Fin.ext e')
      have e' : ((s : ℕ) - 1) / 2 = ((s' : ℕ) - 1) / 2 := e
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hS _ h1 _ h2 (gadget_adj_succ p s s' (by omega))
      · exact hS _ h2 _ h1 (gadget_adj_succ p s' s (by omega)))
  rwa [Finset.card_range] at h

/-- A stable set has at most `q` vertices on a half path, and possibly the middle vertex. -/
theorem halfCount_le (hS : IsIndependentSet (gadget t (2 * q)) S) (p : OrdPair t) :
    halfCount S p ≤ q + midCount S p := by
  unfold halfCount
  rw [← Finset.card_filter_add_card_filter_not (fun s : Fin (2 * q + 1) => (s : ℕ) < 2 * q),
    Finset.filter_filter, Finset.filter_filter]
  refine add_le_add (card_half_lt_le hS p) ?_
  rw [card_filter_last _ fun s hs => by have := s.2; omega]
  unfold midCount
  have hlast : ¬((Fin.last (2 * q) : Fin (2 * q + 1)) : ℕ) < 2 * q := by simp
  simp only [hlast, not_false_eq_true, and_true, le_refl]

/-- A stable set contains at most one of the two middle vertices of a path. -/
theorem midCount_add_swap (hS : IsIndependentSet (gadget t (2 * q)) S) (p : OrdPair t) :
    midCount S p + midCount S p.swap ≤ 1 := by
  unfold midCount
  by_cases h1 : Sum.inr (p, Fin.last (2 * q)) ∈ S
  · have h2 : Sum.inr (p.swap, Fin.last (2 * q)) ∉ S := fun h2 =>
      hS _ h1 _ h2 (gadget_adj_mid p _ _ rfl rfl)
    simp only [h1, h2, ↓reduceIte, add_zero, le_refl]
  · simp only [h1, ↓reduceIte, zero_add]
    split_ifs <;> omega

/-- A stable set has at most `2 q + 1` inner vertices on a path, and at most `2 q` if it
contains both ends. -/
theorem halfCount_pair_le (hS : IsIndependentSet (gadget t (2 * q)) S) (p : OrdPair t) :
    halfCount S p + halfCount S p.swap +
      (if Sum.inl p.1.1 ∈ S ∧ Sum.inl p.1.2 ∈ S then 1 else 0) ≤ 2 * q + 1 := by
  have h1 := halfCount_le hS p
  have h2 := halfCount_le hS p.swap
  have h3 := midCount_add_swap hS p
  by_cases ha : Sum.inl p.1.1 ∈ S <;> by_cases hb : Sum.inl p.1.2 ∈ S
  · have h4 := halfCount_le_of_start hS p ha
    have h5 := halfCount_le_of_start hS p.swap hb
    simp only [ha, hb, and_self, ↓reduceIte]
    omega
  · simp only [ha, hb, and_false, ↓reduceIte]
    omega
  · simp only [ha, hb, false_and, ↓reduceIte]
    omega
  · simp only [ha, hb, and_self, ↓reduceIte]
    omega

/-- **The instance of `a`.** A stable set has at most `1 + (2 q + 1) C(m, 2)` vertices in the
instance of a set `a` of `m` vertices; doubled. -/
theorem two_mul_card_inst_le (hS : IsIndependentSet (gadget t (2 * q)) S) (a : Finset (Fin t)) :
    2 * (univ.filter fun v : GadgetVertex t (2 * q) => v ∈ S ∧ InInst a v).card ≤
      2 + (2 * q + 1) * (a.card * (a.card - 1)) := by
  rw [card_filter_gadget]
  have h1 : (univ.filter fun i : Fin t =>
      (Sum.inl i : GadgetVertex t (2 * q)) ∈ S ∧ InInst (q := q) a (Sum.inl i)) =
        a.filter fun i => (Sum.inl i : GadgetVertex t (2 * q)) ∈ S := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, InInst, Sum.elim_inl]
    exact and_comm
  have h2 : ∀ p : OrdPair t, (univ.filter fun s : Fin (2 * q + 1) =>
      (Sum.inr (p, s) : GadgetVertex t (2 * q)) ∈ S ∧ InInst (q := q) a (Sum.inr (p, s))).card =
        if p.1.1 ∈ a ∧ p.1.2 ∈ a then halfCount S p else 0 := by
    intro p
    by_cases hA : p.1.1 ∈ a ∧ p.1.2 ∈ a
    · simp only [InInst, Sum.elim_inr, hA, and_self, and_true, ↓reduceIte]
      rfl
    · simp only [InInst, Sum.elim_inr, hA, and_false, Finset.filter_false, Finset.card_empty,
        ↓reduceIte]
  rw [h1, Finset.sum_congr rfl fun p _ => h2 p]
  have h3 := two_mul_sum_pairs_le a (fun i => (Sum.inl i : GadgetVertex t (2 * q)) ∈ S)
    (halfCount S) (2 * q + 1) (halfCount_pair_le hS)
  set x := (a.filter fun i => (Sum.inl i : GadgetVertex t (2 * q)) ∈ S).card with hx
  have h4 : 2 * x ≤ 2 + x * (x - 1) := by
    rcases x with _ | _ | x
    · omega
    · omega
    · have : (x + 1 + 1) * (x + 1 + 1 - 1) = x * x + 3 * x + 2 := by
        rw [Nat.add_sub_cancel]
        ring
      omega
  omega

/-- **The middle vertices.** A stable set has at most `C(m, 2)` of the middle vertices of the
paths between `m` vertices; doubled. -/
theorem two_mul_card_mid_le (hS : IsIndependentSet (gadget t (2 * q)) S) (a : Finset (Fin t)) :
    2 * (univ.filter fun v : GadgetVertex t (2 * q) => v ∈ S ∧ InMid a v).card ≤
      a.card * (a.card - 1) := by
  rw [card_filter_gadget]
  have h1 : (univ.filter fun i : Fin t =>
      (Sum.inl i : GadgetVertex t (2 * q)) ∈ S ∧ InMid (q := q) a (Sum.inl i)) = ∅ := by
    ext i
    simp [InMid]
  have h2 : ∀ p : OrdPair t, (univ.filter fun s : Fin (2 * q + 1) =>
      (Sum.inr (p, s) : GadgetVertex t (2 * q)) ∈ S ∧ InMid (q := q) a (Sum.inr (p, s))).card ≤
        if p.1.1 ∈ a ∧ p.1.2 ∈ a then midCount S p else 0 := by
    intro p
    rw [card_filter_last _ fun s hs => hs.2.2]
    unfold midCount
    by_cases hA : p.1.1 ∈ a ∧ p.1.2 ∈ a
    · simp only [InMid, Sum.elim_inr, hA, and_self, Fin.val_last, and_true, ↓reduceIte, le_refl]
    · simp only [InMid, Sum.elim_inr, hA, false_and, and_false, ↓reduceIte, le_refl]
  rw [h1, Finset.card_empty, zero_add]
  have h3 := two_mul_sum_pairs_le a (fun _ => False) (midCount S) 1 (fun p => by
    simp only [false_and, ↓reduceIte, add_zero]
    exact midCount_add_swap hS p)
  have h4 := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (OrdPair t))) => h2 p
  rw [one_mul] at h3
  omega

end Lemmata.AverageCaseSTAB
