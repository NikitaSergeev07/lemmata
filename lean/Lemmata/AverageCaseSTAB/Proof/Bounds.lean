module

public import Lemmata.AverageCaseSTAB.Proof.Stable

@[expose] public section

/-!
# The values of stable sets on the instances

For a set `a` of `m` vertices of the complete graph, a stable set of the gadget with `x` vertices
in `a` has at most `x + (2 q + 1) C(m, 2) - C(x, 2)` vertices in the instance of `a`, and at most
`C(m, 2)` of its middle vertices. The stable set `S(b)` attains both bounds, with
`x = |a ∩ b|`. The statements are doubled, so that they are about ordered pairs.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

variable {t q : ℕ}

/-! ### Sums over the pairs inside a set -/

section Pairs

variable (a : Finset (Fin t)) (P : Fin t → Prop) [DecidablePred P] (h : OrdPair t → ℕ) (K : ℕ)

/-- The number of ordered pairs inside the part of `a` with the property `P`, as a sum. -/
theorem sum_pairs_filter :
    ∑ p : OrdPair t, (if (p.1.1 ∈ a ∧ p.1.2 ∈ a) ∧ P p.1.1 ∧ P p.1.2 then 1 else 0) =
      (a.filter P).card * ((a.filter P).card - 1) := by
  rw [← card_ordPair_filter (a.filter P), Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finset.mem_filter]
  congr 1
  exact propext ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, h2, h4⟩,
    fun ⟨⟨h1, h3⟩, h2, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩

/-- The number of ordered pairs inside `a`, as a sum. -/
theorem sum_pairs :
    ∑ p : OrdPair t, (if p.1.1 ∈ a ∧ p.1.2 ∈ a then K else 0) = K * (a.card * (a.card - 1)) := by
  rw [← card_ordPair_filter a, Finset.card_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp

/-- The doubled sum over the pairs inside `a`, as a sum over the two directions. -/
theorem two_mul_sum_inside :
    2 * ∑ p : OrdPair t, (if p.1.1 ∈ a ∧ p.1.2 ∈ a then h p else 0) =
      ∑ p : OrdPair t, (if p.1.1 ∈ a ∧ p.1.2 ∈ a then h p + h p.swap else 0) := by
  rw [two_mul_sum_ordPair]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hsw : (p.swap.1.1 ∈ a ∧ p.swap.1.2 ∈ a) ↔ (p.1.1 ∈ a ∧ p.1.2 ∈ a) := and_comm
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hsw.mpr h1) h2
  · exact absurd (hsw.mp h2) h1
  · rfl

/-- An upper bound for a doubled sum over the pairs inside `a`. -/
theorem two_mul_sum_pairs_le
    (hK : ∀ p : OrdPair t, h p + h p.swap + (if P p.1.1 ∧ P p.1.2 then 1 else 0) ≤ K) :
    2 * ∑ p : OrdPair t, (if p.1.1 ∈ a ∧ p.1.2 ∈ a then h p else 0) +
        (a.filter P).card * ((a.filter P).card - 1) ≤ K * (a.card * (a.card - 1)) := by
  rw [two_mul_sum_inside, ← sum_pairs_filter, ← sum_pairs, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hA : p.1.1 ∈ a ∧ p.1.2 ∈ a
  · simp only [hA, and_self, true_and, ↓reduceIte]
    exact hK p
  · simp only [hA, false_and, ↓reduceIte, add_zero, le_refl]

/-- The value of a doubled sum over the pairs inside `a`. -/
theorem two_mul_sum_pairs_eq
    (hK : ∀ p : OrdPair t, h p + h p.swap + (if P p.1.1 ∧ P p.1.2 then 1 else 0) = K) :
    2 * ∑ p : OrdPair t, (if p.1.1 ∈ a ∧ p.1.2 ∈ a then h p else 0) +
        (a.filter P).card * ((a.filter P).card - 1) = K * (a.card * (a.card - 1)) := by
  rw [two_mul_sum_inside, ← sum_pairs_filter, ← sum_pairs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hA : p.1.1 ∈ a ∧ p.1.2 ∈ a
  · simp only [hA, and_self, true_and, ↓reduceIte]
    exact hK p
  · simp only [hA, false_and, ↓reduceIte, add_zero]

end Pairs

/-- The number of positions with a property that only the last position can have. -/
theorem card_filter_last {n : ℕ} (R : Fin (n + 1) → Prop) [DecidablePred R]
    (hR : ∀ s, R s → (s : ℕ) = n) :
    (univ.filter R).card = if R (Fin.last n) then 1 else 0 := by
  by_cases h : R (Fin.last n)
  · have e : univ.filter R = {Fin.last n} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hs => Fin.ext (hR s hs), fun hs => hs ▸ h⟩
    rw [e, Finset.card_singleton]
    simp only [h, ↓reduceIte]
  · have e : univ.filter R = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hs
      have : s = Fin.last n := Fin.ext (hR s hs)
      exact h (this ▸ hs)
    rw [e, Finset.card_empty]
    simp only [h, ↓reduceIte]

/-! ### The stable set of a set of vertices -/

/-- The doubled number of vertices of `S(b)` in the instance of `a`. -/
theorem two_mul_card_stab_inst (a b : Finset (Fin t)) :
    2 * (univ.filter fun v : GadgetVertex t (2 * q) => InStab b v ∧ InInst a v).card +
        (a ∩ b).card * ((a ∩ b).card - 1) =
      2 * (a ∩ b).card + (2 * q + 1) * (a.card * (a.card - 1)) := by
  rw [card_filter_gadget]
  have h1 : (univ.filter fun i : Fin t =>
      InStab (q := q) b (Sum.inl i) ∧ InInst (q := q) a (Sum.inl i)) = a ∩ b := by
    ext i
    rw [Finset.mem_filter, Finset.mem_inter]
    simp only [Finset.mem_univ, true_and, InStab, InInst, Sum.elim_inl]
    exact and_comm
  have h2 : ∀ p : OrdPair t, (univ.filter fun s : Fin (2 * q + 1) =>
      InStab b (Sum.inr (p, s)) ∧ InInst (q := q) a (Sum.inr (p, s))).card =
        if p.1.1 ∈ a ∧ p.1.2 ∈ a then q + (if Keeps b p then 1 else 0) else 0 := by
    intro p
    by_cases hA : p.1.1 ∈ a ∧ p.1.2 ∈ a
    · simp only [InInst, Sum.elim_inr, hA, and_self, and_true, ↓reduceIte]
      exact card_inStab_half b p
    · simp only [InInst, Sum.elim_inr, hA, and_false, Finset.filter_false, Finset.card_empty,
        ↓reduceIte]
  rw [h1, Finset.sum_congr rfl fun p _ => h2 p]
  have h3 := two_mul_sum_pairs_eq a (fun i => i ∈ b)
    (fun p => q + if Keeps b p then 1 else 0) (2 * q + 1) (fun p => by
      have := keeps_add_keeps b p
      omega)
  rw [Finset.filter_mem_eq_inter] at h3
  omega

/-- The doubled number of middle vertices of `S(b)` between the vertices of `a`. -/
theorem two_mul_card_stab_mid (a b : Finset (Fin t)) :
    2 * (univ.filter fun v : GadgetVertex t (2 * q) => InStab b v ∧ InMid a v).card +
        (a ∩ b).card * ((a ∩ b).card - 1) = a.card * (a.card - 1) := by
  rw [card_filter_gadget]
  have h1 : (univ.filter fun i : Fin t =>
      InStab (q := q) b (Sum.inl i) ∧ InMid (q := q) a (Sum.inl i)) = ∅ := by
    ext i
    simp [InMid]
  have h2 : ∀ p : OrdPair t, (univ.filter fun s : Fin (2 * q + 1) =>
      InStab b (Sum.inr (p, s)) ∧ InMid (q := q) a (Sum.inr (p, s))).card =
        if p.1.1 ∈ a ∧ p.1.2 ∈ a then (if Keeps b p then 1 else 0) else 0 := by
    intro p
    rw [card_filter_last _ fun s hs => hs.2.2]
    have hlast : ((Fin.last (2 * q) : Fin (2 * q + 1)) : ℕ) = 2 * q := rfl
    by_cases hA : p.1.1 ∈ a ∧ p.1.2 ∈ a
    · by_cases hk : Keeps b p
      · have := (inStab_mid_iff b p (Fin.last (2 * q)) hlast).mpr hk
        simp only [InMid, Sum.elim_inr, hA, and_self, hlast, this, hk, ↓reduceIte]
      · have := (inStab_mid_iff b p (Fin.last (2 * q)) hlast).not.mpr hk
        simp only [this, false_and, hA, and_self, hk, ↓reduceIte]
    · simp only [InMid, Sum.elim_inr, hA, false_and, and_false, ↓reduceIte]
  rw [h1, Finset.card_empty, zero_add, Finset.sum_congr rfl fun p _ => h2 p]
  have h3 := two_mul_sum_pairs_eq a (fun i => i ∈ b) (fun p => if Keeps b p then 1 else 0) 1
    (fun p => keeps_add_keeps b p)
  rw [Finset.filter_mem_eq_inter, one_mul] at h3
  exact h3

end Lemmata.AverageCaseSTAB
