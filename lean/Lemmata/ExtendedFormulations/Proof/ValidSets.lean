module

public import Lemmata.ExtendedFormulations.Defs.Correlation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Valid sets of disjoint pairs

The combinatorial lemma of Kaibel and Weltge: a valid set of pairs of subsets of an `n`-element
set has at most `2 ^ n` elements. The proof removes one element of the ground set and splits the
valid set into two parts on which the removal is injective.
-/

namespace Lemmata.ExtendedFormulations

variable {α : Type*} [DecidableEq α]

/-- A set `R` of pairs of subsets is **valid**: the two sets of every pair are disjoint, and for
any two pairs `(a, b)` and `(a', b')` of `R` the intersection `a ∩ b'` does not have exactly one
element. -/
def IsValidSet (R : Finset (Finset α × Finset α)) : Prop :=
  (∀ p ∈ R, Disjoint p.1 p.2) ∧ ∀ p ∈ R, ∀ q ∈ R, (p.1 ∩ q.2).card ≠ 1

/-- Two sets that agree after erasing `x` and agree on the membership of `x` are equal. -/
theorem eq_of_erase_eq {a b : Finset α} {x : α} (h : a.erase x = b.erase x)
    (hx : x ∈ a ↔ x ∈ b) : a = b := by
  ext y
  by_cases hy : y = x
  · rw [hy]
    exact hx
  · have h1 : y ∈ a.erase x ↔ y ∈ b.erase x := by rw [h]
    simpa [hy] using h1

/-- **The lemma of Kaibel and Weltge.** A valid set of pairs of subsets of a set `S` has at most
`2 ^ |S|` elements. -/
theorem IsValidSet.card_le (S : Finset α) :
    ∀ R : Finset (Finset α × Finset α), (∀ p ∈ R, p.1 ⊆ S ∧ p.2 ⊆ S) → IsValidSet R →
      R.card ≤ 2 ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    intro R hS _
    rw [Finset.card_empty, pow_zero, Finset.card_le_one]
    intro p hp q hq
    have h1 := hS p hp
    have h2 := hS q hq
    rw [Finset.subset_empty, Finset.subset_empty] at h1 h2
    exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
  | insert x S hx ih =>
    intro R hS hR
    set g : Finset α × Finset α → Finset α × Finset α := fun p => (p.1.erase x, p.2.erase x)
      with hg
    set R₁ := R.filter fun p => x ∉ p.2 ∧ (x ∈ p.1 ∨ (insert x p.1, p.2) ∉ R) with hR₁
    set R₂ := R.filter fun p => x ∉ p.1 ∧ (x ∈ p.2 ∨ (p.1, insert x p.2) ∉ R) with hR₂
    -- the two parts cover `R`
    have hcover : R ⊆ R₁ ∪ R₂ := by
      intro p hp
      rw [Finset.mem_union, hR₁, hR₂, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : x ∈ p.1
      · have h2 : x ∉ p.2 := fun h2 => Finset.disjoint_left.mp (hR.1 p hp) h1 h2
        exact Or.inl ⟨hp, h2, Or.inl h1⟩
      · by_cases h2 : x ∈ p.2
        · exact Or.inr ⟨hp, h1, Or.inl h2⟩
        · by_cases h3 : (insert x p.1, p.2) ∈ R
          · by_cases h4 : (p.1, insert x p.2) ∈ R
            · exfalso
              refine hR.2 _ h3 _ h4 ?_
              have e : insert x p.1 ∩ insert x p.2 = {x} := by
                rw [← Finset.insert_inter_distrib, Finset.disjoint_iff_inter_eq_empty.mp
                  (hR.1 p hp)]
                rfl
              change (insert x p.1 ∩ insert x p.2).card = 1
              rw [e, Finset.card_singleton]
            · exact Or.inr ⟨hp, h1, Or.inr h4⟩
          · exact Or.inl ⟨hp, h2, Or.inr h3⟩
    -- removing `x` is injective on both parts
    have hinj₁ : Set.InjOn g R₁ := by
      intro p hp q hq hpq
      rw [Finset.mem_coe, hR₁, Finset.mem_filter] at hp hq
      simp only [hg, Prod.mk.injEq] at hpq
      have h2 : p.2 = q.2 := by
        rw [← Finset.erase_eq_of_notMem hp.2.1, ← Finset.erase_eq_of_notMem hq.2.1]
        exact hpq.2
      by_cases hx1 : x ∈ p.1 ↔ x ∈ q.1
      · exact Prod.ext (eq_of_erase_eq hpq.1 hx1) h2
      · exfalso
        by_cases hp1 : x ∈ p.1
        · have hq1 : x ∉ q.1 := fun h => hx1 ⟨fun _ => h, fun _ => hp1⟩
          have e : insert x q.1 = p.1 := by
            rw [← Finset.erase_eq_of_notMem hq1, ← hpq.1, Finset.insert_erase hp1]
          rcases hq.2.2 with h | h
          · exact hq1 h
          · exact h (by rw [e, ← h2]; exact hp.1)
        · have hq1 : x ∈ q.1 := by
            by_contra hq1
            exact hx1 ⟨fun h => absurd h hp1, fun h => absurd h hq1⟩
          have e : insert x p.1 = q.1 := by
            rw [← Finset.erase_eq_of_notMem hp1, hpq.1, Finset.insert_erase hq1]
          rcases hp.2.2 with h | h
          · exact hp1 h
          · exact h (by rw [e, h2]; exact hq.1)
    have hinj₂ : Set.InjOn g R₂ := by
      intro p hp q hq hpq
      rw [Finset.mem_coe, hR₂, Finset.mem_filter] at hp hq
      simp only [hg, Prod.mk.injEq] at hpq
      have h1 : p.1 = q.1 := by
        rw [← Finset.erase_eq_of_notMem hp.2.1, ← Finset.erase_eq_of_notMem hq.2.1]
        exact hpq.1
      by_cases hx2 : x ∈ p.2 ↔ x ∈ q.2
      · exact Prod.ext h1 (eq_of_erase_eq hpq.2 hx2)
      · exfalso
        by_cases hp2 : x ∈ p.2
        · have hq2 : x ∉ q.2 := fun h => hx2 ⟨fun _ => h, fun _ => hp2⟩
          have e : insert x q.2 = p.2 := by
            rw [← Finset.erase_eq_of_notMem hq2, ← hpq.2, Finset.insert_erase hp2]
          rcases hq.2.2 with h | h
          · exact hq2 h
          · exact h (by rw [e, ← h1]; exact hp.1)
        · have hq2 : x ∈ q.2 := by
            by_contra hq2
            exact hx2 ⟨fun h => absurd h hp2, fun h => absurd h hq2⟩
          have e : insert x p.2 = q.2 := by
            rw [← Finset.erase_eq_of_notMem hp2, hpq.2, Finset.insert_erase hq2]
          rcases hp.2.2 with h | h
          · exact hp2 h
          · exact h (by rw [e, h1]; exact hq.1)
    -- the images are valid sets over `S`
    have hsub : ∀ p ∈ R, (g p).1 ⊆ S ∧ (g p).2 ⊆ S := by
      intro p hp
      have h := hS p hp
      constructor
      · intro y hy
        rw [Finset.mem_erase] at hy
        exact (Finset.mem_insert.mp (h.1 hy.2)).resolve_left hy.1
      · intro y hy
        rw [Finset.mem_erase] at hy
        exact (Finset.mem_insert.mp (h.2 hy.2)).resolve_left hy.1
    have hdisj : ∀ p ∈ R, Disjoint (g p).1 (g p).2 := fun p hp =>
      (hR.1 p hp).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have hvalid₁ : IsValidSet (R₁.image g) := by
      refine ⟨fun p' hp' => ?_, fun p' hp' q' hq' => ?_⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
        exact hdisj p (Finset.mem_filter.mp hp).1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
        rw [hR₁, Finset.mem_filter] at hp hq
        have e : (g p).1 ∩ (g q).2 = p.1 ∩ q.2 := by
          ext y
          simp only [hg, Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, h1⟩, _, h2⟩
            exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            have hy : y ≠ x := fun h => hq.2.1 (h ▸ h2)
            exact ⟨⟨hy, h1⟩, hy, h2⟩
        rw [e]
        exact hR.2 p hp.1 q hq.1
    have hvalid₂ : IsValidSet (R₂.image g) := by
      refine ⟨fun p' hp' => ?_, fun p' hp' q' hq' => ?_⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
        exact hdisj p (Finset.mem_filter.mp hp).1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
        rw [hR₂, Finset.mem_filter] at hp hq
        have e : (g p).1 ∩ (g q).2 = p.1 ∩ q.2 := by
          ext y
          simp only [hg, Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, h1⟩, _, h2⟩
            exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            have hy : y ≠ x := fun h => hp.2.1 (h ▸ h1)
            exact ⟨⟨hy, h1⟩, hy, h2⟩
        rw [e]
        exact hR.2 p hp.1 q hq.1
    have hS₁ : ∀ p' ∈ R₁.image g, p'.1 ⊆ S ∧ p'.2 ⊆ S := by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
      exact hsub p (Finset.mem_filter.mp hp).1
    have hS₂ : ∀ p' ∈ R₂.image g, p'.1 ⊆ S ∧ p'.2 ⊆ S := by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
      exact hsub p (Finset.mem_filter.mp hp).1
    have h₁ := ih (R₁.image g) hS₁ hvalid₁
    have h₂ := ih (R₂.image g) hS₂ hvalid₂
    rw [Finset.card_image_of_injOn hinj₁] at h₁
    rw [Finset.card_image_of_injOn hinj₂] at h₂
    calc R.card ≤ (R₁ ∪ R₂).card := Finset.card_le_card hcover
      _ ≤ R₁.card + R₂.card := Finset.card_union_le _ _
      _ ≤ 2 ^ S.card + 2 ^ S.card := Nat.add_le_add h₁ h₂
      _ = 2 ^ (insert x S).card := by
        rw [Finset.card_insert_of_notMem hx, pow_succ]
        ring

end Lemmata.ExtendedFormulations
