module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Families of triples with large pairwise intersections

A family of three-element subsets of a set with `k ≥ 6` elements in which any two members have at
least two common elements has at most `k - 2` members. This is the case of the Erdős–Ko–Rado
theorem for `2`-intersecting families of triples, and it has a short direct proof: either all
members contain a common pair, or all members lie in a common set of four elements.
-/

namespace Lemmata.MatchingSchemes

open Finset

variable {P : Type*} [DecidableEq P]

/-- Two distinct triples with at least two common elements have exactly two. -/
theorem card_inter_eq_two {A B : Finset P} (hA : A.card = 3) (hB : B.card = 3) (hAB : A ≠ B)
    (h : 2 ≤ (A ∩ B).card) : (A ∩ B).card = 2 := by
  by_contra hne
  have h3 : 3 ≤ (A ∩ B).card := by omega
  have e1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
  have e2 : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact hAB (e1.symm.trans e2)

/-- A triple that meets two triples `A`, `B` in two elements each, without containing their
intersection, lies in their union. -/
theorem subset_union_of_not_inter_subset {A B D : Finset P} (hD : D.card = 3)
    (hI : (A ∩ B).card = 2) (hDA : 2 ≤ (D ∩ A).card) (hDB : 2 ≤ (D ∩ B).card)
    (hn : ¬A ∩ B ⊆ D) : D ⊆ A ∪ B := by
  have h1 : (D ∩ (A ∩ B)).card ≤ 1 := by
    by_contra hc
    have h2 : 2 ≤ (D ∩ (A ∩ B)).card := by omega
    have e : D ∩ (A ∩ B) = A ∩ B := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hn (e ▸ inter_subset_left)
  have h2 := card_union_add_card_inter (D ∩ A) (D ∩ B)
  have e1 : D ∩ A ∪ D ∩ B = D ∩ (A ∪ B) := (inter_union_distrib_left D A B).symm
  have e2 : D ∩ A ∩ (D ∩ B) = D ∩ (A ∩ B) := by
    ext x
    simp only [mem_inter]
    tauto
  rw [e1, e2] at h2
  have h3 : D.card ≤ (D ∩ (A ∪ B)).card := by omega
  have e3 : D ∩ (A ∪ B) = D := eq_of_subset_of_card_le inter_subset_left h3
  exact e3 ▸ inter_subset_right

variable [Fintype P]

/-- **Erdős–Ko–Rado for triples with two common elements.** A family of three-element subsets of
a set with `k ≥ 6` elements in which any two members have at least two common elements has at
most `k - 2` members. -/
theorem card_le_of_two_intersecting (hk : 6 ≤ Fintype.card P) (F : Finset (Finset P))
    (h3 : ∀ s ∈ F, s.card = 3) (h2 : ∀ s ∈ F, ∀ s' ∈ F, s' ≠ s → 2 ≤ (s ∩ s').card) :
    F.card ≤ Fintype.card P - 2 := by
  by_cases h1 : F.card ≤ 1
  · omega
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < F.card)
  have hI : (A ∩ B).card = 2 :=
    card_inter_eq_two (h3 A hA) (h3 B hB) hAB (h2 A hA B hB (Ne.symm hAB))
  by_cases hall : ∀ C ∈ F, A ∩ B ⊆ C
  · -- all members contain the common pair
    have hsub : F ⊆ (univ \ (A ∩ B)).image fun x => insert x (A ∩ B) := by
      intro C hC
      have hd : (C \ (A ∩ B)).card = 1 := by
        rw [card_sdiff_of_subset (hall C hC), h3 C hC, hI]
      obtain ⟨x, hx⟩ := card_eq_one.mp hd
      have hxm : x ∈ C \ (A ∩ B) := by rw [hx]; exact mem_singleton_self x
      refine mem_image.mpr ⟨x, mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hxm).2⟩, ?_⟩
      rw [← sdiff_union_of_subset (hall C hC), hx]
      ext y
      simp only [mem_insert, mem_union, mem_singleton]
    calc F.card ≤ ((univ \ (A ∩ B)).image fun x => insert x (A ∩ B)).card := card_le_card hsub
      _ ≤ (univ \ (A ∩ B)).card := card_image_le
      _ = Fintype.card P - 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hI]
  · -- all members lie in the union of two of them
    push Not at hall
    obtain ⟨C, hC, hCn⟩ := hall
    have hY : (A ∪ B).card = 4 := by
      have := card_union_add_card_inter A B
      rw [h3 A hA, h3 B hB, hI] at this
      omega
    have hIA : A ∩ B ⊆ A := inter_subset_left
    have hIB : A ∩ B ⊆ B := inter_subset_right
    have key : ∀ D ∈ F, ¬A ∩ B ⊆ D → D ⊆ A ∪ B := by
      intro D hD hn
      have hDA : D ≠ A := fun h => hn (h ▸ hIA)
      have hDB : D ≠ B := fun h => hn (h ▸ hIB)
      exact subset_union_of_not_inter_subset (h3 D hD) hI (h2 D hD A hA (Ne.symm hDA))
        (h2 D hD B hB (Ne.symm hDB)) hn
    have hCY : C ⊆ A ∪ B := key C hC hCn
    have hCI : (C ∩ (A ∩ B)).card ≤ 1 := by
      by_contra hc
      have h2' : 2 ≤ (C ∩ (A ∩ B)).card := by omega
      have e : C ∩ (A ∩ B) = A ∩ B := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hCn (e ▸ inter_subset_left)
    have hsub : F ⊆ powersetCard 3 (A ∪ B) := by
      intro D hD
      refine mem_powersetCard.mpr ⟨?_, h3 D hD⟩
      by_cases hn : A ∩ B ⊆ D
      · by_cases hDC : D = C
        · exact hDC ▸ hCY
        · -- `D` is the common pair with one more element, which lies in `C`
          have hd : (D \ (A ∩ B)).card = 1 := by
            rw [card_sdiff_of_subset hn, h3 D hD, hI]
          obtain ⟨x, hx⟩ := card_eq_one.mp hd
          have hDeq : D = (A ∩ B) ∪ {x} := by
            rw [← hx, union_comm]
            exact (sdiff_union_of_subset hn).symm
          have h5 := h2 D hD C hC (Ne.symm hDC)
          have hxC : x ∈ C := by
            by_contra hxC
            have e : D ∩ C ⊆ C ∩ (A ∩ B) := by
              intro y hy
              rw [mem_inter] at hy
              refine mem_inter.mpr ⟨hy.2, ?_⟩
              have := hy.1
              rw [hDeq, mem_union, mem_singleton] at this
              rcases this with h | h
              · exact h
              · exact absurd (h ▸ hy.2) hxC
            have := card_le_card e
            omega
          rw [hDeq]
          exact union_subset (hIA.trans subset_union_left)
            (singleton_subset_iff.mpr (hCY hxC))
      · exact key D hD hn
    calc F.card ≤ (powersetCard 3 (A ∪ B)).card := card_le_card hsub
      _ = 4 := by rw [card_powersetCard, hY]; rfl
      _ ≤ Fintype.card P - 2 := by omega

end Lemmata.MatchingSchemes
