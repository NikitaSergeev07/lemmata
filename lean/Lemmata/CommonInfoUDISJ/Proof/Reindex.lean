module

public import Lemmata.CommonInfoUDISJ.Proof.Seed
public import Lemmata.CommonInfoUDISJ.Defs

@[expose] public section

/-!
# From 0/1 vectors to subsets

The information of a seed does not depend on the names of the rows, the columns and the values of
the condition. This carries the bound for matrices on 0/1 vectors over to matrices whose rows and
columns are the subsets of the ground set.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- 0/1 vectors as subsets. -/
def vecSet : (α → Bool) ≃ Finset α where
  toFun a := Finset.univ.filter fun i => a i = true
  invFun s := fun i => decide (i ∈ s)
  left_inv a := by
    funext i
    simp
  right_inv s := by
    ext i
    simp

theorem mem_vecSet (a : α → Bool) (i : α) : i ∈ vecSet a ↔ a i = true := by
  simp [vecSet]

omit [DecidableEq α] in
theorem rowW_eq_ite (c a : α → Bool) :
    rowW c a = if ∀ i, ¬(c i = true ∧ a i = true) then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ => by
      have := h i
      simp only [rowBit, this, ↓reduceIte]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [rowBit, hi, and_self, ↓reduceIte])

omit [DecidableEq α] in
theorem colW_eq_ite (c b : α → Bool) :
    colW c b = if ∀ i, ¬(c i = false ∧ b i = true) then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ => by
      have := h i
      simp only [colBit, this, ↓reduceIte]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [colBit, hi, and_self, ↓reduceIte])

/-- The condition of unique disjointness on subsets is the condition on 0/1 vectors. -/
theorem udisjCondition_vecSet (c a b : α → Bool) :
    udisjCondition α (vecSet c) (vecSet a) (vecSet b) = boolCond α c a b := by
  have h1 : Disjoint (vecSet a) (vecSet c) ↔ ∀ i, ¬(c i = true ∧ a i = true) := by
    rw [Finset.disjoint_left]
    simp only [mem_vecSet]
    exact ⟨fun h i hi => h hi.2 hi.1, fun h i ha hc => h i ⟨hc, ha⟩⟩
  have h2 : vecSet b ⊆ vecSet c ↔ ∀ i, ¬(c i = false ∧ b i = true) := by
    rw [Finset.subset_iff]
    simp only [mem_vecSet]
    constructor
    · rintro h i ⟨hc, hb⟩
      rw [h hb] at hc
      exact Bool.noConfusion hc
    · intro h i hb
      by_contra hc
      exact h i ⟨by simpa using hc, hb⟩
  rw [boolCond, rowW_eq_ite, colW_eq_ite, udisjCondition]
  simp only [h1, h2]
  split_ifs <;> first | (exfalso; tauto) | norm_num

omit [Fintype α] in
theorem udisjCondition_nonneg (c a b : Finset α) : 0 ≤ udisjCondition α c a b := by
  unfold udisjCondition
  split_ifs <;> norm_num

/-- A matrix on subsets with the pattern of unique disjointness has the pattern on 0/1
vectors. -/
theorem isBoolPattern_of_finset {M : Matrix (Finset α) (Finset α) ℝ} {ε : ℝ}
    (h0 : ∀ a b, Disjoint a b → M a b = 1) (h1 : ∀ a b, (a ∩ b).card = 1 → M a b = 1 - ε) :
    IsBoolPattern ε fun a b => M (vecSet a) (vecSet b) := by
  refine ⟨fun a b h => h0 _ _ ?_, fun a b j ha hb h => h1 _ _ ?_⟩
  · rw [Finset.disjoint_left]
    intro i hia hib
    exact h i ⟨(mem_vecSet a i).mp hia, (mem_vecSet b i).mp hib⟩
  · have e : vecSet a ∩ vecSet b = {j} := by
      ext i
      simp only [Finset.mem_inter, mem_vecSet, Finset.mem_singleton]
      constructor
      · rintro ⟨hia, hib⟩
        by_contra hij
        exact h i hij ⟨hia, hib⟩
      · rintro rfl
        exact ⟨ha, hb⟩
    rw [e, Finset.card_singleton]

namespace Proof

/-- **Common information of unique disjointness.** For a nonnegative matrix on the subsets of an
`n`-element set with entries `1` on disjoint pairs and `1 - ε` on pairs with exactly one common
element, the common information given the condition of unique disjointness is at least
`log 2 · ε · n / 8`. -/
theorem commonInfo_udisj (M : Matrix (Finset α) (Finset α) ℝ) (ε : ℝ) (hM0 : ∀ a b, 0 ≤ M a b)
    (h0 : ∀ a b, Disjoint a b → M a b = 1) (h1 : ∀ a b, (a ∩ b).card = 1 → M a b = 1 - ε) :
    log 2 * ε * Fintype.card α / 8 ≤ commonInfoGiven M (udisjCondition α) := by
  refine le_commonInfoGiven hM0 fun k T U h => ?_
  have hre := seedInfo_reindex_index (ω := udisjCondition α) (T := T) (U := U)
    udisjCondition_nonneg h.1 h.2.1 vecSet vecSet vecSet
  rw [← hre]
  have hcond : (fun z a b => udisjCondition α (vecSet z) (vecSet a) (vecSet b)) = boolCond α := by
    funext z a b
    exact udisjCondition_vecSet z a b
  rw [hcond]
  exact seedInfo_boolCond_ge (M := fun a b => M (vecSet a) (vecSet b)) (fun a b => hM0 _ _)
    (isBoolPattern_of_finset h0 h1) ⟨fun a k => h.1 _ _, fun k b => h.2.1 _ _, fun a b => h.2.2 _ _⟩

end Proof

end Lemmata.CommonInfoUDISJ
