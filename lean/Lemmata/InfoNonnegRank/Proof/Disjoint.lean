module

public import Lemmata.InfoNonnegRank.Defs
public import Lemmata.InfoNonnegRank.Proof.Product

@[expose] public section

/-!
# Common information of unique disjointness given disjointness

A rank-one term of a nonnegative completion of the unique disjointness matrix is supported on a
rectangle without pairs that intersect in one element. By the counting lemma of Kaibel and Weltge
such a rectangle contains at most `2 ^ n` disjoint pairs. So given the seed, the entropy of the
row and column on the disjoint pairs is at most `n log 2`, while without the seed it is
`n log 3`.
-/

namespace Lemmata.InfoNonnegRank

open Real Lemmata.ExtendedFormulations Lemmata.XCLowerBounds

section Entropy

variable {β : Type*} [Fintype β]

/-- The entropy of a distribution that vanishes outside a finite set `S` is at most
`log |S|`. -/
theorem entropy_le_log_support (q : β → ℝ) (hq : IsDistribution q) (S : Finset β)
    (hS : ∀ x, x ∉ S → q x = 0) : entropy q ≤ log S.card := by
  have e1 : entropy q = ∑ x : S, negMulLog (q x) := by
    rw [entropy, Finset.sum_coe_sort S fun x => negMulLog (q x)]
    exact (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by
      rw [hS x hx, negMulLog_zero]).symm
  have hd : IsDistribution fun x : S => q x := by
    refine ⟨fun x => hq.1 x, ?_⟩
    rw [Finset.sum_coe_sort S q, Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hS x hx]
    exact hq.2
  have h := entropy_le_log_card hd
  rw [Fintype.card_coe] at h
  rw [e1]
  exact h

end Entropy

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
theorem disjointCondition_nonneg (z : Unit) (a b : Finset α) : 0 ≤ disjointCondition α z a b := by
  unfold disjointCondition
  split_ifs <;> norm_num

/-- The number of disjoint pairs, as a sum of indicators. -/
theorem sum_disjoint_indicator :
    ∑ a : Finset α, ∑ b : Finset α, (if Disjoint a b then (1 : ℝ) else 0) =
      (3 : ℝ) ^ Fintype.card α := by
  have h := card_disjoint_pairs (α := α)
  rw [Finset.card_filter, Fintype.sum_prod_type] at h
  have h' : ((∑ a : Finset α, ∑ b : Finset α, if Disjoint a b then 1 else 0 : ℕ) : ℝ) =
      ((3 ^ Fintype.card α : ℕ) : ℝ) := by rw [h]
  push_cast at h'
  exact h'

/-- **Rectangles without uniquely intersecting pairs.** If `p a * q b = 0` whenever `a` and `b`
have exactly one common element, then at most `2 ^ n` disjoint pairs have `p a * q b ≠ 0`. -/
theorem card_support_disjoint (p q : Finset α → ℝ)
    (h : ∀ a b, (a ∩ b).card = 1 → p a * q b = 0) :
    (Finset.univ.filter fun t : Finset α × Finset α =>
      Disjoint t.1 t.2 ∧ p t.1 * q t.2 ≠ 0).card ≤ 2 ^ Fintype.card α := by
  refine Lemmata.XCLowerBounds.Proof.disjoint_pairs_bound _
    (fun t ht => (Finset.mem_filter.mp ht).2.1) fun t ht s hs hcard => ?_
  have h1 := (Finset.mem_filter.mp ht).2.2
  have h2 := (Finset.mem_filter.mp hs).2.2
  have h3 := h t.1 s.2 hcard
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact h1 (by rw [h4, zero_mul])
  · exact h2 (by rw [h4, mul_zero])

/-- The logarithm of the number of disjoint pairs of positive weight is at most `n log 2`. -/
theorem log_card_support_disjoint_le (p q : Finset α → ℝ)
    (h : ∀ a b, (a ∩ b).card = 1 → p a * q b = 0) :
    log ((Finset.univ.filter fun t : Finset α × Finset α =>
      Disjoint t.1 t.2 ∧ p t.1 * q t.2 ≠ 0).card : ℝ) ≤ Fintype.card α * log 2 := by
  have hcard := card_support_disjoint p q h
  have hn : (0 : ℝ) ≤ Fintype.card α * log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (log_pos one_lt_two).le
  rcases Nat.eq_zero_or_pos (Finset.univ.filter fun t : Finset α × Finset α =>
    Disjoint t.1 t.2 ∧ p t.1 * q t.2 ≠ 0).card with h0 | h0
  · rw [h0, Nat.cast_zero, log_zero]
    exact hn
  · have h2 : ((Finset.univ.filter fun t : Finset α × Finset α =>
        Disjoint t.1 t.2 ∧ p t.1 * q t.2 ≠ 0).card : ℝ) ≤ (2 : ℝ) ^ Fintype.card α := by
      exact_mod_cast hcard
    calc log _ ≤ log ((2 : ℝ) ^ Fintype.card α) := log_le_log (by exact_mod_cast h0) h2
      _ = Fintype.card α * log 2 := log_pow _ _

namespace Proof

/-- **Recoding disjoint sets.** Let `p` and `q` be nonnegative functions on the subsets of an
`n`-element set with `p a * q b = 0` whenever `a` and `b` have exactly one common element. Then
at most `2 ^ n` disjoint pairs have positive weight `p a * q b`, and the distribution on the
disjoint pairs proportional to `p a * q b` has entropy at most `n log 2`. -/
theorem recoding_disjoint (p q : Finset α → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (h : ∀ a b, (a ∩ b).card = 1 → p a * q b = 0) :
    (Finset.univ.filter fun t : Finset α × Finset α =>
        Disjoint t.1 t.2 ∧ p t.1 * q t.2 ≠ 0).card ≤ 2 ^ Fintype.card α ∧
      entropy (fun t : Finset α × Finset α => (if Disjoint t.1 t.2 then p t.1 * q t.2 else 0) /
        ∑ s : Finset α × Finset α, if Disjoint s.1 s.2 then p s.1 * q s.2 else 0) ≤
          Fintype.card α * log 2 := by
  have hcard := card_support_disjoint p q h
  refine ⟨hcard, ?_⟩
  set W := ∑ s : Finset α × Finset α, if Disjoint s.1 s.2 then p s.1 * q s.2 else 0 with hW
  have hn : (0 : ℝ) ≤ Fintype.card α * log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (log_pos one_lt_two).le
  by_cases hW0 : W = 0
  · have e : (fun t : Finset α × Finset α =>
        (if Disjoint t.1 t.2 then p t.1 * q t.2 else 0) / W) = 0 := by
      funext t
      rw [hW0, div_zero]
      rfl
    rw [e, entropy_zero]
    exact hn
  · have hterm : ∀ s : Finset α × Finset α,
        0 ≤ (if Disjoint s.1 s.2 then p s.1 * q s.2 else 0) := fun s => by
      split_ifs
      · exact mul_nonneg (hp _) (hq _)
      · exact le_rfl
    have hWpos : 0 < W := lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hterm s) (Ne.symm hW0)
    have hd : IsDistribution fun t : Finset α × Finset α =>
        (if Disjoint t.1 t.2 then p t.1 * q t.2 else 0) / W :=
      ⟨fun t => div_nonneg (hterm t) hWpos.le, by rw [← Finset.sum_div, div_self hW0]⟩
    have hsupp := entropy_le_log_support _ hd
      (Finset.univ.filter fun t : Finset α × Finset α => Disjoint t.1 t.2 ∧ p t.1 * q t.2 ≠ 0)
      (fun t ht => by
        have ht' : ¬(Disjoint t.1 t.2 ∧ p t.1 * q t.2 ≠ 0) := fun hc =>
          ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        by_cases hdis : Disjoint t.1 t.2
        · have : p t.1 * q t.2 = 0 := by
            by_contra hne
            exact ht' ⟨hdis, hne⟩
          simp [hdis, this]
        · simp [hdis])
    exact hsupp.trans (log_card_support_disjoint_le p q h)

end Proof

end Lemmata.InfoNonnegRank
