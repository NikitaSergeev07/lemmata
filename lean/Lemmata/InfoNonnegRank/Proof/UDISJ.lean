module

public import Lemmata.InfoNonnegRank.Proof.Disjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The common information of the completions of unique disjointness

For a nonnegative matrix with entries `1` at disjoint pairs and `0` at pairs with one common
element, every seed has information at least `n log (3/2)` given that the row and the column are
disjoint. Hence every such matrix has nonnegative rank at least `(3/2) ^ n`.
-/

namespace Lemmata.InfoNonnegRank

open Real Lemmata.ExtendedFormulations Lemmata.XCLowerBounds

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]
  {M : Matrix (Finset α) (Finset α) ℝ} {T : Matrix (Finset α) K ℝ} {U : Matrix K (Finset α) ℝ}

/-- The total weight of the condition of disjointness is the number of disjoint pairs. -/
theorem sum_disjointCondition (h0 : ∀ a b, Disjoint a b → M a b = 1) :
    ∑ z, ∑ a, ∑ b, disjointCondition α z a b * M a b = (3 : ℝ) ^ Fintype.card α := by
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [← sum_disjoint_indicator]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold disjointCondition
  split_ifs with hd
  · rw [h0 a b hd, mul_one]
  · rw [zero_mul]

omit [Fintype α] in
/-- The terms of a factorization vanish at the pairs with exactly one common element. -/
theorem term_eq_zero (h1 : ∀ a b, (a ∩ b).card = 1 → M a b = 0)
    (h : IsNonnegFactorization M T U) (k : K) (a b : Finset α) (hab : (a ∩ b).card = 1) :
    T a k * U k b = 0 := by
  have hs : ∑ k, T a k * U k b = 0 := by rw [← h.2.2, h1 a b hab]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (h.1 _ _) (h.2.1 _ _)).mp hs k
    (Finset.mem_univ k)

/-- **Seeds of the completions of unique disjointness.** -/
theorem seedInfo_disjoint_ge (h0 : ∀ a b, Disjoint a b → M a b = 1)
    (h1 : ∀ a b, (a ∩ b).card = 1 → M a b = 0) (h : IsNonnegFactorization M T U) :
    Fintype.card α * log (3 / 2) ≤ seedInfo (disjointCondition α) T U := by
  have hω := disjointCondition_nonneg (α := α)
  have hW : ∑ y, seedWeight (disjointCondition α) T U y = (3 : ℝ) ^ Fintype.card α := by
    rw [sum_seedWeight_of_factorization _ h, sum_disjointCondition h0]
  have h3 : (0 : ℝ) < 3 ^ Fintype.card α := by positivity
  set P := seedLaw (disjointCondition α) T U with hPdef
  have hP : IsDistribution P :=
    isDistribution_seedLaw hω h.1 h.2.1 (by rw [hW]; exact h3.ne')
  -- the entropy of the row and the column
  have hA : condEntropy P (fun x => (x.2.1, x.2.2.1)) (fun x => x.1) =
      Fintype.card α * log 3 := by
    have hZ : entropy (law P fun x => x.1) = 0 := entropy_law_const hP
    have hl : ∀ (a b : Finset α) (u : Unit),
        law P (fun x => ((x.2.1, x.2.2.1), x.1)) ((a, b), u) =
          (if Disjoint a b then (1 : ℝ) else 0) / 3 ^ Fintype.card α := by
      intro a b u
      have hinj : Function.Injective fun t : Unit × Finset α × Finset α =>
          ((t.2.1, t.2.2), t.1) := by
        rintro ⟨⟨⟩, a₁, b₁⟩ ⟨⟨⟩, a₂, b₂⟩ h
        simp only [Prod.mk.injEq, and_true] at h
        rw [h.1, h.2]
      have hl := Lemmata.CommonInfoUDISJ.law_comp_injective P
        (fun x => (x.1, x.2.1, x.2.2.1)) hinj (u, a, b)
      rw [hPdef, law_seedLaw_condition _ h, sum_disjointCondition h0] at hl
      refine hl.trans ?_
      unfold disjointCondition
      split_ifs with hd
      · rw [h0 a b hd, mul_one]
      · rw [zero_mul]
    have e : ∀ a b : Finset α,
        negMulLog ((if Disjoint a b then (1 : ℝ) else 0) / 3 ^ Fintype.card α) =
          (if Disjoint a b then (1 : ℝ) else 0) *
            (Fintype.card α * log 3 / 3 ^ Fintype.card α) := by
      intro a b
      split_ifs
      · rw [negMulLog, one_div, log_inv, log_pow]
        ring
      · simp
    unfold condEntropy
    rw [hZ, sub_zero, entropy, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.sum_prod_type]
    have hu : ∀ a b : Finset α, law P (fun x => ((x.2.1, x.2.2.1), x.1)) ((a, b), default) =
        (if Disjoint a b then (1 : ℝ) else 0) / 3 ^ Fintype.card α := fun a b => hl a b default
    simp only [hu, e]
    rw [Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm, ← Finset.sum_mul,
      sum_disjoint_indicator]
    field_simp
  -- the entropy given the seed
  have hinj2 : Function.Injective fun x : Unit × Finset α × Finset α × K =>
      ((x.2.1, x.2.2.1), x.2.2.2, x.1) := by
    rintro ⟨⟨⟩, a₁, b₁, k₁⟩ ⟨⟨⟩, a₂, b₂, k₂⟩ h
    simp only [Prod.mk.injEq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, h2, h3]
  have hB : condEntropy P (fun x => (x.2.1, x.2.2.1)) (fun x => (x.2.2.2, x.1)) ≤
      Fintype.card α * log 2 := by
    rw [condEntropy_eq_sum_condOn hP.1]
    have hbound : ∀ c : K × Unit, law P (fun x => (x.2.2.2, x.1)) c *
        entropy (law (condOn P ((fun x => (x.2.2.2, x.1)) ⁻¹' {c})) fun x => (x.2.1, x.2.2.1)) ≤
          law P (fun x => (x.2.2.2, x.1)) c * (Fintype.card α * log 2) := by
      intro c
      rcases (law_nonneg hP.1 (fun x => (x.2.2.2, x.1)) c).eq_or_lt with hc | hc
      · rw [← hc, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ hc.le
        obtain ⟨k, u⟩ := c
        have hd := (isDistribution_condOn hP.1 (E := (fun x => (x.2.2.2, x.1)) ⁻¹' {(k, u)})
          hc.ne').law fun x => (x.2.1, x.2.2.1)
        have hsupp := entropy_le_log_support _ hd
          (Finset.univ.filter fun t : Finset α × Finset α =>
            Disjoint t.1 t.2 ∧ T t.1 k * U k t.2 ≠ 0)
          (fun t ht => by
            have ht' : ¬(Disjoint t.1 t.2 ∧ T t.1 k * U k t.2 ≠ 0) := fun hc' =>
              ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩)
            rw [law_condOn_fiber]
            have hpt : law P (fun x => ((x.2.1, x.2.2.1), x.2.2.2, x.1)) (t, k, u) =
                P (u, t.1, t.2, k) := law_of_injective P hinj2 (u, t.1, t.2, k)
            rw [hpt]
            have hz : P (u, t.1, t.2, k) = 0 := by
              simp only [hPdef, seedLaw, seedWeight]
              by_cases hdis : Disjoint t.1 t.2
              · have : T t.1 k * U k t.2 = 0 := by
                  by_contra hne
                  exact ht' ⟨hdis, hne⟩
                rw [this, mul_zero, zero_div]
              · simp [disjointCondition, hdis]
            rw [hz, zero_div])
        exact hsupp.trans (log_card_support_disjoint_le (fun a => T a k) (fun b => U k b)
          fun a b hab => term_eq_zero h1 h k a b hab)
    refine (Finset.sum_le_sum fun c _ => hbound c).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, sum_law, hP.2, one_mul]
  have hmi : seedInfo (disjointCondition α) T U =
      condEntropy P (fun x => (x.2.1, x.2.2.1)) (fun x => x.1) -
        condEntropy P (fun x => (x.2.1, x.2.2.1)) (fun x => (x.2.2.2, x.1)) :=
    condMutualInfo_eq_sub P _ _ _
  rw [hmi, hA, log_div (by norm_num) (by norm_num)]
  linarith

namespace Proof

/-- **Common information of unique disjointness given disjointness.** For a nonnegative matrix
on the subsets of an `n`-element set with entries `1` at disjoint pairs and `0` at pairs with
exactly one common element, the common information given that the row and the column are disjoint
is at least `n log (3/2)`. -/
theorem commonInfo_disjoint (M : Matrix (Finset α) (Finset α) ℝ) (hM0 : ∀ a b, 0 ≤ M a b)
    (h0 : ∀ a b, Disjoint a b → M a b = 1) (h1 : ∀ a b, (a ∩ b).card = 1 → M a b = 0) :
    Fintype.card α * log (3 / 2) ≤ commonInfoGiven M (disjointCondition α) :=
  le_commonInfoGiven hM0 fun _ _ _ h => seedInfo_disjoint_ge h0 h1 h

/-- **Nonnegative rank of the completions of unique disjointness.** Such a matrix has
nonnegative rank at least `(3/2) ^ n`. -/
theorem nonnegRank_completion (M : Matrix (Finset α) (Finset α) ℝ) (hM0 : ∀ a b, 0 ≤ M a b)
    (h0 : ∀ a b, Disjoint a b → M a b = 1) (h1 : ∀ a b, (a ∩ b).card = 1 → M a b = 0) (r : ℕ)
    (hr : nonnegRank M ≤ r) : (3 / 2 : ℝ) ^ Fintype.card α ≤ r := by
  have hr1 : 1 ≤ r := by
    by_contra hlt
    have hr0 : r = 0 := by omega
    subst hr0
    have hz : nonnegRank M = 0 := le_antisymm (by simpa using hr) zero_le
    have hM : M = 0 := (nonnegRank_small M).1.mp hz
    have h00 := h0 ∅ ∅ (Finset.disjoint_empty_left _)
    rw [hM] at h00
    simp at h00
  have hci := commonInfo_disjoint M hM0 h0 h1
  have hlog := commonInfo_le_log_rank M (disjointCondition α) disjointCondition_nonneg r hr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hpos : (0 : ℝ) < (3 / 2) ^ Fintype.card α := by positivity
  rw [← log_le_log_iff hpos hrpos, log_pow]
  exact hci.trans hlog

end Proof

end Lemmata.InfoNonnegRank
