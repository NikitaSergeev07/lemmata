module

public import Lemmata.FWPivoting.Cleanup
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Runs of the pivoting meta algorithm (Theorems 4.2 and 5.1)

The initial basis `(x̃_0, D_n)` is a state; Proposition 4.1 propagates the invariant. The lifts of
the active points are distinct columns of an invertible matrix, hence linearly independent, and a
vanishing affine combination of the points lifts to a vanishing linear combination of the lifts:
the active points are affinely independent, which bounds their number by the dimension.
-/

namespace Lemmata.FWPivoting

open Matrix

variable {n : ℕ}

/-- The rows of the initial basis applied to a vector. -/
theorem initBasis_mulVec (x0 : Fin n → ℝ) (c : Fin (n + 2) → ℝ) (r : Fin (n + 2)) :
    (initBasis x0 *ᵥ c) r = ext x0 r * c 0 +
      if h : (r : ℕ) < n then c ⟨r + 1, by omega⟩ else ∑ j ∈ Finset.univ.erase 0, c j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  have h0 : initBasis x0 r 0 = ext x0 r := by simp [initBasis]
  rw [h0]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r + 1, by omega⟩]
    · have : initBasis x0 r ⟨r + 1, by omega⟩ = 1 := by simp [initBasis, h]
      rw [this, one_mul]
    · intro j hj hne
      have hj0 : (j : ℕ) ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hj) (Fin.ext h0)
      have hne' : (r : ℕ) + 1 ≠ j := fun h' => hne (Fin.ext h'.symm)
      have : initBasis x0 r j = 0 := by simp only [initBasis, hj0, h, hne', ↓reduceIte]
      rw [this, zero_mul]
    · intro hn
      exact absurd (Finset.mem_erase.2 ⟨fun h0 => absurd (congrArg Fin.val h0) (by simp),
        Finset.mem_univ _⟩) hn
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : (j : ℕ) ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hj) (Fin.ext h0)
    have : initBasis x0 r j = 1 := by simp only [initBasis, hj0, h, ↓reduceIte]
    rw [this, one_mul]

/-- The initial basis is a state. -/
theorem init_state (x0 : Fin n → ℝ) : IsPMState (initBasis x0) (Pi.single 0 1) x0 := by
  have hrowA : ∀ c : Fin (n + 2), initBasis x0 (rowA n) c = if (c : ℕ) = 0 then 0 else 1 := by
    intro c
    by_cases hc : (c : ℕ) = 0
    · simp [initBasis, hc, ext_rowA]
    · simp [initBasis, hc, rowA]
  have hrowB : ∀ c : Fin (n + 2), initBasis x0 (rowB n) c = 1 := by
    intro c
    by_cases hc : (c : ℕ) = 0
    · simp [initBasis, hc, ext_rowB]
    · simp [initBasis, hc, rowB]
  refine ⟨det_ne_zero_of_ker fun c hc => ?_, fun i => ?_, fun i => (hrowB i).ge, fun i => ?_,
    ?_, fun i hi => ?_⟩
  · have hA := congrFun hc (rowA n)
    have hB := congrFun hc (rowB n)
    have hnA : ¬ ((rowA n : Fin (n + 2)) : ℕ) < n := by simp [rowA]
    have hnB : ¬ ((rowB n : Fin (n + 2)) : ℕ) < n := by simp [rowB]
    rw [initBasis_mulVec, ext_rowA] at hA
    rw [initBasis_mulVec, ext_rowB] at hB
    simp only [hnA, hnB, ↓reduceDIte] at hA hB
    simp only [Pi.zero_apply, zero_mul, zero_add, one_mul] at hA hB
    have h0 : c 0 = 0 := by linarith
    have hmid : ∀ j : ℕ, (hj : j < n) → c ⟨j + 1, by omega⟩ = 0 := by
      intro j hj
      have := congrFun hc ⟨j, by omega⟩
      rw [initBasis_mulVec, h0, mul_zero, zero_add] at this
      simp only [hj, ↓reduceDIte] at this
      exact this
    have hlast : c ⟨n + 1, by omega⟩ = 0 := by
      rw [Finset.sum_eq_single ⟨n + 1, by omega⟩] at hA
      · exact hA
      · intro j hj hne
        have hj0 : (j : ℕ) ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hj) (Fin.ext h0)
        obtain ⟨j', hj'⟩ : ∃ j', (j : ℕ) = j' + 1 := ⟨(j : ℕ) - 1, by omega⟩
        have hlt : j' < n := by
          have := j.2
          have : (j : ℕ) ≠ n + 1 := fun h => hne (Fin.ext h)
          omega
        have := hmid j' hlt
        rwa [show (⟨j' + 1, by omega⟩ : Fin (n + 2)) = j from Fin.ext hj'.symm] at this
      · intro hn
        exact absurd (Finset.mem_erase.2 ⟨fun h0 => absurd (congrArg Fin.val h0) (by simp),
          Finset.mem_univ _⟩) hn
    funext i
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · rw [show i = 0 from Fin.ext hi]; exact h0
    · by_cases hi' : (i : ℕ) = n + 1
      · rw [show i = ⟨n + 1, by omega⟩ from Fin.ext hi']; exact hlast
      · have := hmid ((i : ℕ) - 1) (by omega)
        rwa [show (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin (n + 2)) = i from
          Fin.ext (by simp; omega)] at this
  · rw [hrowA]; split_ifs <;> norm_num
  · simp [Pi.single_apply]; split_ifs <;> norm_num
  · rw [Matrix.mulVec_single_one]
    funext r
    simp [Matrix.col, initBasis]
  · rw [hrowA] at hi
    have hi0 : (i : ℕ) = 0 := by
      by_contra h0; simp only [h0, ↓reduceIte] at hi; exact one_ne_zero hi
    have : i = 0 := Fin.ext hi0
    subst this
    exact ⟨by simp, hrowB 0⟩

namespace Proof

theorem pm_properties : PMProperties := by
  intro n x β T M lam hrun
  have hstate : ∀ t, IsPMState (M t) (lam t) (x t) := by
    intro t
    induction t with
    | zero => rw [hrun.1, hrun.2.1]; exact init_state (x 0)
    | succ t ih =>
      obtain ⟨hβ0, hβT, hy, hcase⟩ := hrun.2.2 t
      rcases hcase with ⟨hT, ℓ, hℓ, hM, hl⟩ | ⟨v, r, k, ℓ, hvT, hvS, hT, hr, hk, hℓ, hM, hl⟩
      · rw [hM, hl]; exact (cleanup_no_new_aux ih hβ0 hβT hy hT hℓ).1
      · rw [hM, hl]; exact (cleanup_new_aux ih hβ0 hβT hy hvT hvS hT hr hk hℓ).1
  intro t
  refine ⟨hstate t, card_activeSet_le (hstate t), ?_⟩
  obtain ⟨hβ0, hβT, hy, hcase⟩ := hrun.2.2 t
  rcases hcase with ⟨hT, ℓ, hℓ, hM, hl⟩ | ⟨v, r, k, ℓ, hvT, hvS, hT, hr, hk, hℓ, hM, hl⟩
  · rw [hM]
    exact (cleanup_no_new_aux (hstate t) hβ0 hβT hy hT hℓ).2.trans Finset.subset_union_left
  · rw [hM]
    exact (cleanup_new_aux (hstate t) hβ0 hβT hy hvT hvS hT hr hk hℓ).2.1

theorem active_set_dimension : ActiveSetDimension := by
  classical
  intro n M lam x Cstar h
  have hcol : ∀ s : activeSet M, ∃ i, M (rowA n) i = 0 ∧ dec (column M i) = s :=
    fun s => mem_activeSet.1 s.2
  choose idx hidx using hcol
  have hinj : Function.Injective idx := by
    intro s t hst
    apply Subtype.ext
    rw [← (hidx s).2, ← (hidx t).2, hst]
  have hli : LinearIndependent ℝ (fun i => column M i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have : M *ᵥ g = 0 := by
      rw [← hg]
      funext r
      simp [Matrix.mulVec, dotProduct, column, Finset.sum_apply, mul_comm]
    exact congrFun (ker_of_det_ne_zero h.1 this)
  have hli' : LinearIndependent ℝ (fun s : activeSet M => ext (s : Fin n → ℝ)) := by
    have := hli.comp idx hinj
    convert this using 1
    funext s
    simp only [Function.comp]
    rw [← (hidx s).2, ← column_eq_ext h (hidx s).1]
  have haff : AffineIndependent ℝ (fun s : activeSet M => (s : Fin n → ℝ)) := by
    intro s w hw hv i hi
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero s w _ hw 0,
      Finset.weightedVSubOfPoint_apply] at hv
    simp only [vsub_eq_sub, sub_zero] at hv
    have hzero : ∑ j ∈ s, w j • ext (j : Fin n → ℝ) = 0 := by
      funext r
      rw [sum_smul_ext_apply]
      split_ifs
      · rw [hv]; rfl
      · rfl
      · rw [hw]; rfl
    exact linearIndependent_iff'.1 hli' s w hzero i hi
  refine ⟨haff, fun hsub => ?_⟩
  have hcard := haff.card_le_finrank_succ
  rw [Fintype.card_coe] at hcard
  have hrange : Set.range (fun s : activeSet M => (s : Fin n → ℝ)) ⊆ Cstar := by
    rintro _ ⟨s, rfl⟩; exact hsub s.2
  have := Submodule.finrank_mono (vectorSpan_mono ℝ hrange)
  omega

theorem pairwise_decomposition : PairwiseDecomposition := by
  intro E _ _ x a v η hη
  have h1 : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hc : η / (1 - η) * (1 - η) = η := div_mul_cancel₀ η h1
  have e : (x + (η / (1 - η)) • (x - a)) + η • (v - (x + (η / (1 - η)) • (x - a))) =
      (1 + η / (1 - η) - η - η * (η / (1 - η))) • x +
        (η * (η / (1 - η)) - η / (1 - η)) • a + η • v := by
    simp only [smul_sub, smul_add, sub_smul, add_smul, mul_smul, one_smul]
    abel
  rw [e]
  have e1 : 1 + η / (1 - η) - η - η * (η / (1 - η)) = 1 := by linear_combination hc
  have e2 : η * (η / (1 - η)) - η / (1 - η) = -η := by linear_combination -hc
  rw [e1, e2, one_smul, neg_smul, smul_sub]
  abel

end Proof

end Lemmata.FWPivoting
