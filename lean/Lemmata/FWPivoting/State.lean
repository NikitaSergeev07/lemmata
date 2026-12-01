module

public import Lemmata.FWPivoting.Lift

@[expose] public section

/-!
# States of the pivoting meta algorithm

In a state, a column with positive weight has row `n+1` zero (row `n+1` of `Mλ = x̃` is a sum of
nonnegative terms that vanishes), so the vertex columns carry all the weight; they are distinct
lifts, which identifies the active set with the vertex columns. An invertible basis has a column
with nonzero row `n+1`, so at most `n + 1` columns are vertex columns. The cleanup turns any
invertible basis with the right signs and a nonnegative representation into a state.
-/

namespace Lemmata.FWPivoting

open Matrix

variable {n : ℕ}

theorem mem_activeSet {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {s : Fin n → ℝ} :
    s ∈ activeSet M ↔ ∃ i, M (rowA n) i = 0 ∧ dec (column M i) = s := by
  classical
  simp [activeSet]

/-- In a state, the vertex columns are lifts. -/
theorem column_eq_ext {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {lam : Fin (n + 2) → ℝ}
    {x : Fin n → ℝ} (h : IsPMState M lam x) {i : Fin (n + 2)} (hi : M (rowA n) i = 0) :
    column M i = ext (dec (column M i)) :=
  (ext_dec hi (h.2.2.2.2.2 i hi).2).symm

/-- In a state, the vertex columns decode injectively. -/
theorem dec_inj {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {lam : Fin (n + 2) → ℝ}
    {x : Fin n → ℝ} (h : IsPMState M lam x) {i j : Fin (n + 2)} (hi : M (rowA n) i = 0)
    (hj : M (rowA n) j = 0) (hij : dec (column M i) = dec (column M j)) : i = j :=
  col_inj_of_det h.1 (by rw [column_eq_ext h hi, column_eq_ext h hj, hij])

/-- Columns with positive weight have row `n+1` zero. -/
theorem rowA_eq_zero_of_pos {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {lam : Fin (n + 2) → ℝ}
    {x : Fin n → ℝ} (hA : ∀ i, 0 ≤ M (rowA n) i) (hlam : ∀ i, 0 ≤ lam i)
    (hrep : M *ᵥ lam = ext x) {i : Fin (n + 2)} (hi : 0 < lam i) : M (rowA n) i = 0 := by
  have h := congrFun hrep (rowA n)
  rw [ext_rowA] at h
  simp only [Matrix.mulVec, dotProduct] at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hA j) (hlam j)).1 h i
    (Finset.mem_univ i)
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact h1
  · exact absurd h1 hi.ne'

theorem lam_eq_zero_of_rowA {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {lam : Fin (n + 2) → ℝ}
    {x : Fin n → ℝ} (h : IsPMState M lam x) {i : Fin (n + 2)} (hi : M (rowA n) i ≠ 0) :
    lam i = 0 := by
  rcases (h.2.2.2.1 i).lt_or_eq with hp | hp
  · exact absurd (rowA_eq_zero_of_pos h.2.1 h.2.2.2.1 h.2.2.2.2.1 hp) hi
  · exact hp.symm

open Classical in
/-- The active set is the image of the vertex columns. -/
theorem card_activeSet_le {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {lam : Fin (n + 2) → ℝ}
    {x : Fin n → ℝ} (h : IsPMState M lam x) : (activeSet M).card ≤ n + 1 := by
  obtain ⟨ℓ, hℓ⟩ := exists_rowA_ne h.1
  have hsub : Finset.univ.filter (fun i => M (rowA n) i = 0) ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have : ℓ ∈ Finset.univ.filter (fun i => M (rowA n) i = 0) := by
      rw [heq]; exact Finset.mem_univ ℓ
    exact hℓ (Finset.mem_filter.1 this).2
  have := Finset.card_lt_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at this
  calc (activeSet M).card ≤ (Finset.univ.filter (fun i => M (rowA n) i = 0)).card := by
        unfold activeSet; convert Finset.card_image_le
    _ ≤ n + 1 := by omega

open Classical in
/-- The representation in terms of the active set. -/
theorem sum_activeSet {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {lam : Fin (n + 2) → ℝ}
    {x : Fin n → ℝ} (h : IsPMState M lam x) {β : Type*} [AddCommMonoid β]
    (g : (Fin n → ℝ) → (Fin (n + 2) → ℝ) → β) :
    ∑ s ∈ activeSet M, g s (ext s) =
      ∑ i ∈ Finset.univ.filter (fun i => M (rowA n) i = 0), g (dec (column M i)) (column M i) := by
  unfold activeSet
  rw [Finset.sum_image fun i hi j hj hij =>
    dec_inj h (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 hij]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← column_eq_ext h (Finset.mem_filter.1 hi).2]

open Classical in
theorem weight_eq {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {lam : Fin (n + 2) → ℝ}
    {x : Fin n → ℝ} (h : IsPMState M lam x) {i : Fin (n + 2)} (hi : M (rowA n) i = 0) :
    weight M lam (dec (column M i)) = lam i := by
  unfold weight
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    rw [ite_eq_right_iff]
    rintro ⟨hj, hd⟩
    exact absurd (dec_inj h hj hi hd) hji
  · simp

namespace Proof

theorem state_representation : StateRepresentation := by
  classical
  intro n M lam x h
  have hsum : ∑ s ∈ activeSet M, weight M lam s • ext s = ext x := by
    rw [sum_activeSet h (fun s w => weight M lam s • w)]
    rw [← h.2.2.2.2.1]
    have : M *ᵥ lam = ∑ i, lam i • column M i := by
      funext r
      simp [Matrix.mulVec, dotProduct, column, Finset.sum_apply, mul_comm]
    rw [this, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [weight_eq h hi]
    · rw [lam_eq_zero_of_rowA h hi, zero_smul]
  obtain ⟨h1, h2⟩ := sum_smul_ext_eq hsum
  refine ⟨fun s hs => ?_, fun V hV => ⟨hV, fun s => ?_, fun s hs => ?_, h1, h2.symm⟩⟩
  · obtain ⟨i, hi, rfl⟩ := mem_activeSet.1 hs
    rw [weight_eq h hi]
    exact (h.2.2.2.2.2 i hi).1
  · exact Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact h.2.2.2.1 i
      · exact le_rfl
  · refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · exact absurd (mem_activeSet.2 ⟨i, hi.1, hi.2⟩) hs
    · rfl

theorem pivot_exists : PivotExists := by
  intro n N lamOld x v mu h
  refine ⟨⟨N⁻¹ *ᵥ (-ext v), ?_⟩, fun r hr => ?_, fun Q hQ => exists_rowA_ne hQ⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h.1),
      Matrix.one_mulVec]
  · have hneg : ∃ i, r i < 0 := by
      by_contra hcon
      push Not at hcon
      have hB := congrFun hr (rowB n)
      simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, ext_rowB] at hB
      have : 0 ≤ ∑ j, N (rowB n) j * r j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (le_trans zero_le_one (h.2.2.1 j)) (hcon j)
      linarith
    classical
    obtain ⟨i0, hi0⟩ := hneg
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => r i < 0)
      (fun i => -mu i / r i) ⟨i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0⟩⟩
    exact ⟨k, (Finset.mem_filter.1 hk).2, fun i hi =>
      hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)⟩

end Proof

/-- The cleanup produces a state. -/
theorem merge_state {Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {lam : Fin (n + 2) → ℝ}
    {y : Fin n → ℝ} {ℓ : Fin (n + 2)} (hd : Q.det ≠ 0) (hA : ∀ i, 0 ≤ Q (rowA n) i)
    (hB : ∀ i, 1 ≤ Q (rowB n) i) (hlam : ∀ i, 0 ≤ lam i) (hrep : Q *ᵥ lam = ext y)
    (hvert : ∀ i, Q (rowA n) i = 0 → Q (rowB n) i = 1) (hℓ : Q (rowA n) ℓ ≠ 0) :
    IsPMState (mergeCols Q lam ℓ) lam y ∧
      ∀ i, mergeCols Q lam ℓ (rowA n) i = 0 →
        Q (rowA n) i = 0 ∧ lam i ≠ 0 ∧ column (mergeCols Q lam ℓ) i = column Q i := by
  classical
  have hℓpos : 0 < Q (rowA n) ℓ := lt_of_le_of_ne (hA ℓ) (Ne.symm hℓ)
  have hcols : ∀ i, mergeCols Q lam ℓ (rowA n) i = 0 →
      Q (rowA n) i = 0 ∧ lam i ≠ 0 ∧ column (mergeCols Q lam ℓ) i = column Q i := by
    intro i hi
    by_cases hz : lam i = 0 ∧ Q (rowA n) i = 0
    · have : mergeCols Q lam ℓ (rowA n) i = Q (rowA n) i + Q (rowA n) ℓ := by
        simp [mergeCols, hz]
      linarith [hz.2]
    · have hi' : Q (rowA n) i = 0 := by simpa [mergeCols, hz] using hi
      refine ⟨hi', fun h0 => hz ⟨h0, hi'⟩, ?_⟩
      funext r
      simp [column, mergeCols, hz]
  refine ⟨⟨mergeCols_det_ne hd hℓ, fun i => ?_, fun i => ?_, hlam, ?_, fun i hi => ?_⟩, hcols⟩
  · simp only [mergeCols]
    split_ifs
    · linarith [hA i]
    · exact hA i
  · simp only [mergeCols]
    split_ifs
    · linarith [hB i, hB ℓ]
    · exact hB i
  · rw [mergeCols_mulVec, ← hrep]
    congr 1
    have : ∑ i ∈ Finset.univ.filter (fun i => lam i = 0 ∧ Q (rowA n) i = 0), lam i = 0 :=
      Finset.sum_eq_zero fun i hi => (Finset.mem_filter.1 hi).2.1
    rw [this, zero_smul, add_zero]
  · obtain ⟨h1, h2, h3⟩ := hcols i hi
    refine ⟨lt_of_le_of_ne (hlam i) (Ne.symm h2), ?_⟩
    have := congrFun h3 (rowB n)
    simp only [column] at this
    rw [this]
    exact hvert i h1

end Lemmata.FWPivoting
