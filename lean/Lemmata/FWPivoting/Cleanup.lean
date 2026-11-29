module

public import Lemmata.FWPivoting.State

@[expose] public section

/-!
# The active set cleanup (Proposition 4.1)

If the update only uses active points, the column weights of `β` represent the new point in the
old basis. If it adds a point `v`, then `Nμ + β_v ṽ = ỹ` for the column weights `μ`, and the pivot
weights satisfy `λ[k ↦ 0] - λ_k r = μ - β_v r`, so the kernel identity of the column replacement
gives `Qλ = Nμ + β_v ṽ = ỹ`; the ratio test makes them nonnegative. The cleanup then yields a
state in both cases.
-/

namespace Lemmata.FWPivoting

open Matrix

variable {n : ℕ}

open Classical in
theorem mulVec_colWeights {N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {lamOld : Fin (n + 2) → ℝ}
    {x : Fin n → ℝ} (h : IsPMState N lamOld x) (β : (Fin n → ℝ) → ℝ) :
    N *ᵥ colWeights N β = ∑ s ∈ activeSet N, β s • ext s := by
  rw [sum_activeSet h (fun s w => β s • w)]
  have : N *ᵥ colWeights N β = ∑ i, colWeights N β i • column N i := by
    funext r
    simp [Matrix.mulVec, dotProduct, column, Finset.sum_apply, mul_comm]
  rw [this, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold colWeights
  split_ifs <;> simp

theorem colWeights_nonneg {N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {β : (Fin n → ℝ) → ℝ}
    (hβ0 : ∀ s, 0 ≤ β s) (i : Fin (n + 2)) : 0 ≤ colWeights N β i := by
  unfold colWeights
  split_ifs
  · exact hβ0 _
  · exact le_rfl

theorem colWeights_of_rowA {N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {β : (Fin n → ℝ) → ℝ}
    {i : Fin (n + 2)} (hi : N (rowA n) i = 0) : colWeights N β i = β (dec (column N i)) := by
  unfold colWeights; simp [hi]

theorem beta_zero {β : (Fin n → ℝ) → ℝ} {T : Finset (Fin n → ℝ)} (hβ0 : ∀ s, 0 ≤ β s)
    (hβT : ∀ s, 0 < β s ↔ s ∈ T) {s : Fin n → ℝ} (hs : s ∉ T) : β s = 0 :=
  le_antisymm (not_lt.1 fun h => hs ((hβT s).1 h)) (hβ0 s)

theorem column_updateCol (N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (k : Fin (n + 2))
    (w : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    column (N.updateCol k w) i = if i = k then w else column N i := by
  funext r
  by_cases hi : i = k <;> simp [column, hi]

/-- Proposition 4.1 without a new point. -/
theorem cleanup_no_new_aux {N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {lamOld : Fin (n + 2) → ℝ}
    {x y : Fin n → ℝ} {β : (Fin n → ℝ) → ℝ} {T : Finset (Fin n → ℝ)} {ℓ : Fin (n + 2)}
    (h : IsPMState N lamOld x) (hβ0 : ∀ s, 0 ≤ β s) (hβT : ∀ s, 0 < β s ↔ s ∈ T)
    (hy : ∑ s ∈ T, β s • ext s = ext y) (hT : T ⊆ activeSet N) (hℓ : N (rowA n) ℓ ≠ 0) :
    IsPMState (mergeCols N (colWeights N β) ℓ) (colWeights N β) y ∧
      activeSet (mergeCols N (colWeights N β) ℓ) ⊆ T := by
  have hrep : N *ᵥ colWeights N β = ext y := by
    rw [mulVec_colWeights h, ← hy]
    exact (Finset.sum_subset hT fun s _ hs => by rw [beta_zero hβ0 hβT hs, zero_smul]).symm
  obtain ⟨hst, hcols⟩ := merge_state h.1 h.2.1 h.2.2.1 (colWeights_nonneg hβ0) hrep
    (fun i hi => (h.2.2.2.2.2 i hi).2) hℓ
  refine ⟨hst, fun s hs => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_activeSet.1 hs
  obtain ⟨h1, h2, h3⟩ := hcols i hi
  rw [h3]
  rw [colWeights_of_rowA h1] at h2
  exact (hβT _).1 (lt_of_le_of_ne (hβ0 _) (Ne.symm h2))

/-- Proposition 4.1 with a new point, corrected. -/
theorem cleanup_new_aux {N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {lamOld : Fin (n + 2) → ℝ}
    {x y : Fin n → ℝ} {β : (Fin n → ℝ) → ℝ} {T : Finset (Fin n → ℝ)} {v : Fin n → ℝ}
    {r : Fin (n + 2) → ℝ} {k ℓ : Fin (n + 2)} (h : IsPMState N lamOld x)
    (hβ0 : ∀ s, 0 ≤ β s) (hβT : ∀ s, 0 < β s ↔ s ∈ T) (hy : ∑ s ∈ T, β s • ext s = ext y)
    (hvT : v ∈ T) (hvS : v ∉ activeSet N) (hT : T ⊆ insert v (activeSet N))
    (hr : N *ᵥ r = -ext v) (hk : IsRatioIndex r (colWeights N β) k)
    (hℓ : N.updateCol k (ext v) (rowA n) ℓ ≠ 0) :
    IsPMState (mergeCols (N.updateCol k (ext v)) (pivotWeights r (colWeights N β) (β v) k) ℓ)
        (pivotWeights r (colWeights N β) (β v) k) y ∧
      activeSet (mergeCols (N.updateCol k (ext v)) (pivotWeights r (colWeights N β) (β v) k) ℓ)
        ⊆ T ∪ activeSet N ∧
      (activeSet N ⊆ T → activeSet (mergeCols (N.updateCol k (ext v))
        (pivotWeights r (colWeights N β) (β v) k) ℓ) ⊆ T) := by
  set mu := colWeights N β with hmu
  set lam := pivotWeights r mu (β v) k with hlam
  have hmu0 := colWeights_nonneg (N := N) hβ0
  have hrk := hk.1
  have hθ : 0 ≤ -mu k / r k := div_nonneg_of_nonpos (neg_nonpos.2 (hmu0 k)) hrk.le
  -- the pivot weights are nonnegative
  have hlam0 : ∀ i, 0 ≤ lam i := by
    intro i
    simp only [hlam, pivotWeights]
    split_ifs with hik
    · linarith [hβ0 v]
    · rcases le_or_gt 0 (r i) with hri | hri
      · nlinarith [hmu0 i]
      · have := hk.2 i hri
        rw [le_div_iff_of_neg hri] at this
        linarith
  -- the pivot weights represent the new point
  have hshift : Function.update lam k 0 - lam k • r = mu - β v • r := by
    funext i
    have hrk0 : r k ≠ 0 := hrk.ne
    by_cases hik : i = k
    · rw [hik]
      simp only [Pi.sub_apply, Function.update_self, Pi.smul_apply, smul_eq_mul, hlam,
        pivotWeights, ↓reduceIte]
      field_simp
      ring
    · simp only [Pi.sub_apply, Function.update_of_ne hik, Pi.smul_apply, smul_eq_mul, hlam,
        pivotWeights, hik, ↓reduceIte]
      ring
  have hNmu : N *ᵥ mu + β v • ext v = ext y := by
    rw [hmu, mulVec_colWeights h, ← hy, add_comm (∑ s ∈ activeSet N, β s • ext s),
      ← Finset.sum_insert (f := fun s => β s • ext s) hvS]
    exact (Finset.sum_subset hT fun s _ hs => by rw [beta_zero hβ0 hβT hs, zero_smul]).symm
  have hrep : N.updateCol k (ext v) *ᵥ lam = ext y := by
    rw [updateCol_mulVec N k (ext v) r lam hr, hshift, Matrix.mulVec_sub, Matrix.mulVec_smul, hr,
      ← hNmu]
    simp [sub_eq_add_neg]
  -- the new basis
  have hd := updateCol_det_ne h.1 hr hrk.ne
  have hA : ∀ i, 0 ≤ N.updateCol k (ext v) (rowA n) i := fun i => by
    rw [Matrix.updateCol_apply]; split_ifs
    · rw [ext_rowA]
    · exact h.2.1 i
  have hB : ∀ i, 1 ≤ N.updateCol k (ext v) (rowB n) i := fun i => by
    rw [Matrix.updateCol_apply]; split_ifs
    · rw [ext_rowB]
    · exact h.2.2.1 i
  have hvert : ∀ i, N.updateCol k (ext v) (rowA n) i = 0 →
      N.updateCol k (ext v) (rowB n) i = 1 := fun i hi => by
    rw [Matrix.updateCol_apply] at hi ⊢
    split_ifs at hi ⊢ with hik
    · exact ext_rowB v
    · exact (h.2.2.2.2.2 i hi).2
  obtain ⟨hst, hcols⟩ := merge_state hd hA hB hlam0 hrep hvert hℓ
  have hsub : activeSet (mergeCols (N.updateCol k (ext v)) lam ℓ) ⊆ T ∪ activeSet N := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := mem_activeSet.1 hs
    obtain ⟨h1, -, h3⟩ := hcols i hi
    rw [h3, column_updateCol]
    by_cases hik : i = k
    · simp only [hik, ↓reduceIte, dec_ext]
      exact Finset.mem_union_left _ hvT
    · simp only [hik, ↓reduceIte]
      rw [Matrix.updateCol_apply] at h1
      simp only [hik, ↓reduceIte] at h1
      exact Finset.mem_union_right _ (mem_activeSet.2 ⟨i, h1, rfl⟩)
  refine ⟨hst, hsub, fun hST s hs => ?_⟩
  rcases Finset.mem_union.1 (hsub hs) with h1 | h1
  · exact h1
  · exact hST h1

namespace Proof

theorem cleanup_no_new_point : CleanupNoNewPoint := by
  intro n N lamOld x y β T ℓ h hβ0 hβT hy hT hℓ
  exact cleanup_no_new_aux h hβ0 hβT hy hT hℓ

theorem cleanup_new_point : CleanupNewPoint := by
  intro n N lamOld x y β T v r k ℓ h hβ0 hβT hy hvT hvS hT hr hk hℓ
  exact cleanup_new_aux h hβ0 hβT hy hvT hvS hT hr hk hℓ

end Proof

end Lemmata.FWPivoting
