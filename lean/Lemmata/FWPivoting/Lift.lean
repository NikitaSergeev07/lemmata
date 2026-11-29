module

public import Lemmata.FWPivoting.Statement
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-!
# Lifted vectors and the two basis updates

`x ↦ x̃ = (x, 0, 1)` is injective with left inverse `dec`, and a combination `∑ c_i p̃_i` is the
lift of `∑ c_i p_i` exactly when `∑ c_i = 1`. Invertibility is handled through kernels: replacing
column `k` of `N` by `w = -Nr` with `r_k ≠ 0`, and adding a column `ℓ ∉ Z` to the columns in `Z`,
both have explicit kernel identities, `Q c = N (c[k ↦ 0] - c_k r)` and
`M c = Q (c + (∑_{i ∈ Z} c_i) e_ℓ)`.
-/

namespace Lemmata.FWPivoting

open Matrix

variable {n : ℕ}

theorem rowA_val : ((rowA n : Fin (n + 2)) : ℕ) = n := rfl

theorem rowB_val : ((rowB n : Fin (n + 2)) : ℕ) = n + 1 := rfl

theorem ext_rowA (x : Fin n → ℝ) : ext x (rowA n) = 0 := by simp [ext, rowA]

theorem ext_rowB (x : Fin n → ℝ) : ext x (rowB n) = 1 := by simp [ext, rowB]

theorem ext_of_lt (x : Fin n → ℝ) (i : Fin (n + 2)) (h : (i : ℕ) < n) : ext x i = x ⟨i, h⟩ := by
  simp [ext, h]

theorem dec_ext (x : Fin n → ℝ) : dec (ext x) = x := by
  funext j; simp [dec, ext]

theorem ext_dec {w : Fin (n + 2) → ℝ} (hA : w (rowA n) = 0) (hB : w (rowB n) = 1) :
    ext (dec w) = w := by
  funext i
  unfold ext dec
  split_ifs with h h'
  · rfl
  · have : i = rowA n := Fin.ext h'
    rw [this, hA]
  · have : i = rowB n := Fin.ext (by simp [rowB]; omega)
    rw [this, hB]

theorem ext_injective : Function.Injective (ext : (Fin n → ℝ) → Fin (n + 2) → ℝ) :=
  fun x y h => by rw [← dec_ext x, ← dec_ext y, h]

/-- A combination of lifts at the rows. -/
theorem sum_smul_ext_apply {ι : Type*} (I : Finset ι) (c : ι → ℝ) (p : ι → Fin n → ℝ)
    (i : Fin (n + 2)) : (∑ j ∈ I, c j • ext (p j)) i =
      if h : (i : ℕ) < n then (∑ j ∈ I, c j • p j) ⟨i, h⟩
      else if (i : ℕ) = n then 0 else ∑ j ∈ I, c j := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, ext]
  split_ifs with h1 h2
  · rw [Finset.sum_apply]; simp
  · simp
  · simp

/-- A combination of lifts that is a lift has weights summing to one and is the lift of the
combination. -/
theorem sum_smul_ext_eq {ι : Type*} {I : Finset ι} {c : ι → ℝ} {p : ι → Fin n → ℝ}
    {y : Fin n → ℝ} (h : ∑ j ∈ I, c j • ext (p j) = ext y) :
    ∑ j ∈ I, c j = 1 ∧ ∑ j ∈ I, c j • p j = y := by
  constructor
  · have := congrFun h (rowB n)
    rw [sum_smul_ext_apply, ext_rowB] at this
    simpa [rowB] using this
  · funext j
    have := congrFun h ⟨j, by omega⟩
    rw [sum_smul_ext_apply, ext_of_lt _ _ (by simp)] at this
    simpa using this

/-! ### Invertibility through kernels -/

theorem det_ne_zero_of_ker {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (h : ∀ c, M *ᵥ c = 0 → c = 0) : M.det ≠ 0 := by
  intro hd
  obtain ⟨c, hc, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  exact hc (h c hMc)

theorem ker_of_det_ne_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hd : M.det ≠ 0)
    {c : Fin k → ℝ} (h : M *ᵥ c = 0) : c = 0 := by
  by_contra hc
  exact hd (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc, h⟩)

/-- The columns of an invertible matrix are distinct. -/
theorem col_inj_of_det {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hd : M.det ≠ 0)
    {i j : Fin (n + 2)} (h : column M i = column M j) : i = j := by
  by_contra hij
  have hker : M *ᵥ (Pi.single i 1 - Pi.single j 1) = 0 := by
    funext r
    rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    have := congrFun h r
    simp only [column] at this
    simp [Matrix.col, this]
  have := congrFun (ker_of_det_ne_zero hd hker) i
  simp [hij] at this

/-- An invertible matrix has a column with nonzero row `n+1`. -/
theorem exists_rowA_ne {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hd : M.det ≠ 0) :
    ∃ ℓ, M (rowA n) ℓ ≠ 0 := by
  by_contra h
  push Not at h
  exact hd (Matrix.det_eq_zero_of_row_eq_zero (rowA n) h)

/-- The kernel identity of the column replacement. -/
theorem updateCol_mulVec {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ) (kk : Fin k) (w r c : Fin k → ℝ)
    (hr : N *ᵥ r = -w) : N.updateCol kk w *ᵥ c = N *ᵥ (Function.update c kk 0 - c kk • r) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hr]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.neg_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kk),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ kk)]
  have hrest : ∑ x ∈ Finset.univ.erase kk, (if x = kk then w i else N i x) * c x =
      ∑ x ∈ Finset.univ.erase kk, N i x * Function.update c kk 0 x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : x ≠ kk := Finset.ne_of_mem_erase hx
    simp [hx']
  rw [hrest]
  simp
  ring

theorem updateCol_det_ne {k : ℕ} {N : Matrix (Fin k) (Fin k) ℝ} (hd : N.det ≠ 0) {kk : Fin k}
    {w r : Fin k → ℝ} (hr : N *ᵥ r = -w) (hk : r kk ≠ 0) : (N.updateCol kk w).det ≠ 0 := by
  apply det_ne_zero_of_ker
  intro c hc
  rw [updateCol_mulVec N kk w r c hr] at hc
  have h0 := ker_of_det_ne_zero hd hc
  have hck : c kk = 0 := by
    have := congrFun h0 kk
    simp only [Pi.sub_apply, Function.update_self, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      zero_sub, neg_eq_zero, mul_eq_zero] at this
    exact this.resolve_right hk
  funext i
  by_cases hi : i = kk
  · rw [hi, hck]; rfl
  · have := congrFun h0 i
    simp only [Pi.sub_apply, Function.update_of_ne hi, Pi.smul_apply, smul_eq_mul, hck, zero_mul,
      sub_zero, Pi.zero_apply] at this
    exact this

open Classical in
/-- The kernel identity of the cleanup. -/
theorem mergeCols_mulVec (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (lam : Fin (n + 2) → ℝ)
    (ℓ : Fin (n + 2)) (c : Fin (n + 2) → ℝ) :
    mergeCols Q lam ℓ *ᵥ c = Q *ᵥ (c + (∑ i ∈ Finset.univ.filter
      (fun i => lam i = 0 ∧ Q (rowA n) i = 0), c i) • Pi.single ℓ 1) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one]
  funext r
  simp only [Matrix.mulVec, dotProduct, mergeCols, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.col, Matrix.transpose_apply]
  rw [Finset.sum_mul, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

open Classical in
theorem mergeCols_det_ne {Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hd : Q.det ≠ 0)
    {lam : Fin (n + 2) → ℝ} {ℓ : Fin (n + 2)} (hℓ : Q (rowA n) ℓ ≠ 0) :
    (mergeCols Q lam ℓ).det ≠ 0 := by
  apply det_ne_zero_of_ker
  intro c hc
  rw [mergeCols_mulVec] at hc
  have h0 := ker_of_det_ne_zero hd hc
  have hoff : ∀ i, i ≠ ℓ → c i = 0 := fun i hi => by
    have := congrFun h0 i
    simpa [Pi.single_apply, hi] using this
  have hsum : ∑ i ∈ Finset.univ.filter (fun i => lam i = 0 ∧ Q (rowA n) i = 0), c i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hi' : Q (rowA n) i = 0 := (Finset.mem_filter.1 hi).2.2
      exact hoff i fun h => hℓ (h ▸ hi')
  funext i
  by_cases hi : i = ℓ
  · have := congrFun h0 ℓ
    rw [hsum] at this
    simpa [hi] using this
  · exact hoff i hi

end Lemmata.FWPivoting
