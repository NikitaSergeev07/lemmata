module

public import Lemmata.ExtendedFormulations.Proof.Rank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Hadamard

@[expose] public section

/-!
# The algebra of the nonnegative rank

How the nonnegative rank and the LP rank behave under transposition, sums, products with
nonnegative matrices, Kronecker and Hadamard products and scaling, and how the nonnegative rank
compares with the rank and with the numbers of rows and columns.
-/

namespace Lemmata.ExtendedFormulations

open scoped Kronecker
open Matrix

variable {I J I' J' κ κ' : Type*} [Fintype κ] [Fintype κ']
variable {M N : Matrix I J ℝ} {T : Matrix I κ ℝ} {U : Matrix κ J ℝ} {μ : I → ℝ}

/-- A nonnegative factorization is a factorization as a product of matrices. -/
theorem IsNonnegFactorization.eq_mul (h : IsNonnegFactorization M T U) : M = T * U := by
  ext i j
  rw [h.2.2 i j, Matrix.mul_apply]

/-- A product of entrywise nonnegative matrices is a nonnegative factorization. -/
theorem isNonnegFactorization_mul (hT : ∀ i k, 0 ≤ T i k) (hU : ∀ k j, 0 ≤ U k j) :
    IsNonnegFactorization (T * U) T U :=
  ⟨hT, hU, fun _ _ => Matrix.mul_apply⟩

/-- The transpose of a nonnegative factorization. -/
theorem IsNonnegFactorization.transpose (h : IsNonnegFactorization M T U) :
    IsNonnegFactorization Mᵀ Uᵀ Tᵀ :=
  ⟨fun j k => h.2.1 k j, fun k i => h.1 i k, fun j i => by
    simp only [Matrix.transpose_apply, h.2.2 i j, mul_comm]⟩

/-- The sum of two LP factorizations. -/
theorem IsLPFactorization.add {T' : Matrix I κ' ℝ} {U' : Matrix κ' J ℝ} {μ' : I → ℝ}
    (h : IsLPFactorization M T U μ) (h' : IsLPFactorization N T' U' μ') :
    IsLPFactorization (κ := κ ⊕ κ') (M + N) (fun i => Sum.elim (T i) (T' i))
      (fun k j => Sum.elim (fun k => U k j) (fun k => U' k j) k) (fun i => μ i + μ' i) :=
  ⟨fun i k => by cases k <;> simp [h.1, h'.1], fun k j => by cases k <;> simp [h.2.1, h'.2.1],
    fun i => add_nonneg (h.2.2.1 i) (h'.2.2.1 i), fun i j => by
      simp only [Matrix.add_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        h.2.2.2 i j, h'.2.2.2 i j]
      ring⟩

/-- The sum of two nonnegative factorizations. -/
theorem IsNonnegFactorization.add {T' : Matrix I κ' ℝ} {U' : Matrix κ' J ℝ}
    (h : IsNonnegFactorization M T U) (h' : IsNonnegFactorization N T' U') :
    IsNonnegFactorization (κ := κ ⊕ κ') (M + N) (fun i => Sum.elim (T i) (T' i))
      (fun k j => Sum.elim (fun k => U k j) (fun k => U' k j) k) :=
  ⟨fun i k => by cases k <;> simp [h.1, h'.1], fun k j => by cases k <;> simp [h.2.1, h'.2.1],
    fun i j => by
      simp only [Matrix.add_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        h.2.2 i j, h'.2.2 i j]⟩

/-- A nonnegative factorization multiplied from the left by a nonnegative matrix. -/
theorem IsNonnegFactorization.mul_left [Fintype I] (h : IsNonnegFactorization M T U)
    (A : Matrix I' I ℝ) (hA : ∀ i l, 0 ≤ A i l) : IsNonnegFactorization (A * M) (A * T) U := by
  refine ⟨fun i k => ?_, h.2.1, fun i j => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hA i l) (h.1 l k)
  · simp only [Matrix.mul_apply, h.2.2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- An LP factorization multiplied from the left by a nonnegative matrix. -/
theorem IsLPFactorization.mul_left [Fintype I] (h : IsLPFactorization M T U μ)
    (A : Matrix I' I ℝ) (hA : ∀ i l, 0 ≤ A i l) :
    IsLPFactorization (A * M) (A * T) U (fun i => ∑ l, A i l * μ l) := by
  refine ⟨fun i k => ?_, h.2.1, fun i => ?_, fun i j => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hA i l) (h.1 l k)
  · exact Finset.sum_nonneg fun l _ => mul_nonneg (hA i l) (h.2.2.1 l)
  · simp only [Matrix.mul_apply, h.2.2.2, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- An LP factorization multiplied from the right by a nonnegative matrix whose columns sum
to one. -/
theorem IsLPFactorization.mul_right [Fintype J] (h : IsLPFactorization M T U μ)
    (B : Matrix J J' ℝ) (hB : ∀ l j, 0 ≤ B l j) (hsum : ∀ j, ∑ l, B l j = 1) :
    IsLPFactorization (M * B) T (U * B) μ := by
  refine ⟨h.1, fun k j => ?_, h.2.2.1, fun i j => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (h.2.1 k l) (hB l j)
  · simp only [Matrix.mul_apply, h.2.2.2, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.mul_sum, hsum j, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- A nonnegative factorization multiplied from the right by a nonnegative matrix. -/
theorem IsNonnegFactorization.mul_right [Fintype J] (h : IsNonnegFactorization M T U)
    (B : Matrix J J' ℝ) (hB : ∀ l j, 0 ≤ B l j) :
    IsNonnegFactorization (M * B) T (U * B) := by
  refine ⟨h.1, fun k j => ?_, fun i j => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (h.2.1 k l) (hB l j)
  · simp only [Matrix.mul_apply, h.2.2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The Kronecker product of two nonnegative factorizations. -/
theorem IsNonnegFactorization.kronecker {N : Matrix I' J' ℝ} {T' : Matrix I' κ' ℝ}
    {U' : Matrix κ' J' ℝ} (h : IsNonnegFactorization M T U)
    (h' : IsNonnegFactorization N T' U') :
    IsNonnegFactorization (M ⊗ₖ N) (T ⊗ₖ T') (U ⊗ₖ U') :=
  ⟨fun i k => mul_nonneg (h.1 _ _) (h'.1 _ _), fun k j => mul_nonneg (h.2.1 _ _) (h'.2.1 _ _),
    fun i j => by
      simp only [Matrix.kroneckerMap_apply, h.2.2, h'.2.2, Fintype.sum_prod_type,
        Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring⟩

/-- The Hadamard product of two nonnegative factorizations. -/
theorem IsNonnegFactorization.hadamard {T' : Matrix I κ' ℝ} {U' : Matrix κ' J ℝ}
    (h : IsNonnegFactorization M T U) (h' : IsNonnegFactorization N T' U') :
    IsNonnegFactorization (κ := κ × κ') (M ⊙ N) (fun i k => T i k.1 * T' i k.2)
      (fun k j => U k.1 j * U' k.2 j) :=
  ⟨fun i k => mul_nonneg (h.1 _ _) (h'.1 _ _), fun k j => mul_nonneg (h.2.1 _ _) (h'.2.1 _ _),
    fun i j => by
      simp only [Matrix.hadamard_apply, h.2.2 i j, h'.2.2 i j, Fintype.sum_prod_type,
        Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring⟩

/-- Scaling the rows and the columns of a nonnegative factorization by nonnegative numbers. -/
theorem IsNonnegFactorization.scale (h : IsNonnegFactorization M T U) {d : I → ℝ} {e : J → ℝ}
    (hd : ∀ i, 0 ≤ d i) (he : ∀ j, 0 ≤ e j) :
    IsNonnegFactorization (fun i j => d i * M i j * e j) (fun i k => d i * T i k)
      (fun k j => U k j * e j) :=
  ⟨fun i k => mul_nonneg (hd i) (h.1 i k), fun k j => mul_nonneg (h.2.1 k j) (he j),
    fun i j => by
      change d i * M i j * e j = ∑ k, d i * T i k * (U k j * e j)
      rw [h.2.2 i j, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring⟩

/-- The nonnegative rank is zero exactly for the zero matrix. -/
theorem nonnegRank_eq_zero_iff : nonnegRank M = 0 ↔ M = 0 := by
  constructor
  · intro h
    obtain ⟨T, U, hf⟩ := (nonnegRank_le_iff (M := M) (r := 0)).mp (by rw [h]; rfl)
    ext i j
    simp [hf.2.2 i j]
  · rintro rfl
    refine le_antisymm ?_ zero_le
    exact (nonnegRank_le_iff (r := 0)).mpr
      ⟨fun _ k => k.elim0, fun k _ => k.elim0, fun _ k => k.elim0, fun k _ => k.elim0,
        fun _ _ => by simp⟩

namespace Proof

/-- **Rank.** The rank of a real matrix is at most its nonnegative rank. -/
theorem rank_le_nonnegRank [Fintype J] (M : Matrix I J ℝ) : (M.rank : ℕ∞) ≤ nonnegRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, hf⟩ := nonnegRank_le_iff.mp hr
  rw [hf.eq_mul]
  have h1 : (T * U).rank ≤ T.rank := Matrix.rank_mul_le_left T U
  have h2 : T.rank ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width T
  have h3 : (T * U).rank ≤ r := by simpa using h1.trans h2
  exact_mod_cast h3

/-- **Rows.** An entrywise nonnegative matrix has nonnegative rank at most its number of rows. -/
theorem nonnegRank_le_card_rows [Fintype I] (M : Matrix I J ℝ) (hM : ∀ i j, 0 ≤ M i j) :
    nonnegRank M ≤ Fintype.card I := by
  classical
  have h : IsNonnegFactorization M (1 : Matrix I I ℝ) M :=
    ⟨fun i k => by by_cases hik : i = k <;> simp [Matrix.one_apply, hik], hM, fun i j => by
      simp [Matrix.one_apply]⟩
  exact h.nonnegRank_le

/-- **Columns.** An entrywise nonnegative matrix has nonnegative rank at most its number of
columns. -/
theorem nonnegRank_le_card_cols [Fintype J] (M : Matrix I J ℝ) (hM : ∀ i j, 0 ≤ M i j) :
    nonnegRank M ≤ Fintype.card J := by
  classical
  have h : IsNonnegFactorization M M (1 : Matrix J J ℝ) :=
    ⟨hM, fun k j => by by_cases hkj : k = j <;> simp [Matrix.one_apply, hkj], fun i j => by
      simp [Matrix.one_apply]⟩
  exact h.nonnegRank_le

/-- The transpose has at most the nonnegative rank of the matrix. -/
theorem nonnegRank_transpose_le (M : Matrix I J ℝ) : nonnegRank Mᵀ ≤ nonnegRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, hf⟩ := nonnegRank_le_iff.mp hr
  exact nonnegRank_le_iff.mpr ⟨_, _, hf.transpose⟩

/-- **Transposition.** A matrix and its transpose have the same nonnegative rank. -/
theorem nonnegRank_transpose (M : Matrix I J ℝ) : nonnegRank Mᵀ = nonnegRank M := by
  refine le_antisymm (nonnegRank_transpose_le M) ?_
  have h := nonnegRank_transpose_le Mᵀ
  rwa [Matrix.transpose_transpose] at h

/-- **Sums.** The LP rank is subadditive. -/
theorem lpRank_add_le (M N : Matrix I J ℝ) : lpRank (M + N) ≤ lpRank M + lpRank N := by
  induction hM : lpRank M using ENat.recTopCoe with
  | top => simp
  | coe r =>
    induction hN : lpRank N using ENat.recTopCoe with
    | top => simp
    | coe r' =>
      obtain ⟨T, U, μ, hf⟩ := lpRank_le_iff.mp hM.le
      obtain ⟨T', U', μ', hf'⟩ := lpRank_le_iff.mp hN.le
      simpa using (hf.add hf').lpRank_le

/-- **Sums.** The nonnegative rank is subadditive. -/
theorem nonnegRank_add_le (M N : Matrix I J ℝ) :
    nonnegRank (M + N) ≤ nonnegRank M + nonnegRank N := by
  induction hM : nonnegRank M using ENat.recTopCoe with
  | top => simp
  | coe r =>
    induction hN : nonnegRank N using ENat.recTopCoe with
    | top => simp
    | coe r' =>
      obtain ⟨T, U, hf⟩ := nonnegRank_le_iff.mp hM.le
      obtain ⟨T', U', hf'⟩ := nonnegRank_le_iff.mp hN.le
      simpa using (hf.add hf').nonnegRank_le

/-- **Products.** Multiplying from the left by an entrywise nonnegative matrix does not increase
the LP rank. -/
theorem lpRank_mul_left_le [Fintype I] (A : Matrix I' I ℝ) (hA : ∀ i l, 0 ≤ A i l)
    (M : Matrix I J ℝ) : lpRank (A * M) ≤ lpRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, μ, hf⟩ := lpRank_le_iff.mp hr
  exact lpRank_le_iff.mpr ⟨_, _, _, hf.mul_left A hA⟩

/-- **Products.** Multiplying from the right by an entrywise nonnegative matrix whose columns sum
to one does not increase the LP rank. -/
theorem lpRank_mul_right_le [Fintype J] (M : Matrix I J ℝ) (B : Matrix J J' ℝ)
    (hB : ∀ l j, 0 ≤ B l j) (hsum : ∀ j, ∑ l, B l j = 1) : lpRank (M * B) ≤ lpRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, μ, hf⟩ := lpRank_le_iff.mp hr
  exact lpRank_le_iff.mpr ⟨_, _, _, hf.mul_right B hB hsum⟩

/-- **Products.** Multiplying from the left by an entrywise nonnegative matrix does not increase
the nonnegative rank. -/
theorem nonnegRank_mul_left_le [Fintype I] (A : Matrix I' I ℝ) (hA : ∀ i l, 0 ≤ A i l)
    (M : Matrix I J ℝ) : nonnegRank (A * M) ≤ nonnegRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, hf⟩ := nonnegRank_le_iff.mp hr
  exact nonnegRank_le_iff.mpr ⟨_, _, hf.mul_left A hA⟩

/-- **Products.** Multiplying from the right by an entrywise nonnegative matrix does not increase
the nonnegative rank. -/
theorem nonnegRank_mul_right_le [Fintype J] (M : Matrix I J ℝ) (B : Matrix J J' ℝ)
    (hB : ∀ l j, 0 ≤ B l j) : nonnegRank (M * B) ≤ nonnegRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, hf⟩ := nonnegRank_le_iff.mp hr
  exact nonnegRank_le_iff.mpr ⟨_, _, hf.mul_right B hB⟩

/-- **Kronecker products.** The nonnegative rank is submultiplicative under the Kronecker
product. -/
theorem nonnegRank_kronecker_le (M : Matrix I J ℝ) (N : Matrix I' J' ℝ) :
    nonnegRank (M ⊗ₖ N) ≤ nonnegRank M * nonnegRank N := by
  by_cases hM0 : M = 0
  · have : M ⊗ₖ N = 0 := by ext i j; simp [hM0]
    rw [this, nonnegRank_eq_zero_iff.mpr rfl]
    exact zero_le
  by_cases hN0 : N = 0
  · have : M ⊗ₖ N = 0 := by ext i j; simp [hN0]
    rw [this, nonnegRank_eq_zero_iff.mpr rfl]
    exact zero_le
  induction hM : nonnegRank M using ENat.recTopCoe with
  | top =>
    rw [ENat.top_mul (fun h => hN0 (nonnegRank_eq_zero_iff.mp h))]
    exact le_top
  | coe r =>
    induction hN : nonnegRank N using ENat.recTopCoe with
    | top =>
      rw [ENat.mul_top (fun h => hM0 (nonnegRank_eq_zero_iff.mp (hM.trans h)))]
      exact le_top
    | coe r' =>
      obtain ⟨T, U, hf⟩ := nonnegRank_le_iff.mp hM.le
      obtain ⟨T', U', hf'⟩ := nonnegRank_le_iff.mp hN.le
      simpa using (hf.kronecker hf').nonnegRank_le

/-- **Hadamard products.** The nonnegative rank is submultiplicative under the entrywise
product. -/
theorem nonnegRank_hadamard_le (M N : Matrix I J ℝ) :
    nonnegRank (M ⊙ N) ≤ nonnegRank M * nonnegRank N := by
  by_cases hM0 : M = 0
  · have : M ⊙ N = 0 := by ext i j; simp [hM0]
    rw [this, nonnegRank_eq_zero_iff.mpr rfl]
    exact zero_le
  by_cases hN0 : N = 0
  · have : M ⊙ N = 0 := by ext i j; simp [hN0]
    rw [this, nonnegRank_eq_zero_iff.mpr rfl]
    exact zero_le
  induction hM : nonnegRank M using ENat.recTopCoe with
  | top =>
    rw [ENat.top_mul (fun h => hN0 (nonnegRank_eq_zero_iff.mp h))]
    exact le_top
  | coe r =>
    induction hN : nonnegRank N using ENat.recTopCoe with
    | top =>
      rw [ENat.mul_top (fun h => hM0 (nonnegRank_eq_zero_iff.mp (hM.trans h)))]
      exact le_top
    | coe r' =>
      obtain ⟨T, U, hf⟩ := nonnegRank_le_iff.mp hM.le
      obtain ⟨T', U', hf'⟩ := nonnegRank_le_iff.mp hN.le
      simpa using (hf.hadamard hf').nonnegRank_le

/-- **Scaling.** Scaling rows and columns by nonnegative numbers does not increase the
nonnegative rank. -/
theorem nonnegRank_scale_le (M : Matrix I J ℝ) (d : I → ℝ) (e : J → ℝ) (hd : ∀ i, 0 ≤ d i)
    (he : ∀ j, 0 ≤ e j) : nonnegRank (fun i j => d i * M i j * e j : Matrix I J ℝ) ≤
      nonnegRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, hf⟩ := nonnegRank_le_iff.mp hr
  exact nonnegRank_le_iff.mpr ⟨_, _, hf.scale hd he⟩

/-- **Rank one.** A matrix has nonnegative rank at most one exactly when it is the outer product
of two nonnegative vectors. -/
theorem nonnegRank_le_one_iff (M : Matrix I J ℝ) :
    nonnegRank M ≤ 1 ↔ ∃ (u : I → ℝ) (v : J → ℝ), (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧
      ∀ i j, M i j = u i * v j := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, nonnegRank_le_iff]
  constructor
  · rintro ⟨T, U, hf⟩
    exact ⟨fun i => T i 0, fun j => U 0 j, fun i => hf.1 i 0, fun j => hf.2.1 0 j, fun i j => by
      simpa using hf.2.2 i j⟩
  · rintro ⟨u, v, hu, hv, h⟩
    exact ⟨fun i _ => u i, fun _ j => v j, fun i _ => hu i, fun _ j => hv j, fun i j => by
      simpa using h i j⟩

end Proof

end Lemmata.ExtendedFormulations
