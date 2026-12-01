module

public import Lemmata.ExtendedFormulations.Proof.PSDRank

@[expose] public section

/-!
# The algebra of the PSD rank and the SDP rank

Transposition, sums, products with nonnegative matrices, and Kronecker and Hadamard products,
parallel to the rules for the nonnegative rank and the LP rank.
-/

namespace Lemmata.ExtendedFormulations

open scoped Kronecker
open Matrix

variable {I J I' J' κ κ' : Type*} [Fintype κ] [Fintype κ']
variable {M N : Matrix I J ℝ} {A : I → Matrix κ κ ℝ} {B : J → Matrix κ κ ℝ} {μ : I → ℝ}

/-- The transpose of a PSD factorization: the two families change roles. -/
theorem IsPSDFactorization.transpose (h : IsPSDFactorization M A B) :
    IsPSDFactorization Mᵀ B A :=
  ⟨h.2.1, h.1, fun j i => by rw [Matrix.transpose_apply, h.2.2 i j, Matrix.trace_mul_comm]⟩

/-- The sum of two SDP factorizations, by block diagonal matrices. -/
theorem IsSDPFactorization.add {A' : I → Matrix κ' κ' ℝ} {B' : J → Matrix κ' κ' ℝ} {μ' : I → ℝ}
    (h : IsSDPFactorization M A B μ) (h' : IsSDPFactorization N A' B' μ') :
    IsSDPFactorization (κ := κ ⊕ κ') (M + N) (fun i => Matrix.fromBlocks (A i) 0 0 (A' i))
      (fun j => Matrix.fromBlocks (B j) 0 0 (B' j)) (fun i => μ i + μ' i) :=
  ⟨fun i => posSemidef_fromBlocks_diag (h.1 i) (h'.1 i),
    fun j => posSemidef_fromBlocks_diag (h.2.1 j) (h'.2.1 j),
    fun i => add_nonneg (h.2.2.1 i) (h'.2.2.1 i), fun i j => by
      rw [trace_fromBlocks_mul, Matrix.add_apply, h.2.2.2 i j, h'.2.2.2 i j]
      ring⟩

/-- The sum of two PSD factorizations, by block diagonal matrices. -/
theorem IsPSDFactorization.add {A' : I → Matrix κ' κ' ℝ} {B' : J → Matrix κ' κ' ℝ}
    (h : IsPSDFactorization M A B) (h' : IsPSDFactorization N A' B') :
    IsPSDFactorization (κ := κ ⊕ κ') (M + N) (fun i => Matrix.fromBlocks (A i) 0 0 (A' i))
      (fun j => Matrix.fromBlocks (B j) 0 0 (B' j)) :=
  ⟨fun i => posSemidef_fromBlocks_diag (h.1 i) (h'.1 i),
    fun j => posSemidef_fromBlocks_diag (h.2.1 j) (h'.2.1 j), fun i j => by
      rw [trace_fromBlocks_mul, Matrix.add_apply, h.2.2 i j, h'.2.2 i j]⟩

/-- An SDP factorization multiplied from the left by a nonnegative matrix. -/
theorem IsSDPFactorization.mul_left [Fintype I] (h : IsSDPFactorization M A B μ)
    (R : Matrix I' I ℝ) (hR : ∀ i l, 0 ≤ R i l) :
    IsSDPFactorization (R * M) (fun i => ∑ l, R i l • A l) B (fun i => ∑ l, R i l * μ l) := by
  refine ⟨fun i => Matrix.posSemidef_sum _ fun l _ => (h.1 l).smul (hR i l), h.2.1,
    fun i => Finset.sum_nonneg fun l _ => mul_nonneg (hR i l) (h.2.2.1 l), fun i j => ?_⟩
  rw [Matrix.mul_apply, Matrix.sum_mul, Matrix.trace_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, h.2.2.2 l j, smul_eq_mul]
  ring

/-- An SDP factorization multiplied from the right by a nonnegative matrix whose columns sum
to one. -/
theorem IsSDPFactorization.mul_right [Fintype J] (h : IsSDPFactorization M A B μ)
    (C : Matrix J J' ℝ) (hC : ∀ l j, 0 ≤ C l j) (hsum : ∀ j, ∑ l, C l j = 1) :
    IsSDPFactorization (M * C) A (fun j => ∑ l, C l j • B l) μ := by
  refine ⟨h.1, fun j => Matrix.posSemidef_sum _ fun l _ => (h.2.1 l).smul (hC l j), h.2.2.1,
    fun i j => ?_⟩
  rw [Matrix.mul_apply, Matrix.mul_sum, Matrix.trace_sum]
  have e : ∀ l, M i l * C l j = (A i * C l j • B l).trace + C l j * μ i := fun l => by
    rw [Matrix.mul_smul, Matrix.trace_smul, h.2.2.2 i l, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, ← Finset.sum_mul, hsum j,
    one_mul]

/-- A PSD factorization multiplied from the left by a nonnegative matrix. -/
theorem IsPSDFactorization.mul_left [Fintype I] (h : IsPSDFactorization M A B)
    (R : Matrix I' I ℝ) (hR : ∀ i l, 0 ≤ R i l) :
    IsPSDFactorization (R * M) (fun i => ∑ l, R i l • A l) B := by
  refine ⟨fun i => Matrix.posSemidef_sum _ fun l _ => (h.1 l).smul (hR i l), h.2.1,
    fun i j => ?_⟩
  rw [Matrix.mul_apply, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, h.2.2 l j, smul_eq_mul]

/-- A PSD factorization multiplied from the right by a nonnegative matrix. -/
theorem IsPSDFactorization.mul_right [Fintype J] (h : IsPSDFactorization M A B)
    (C : Matrix J J' ℝ) (hC : ∀ l j, 0 ≤ C l j) :
    IsPSDFactorization (M * C) A (fun j => ∑ l, C l j • B l) := by
  refine ⟨h.1, fun j => Matrix.posSemidef_sum _ fun l _ => (h.2.1 l).smul (hC l j),
    fun i j => ?_⟩
  rw [Matrix.mul_apply, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, h.2.2 i l, smul_eq_mul]
  ring

/-- The Kronecker product of two PSD factorizations. -/
theorem IsPSDFactorization.kronecker {N : Matrix I' J' ℝ} {A' : I' → Matrix κ' κ' ℝ}
    {B' : J' → Matrix κ' κ' ℝ} (h : IsPSDFactorization M A B)
    (h' : IsPSDFactorization N A' B') :
    IsPSDFactorization (M ⊗ₖ N) (fun i => A i.1 ⊗ₖ A' i.2) (fun j => B j.1 ⊗ₖ B' j.2) :=
  ⟨fun i => (h.1 i.1).kronecker (h'.1 i.2), fun j => (h.2.1 j.1).kronecker (h'.2.1 j.2),
    fun i j => by
      rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.kroneckerMap_apply,
        h.2.2 i.1 j.1, h'.2.2 i.2 j.2]⟩

/-- The Hadamard product of two PSD factorizations. -/
theorem IsPSDFactorization.hadamard {A' : I → Matrix κ' κ' ℝ} {B' : J → Matrix κ' κ' ℝ}
    (h : IsPSDFactorization M A B) (h' : IsPSDFactorization N A' B') :
    IsPSDFactorization (M ⊙ N) (fun i => A i ⊗ₖ A' i) (fun j => B j ⊗ₖ B' j) :=
  ⟨fun i => (h.1 i).kronecker (h'.1 i), fun j => (h.2.1 j).kronecker (h'.2.1 j), fun i j => by
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.hadamard_apply, h.2.2 i j,
      h'.2.2 i j]⟩

/-- The PSD rank is zero exactly for the zero matrix. -/
theorem psdRank_eq_zero_iff : psdRank M = 0 ↔ M = 0 := by
  constructor
  · intro h
    obtain ⟨A, B, hf⟩ := (psdRank_le_iff (M := M) (r := 0)).mp (by rw [h]; rfl)
    ext i j
    rw [hf.2.2 i j]
    simp [Matrix.trace]
  · rintro rfl
    refine le_antisymm ?_ zero_le
    exact (psdRank_le_iff (r := 0)).mpr
      ⟨fun _ => 0, fun _ => 0, fun _ => Matrix.PosSemidef.zero, fun _ => Matrix.PosSemidef.zero,
        fun _ _ => by simp⟩

namespace Proof

/-- The transpose has at most the PSD rank of the matrix. -/
theorem psdRank_transpose_le (M : Matrix I J ℝ) : psdRank Mᵀ ≤ psdRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨A, B, hf⟩ := psdRank_le_iff.mp hr
  exact psdRank_le_iff.mpr ⟨_, _, hf.transpose⟩

/-- **Transposition.** A matrix and its transpose have the same PSD rank. -/
theorem psdRank_transpose (M : Matrix I J ℝ) : psdRank Mᵀ = psdRank M := by
  refine le_antisymm (psdRank_transpose_le M) ?_
  have h := psdRank_transpose_le Mᵀ
  rwa [Matrix.transpose_transpose] at h

/-- **Sums.** The SDP rank is subadditive. -/
theorem sdpRank_add_le (M N : Matrix I J ℝ) : sdpRank (M + N) ≤ sdpRank M + sdpRank N := by
  induction hM : sdpRank M using ENat.recTopCoe with
  | top => simp
  | coe r =>
    induction hN : sdpRank N using ENat.recTopCoe with
    | top => simp
    | coe r' =>
      obtain ⟨A, B, μ, hf⟩ := sdpRank_le_iff.mp hM.le
      obtain ⟨A', B', μ', hf'⟩ := sdpRank_le_iff.mp hN.le
      simpa using (hf.add hf').sdpRank_le

/-- **Sums.** The PSD rank is subadditive. -/
theorem psdRank_add_le (M N : Matrix I J ℝ) : psdRank (M + N) ≤ psdRank M + psdRank N := by
  induction hM : psdRank M using ENat.recTopCoe with
  | top => simp
  | coe r =>
    induction hN : psdRank N using ENat.recTopCoe with
    | top => simp
    | coe r' =>
      obtain ⟨A, B, hf⟩ := psdRank_le_iff.mp hM.le
      obtain ⟨A', B', hf'⟩ := psdRank_le_iff.mp hN.le
      simpa using (hf.add hf').psdRank_le

/-- **Products.** Multiplying from the left by an entrywise nonnegative matrix does not increase
the SDP rank. -/
theorem sdpRank_mul_left_le [Fintype I] (R : Matrix I' I ℝ) (hR : ∀ i l, 0 ≤ R i l)
    (M : Matrix I J ℝ) : sdpRank (R * M) ≤ sdpRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨A, B, μ, hf⟩ := sdpRank_le_iff.mp hr
  exact sdpRank_le_iff.mpr ⟨_, _, _, hf.mul_left R hR⟩

/-- **Products.** Multiplying from the right by an entrywise nonnegative matrix whose columns sum
to one does not increase the SDP rank. -/
theorem sdpRank_mul_right_le [Fintype J] (M : Matrix I J ℝ) (C : Matrix J J' ℝ)
    (hC : ∀ l j, 0 ≤ C l j) (hsum : ∀ j, ∑ l, C l j = 1) : sdpRank (M * C) ≤ sdpRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨A, B, μ, hf⟩ := sdpRank_le_iff.mp hr
  exact sdpRank_le_iff.mpr ⟨_, _, _, hf.mul_right C hC hsum⟩

/-- **Products.** Multiplying from the left by an entrywise nonnegative matrix does not increase
the PSD rank. -/
theorem psdRank_mul_left_le [Fintype I] (R : Matrix I' I ℝ) (hR : ∀ i l, 0 ≤ R i l)
    (M : Matrix I J ℝ) : psdRank (R * M) ≤ psdRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨A, B, hf⟩ := psdRank_le_iff.mp hr
  exact psdRank_le_iff.mpr ⟨_, _, hf.mul_left R hR⟩

/-- **Products.** Multiplying from the right by an entrywise nonnegative matrix does not increase
the PSD rank. -/
theorem psdRank_mul_right_le [Fintype J] (M : Matrix I J ℝ) (C : Matrix J J' ℝ)
    (hC : ∀ l j, 0 ≤ C l j) : psdRank (M * C) ≤ psdRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨A, B, hf⟩ := psdRank_le_iff.mp hr
  exact psdRank_le_iff.mpr ⟨_, _, hf.mul_right C hC⟩

/-- **Kronecker products.** The PSD rank is submultiplicative under the Kronecker product. -/
theorem psdRank_kronecker_le (M : Matrix I J ℝ) (N : Matrix I' J' ℝ) :
    psdRank (M ⊗ₖ N) ≤ psdRank M * psdRank N := by
  by_cases hM0 : M = 0
  · have : M ⊗ₖ N = 0 := by ext i j; simp [hM0]
    rw [this, psdRank_eq_zero_iff.mpr rfl]
    exact zero_le
  by_cases hN0 : N = 0
  · have : M ⊗ₖ N = 0 := by ext i j; simp [hN0]
    rw [this, psdRank_eq_zero_iff.mpr rfl]
    exact zero_le
  induction hM : psdRank M using ENat.recTopCoe with
  | top =>
    rw [ENat.top_mul (fun h => hN0 (psdRank_eq_zero_iff.mp h))]
    exact le_top
  | coe r =>
    induction hN : psdRank N using ENat.recTopCoe with
    | top =>
      rw [ENat.mul_top (fun h => hM0 (psdRank_eq_zero_iff.mp (hM.trans h)))]
      exact le_top
    | coe r' =>
      obtain ⟨A, B, hf⟩ := psdRank_le_iff.mp hM.le
      obtain ⟨A', B', hf'⟩ := psdRank_le_iff.mp hN.le
      simpa using (hf.kronecker hf').psdRank_le

/-- **Hadamard products.** The PSD rank is submultiplicative under the entrywise product. -/
theorem psdRank_hadamard_le (M N : Matrix I J ℝ) :
    psdRank (M ⊙ N) ≤ psdRank M * psdRank N := by
  by_cases hM0 : M = 0
  · have : M ⊙ N = 0 := by ext i j; simp [hM0]
    rw [this, psdRank_eq_zero_iff.mpr rfl]
    exact zero_le
  by_cases hN0 : N = 0
  · have : M ⊙ N = 0 := by ext i j; simp [hN0]
    rw [this, psdRank_eq_zero_iff.mpr rfl]
    exact zero_le
  induction hM : psdRank M using ENat.recTopCoe with
  | top =>
    rw [ENat.top_mul (fun h => hN0 (psdRank_eq_zero_iff.mp h))]
    exact le_top
  | coe r =>
    induction hN : psdRank N using ENat.recTopCoe with
    | top =>
      rw [ENat.mul_top (fun h => hM0 (psdRank_eq_zero_iff.mp (hM.trans h)))]
      exact le_top
    | coe r' =>
      obtain ⟨A, B, hf⟩ := psdRank_le_iff.mp hM.le
      obtain ⟨A', B', hf'⟩ := psdRank_le_iff.mp hN.le
      simpa using (hf.hadamard hf').psdRank_le

end Proof

end Lemmata.ExtendedFormulations
