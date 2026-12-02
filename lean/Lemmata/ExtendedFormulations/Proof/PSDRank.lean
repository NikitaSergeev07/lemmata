module

public import Lemmata.ExtendedFormulations.Defs.PSD
public import Lemmata.ExtendedFormulations.Proof.Rank
public import Lemmata.ExtendedFormulations.Proof.SDPFarkas
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# PSD rank and SDP rank

The interface of the two semidefinite ranks, parallel to that of the nonnegative rank and the LP
rank: factorizations can be reindexed and padded, a PSD factorization is an SDP factorization
without shift, the shift is one more block of size one, and a nonnegative factorization is a PSD
factorization by diagonal matrices.
-/

namespace Lemmata.ExtendedFormulations

open scoped Kronecker
open Matrix

variable {I J I' J' κ κ' : Type*} [Fintype κ] [Fintype κ']
variable {M N : Matrix I J ℝ} {A : I → Matrix κ κ ℝ} {B : J → Matrix κ κ ℝ} {μ : I → ℝ}

/-- A PSD factorization is an SDP factorization with zero shift. -/
theorem isPSDFactorization_iff :
    IsPSDFactorization M A B ↔ IsSDPFactorization M A B 0 := by
  simp [IsPSDFactorization, IsSDPFactorization]

/-- The entries of a matrix with an SDP factorization are nonnegative. -/
theorem IsSDPFactorization.nonneg (h : IsSDPFactorization M A B μ) (i : I) (j : J) :
    0 ≤ M i j := by
  rw [h.2.2.2 i j]
  exact add_nonneg (Proof.trace_mul_nonneg (h.1 i) (h.2.1 j)) (h.2.2.1 i)

/-- The trace does not change under reindexing along a bijection. -/
theorem trace_submatrix_equiv (e : κ' ≃ κ) (X : Matrix κ κ ℝ) :
    (X.submatrix e e).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun k => X k k)

/-- An SDP factorization can be reindexed along a bijection of the index of the matrices. -/
theorem IsSDPFactorization.reindex (h : IsSDPFactorization M A B μ) (e : κ' ≃ κ) :
    IsSDPFactorization M (fun i => (A i).submatrix e e) (fun j => (B j).submatrix e e) μ :=
  ⟨fun i => (h.1 i).submatrix e, fun j => (h.2.1 j).submatrix e, h.2.2.1, fun i j => by
    rw [Matrix.submatrix_mul_equiv, trace_submatrix_equiv, h.2.2.2 i j]⟩

/-- A block diagonal matrix with positive semidefinite blocks is positive semidefinite. -/
theorem posSemidef_fromBlocks_diag {X : Matrix κ κ ℝ} {Y : Matrix κ' κ' ℝ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) : (Matrix.fromBlocks X 0 0 Y).PosSemidef := by
  refine Proof.posSemidef_of_quadratic ?_ fun z => ?_
  · rw [Matrix.fromBlocks_transpose, Proof.transpose_eq_of_posSemidef hX,
      Proof.transpose_eq_of_posSemidef hY, Matrix.transpose_zero, Matrix.transpose_zero]
  · have h1 := Proof.quadratic_nonneg hX (z ∘ Sum.inl)
    have h2 := Proof.quadratic_nonneg hY (z ∘ Sum.inr)
    rw [Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    simp only [dotProduct, Function.comp_apply] at h1 h2
    linarith

/-- The trace of a product of block diagonal matrices. -/
theorem trace_fromBlocks_mul (X X' : Matrix κ κ ℝ) (Y Y' : Matrix κ' κ' ℝ) :
    (Matrix.fromBlocks X 0 0 Y * Matrix.fromBlocks X' 0 0 Y').trace =
      (X * X').trace + (Y * Y').trace := by
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- An SDP factorization can be padded with zero blocks. -/
theorem IsSDPFactorization.sumInl (h : IsSDPFactorization M A B μ) :
    IsSDPFactorization (κ := κ ⊕ κ') M (fun i => Matrix.fromBlocks (A i) 0 0 0)
      (fun j => Matrix.fromBlocks (B j) 0 0 0) μ :=
  ⟨fun i => posSemidef_fromBlocks_diag (h.1 i) Matrix.PosSemidef.zero,
    fun j => posSemidef_fromBlocks_diag (h.2.1 j) Matrix.PosSemidef.zero, h.2.2.1, fun i j => by
      rw [trace_fromBlocks_mul, h.2.2.2 i j]
      simp⟩

/-- An SDP factorization gives one indexed by `Fin r` for every `r` at least its size. -/
theorem IsSDPFactorization.exists_fin (h : IsSDPFactorization M A B μ) {r : ℕ}
    (hr : Fintype.card κ ≤ r) :
    ∃ (A' : I → Matrix (Fin r) (Fin r) ℝ) (B' : J → Matrix (Fin r) (Fin r) ℝ),
      IsSDPFactorization M A' B' μ := by
  have hcard : Fintype.card (κ ⊕ Fin (r - Fintype.card κ)) = r := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  exact ⟨_, _, (h.sumInl (κ' := Fin (r - Fintype.card κ))).reindex
    (Fintype.equivFinOfCardEq hcard).symm⟩

/-- The SDP rank is at most `r` exactly when there is an SDP factorization of size `r`. -/
theorem sdpRank_le_iff {r : ℕ} : sdpRank M ≤ r ↔
    ∃ (A : I → Matrix (Fin r) (Fin r) ℝ) (B : J → Matrix (Fin r) (Fin r) ℝ) (μ : I → ℝ),
      IsSDPFactorization M A B μ := by
  constructor
  · intro h
    by_contra hno
    have hlt : ∀ (r' : ℕ), (∃ (A : I → Matrix (Fin r') (Fin r') ℝ)
        (B : J → Matrix (Fin r') (Fin r') ℝ) (μ : I → ℝ), IsSDPFactorization M A B μ) →
        ((r + 1 : ℕ) : ℕ∞) ≤ r' := by
      rintro r' ⟨A, B, μ, hf⟩
      by_contra hle
      have hle' : r' ≤ r := by
        have : ¬ (r + 1 ≤ r') := fun h' => hle (by exact_mod_cast h')
        omega
      obtain ⟨A', B', hf'⟩ := hf.exists_fin (r := r) (by simpa using hle')
      exact hno ⟨A', B', μ, hf'⟩
    have h1 : ((r + 1 : ℕ) : ℕ∞) ≤ sdpRank M := le_iInf₂ hlt
    have h3 : r + 1 ≤ r := by exact_mod_cast h1.trans h
    omega
  · rintro ⟨A, B, μ, hf⟩
    exact iInf₂_le r ⟨A, B, μ, hf⟩

/-- An SDP factorization bounds the SDP rank by its size. -/
theorem IsSDPFactorization.sdpRank_le (h : IsSDPFactorization M A B μ) :
    sdpRank M ≤ Fintype.card κ := by
  obtain ⟨A', B', h'⟩ := h.exists_fin le_rfl
  exact sdpRank_le_iff.mpr ⟨A', B', μ, h'⟩

/-- A PSD factorization gives one indexed by `Fin r` for every `r` at least its size. -/
theorem IsPSDFactorization.exists_fin (h : IsPSDFactorization M A B) {r : ℕ}
    (hr : Fintype.card κ ≤ r) :
    ∃ (A' : I → Matrix (Fin r) (Fin r) ℝ) (B' : J → Matrix (Fin r) (Fin r) ℝ),
      IsPSDFactorization M A' B' := by
  obtain ⟨A', B', h'⟩ := (isPSDFactorization_iff.mp h).exists_fin hr
  exact ⟨A', B', isPSDFactorization_iff.mpr h'⟩

/-- The PSD rank is at most `r` exactly when there is a PSD factorization of size `r`. -/
theorem psdRank_le_iff {r : ℕ} : psdRank M ≤ r ↔
    ∃ (A : I → Matrix (Fin r) (Fin r) ℝ) (B : J → Matrix (Fin r) (Fin r) ℝ),
      IsPSDFactorization M A B := by
  constructor
  · intro h
    by_contra hno
    have hlt : ∀ (r' : ℕ), (∃ (A : I → Matrix (Fin r') (Fin r') ℝ)
        (B : J → Matrix (Fin r') (Fin r') ℝ), IsPSDFactorization M A B) →
        ((r + 1 : ℕ) : ℕ∞) ≤ r' := by
      rintro r' ⟨A, B, hf⟩
      by_contra hle
      have hle' : r' ≤ r := by
        have : ¬ (r + 1 ≤ r') := fun h' => hle (by exact_mod_cast h')
        omega
      exact hno (hf.exists_fin (r := r) (by simpa using hle'))
    have h1 : ((r + 1 : ℕ) : ℕ∞) ≤ psdRank M := le_iInf₂ hlt
    have h3 : r + 1 ≤ r := by exact_mod_cast h1.trans h
    omega
  · rintro ⟨A, B, hf⟩
    exact iInf₂_le r ⟨A, B, hf⟩

/-- A PSD factorization bounds the PSD rank by its size. -/
theorem IsPSDFactorization.psdRank_le (h : IsPSDFactorization M A B) :
    psdRank M ≤ Fintype.card κ :=
  psdRank_le_iff.mpr (h.exists_fin le_rfl)

/-- The shift of an SDP factorization is one more block of size one. -/
theorem IsSDPFactorization.toPSD (h : IsSDPFactorization M A B μ) :
    IsPSDFactorization (κ := κ ⊕ Unit) M
      (fun i => Matrix.fromBlocks (A i) 0 0 (Matrix.diagonal fun _ => μ i))
      (fun j => Matrix.fromBlocks (B j) 0 0 1) :=
  ⟨fun i => posSemidef_fromBlocks_diag (h.1 i) (Matrix.PosSemidef.diagonal fun _ => h.2.2.1 i),
    fun j => posSemidef_fromBlocks_diag (h.2.1 j) Matrix.PosSemidef.one, fun i j => by
      rw [trace_fromBlocks_mul, h.2.2.2 i j]
      simp [Matrix.trace]⟩

/-- A nonnegative factorization with shift is an SDP factorization by diagonal matrices. -/
theorem IsLPFactorization.toSDP [DecidableEq κ] {T : Matrix I κ ℝ} {U : Matrix κ J ℝ}
    (h : IsLPFactorization M T U μ) :
    IsSDPFactorization M (fun i => Matrix.diagonal (T i))
      (fun j => Matrix.diagonal fun k => U k j) μ :=
  ⟨fun i => Matrix.PosSemidef.diagonal fun k => h.1 i k,
    fun j => Matrix.PosSemidef.diagonal fun k => h.2.1 k j, h.2.2.1, fun i j => by
      rw [h.2.2.2 i j, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]⟩

/-- An SDP factorization restricts to submatrices. -/
theorem IsSDPFactorization.submatrix (h : IsSDPFactorization M A B μ) (f : I' → I)
    (g : J' → J) :
    IsSDPFactorization (M.submatrix f g) (fun i => A (f i)) (fun j => B (g j))
      (fun i => μ (f i)) :=
  ⟨fun _ => h.1 _, fun _ => h.2.1 _, fun _ => h.2.2.1 _, fun _ _ => h.2.2.2 _ _⟩

/-- A row with a zero entry has no shift. -/
theorem IsSDPFactorization.shift_eq_zero (h : IsSDPFactorization M A B μ) {i : I}
    (hz : ∃ j, M i j = 0) : μ i = 0 := by
  obtain ⟨j, hj⟩ := hz
  have h1 := h.2.2.2 i j
  have h2 := Proof.trace_mul_nonneg (h.1 i) (h.2.1 j)
  have h3 := h.2.2.1 i
  linarith

/-- **Absorbing the shift.** If two rows of `M` have a zero entry each and add up to a positive
constant, an SDP factorization of `M` becomes a PSD factorization of the same size. -/
theorem IsSDPFactorization.absorb (h : IsSDPFactorization M A B μ) {i₁ i₂ : I} {c : ℝ}
    (hc : 0 < c) (hsum : ∀ j, M i₁ j + M i₂ j = c) (hz₁ : ∃ j, M i₁ j = 0)
    (hz₂ : ∃ j, M i₂ j = 0) :
    IsPSDFactorization M (fun i => A i + (μ i / c) • (A i₁ + A i₂)) B := by
  have hμ₁ := h.shift_eq_zero hz₁
  have hμ₂ := h.shift_eq_zero hz₂
  have hone : ∀ j, ((A i₁ + A i₂) * B j).trace = c := fun j => by
    have e₁ := h.2.2.2 i₁ j
    have e₂ := h.2.2.2 i₂ j
    rw [hμ₁, add_zero] at e₁
    rw [hμ₂, add_zero] at e₂
    rw [Matrix.add_mul, Matrix.trace_add, ← e₁, ← e₂, hsum j]
  refine ⟨fun i => (h.1 i).add (((h.1 i₁).add (h.1 i₂)).smul
    (div_nonneg (h.2.2.1 i) hc.le)), h.2.1, fun i j => ?_⟩
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, hone j,
    h.2.2.2 i j, smul_eq_mul, div_mul_cancel₀ _ hc.ne']

/-- **Absorbing the shift, without zeros.** If two rows of `M` add up to a constant `c` and one
of them is not constant, then `c` exceeds the two shifts of an SDP factorization of `M`, which
becomes a PSD factorization of the same size. -/
theorem IsSDPFactorization.absorb_of_ne (h : IsSDPFactorization M A B μ) {i₁ i₂ : I} {c : ℝ}
    (hsum : ∀ j, M i₁ j + M i₂ j = c) {j₁ j₂ : J} (hne : M i₁ j₁ ≠ M i₁ j₂) :
    IsPSDFactorization M (fun i => A i + (μ i / (c - μ i₁ - μ i₂)) • (A i₁ + A i₂)) B := by
  have hs : ∀ i j, 0 ≤ (A i * B j).trace := fun i j =>
    Proof.trace_mul_nonneg (h.1 i) (h.2.1 j)
  have hd : ∀ j, ((A i₁ + A i₂) * B j).trace = c - μ i₁ - μ i₂ := fun j => by
    have e₁ := h.2.2.2 i₁ j
    have e₂ := h.2.2.2 i₂ j
    have e₃ := hsum j
    rw [Matrix.add_mul, Matrix.trace_add]
    linarith
  have hd' : ∀ j, (A i₁ * B j).trace + (A i₂ * B j).trace = c - μ i₁ - μ i₂ := fun j => by
    rw [← hd j, Matrix.add_mul, Matrix.trace_add]
  have hpos : 0 < c - μ i₁ - μ i₂ := by
    refine lt_of_le_of_ne (by linarith [hd' j₁, hs i₁ j₁, hs i₂ j₁]) fun h0 => hne ?_
    have z : ∀ j, (A i₁ * B j).trace = 0 := fun j =>
      le_antisymm (by linarith [hd' j, hs i₂ j]) (hs i₁ j)
    rw [h.2.2.2 i₁ j₁, h.2.2.2 i₁ j₂, z j₁, z j₂]
  refine ⟨fun i => (h.1 i).add (((h.1 i₁).add (h.1 i₂)).smul
    (div_nonneg (h.2.2.1 i) hpos.le)), h.2.1, fun i j => ?_⟩
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, hd j,
    h.2.2.2 i j, smul_eq_mul, div_mul_cancel₀ _ hpos.ne']

namespace Proof

/-- The SDP rank is at most the PSD rank. -/
theorem sdpRank_le_psdRank (M : Matrix I J ℝ) : sdpRank M ≤ psdRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨A, B, h⟩ := psdRank_le_iff.mp hr
  exact sdpRank_le_iff.mpr ⟨A, B, 0, isPSDFactorization_iff.mp h⟩

/-- The PSD rank is at most the SDP rank plus one. -/
theorem psdRank_le_sdpRank_add_one (M : Matrix I J ℝ) : psdRank M ≤ sdpRank M + 1 := by
  induction hl : sdpRank M using ENat.recTopCoe with
  | top => simp
  | coe r =>
    obtain ⟨A, B, μ, h⟩ := sdpRank_le_iff.mp hl.le
    simpa using h.toPSD.psdRank_le

/-- **Rows with a constant sum.** If two rows of `M` add up to a constant and one of them is not
constant, the SDP rank of `M` is its PSD rank. -/
theorem sdpRank_eq_psdRank_of_rows (M : Matrix I J ℝ) {i₁ i₂ : I} {c : ℝ}
    (hsum : ∀ j, M i₁ j + M i₂ j = c) {j₁ j₂ : J} (hne : M i₁ j₁ ≠ M i₁ j₂) :
    sdpRank M = psdRank M := by
  refine le_antisymm (sdpRank_le_psdRank M) (enat_le_of_forall_nat fun r hr => ?_)
  obtain ⟨A, B, μ, h⟩ := sdpRank_le_iff.mp hr
  simpa using (h.absorb_of_ne hsum hne).psdRank_le

/-- The SDP rank is at most the LP rank. -/
theorem sdpRank_le_lpRank (M : Matrix I J ℝ) : sdpRank M ≤ lpRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, μ, h⟩ := lpRank_le_iff.mp hr
  exact sdpRank_le_iff.mpr ⟨_, _, μ, h.toSDP⟩

/-- The PSD rank is at most the nonnegative rank. -/
theorem psdRank_le_nonnegRank (M : Matrix I J ℝ) : psdRank M ≤ nonnegRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, h⟩ := nonnegRank_le_iff.mp hr
  exact psdRank_le_iff.mpr ⟨_, _, isPSDFactorization_iff.mpr (isNonnegFactorization_iff.mp h).toSDP⟩

/-- **Submatrices.** The SDP rank does not increase when rows and columns are selected. -/
theorem sdpRank_submatrix_le (M : Matrix I J ℝ) (f : I' → I) (g : J' → J) :
    sdpRank (M.submatrix f g) ≤ sdpRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨A, B, μ, h⟩ := sdpRank_le_iff.mp hr
  exact sdpRank_le_iff.mpr ⟨_, _, _, h.submatrix f g⟩

/-- **Submatrices.** The PSD rank does not increase when rows and columns are selected. -/
theorem psdRank_submatrix_le (M : Matrix I J ℝ) (f : I' → I) (g : J' → J) :
    psdRank (M.submatrix f g) ≤ psdRank M := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨A, B, h⟩ := psdRank_le_iff.mp hr
  have h' := (isPSDFactorization_iff.mp h).submatrix f g
  exact psdRank_le_iff.mpr ⟨_, _, isPSDFactorization_iff.mpr h'⟩

end Proof

end Lemmata.ExtendedFormulations
