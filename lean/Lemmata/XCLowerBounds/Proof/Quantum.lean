module

public import Lemmata.XCLowerBounds.Proof.PSD
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# One-way quantum protocols and PSD factorizations

A one-way quantum protocol that computes a matrix in expectation is a PSD factorization: the
states are one factor, and the expected outputs of the measurements are the other. Conversely, a
PSD factorization of size `r` is normalized to a protocol with messages of dimension `r + 1`;
the additional dimension absorbs the normalization of the states.
-/

namespace Lemmata.XCLowerBounds

open Lemmata.ExtendedFormulations

open scoped Matrix

section Bound

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- For a vector `z`, the matrix `|z|² I - z zᵀ` is positive semidefinite. -/
theorem posSemidef_sq_sub_vecMulVec (z : κ → ℝ) :
    ((z ⬝ᵥ z) • (1 : Matrix κ κ ℝ) - Matrix.vecMulVec z z).PosSemidef := by
  refine ExtendedFormulations.Proof.posSemidef_of_quadratic ?_ fun y => ?_
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    rw [mul_comm (z j) (z i)]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · have e : y ⬝ᵥ (((z ⬝ᵥ z) • (1 : Matrix κ κ ℝ) - Matrix.vecMulVec z z) *ᵥ y) =
        (z ⬝ᵥ z) * (y ⬝ᵥ y) - (z ⬝ᵥ y) ^ 2 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sq]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z y
    have e1 : z ⬝ᵥ z = ∑ i, z i ^ 2 := by simp [dotProduct, sq]
    have e2 : y ⬝ᵥ y = ∑ i, y i ^ 2 := by simp [dotProduct, sq]
    have e3 : z ⬝ᵥ y = ∑ i, z i * y i := rfl
    rw [e1, e2, e3]
    linarith

/-- The quadratic form of a positive semidefinite matrix is at most its trace times the squared
length of the vector. -/
theorem quadratic_le_trace {B : Matrix κ κ ℝ} (hB : B.PosSemidef) (z : κ → ℝ) :
    z ⬝ᵥ (B *ᵥ z) ≤ B.trace * (z ⬝ᵥ z) := by
  have h := trace_mul_nonneg _ _ hB (posSemidef_sq_sub_vecMulVec z)
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, smul_eq_mul] at h
  have hc : (B *ᵥ z) ⬝ᵥ z = z ⬝ᵥ (B *ᵥ z) := dotProduct_comm _ _
  rw [hc] at h
  linarith [mul_comm (z ⬝ᵥ z) B.trace]

/-- A positive semidefinite matrix divided by a bound on its trace is at most the identity. -/
theorem posSemidef_one_sub_smul {B : Matrix κ κ ℝ} (hB : B.PosSemidef) {c : ℝ} (hc : 0 < c)
    (htr : B.trace ≤ c) : ((1 : Matrix κ κ ℝ) - (1 / c) • B).PosSemidef := by
  refine ExtendedFormulations.Proof.posSemidef_of_quadratic ?_ fun z => ?_
  · rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      ExtendedFormulations.Proof.transpose_eq_of_posSemidef hB]
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have h1 := quadratic_le_trace hB z
    have h2 : 0 ≤ z ⬝ᵥ z := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
    have h3 : z ⬝ᵥ (B *ᵥ z) ≤ c * (z ⬝ᵥ z) := h1.trans (mul_le_mul_of_nonneg_right htr h2)
    have h4 : 1 / c * (z ⬝ᵥ (B *ᵥ z)) ≤ z ⬝ᵥ z := by
      rw [one_div, inv_mul_le_iff₀ hc]
      exact h3
    linarith

omit [DecidableEq κ] in
/-- The trace of a block diagonal matrix. -/
theorem trace_fromBlocks_diag {κ' : Type*} [Fintype κ'] (X : Matrix κ κ ℝ) (Y : Matrix κ' κ' ℝ) :
    (Matrix.fromBlocks X 0 0 Y).trace = X.trace + Y.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

end Bound

namespace Proof

/-- **From a protocol to a factorization.** A one-way quantum protocol with messages of
dimension `r` that computes `M` in expectation gives a PSD factorization of `M` of size `r`: the
states and the expected outputs of the measurements. -/
theorem quantumProtocol_factorization {I J κ Θ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype Θ] (M : Matrix I J ℝ) (ρ : I → Matrix κ κ ℝ) (E : J → Θ → Matrix κ κ ℝ)
    (val : J → Θ → ℝ) (hp : IsQuantumProtocol ρ E val) (hM : ComputesInExpectation M ρ E val) :
    IsPSDFactorization M ρ fun j => ∑ θ, val j θ • E j θ := by
  refine ⟨fun i => (hp.1 i).1, fun j => ?_, fun i j => ?_⟩
  · exact Matrix.posSemidef_sum _ fun θ _ => ((hp.2.1 j).1 θ).smul (hp.2.2 j θ)
  · rw [hM i j, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]

/-- **From a factorization to a protocol.** A PSD factorization of size `r` of a matrix with
finitely many rows gives a one-way quantum protocol with messages of dimension `r + 1` and two
outcomes that computes the matrix in expectation. -/
theorem factorization_quantumProtocol {I J κ : Type*} [Finite I] [Fintype κ] [DecidableEq κ]
    (M : Matrix I J ℝ) (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ)
    (h : IsPSDFactorization M A B) :
    ∃ (ρ : I → Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ)
      (E : J → Bool → Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ) (val : J → Bool → ℝ),
      IsQuantumProtocol ρ E val ∧ ComputesInExpectation M ρ E val := by
  cases nonempty_fintype I
  -- normalizations
  set τ : ℝ := 1 + ∑ i, (A i).trace with hτ
  have htr : ∀ i, 0 ≤ (A i).trace := fun i => (h.1 i).trace_nonneg
  have hτ1 : 1 ≤ τ := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => htr i
    linarith
  have hτi : ∀ i, (A i).trace ≤ τ := fun i => by
    have := Finset.single_le_sum (fun i _ => htr i) (Finset.mem_univ i)
    linarith
  have hτ0 : 0 < τ := by linarith
  let lam : J → ℝ := fun j => 1 + (B j).trace
  have hlam : ∀ j, 0 < lam j := fun j => by
    have := (h.2.1 j).trace_nonneg
    change 0 < 1 + (B j).trace
    linarith
  refine ⟨fun i => Matrix.fromBlocks ((1 / τ) • A i) 0 0
      ((1 - (A i).trace / τ) • (1 : Matrix Unit Unit ℝ)),
    fun j θ => if θ then Matrix.fromBlocks ((1 / lam j) • B j) 0 0 0
      else Matrix.fromBlocks (1 - (1 / lam j) • B j) 0 0 1,
    fun j θ => if θ then τ * lam j else 0, ⟨fun i => ⟨?_, ?_⟩, fun j => ⟨fun θ => ?_, ?_⟩,
      fun j θ => ?_⟩, fun i j => ?_⟩
  · refine posSemidef_fromBlocks_diag ((h.1 i).smul (by positivity))
      (Matrix.PosSemidef.one.smul ?_)
    rw [sub_nonneg, div_le_one hτ0]
    exact hτi i
  · rw [trace_fromBlocks_diag, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_unit]
    simp only [smul_eq_mul, Nat.cast_one, mul_one]
    field_simp
    ring
  · cases θ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hle : (B j).trace ≤ lam j := by
        change (B j).trace ≤ 1 + (B j).trace
        linarith
      exact posSemidef_fromBlocks_diag (posSemidef_one_sub_smul (h.2.1 j) (hlam j) hle)
        Matrix.PosSemidef.one
    · simp only [↓reduceIte]
      exact posSemidef_fromBlocks_diag ((h.2.1 j).smul (by have := hlam j; positivity))
        Matrix.PosSemidef.zero
  · rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [Matrix.fromBlocks_add]
    simp only [add_zero, zero_add, add_sub_cancel]
    exact Matrix.fromBlocks_one
  · cases θ
    · simp
    · simp only [↓reduceIte]
      exact mul_nonneg hτ0.le (hlam j).le
  · rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, zero_mul, add_zero]
    rw [trace_fromBlocks_mul, Matrix.zero_mul, Matrix.trace_zero, add_zero, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      Matrix.trace_mul_comm, ← h.2.2 i j]
    have := hlam j
    field_simp

/-- **Entrywise squares, as a protocol.** If the entries of `M` are the squares of the entries
of a matrix with a factorization of size `r`, a one-way quantum protocol with messages of
dimension `r + 1` computes `M` in expectation. -/
theorem quantumProtocol_square {I J κ : Type*} [Finite I] [Fintype κ] [DecidableEq κ]
    (M : Matrix I J ℝ) (t : I → κ → ℝ) (u : J → κ → ℝ)
    (h : ∀ i j, M i j = (∑ k, t i k * u j k) ^ 2) :
    ∃ (ρ : I → Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ)
      (E : J → Bool → Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ) (val : J → Bool → ℝ),
      IsQuantumProtocol ρ E val ∧ ComputesInExpectation M ρ E val :=
  factorization_quantumProtocol M _ _ (isPSDFactorization_square M t u h)

/-- **A protocol for the matrix `M`** with messages of dimension `n + 2`. -/
theorem quantumProtocol_udisj {α : Type*} [Fintype α] [DecidableEq α] :
    ∃ (ρ : Finset α → Matrix (Option α ⊕ Unit) (Option α ⊕ Unit) ℝ)
      (E : Finset α → Bool → Matrix (Option α ⊕ Unit) (Option α ⊕ Unit) ℝ)
      (val : Finset α → Bool → ℝ),
      IsQuantumProtocol ρ E val ∧ ComputesInExpectation (udisjMatrix α) ρ E val :=
  quantumProtocol_square (udisjMatrix α) _ _ udisjMatrix_eq_sq

/-- **Protocols and semidefinite extensions.** For a polytope with two distinct points, a
protocol with messages of dimension `r` for a slack matrix bounds the semidefinite extension
complexity by `r`, and a semidefinite extension of size `r` gives a protocol with messages of
dimension `r + 1`. -/
theorem quantumProtocol_extension {F I J : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] [Finite I] [Finite J] (h : I → F →ᵃ[ℝ] ℝ) (v : J → F)
    (hP : convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x}) (hne : ∃ j₁ j₂, v j₁ ≠ v j₂) :
    (∀ {κ Θ : Type*} [Fintype κ] [DecidableEq κ] [Fintype Θ] (ρ : I → Matrix κ κ ℝ)
      (E : J → Θ → Matrix κ κ ℝ) (val : J → Θ → ℝ), IsQuantumProtocol ρ E val →
      ComputesInExpectation (slackMatrix h v) ρ E val →
        xcPSD (convexHull ℝ (Set.range v)) ≤ Fintype.card κ) ∧
      ∀ r : ℕ, xcPSD (convexHull ℝ (Set.range v)) ≤ r →
        ∃ (ρ : I → Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℝ)
          (E : J → Bool → Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℝ) (val : J → Bool → ℝ),
          IsQuantumProtocol ρ E val ∧ ComputesInExpectation (slackMatrix h v) ρ E val := by
  have hY := yannakakis_psd h v hP hne
  refine ⟨fun ρ E val hp hM => ?_, fun r hr => ?_⟩
  · rw [hY]
    exact (psdRank_spec _).2 _ _ (quantumProtocol_factorization _ ρ E val hp hM)
  · rw [hY] at hr
    obtain ⟨A, B, hf⟩ := ((psdRank_spec.{_, _, 0} _).1 r).mp hr
    exact factorization_quantumProtocol _ A B hf

end Proof

end Lemmata.XCLowerBounds
