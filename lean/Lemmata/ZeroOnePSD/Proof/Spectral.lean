module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Trace normalization of PSD factorizations

A PSD factorization `M i j = tr (A i * B j)` with finitely many rows can be rescaled so that the
sum of the left factors is a projection, hence at most the identity, and the trace of the right
factor of a column is the sum of the entries of this column.

Let `P = ∑ i, A i` with the eigendecomposition `P = Q diag(λ) Qᵀ`, and for a function `f` let
`f(P) = Q diag(f(λ)) Qᵀ`. With the square root `S`, its pseudo-inverse `T` and the projection `Π`
onto the range of `P`, the new factors are `T * A i * T` and `S * B j * S`. Since
`0 ⪯ A i ⪯ P`, the matrix `A i` vanishes on the kernel of `P`, so `Π * A i * Π = A i` and the
traces of the products do not change.
-/

namespace Lemmata.ZeroOnePSD

open Matrix Lemmata.ExtendedFormulations

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The function `f` of a symmetric matrix `P`: with the eigendecomposition `P = Q diag(λ) Qᵀ`,
the matrix `Q diag(f(λ)) Qᵀ`. -/
noncomputable def specFun {P : Matrix κ κ ℝ} (hP : P.IsHermitian) (f : ℝ → ℝ) : Matrix κ κ ℝ :=
  (hP.eigenvectorUnitary : Matrix κ κ ℝ) * diagonal (f ∘ hP.eigenvalues) *
    (star hP.eigenvectorUnitary : Matrix κ κ ℝ)

theorem specFun_id {P : Matrix κ κ ℝ} (hP : P.IsHermitian) : specFun hP id = P := by
  have h := hP.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h.symm

theorem specFun_mul {P : Matrix κ κ ℝ} (hP : P.IsHermitian) (f g : ℝ → ℝ) :
    specFun hP f * specFun hP g = specFun hP (fun t => f t * g t) := by
  unfold specFun
  have h : (star hP.eigenvectorUnitary : Matrix κ κ ℝ) * (hP.eigenvectorUnitary : Matrix κ κ ℝ) =
      1 := Unitary.coe_star_mul_self _
  calc _ = (hP.eigenvectorUnitary : Matrix κ κ ℝ) * (diagonal (f ∘ hP.eigenvalues) *
        ((star hP.eigenvectorUnitary : Matrix κ κ ℝ) * (hP.eigenvectorUnitary : Matrix κ κ ℝ)) *
        diagonal (g ∘ hP.eigenvalues)) * (star hP.eigenvectorUnitary : Matrix κ κ ℝ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h, Matrix.mul_one, diagonal_mul_diagonal]
        rfl

theorem specFun_congr {P : Matrix κ κ ℝ} (hP : P.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i, f (hP.eigenvalues i) = g (hP.eigenvalues i)) : specFun hP f = specFun hP g := by
  unfold specFun
  congr 2
  exact congrArg diagonal (funext h)

theorem specFun_one {P : Matrix κ κ ℝ} (hP : P.IsHermitian) : specFun hP (fun _ => 1) = 1 := by
  unfold specFun
  have : diagonal ((fun _ : ℝ => (1 : ℝ)) ∘ hP.eigenvalues) = (1 : Matrix κ κ ℝ) := by
    ext i j
    simp [diagonal, Matrix.one_apply]
  rw [this, Matrix.mul_one]
  exact Unitary.coe_mul_star_self _

theorem specFun_zero {P : Matrix κ κ ℝ} (hP : P.IsHermitian) : specFun hP (fun _ => 0) = 0 := by
  unfold specFun
  have : diagonal ((fun _ : ℝ => (0 : ℝ)) ∘ hP.eigenvalues) = (0 : Matrix κ κ ℝ) := by
    ext i j
    simp [diagonal]
  rw [this, Matrix.mul_zero, Matrix.zero_mul]

theorem specFun_sub {P : Matrix κ κ ℝ} (hP : P.IsHermitian) (f g : ℝ → ℝ) :
    specFun hP f - specFun hP g = specFun hP (fun t => f t - g t) := by
  unfold specFun
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

theorem specFun_posSemidef {P : Matrix κ κ ℝ} (hP : P.IsHermitian) {f : ℝ → ℝ}
    (h : ∀ i, 0 ≤ f (hP.eigenvalues i)) : (specFun hP f).PosSemidef := by
  unfold specFun
  have h1 : (diagonal (f ∘ hP.eigenvalues)).PosSemidef := PosSemidef.diagonal fun i => h i
  have h2 := h1.mul_mul_conjTranspose_same (hP.eigenvectorUnitary : Matrix κ κ ℝ)
  rwa [← star_eq_conjTranspose] at h2

theorem specFun_isHermitian {P : Matrix κ κ ℝ} (hP : P.IsHermitian) (f : ℝ → ℝ) :
    (specFun hP f).IsHermitian := by
  unfold specFun
  have h1 : (diagonal (f ∘ hP.eigenvalues)).IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]
    rfl
  have h2 := isHermitian_mul_mul_conjTranspose (hP.eigenvectorUnitary : Matrix κ κ ℝ) h1
  rwa [← star_eq_conjTranspose] at h2


section Range

variable {P : Matrix κ κ ℝ}

/-- The indicator function of the positive numbers. -/
noncomputable def chi (t : ℝ) : ℝ := if 0 < t then 1 else 0

/-- The inverse square root on the positive numbers, and zero elsewhere. -/
noncomputable def invSqrt (t : ℝ) : ℝ := if 0 < t then (Real.sqrt t)⁻¹ else 0

theorem invSqrt_mul_sqrt {t : ℝ} : invSqrt t * Real.sqrt t = chi t := by
  unfold invSqrt chi
  split_ifs with h
  · exact inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne'
  · rw [zero_mul]

theorem invSqrt_mul_self_mul {t : ℝ} : invSqrt t * t * invSqrt t = chi t := by
  unfold invSqrt chi
  split_ifs with h
  · have h2 := (Real.sqrt_pos.mpr h).ne'
    calc (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹
        = (Real.sqrt t)⁻¹ * (Real.sqrt t * Real.sqrt t) * (Real.sqrt t)⁻¹ := by
          rw [Real.mul_self_sqrt h.le]
      _ = 1 := by field_simp
  · simp

theorem chi_mul_sqrt {t : ℝ} : chi t * Real.sqrt t = Real.sqrt t := by
  unfold chi
  split_ifs with h
  · rw [one_mul]
  · rw [zero_mul, Real.sqrt_eq_zero_of_nonpos (not_lt.mp h)]

theorem one_sub_chi_mul {t : ℝ} (ht : 0 ≤ t) : (1 - chi t) * t = 0 := by
  unfold chi
  split_ifs with h
  · simp
  · have : t = 0 := le_antisymm (not_lt.mp h) ht
    simp [this]

theorem chi_nonneg (t : ℝ) : 0 ≤ chi t := by
  unfold chi
  split_ifs <;> norm_num

theorem chi_le_one (t : ℝ) : chi t ≤ 1 := by
  unfold chi
  split_ifs <;> norm_num

/-- If `0 ⪯ U ⪯ P`, then `U` vanishes on the kernel of `P`. -/
theorem mul_proj_of_le (hP : P.PosSemidef) {U : Matrix κ κ ℝ} (hU : U.PosSemidef)
    (hUP : (P - U).PosSemidef) : U * specFun hP.1 chi = U := by
  set N := specFun hP.1 (fun t => 1 - chi t) with hN
  have hNh : Nᴴ = N := specFun_isHermitian hP.1 _
  have hNP : N * P * N = 0 := by
    have h1 : N * P = 0 := by
      conv_lhs => rw [← specFun_id hP.1]
      rw [hN, specFun_mul]
      rw [specFun_congr hP.1 (g := fun _ => 0) fun i => one_sub_chi_mul (hP.eigenvalues_nonneg i)]
      exact specFun_zero hP.1
    rw [h1, Matrix.zero_mul]
  have h1 : (N * U * N).PosSemidef := by
    have := hU.mul_mul_conjTranspose_same N
    rwa [hNh] at this
  have h2 : (N * (P - U) * N).PosSemidef := by
    have := hUP.mul_mul_conjTranspose_same N
    rwa [hNh] at this
  have h3 : N * U * N + N * (P - U) * N = 0 := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, hNP]
  have h4 : (N * U * N).trace = 0 := by
    have e := congrArg Matrix.trace h3
    rw [Matrix.trace_add, Matrix.trace_zero] at e
    linarith [h1.trace_nonneg, h2.trace_nonneg]
  have h5 : N * U * N = 0 := h1.trace_eq_zero_iff.mp h4
  set C := specFun hU.1 Real.sqrt with hC
  have hCh : Cᴴ = C := specFun_isHermitian hU.1 _
  have hCC : C * C = U := by
    rw [hC, specFun_mul]
    conv_rhs => rw [← specFun_id hU.1]
    exact specFun_congr hU.1 fun i => Real.mul_self_sqrt (hU.eigenvalues_nonneg i)
  have h6 : (C * N)ᴴ * (C * N) = 0 := by
    rw [Matrix.conjTranspose_mul, hNh, hCh, ← h5, ← hCC]
    simp only [Matrix.mul_assoc]
  have h7 : C * N = 0 := conjTranspose_mul_self_eq_zero.mp h6
  have h8 : U * N = 0 := by rw [← hCC, Matrix.mul_assoc, h7, Matrix.mul_zero]
  have h9 : N = 1 - specFun hP.1 chi := by
    rw [hN, ← specFun_one hP.1, specFun_sub]
  rw [h9, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h8
  exact h8.symm

end Range

/-- **Trace normalization.** A PSD factorization with finitely many rows can be rescaled so that
the sum of the left factors is at most the identity and the trace of the right factor of a column
is the sum of the entries of the column. -/
theorem exists_normalized {I J : Type*} [Fintype I] {M : Matrix I J ℝ} {A : I → Matrix κ κ ℝ}
    {B : J → Matrix κ κ ℝ} (h : IsPSDFactorization M A B) :
    ∃ (A' : I → Matrix κ κ ℝ) (B' : J → Matrix κ κ ℝ), IsPSDFactorization M A' B' ∧
      (1 - ∑ i, A' i).PosSemidef ∧ ∀ j, (B' j).trace = ∑ i, M i j := by
  classical
  set P := ∑ i, A i with hPdef
  have hP : P.PosSemidef := Matrix.posSemidef_sum _ fun i _ => h.1 i
  set S := specFun hP.1 Real.sqrt with hS
  set T := specFun hP.1 invSqrt with hT
  set Q := specFun hP.1 chi with hQ
  have hSh : Sᴴ = S := specFun_isHermitian hP.1 _
  have hTh : Tᴴ = T := specFun_isHermitian hP.1 _
  have hTS : T * S = Q := by
    rw [hT, hS, specFun_mul]
    exact specFun_congr hP.1 fun i => invSqrt_mul_sqrt
  have hST : S * T = Q := by
    rw [hT, hS, specFun_mul]
    exact specFun_congr hP.1 fun i => by rw [mul_comm]; exact invSqrt_mul_sqrt
  have hTPT : T * P * T = Q := by
    conv_lhs => rw [← specFun_id hP.1]
    rw [hT, specFun_mul, specFun_mul]
    exact specFun_congr hP.1 fun i => invSqrt_mul_self_mul
  have hQS : Q * S = S := by
    rw [hQ, hS, specFun_mul]
    exact specFun_congr hP.1 fun i => chi_mul_sqrt
  have hAQ : ∀ i, A i * Q = A i := fun i => by
    refine mul_proj_of_le hP (h.1 i) ?_
    have : P - A i = ∑ i' ∈ Finset.univ.erase i, A i' := by
      rw [hPdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
    rw [this]
    exact Matrix.posSemidef_sum _ fun i' _ => h.1 i'
  have hQA : ∀ i, Q * A i = A i := fun i => by
    have e := congrArg Matrix.conjTranspose (hAQ i)
    rw [Matrix.conjTranspose_mul, (h.1 i).1.eq, (specFun_isHermitian hP.1 chi).eq] at e
    exact e
  have hsum : ∑ i, T * A i * T = Q := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← hPdef, hTPT]
  have htr : ∀ i j, (T * A i * T * (S * B j * S)).trace = (A i * B j).trace := fun i j => by
    calc (T * A i * T * (S * B j * S)).trace
        = (S * T * A i * (T * S) * B j).trace := by
          rw [show T * A i * T * (S * B j * S) = (T * A i * (T * S) * B j) * S by
            simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = (A i * B j).trace := by
          rw [hST, hTS, hQA, hAQ]
  refine ⟨fun i => T * A i * T, fun j => S * B j * S, ⟨fun i => ?_, fun j => ?_, fun i j => ?_⟩,
    ?_, fun j => ?_⟩
  · have := (h.1 i).mul_mul_conjTranspose_same T
    rwa [hTh] at this
  · have := (h.2.1 j).mul_mul_conjTranspose_same S
    rwa [hSh] at this
  · rw [htr, h.2.2]
  · rw [hsum, hQ, ← specFun_one hP.1, specFun_sub]
    exact specFun_posSemidef hP.1 fun i => sub_nonneg.mpr (chi_le_one _)
  · have e1 : S * B j * S = Q * (S * B j * S) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQS]
    calc (S * B j * S).trace = (Q * (S * B j * S)).trace := by rw [← e1]
      _ = ∑ i, (T * A i * T * (S * B j * S)).trace := by
          rw [← hsum, Finset.sum_mul, Matrix.trace_sum]
      _ = ∑ i, M i j := Finset.sum_congr rfl fun i _ => by rw [htr, h.2.2]

end Lemmata.ZeroOnePSD
