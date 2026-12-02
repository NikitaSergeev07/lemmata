module

public import Lemmata.ExtendedFormulations.Defs.SymmetricSDP
public import Lemmata.ExtendedFormulations.Proof.Problem
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Span.Defs

@[expose] public section

/-!
# Sums of squares from an SDP factorization

In an SDP factorization `M i j = tr (A i * B j) + μ i`, the trace is the squared Frobenius norm
of the product of the square roots of the two matrices. So every row of `M` is a sum of squares
of linear combinations of the entries of the square roots of the matrices `B j`, plus a
nonnegative constant. The square root of a positive semidefinite matrix is unique, so a group
that permutes the rows and the columns of the matrices `B j` permutes the entries of their square
roots in the same way.
-/

namespace Lemmata.ExtendedFormulations

open scoped MatrixOrder
open Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The square root of a matrix is positive semidefinite. -/
theorem posSemidef_sqrt (B : Matrix κ κ ℝ) : (CFC.sqrt B).PosSemidef :=
  (CFC.sqrt_nonneg B).posSemidef

/-- The square root of a positive semidefinite matrix squares to the matrix. -/
theorem sqrt_mul_sqrt {B : Matrix κ κ ℝ} (hB : B.PosSemidef) : CFC.sqrt B * CFC.sqrt B = B :=
  CFC.sqrt_mul_sqrt_self B hB.nonneg

/-- The square root of a matrix is symmetric. -/
theorem sqrt_apply_comm (B : Matrix κ κ ℝ) (k l : κ) : CFC.sqrt B k l = CFC.sqrt B l k := by
  have h := congrFun (congrFun (posSemidef_sqrt B).isHermitian l) k
  simpa using h

/-- The square root commutes with a simultaneous permutation of rows and columns. -/
theorem sqrt_submatrix {B : Matrix κ κ ℝ} (hB : B.PosSemidef) (e : κ ≃ κ) :
    CFC.sqrt (B.submatrix e e) = (CFC.sqrt B).submatrix e e := by
  refine CFC.sqrt_unique ?_ ((posSemidef_sqrt B).submatrix e).nonneg
  rw [Matrix.submatrix_mul_equiv, sqrt_mul_sqrt hB]

/-- The trace of a product of two positive semidefinite matrices is the sum of the squares of the
entries of the product of their square roots. -/
theorem trace_mul_eq_sum_sq {A B : Matrix κ κ ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace = ∑ k, ∑ l, (∑ m, CFC.sqrt A k m * CFC.sqrt B m l) ^ 2 := by
  set a := CFC.sqrt A with ha
  set b := CFC.sqrt B with hb
  have hA' : a * a = A := sqrt_mul_sqrt hA
  have hB' : b * b = B := sqrt_mul_sqrt hB
  have hat : aᵀ = a := by
    ext k l
    exact sqrt_apply_comm A l k
  have hbt : bᵀ = b := by
    ext k l
    exact sqrt_apply_comm B l k
  have e1 : (A * B).trace = ((a * b) * (a * b)ᵀ).trace := by
    rw [Matrix.transpose_mul, hat, hbt, ← hA', ← hB']
    calc (a * a * (b * b)).trace = (a * (a * b * b)).trace := by simp only [Matrix.mul_assoc]
      _ = (a * b * b * a).trace := Matrix.trace_mul_comm _ _
      _ = (a * b * (b * a)).trace := by simp only [Matrix.mul_assoc]
  rw [e1, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sq]

namespace Proof

omit [DecidableEq κ] in
/-- **Sums of squares from an SDP factorization.** The functions `h k l` are the entries of the
square roots of the matrices `B j`. -/
theorem sumOfSquares_factorization {G I J : Type*} [Group G] [MulAction G J] [MulAction G κ]
    (M : Matrix I J ℝ) (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ) (μ : I → ℝ)
    (hf : IsSDPFactorization M A B μ)
    (hB : ∀ (g : G) (j : J) (k l : κ), B (g • j) (g • k) (g • l) = B j k l) :
    ∃ h : κ → κ → J → ℝ,
      (∀ k l j, h k l j = h l k j) ∧
      (∀ j k l, B j k l = ∑ m, h k m j * h m l j) ∧
      (∀ (g : G) k l j, h (g • k) (g • l) (g • j) = h k l j) ∧
      ∀ i, ∃ c : κ → κ → ℝ, ∀ j, M i j = ∑ k, ∑ l, (∑ m, c k m * h m l j) ^ 2 + μ i := by
  classical
  refine ⟨fun k l j => CFC.sqrt (B j) k l, fun k l j => sqrt_apply_comm (B j) k l,
    fun j k l => ?_, fun g k l j => ?_, fun i => ⟨fun k m => CFC.sqrt (A i) k m, fun j => ?_⟩⟩
  · have h := congrFun (congrFun (sqrt_mul_sqrt (hf.2.1 j)) k) l
    rw [Matrix.mul_apply] at h
    exact h.symm
  · have e : B (g • j) =
        (B j).submatrix (MulAction.toPerm g⁻¹ : κ ≃ κ) (MulAction.toPerm g⁻¹ : κ ≃ κ) := by
      ext k l
      have h := hB g j (g⁻¹ • k) (g⁻¹ • l)
      simpa using h
    change CFC.sqrt (B (g • j)) (g • k) (g • l) = CFC.sqrt (B j) k l
    rw [e, sqrt_submatrix (hf.2.1 j)]
    simp
  · rw [hf.2.2.2 i j, trace_mul_eq_sum_sq (hf.1 i) (hf.2.1 j)]

omit [DecidableEq κ] in
/-- **Sums of squares for a symmetric SDP formulation.** -/
theorem symmetric_sdp_sumOfSquares {G Inst Sol F : Type*} [Group G] [MulAction G Inst]
    [MulAction G Sol] [MulAction G κ] [AddCommGroup F] [Module ℝ F] (τ : ℝ)
    (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ) (L : AffineSubspace ℝ F)
    (P : F →ᵃ[ℝ] Matrix κ κ ℝ) (p : Sol → F) (w : Inst → F →ᵃ[ℝ] ℝ) (ρ : G →* (F ≃ᵃ[ℝ] F))
    (hsym : IsSymmetricSDPFormulationOf G τ val C Sd L P p w ρ) :
    ∃ H : Set (Sol → ℝ), H.Finite ∧ H.ncard ≤ (Fintype.card κ + 1).choose 2 ∧
      (∀ (g : G), ∀ h ∈ H, (fun s => h (g⁻¹ • s)) ∈ H) ∧
      ∀ f, IsSoundInstance τ val Sd f →
        ∃ (q : κ → κ → Sol → ℝ) (μ : ℝ), 0 ≤ μ ∧ (∀ k l, q k l ∈ Submodule.span ℝ H) ∧
          ∀ s, τ * (C f - val f s) = ∑ k, ∑ l, q k l s ^ 2 + μ := by
  classical
  obtain ⟨A, μ, hfac⟩ := sdp_formulation_factorization _ L P p _ hsym.1.toMatrix
  have hB : ∀ (g : G) (t : Sol) (k l : κ), P (p (g • t)) (g • k) (g • l) = P (p t) k l :=
    fun g t k l => by
      rw [hsym.2.2.2.1 g t]
      exact hsym.2.2.1 g k l (p t) (hsym.1.1 t)
  obtain ⟨h, hsymm, -, hperm, hsq⟩ :=
    sumOfSquares_factorization (G := G) _ A (fun t => P (p t)) μ hfac hB
  let φ : Sym2 κ → Sol → ℝ := Sym2.lift ⟨fun k l => h k l, fun k l => funext fun s => hsymm k l s⟩
  have hφ : ∀ k l, φ s(k, l) = h k l := fun k l => rfl
  refine ⟨Set.range φ, Set.finite_range φ, ?_, ?_, fun f hf => ?_⟩
  · rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Sym2.card]
  · rintro g _ ⟨e, rfl⟩
    induction e using Sym2.ind with
    | _ k l =>
      refine ⟨s(g • k, g • l), funext fun s => ?_⟩
      rw [hφ, hφ]
      have h1 := hperm g k l (g⁻¹ • s)
      rwa [smul_inv_smul] at h1
  · obtain ⟨c, hc⟩ := hsq ⟨f, hf⟩
    refine ⟨fun k l s => ∑ m, c k m * h m l s, μ ⟨f, hf⟩, hfac.2.2.1 _, fun k l => ?_,
      fun s => hc s⟩
    have e : (fun s => ∑ m, c k m * h m l s) = ∑ m, c k m • φ s(m, l) := by
      funext s
      simp [hφ]
    change (fun s => ∑ m, c k m * h m l s) ∈ _
    rw [e]
    exact Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s(m, l), rfl⟩)

end Proof

end Lemmata.ExtendedFormulations
