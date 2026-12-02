module

public import Lemmata.StrongReductions.Proof.Fractional

@[expose] public section

/-!
# Reductions between fractional problems

A reduction with distortion between two fractional problems expresses the two rows of an instance
in the first slack matrix by the two rows of its image in the second, multiplied entrywise by
distortion matrices and shifted. For a constant denominator a fractional problem is an ordinary
optimization problem.
-/

namespace Lemmata.StrongReductions

open Lemmata.ExtendedFormulations
open Matrix

variable {Inst Sol Inst₁ Sol₁ Inst₂ Sol₂ : Type*}

namespace Proof

/-- The slack matrix of the first problem of a reduction between fractional problems. -/
theorem fractionalSlack_eq_of_reduction (τ₁ τ₂ : ℝ) (valn₁ vald₁ : Inst₁ → Sol₁ → ℝ)
    (C₁ Sd₁ : Inst₁ → ℝ) (valn₂ vald₂ : Inst₂ → Sol₂ → ℝ) (C₂ Sd₂ : Inst₂ → ℝ)
    (inst : Inst₁ → Inst₂) (sol : Sol₁ → Sol₂) (Nn₁ Nd₁ Nn₂ Nd₂ : Matrix Inst₁ Sol₁ ℝ)
    (h : ∀ f, IsSoundFractional τ₁ valn₁ vald₁ Sd₁ f →
      IsSoundFractional τ₂ valn₂ vald₂ Sd₂ (inst f) ∧
      ∀ s, τ₁ * (C₁ f * vald₁ f s - valn₁ f s) =
          τ₂ * (C₂ (inst f) * vald₂ (inst f) (sol s) - valn₂ (inst f) (sol s)) * Nn₁ f s +
            Nn₂ f s ∧
        vald₁ f s = vald₂ (inst f) (sol s) * Nd₁ f s + Nd₂ f s) :
    fractionalSlack τ₁ valn₁ vald₁ C₁ Sd₁ =
      ((fractionalSlack τ₂ valn₂ vald₂ C₂ Sd₂).submatrix
          (fun i => (⟨inst i.1.1, (h i.1.1 i.1.2).1⟩, i.2)) sol) ⊙
        ((stack Nn₁ Nd₁).submatrix (fun i => (i.1.1, i.2)) id) +
        (stack Nn₂ Nd₂).submatrix (fun i => (i.1.1, i.2)) id := by
  ext ⟨f, b⟩ s
  cases b
  · simpa [fractionalSlack, stack, Matrix.hadamard] using ((h f.1 f.2).2 s).1
  · simpa [fractionalSlack, stack, Matrix.hadamard] using ((h f.1 f.2).2 s).2

/-- **Reductions between fractional problems.** -/
theorem fractional_reduction {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0)
    (valn₁ vald₁ : Inst₁ → Sol₁ → ℝ) (C₁ Sd₁ : Inst₁ → ℝ) (valn₂ vald₂ : Inst₂ → Sol₂ → ℝ)
    (C₂ Sd₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂) (sol : Sol₁ → Sol₂)
    (Nn₁ Nd₁ Nn₂ Nd₂ : Matrix Inst₁ Sol₁ ℝ)
    (h : ∀ f, IsSoundFractional τ₁ valn₁ vald₁ Sd₁ f →
      IsSoundFractional τ₂ valn₂ vald₂ Sd₂ (inst f) ∧
      ∀ s, τ₁ * (C₁ f * vald₁ f s - valn₁ f s) =
          τ₂ * (C₂ (inst f) * vald₂ (inst f) (sol s) - valn₂ (inst f) (sol s)) * Nn₁ f s +
            Nn₂ f s ∧
        vald₁ f s = vald₂ (inst f) (sol s) * Nd₁ f s + Nd₂ f s) :
    fcFracLP τ₁ valn₁ vald₁ C₁ Sd₁ ≤
        lpRank (stack Nn₂ Nd₂) + lpRank (stack Nn₁ Nd₁) +
          nonnegRank (stack Nn₁ Nd₁) * fcFracLP τ₂ valn₂ vald₂ C₂ Sd₂ ∧
      fcFracSDP τ₁ valn₁ vald₁ C₁ Sd₁ ≤
        sdpRank (stack Nn₂ Nd₂) + sdpRank (stack Nn₁ Nd₁) +
          psdRank (stack Nn₁ Nd₁) * fcFracSDP τ₂ valn₂ vald₂ C₂ Sd₂ := by
  rw [fcFracLP_eq hτ₁, fcFracLP_eq hτ₂, fcFracSDP_eq hτ₁, fcFracSDP_eq hτ₂,
    fractionalSlack_eq_of_reduction τ₁ τ₂ valn₁ vald₁ C₁ Sd₁ valn₂ vald₂ C₂ Sd₂ inst sol Nn₁ Nd₁
      Nn₂ Nd₂ h]
  constructor
  · refine (reduction_rank _ _ _ _ _).1.trans ?_
    exact add_le_add (add_le_add (rank_submatrix _ _ _).2 (rank_submatrix _ _ _).2)
      (mul_le_mul' (rank_submatrix _ _ _).1 le_rfl)
  · refine (reduction_rank _ _ _ _ _).2.trans ?_
    exact add_le_add (add_le_add (psdRank_submatrix _ _ _).2 (psdRank_submatrix _ _ _).2)
      (mul_le_mul' (psdRank_submatrix _ _ _).1 le_rfl)

/-- For the constant denominator `1`, soundness is that of the optimization problem. -/
theorem isSoundFractional_one (τ : ℝ) (val : Inst → Sol → ℝ) (Sd : Inst → ℝ) (f : Inst) :
    IsSoundFractional τ val (fun _ _ => 1) Sd f ↔ IsSoundInstance τ val Sd f := by
  simp [IsSoundFractional, IsSoundInstance]

/-- For the constant denominator `1`, the slack matrix of the fractional problem has the LP rank
of the slack matrix of the optimization problem. -/
theorem lpRank_fractionalSlack_one (τ : ℝ) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ) :
    lpRank (fractionalSlack τ val (fun _ _ => 1) C Sd) = lpRank (problemSlack τ val C Sd) := by
  refine le_antisymm (enat_le_of_forall_nat fun r hr => ?_) ?_
  · obtain ⟨T, U, μ, hf⟩ := lpRank_le_iff.mp hr
    refine lpRank_le_iff.mpr ⟨fun i k => if i.2 = true then 0 else
      T ⟨i.1.1, (isSoundFractional_one τ val Sd _).mp i.1.2⟩ k, U, fun i => if i.2 = true then 1
      else μ ⟨i.1.1, (isSoundFractional_one τ val Sd _).mp i.1.2⟩, ?_, hf.2.1, ?_, ?_⟩
    · rintro ⟨f, b⟩ k
      cases b
      · simpa using hf.1 _ k
      · simp
    · rintro ⟨f, b⟩
      cases b
      · simpa using hf.2.2.1 _
      · simp
    · rintro ⟨f, b⟩ s
      cases b
      · have h1 := hf.2.2.2 ⟨f.1, (isSoundFractional_one τ val Sd _).mp f.2⟩ s
        simpa [fractionalSlack, problemSlack] using h1
      · simp [fractionalSlack]
  · have e : problemSlack τ val C Sd = (fractionalSlack τ val (fun _ _ => 1) C Sd).submatrix
        (fun f => (⟨f.1, (isSoundFractional_one τ val Sd _).mpr f.2⟩, false)) id := by
      ext f s
      simp [problemSlack, fractionalSlack]
    rw [e]
    exact (rank_submatrix _ _ _).2

/-- For the constant denominator `1`, the slack matrix of the fractional problem has the SDP
rank of the slack matrix of the optimization problem. -/
theorem sdpRank_fractionalSlack_one (τ : ℝ) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ) :
    sdpRank (fractionalSlack τ val (fun _ _ => 1) C Sd) =
      sdpRank (problemSlack τ val C Sd) := by
  refine le_antisymm (enat_le_of_forall_nat fun r hr => ?_) ?_
  · obtain ⟨A, B, μ, hf⟩ := sdpRank_le_iff.mp hr
    refine sdpRank_le_iff.mpr ⟨fun i => if i.2 = true then 0 else
      A ⟨i.1.1, (isSoundFractional_one τ val Sd _).mp i.1.2⟩, B, fun i => if i.2 = true then 1
      else μ ⟨i.1.1, (isSoundFractional_one τ val Sd _).mp i.1.2⟩, ?_, hf.2.1, ?_, ?_⟩
    · rintro ⟨f, b⟩
      cases b
      · simpa using hf.1 _
      · simpa using Matrix.PosSemidef.zero
    · rintro ⟨f, b⟩
      cases b
      · simpa using hf.2.2.1 _
      · simp
    · rintro ⟨f, b⟩ s
      cases b
      · have h1 := hf.2.2.2 ⟨f.1, (isSoundFractional_one τ val Sd _).mp f.2⟩ s
        simpa [fractionalSlack, problemSlack] using h1
      · simp [fractionalSlack]
  · have e : problemSlack τ val C Sd = (fractionalSlack τ val (fun _ _ => 1) C Sd).submatrix
        (fun f => (⟨f.1, (isSoundFractional_one τ val Sd _).mpr f.2⟩, false)) id := by
      ext f s
      simp [problemSlack, fractionalSlack]
    rw [e]
    exact (psdRank_submatrix _ _ _).2

end Proof

end Lemmata.StrongReductions
