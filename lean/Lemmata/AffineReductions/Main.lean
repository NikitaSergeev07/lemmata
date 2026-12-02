module

public import Lemmata.AffineReductions.Statement
public import Lemmata.AffineReductions.Proof.Printed
public import Lemmata.AffineReductions.Proof.CSP
public import Lemmata.AffineReductions.Proof.Conflict
public import Lemmata.AffineReductions.Proof.Uniform
public import Lemmata.AffineReductions.Proof.Juntas

public section

namespace Lemmata.AffineReductions

open Lemmata.ExtendedFormulations

-- DOCS_BEGIN_MAIN
theorem simple_reduction : SimpleReduction :=
  fun τ₁ τ₂ hτ₁ hτ₂ val₁ val₂ size₁ size₂ β γ α μ ν c₁ Sd₁ Sd₂ hα hν hval hsize hsound =>
    Proof.simple_reduction τ₁ τ₂ hτ₁ hτ₂ val₁ val₂ size₁ size₂ β γ α μ ν c₁ Sd₁ Sd₂ hα hν hval
      hsize hsound

theorem simple_reduction_exact : SimpleReductionExact :=
  fun τ₁ τ₂ hτ₁ hτ₂ val₁ val₂ size₁ size₂ β γ α μ ν c₁ σ₁ hα hν hval hsize hexact =>
    Proof.simple_reduction_exact τ₁ τ₂ hτ₁ hτ₂ val₁ val₂ size₁ size₂ β γ α μ ν c₁ σ₁ hα hν hval
      hsize hexact

theorem printed_corollary_fails : PrintedCorollaryFails := by
  refine ⟨squareValue, fun f s => squareValue f s + 1, fun _ => 1, fun _ => 2, 1, 1, 1, 1,
    one_pos, fun _ => zero_le_one, zero_le_one, fun f s => by ring, fun f => by norm_num,
    fun f s => ?_, ?_⟩
  · change squareValue f s + 1 ≤ 1 * 2
    unfold squareValue
    split_ifs <;> norm_num
  · have e1 : (fun _ : Fin 2 × Bool => ((1 : ℝ) * 1 + 1) * 2) = fun _ => 4 := by
      funext
      norm_num
    have e2 : (fun _ : Fin 2 × Bool => (1 : ℝ) * 2) = fun _ => 2 := by
      funext
      norm_num
    have e3 : (fun _ : Fin 2 × Bool => (1 : ℝ) * 1) = fun _ => 1 := by
      funext
      norm_num
    rw [e1, e2, e3]
    exact lt_of_le_of_lt Proof.fcLP_shifted_square_le
      (lt_of_lt_of_le (by norm_num) Proof.four_le_fcLP_square)

theorem maxCut_le_maxXor : MaxCutMaxXor := fun _ τ σ => Proof.maxCut_le_maxXor τ σ

theorem maxXor_le_maxBinary : MaxXorMaxBinary := fun _ τ σ => Proof.maxXor_le_maxBinary τ σ

theorem maxXor_le_maxConj : MaxXorMaxConj := fun _ τ σ => Proof.maxXor_le_maxConj τ σ

theorem maxCut_le_maxSat : MaxCutMaxSat := fun _ _ τ σ hk =>
  ⟨(Proof.maxCut_le_maxSat τ σ).1.trans (Proof.maxSat_mono hk _ _).1,
    (Proof.maxCut_le_maxSat τ σ).2.trans (Proof.maxSat_mono hk _ _).2⟩

theorem maxCut_le_maxDicut : MaxCutMaxDicut := fun _ τ σ => Proof.maxCut_le_maxDicut τ σ

theorem maxCut_le_minCnf : MaxCutMinCnf := fun _ τ σ => Proof.maxCut_le_minCnf τ σ

theorem maxCut_le_minUncut : MaxCutMinUncut := fun _ τ σ => Proof.maxCut_le_minUncut τ σ

theorem card_conflictGraph : ConflictGraphCard := fun n => Proof.card_conflictGraph n

theorem maxCutDeg_le_maxCut : MaxCutDegMaxCut := fun n Δ τ σ => Proof.maxCutDeg_le_maxCut n Δ τ σ

theorem vertexCover_from_maxCut : VertexCoverFromMaxCut := fun n Δ τ σ =>
  Proof.vertexCover_from_maxCut n Δ τ σ

theorem independentSet_from_maxCut : IndependentSetFromMaxCut := fun n Δ τ σ =>
  Proof.independentSet_from_maxCut n Δ τ σ

theorem rank_of_row_zeros : RowZeros := fun M h =>
  ⟨Proof.lpRank_eq_nonnegRank_of_zeros M h, Proof.sdpRank_eq_psdRank_of_zeros M h⟩

theorem independentSet_uniform : IndependentSetUniform := fun n ρ hρ0 hρ1 k hk =>
  natCast_lt_of_forall_le
    (fun r hr => sub_le_iff_le_add.mpr (Proof.independentSet_uniform n ρ hρ0 hρ1 r hr)) k
    (lt_sub_iff_add_lt.mpr hk)

theorem junta_lowerBound : JuntaLowerBound := fun n k hk hkn =>
  natCast_lt_of_forall_le fun r hr => Proof.junta_lowerBound n k hk hkn r hr
-- DOCS_END_MAIN

end Lemmata.AffineReductions
