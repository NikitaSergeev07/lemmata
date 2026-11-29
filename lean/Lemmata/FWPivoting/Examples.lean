module

public import Lemmata.FWPivoting.Run
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-!
# Two counterexamples

For `n = 1`, the initial basis at `0` and the Frank–Wolfe update to `1` with step size `1/2`:
`r = (-1, -1, 1)`, the ratio test picks the second column with `θ* = 0`, and the printed weights
`(1/2, 0, 0)` give `Qλ = (0, 0, 1/2) ≠ (1/2, 0, 1)`.

In the unit square, the state with active set `{(0,0), (1,1), (1,0)}` reached by two Frank–Wolfe
steps, and the pairwise update moving all weight from `(1,0)` to `(0,1)`: here `r = (-1, -1, 0, 1)`
and `θ* = 1/4`, so the column of `(1,0)`, whose point has left the support, receives the weight
`1/4`.
-/

namespace Lemmata.FWPivoting

open Matrix

/-! ### The printed pivot weights -/

theorem initBasis_one : initBasis (0 : Fin 1 → ℝ) = !![0, 1, 0; 0, 1, 1; 1, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [initBasis, ext]

open Classical in
theorem paper_pivot_fails_aux : PaperPivotFails := by
  set v : Fin 1 → ℝ := fun _ => 1 with hv
  have hv0 : v ≠ 0 := fun h => by simpa [hv] using congrFun h 0
  refine ⟨fun s => if s = 0 then 1 / 2 else if s = v then 1 / 2 else 0, {0, v}, v,
    fun _ => 1 / 2, ![-1, -1, 1], 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; dsimp only; split_ifs <;> norm_num
  · intro s
    by_cases h0 : s = 0
    · simp [h0]
    · by_cases h1 : s = v
      · simp [h1, hv0]
      · simp [h0, h1]
  · rw [Finset.sum_pair (Ne.symm hv0)]
    funext i
    fin_cases i <;> simp [ext, hv]
    norm_num
  · simp
  · rw [mem_activeSet, initBasis_one]
    rintro ⟨i, hi, hdec⟩
    fin_cases i
    · apply hv0
      rw [← hdec]
      funext j
      fin_cases j
      simp [dec, column]
    · simp [rowA] at hi
    · simp [rowA] at hi
  · intro s hs
    rw [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · refine Finset.mem_insert_of_mem (mem_activeSet.2 ⟨0, ?_, ?_⟩)
      · rw [initBasis_one]; simp [rowA]
      · rw [initBasis_one]; funext j; fin_cases j; simp [dec, column]
    · exact Finset.mem_insert_self _ _
  · rw [initBasis_one]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ext, hv]
  · have hcw : colWeights (initBasis (0 : Fin 1 → ℝ))
        (fun s => if s = 0 then 1 / 2 else if s = v then 1 / 2 else 0) = ![1 / 2, 0, 0] := by
      funext i
      rw [initBasis_one]
      fin_cases i
      · have : dec (column !![(0 : ℝ), 1, 0; 0, 1, 1; 1, 1, 1] 0) = 0 := by
          funext j; fin_cases j; simp [dec, column]
        simp [colWeights, rowA, this]
      · simp [colWeights, rowA]
      · simp [colWeights, rowA]
    rw [hcw]
    refine ⟨by simp, fun i hi => ?_⟩
    fin_cases i <;> simp at hi ⊢
  · have hcw : colWeights (initBasis (0 : Fin 1 → ℝ))
        (fun s => if s = 0 then 1 / 2 else if s = v then 1 / 2 else 0) = ![1 / 2, 0, 0] := by
      funext i
      rw [initBasis_one]
      fin_cases i
      · have : dec (column !![(0 : ℝ), 1, 0; 0, 1, 1; 1, 1, 1] 0) = 0 := by
          funext j; fin_cases j; simp [dec, column]
        simp [colWeights, rowA, this]
      · simp [colWeights, rowA]
      · simp [colWeights, rowA]
    rw [hcw, initBasis_one]
    intro h
    have := congrFun h 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, paperPivotWeights, ext,
      Matrix.updateCol_apply] at this

/-! ### The active set leaves the support -/

/-- The basis `(ã₁, ã₂, d₂, b̃)` with `a₁ = (0,0)`, `a₂ = (1,1)`, `b = (1,0)`. -/
def squareBasis : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 1; 0, 1, 1, 0; 0, 0, 1, 0; 1, 1, 1, 1]

theorem squareBasis_state :
    IsPMState squareBasis ![1 / 4, 1 / 4, 0, 1 / 2] ![3 / 4, 1 / 4] := by
  refine ⟨det_ne_zero_of_ker fun c hc => ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_,
    fun i hi => ?_⟩
  · have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    have h3 := congrFun hc 3
    simp [squareBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
    funext i
    fin_cases i <;> simp <;> linarith
  · fin_cases i <;> simp [squareBasis, rowA]
  · fin_cases i <;> simp [squareBasis, rowB]
  · fin_cases i <;> simp
  · funext i
    fin_cases i <;> simp [squareBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_four, ext] <;>
      norm_num
  · fin_cases i <;> simp [squareBasis, rowA, rowB] at hi ⊢

open Classical in
theorem active_set_leaves_support_aux : ActiveSetLeavesSupport := by
  set a1 : Fin 2 → ℝ := ![0, 0] with ha1
  set a2 : Fin 2 → ℝ := ![1, 1] with ha2
  set b : Fin 2 → ℝ := ![1, 0] with hb
  set c : Fin 2 → ℝ := ![0, 1] with hc
  have h12 : a1 ≠ a2 := fun h => by simpa [ha1, ha2] using congrFun h 0
  have h1c : a1 ≠ c := fun h => by simpa [ha1, hc] using congrFun h 1
  have h2c : a2 ≠ c := fun h => by simpa [ha2, hc] using congrFun h 0
  have hb1 : b ≠ a1 := fun h => by simpa [hb, ha1] using congrFun h 0
  have hb2 : b ≠ a2 := fun h => by simpa [hb, ha2] using congrFun h 1
  have hbc : b ≠ c := fun h => by simpa [hb, hc] using congrFun h 0
  set β : (Fin 2 → ℝ) → ℝ := fun s =>
    if s = a1 then 1 / 4 else if s = a2 then 1 / 4 else if s = c then 1 / 2 else 0 with hβ
  have hdec : ∀ i : Fin 4, dec (column squareBasis i) =
      if i = 0 then a1 else if i = 1 then a2 else if i = 2 then ![0, 1] else b := by
    intro i
    funext j
    fin_cases i <;> fin_cases j <;> simp [dec, column, squareBasis, ha1, ha2, hb]
  have hact : ∀ s, s ∈ activeSet squareBasis ↔ s = a1 ∨ s = a2 ∨ s = b := by
    intro s
    rw [mem_activeSet]
    constructor
    · rintro ⟨i, hi, hs⟩
      rw [hdec] at hs
      fin_cases i <;> simp [squareBasis, rowA] at hi hs ⊢ <;> tauto
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [squareBasis, rowA], by rw [hdec]; simp⟩
      · exact ⟨1, by simp [squareBasis, rowA], by rw [hdec]; simp⟩
      · exact ⟨3, by simp [squareBasis, rowA], by rw [hdec]; simp⟩
  have hcw : colWeights squareBasis β = ![1 / 4, 1 / 4, 0, 0] := by
    funext i
    unfold colWeights
    rw [hdec]
    fin_cases i <;> simp [squareBasis, rowA, hβ, hb1, hb2, hbc]
  refine ⟨squareBasis, ![1 / 4, 1 / 4, 0, 1 / 2], ![3 / 4, 1 / 4], ![1 / 4, 3 / 4], c, b, β,
    {a1, a2, c}, ![-1, -1, 0, 1], 0, 2, squareBasis_state, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro s; simp only [hβ]; split_ifs <;> norm_num
  · intro s
    simp only [hβ, Finset.mem_insert, Finset.mem_singleton]
    by_cases e1 : s = a1
    · simp [e1]
    · by_cases e2 : s = a2
      · simp [e2, Ne.symm h12]
      · by_cases e3 : s = c
        · simp [e3, Ne.symm h1c, Ne.symm h2c]
        · simp [e1, e2, e3]
  · rw [Finset.sum_insert (by simp [h12, h1c]), Finset.sum_pair h2c]
    funext i
    fin_cases i <;> simp [hβ, ext, ha1, ha2, hc] <;> norm_num
  · simp
  · rw [hact]
    rintro (h | h | h)
    · exact h1c h.symm
    · exact h2c h.symm
    · exact hbc h.symm
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rw [Finset.mem_insert, hact]
    tauto
  · funext i
    fin_cases i <;> simp [squareBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_four, ext, hc]
  · rw [hcw]
    refine ⟨by simp, fun i hi => ?_⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with
      rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact absurd hi (by norm_num)
    · exact absurd hi (by norm_num)
  · simp [squareBasis, rowA]
  · rw [mem_activeSet]
    refine ⟨3, ?_, ?_⟩
    · rw [hcw]
      simp [mergeCols, pivotWeights, squareBasis, rowA]
    · rw [hcw]
      funext j
      fin_cases j <;> simp [dec, column, mergeCols, pivotWeights, squareBasis, rowA, hb]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

namespace Proof

theorem paper_pivot_fails : PaperPivotFails := paper_pivot_fails_aux

theorem active_set_leaves_support : ActiveSetLeavesSupport := active_set_leaves_support_aux

end Proof

end Lemmata.FWPivoting
