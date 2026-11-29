module

public import Lemmata.NesterovExactRate.NAGRelativeHistoryBounds
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Finite-dimensional realization of the actual probability Gram matrix.
No atomicity or finite-support assumption is made on the probability measure. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace MatrixOrder
namespace NAGRelative

/-- Any finite real Gram matrix is realized in the coordinate space indexed
by the original family, including singular matrices and empty families. -/
theorem real_gram_vectors {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : ι → E) :
    ∃ V : ι → EuclideanSpace ℝ ι, ∀ i j, inner ℝ (V i) (V j) = inner ℝ (f i) (f j) := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.posSemidef_gram ℝ f).nonneg
  refine ⟨fun i ↦ WithLp.toLp 2 (fun k ↦ B k i), ?_⟩
  intro i j
  have h := congrArg (fun A : Matrix ι ι ℝ ↦ A i j) hB
  simpa [Matrix.gram, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h.symm

/-- Real Gram entries of continuous complex functions, with respect to an
arbitrary probability measure. The intermediate L2 space is not the witness dimension. -/
theorem continuous_probability_gram_exists {ι : Type*} [Fintype ι]
    (ν : ProbabilityMeasure Angle) (f : ι → Angle → ℂ) (hf : ∀ i, Continuous (f i)) :
    ∃ V : ι → EuclideanSpace ℝ ι, ∀ i j, inner ℝ (V i) (V j) =
      ∫ θ, (star (f i θ) * f j θ).re ∂(ν : Measure Angle) := by
  have hm (i : ι) : MemLp (f i) 2 (ν : Measure Angle) :=
    (hf i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let F (i : ι) : Lp ℂ 2 (ν : Measure Angle) := (hm i).toLp (f i)
  obtain ⟨V, hV⟩ := real_gram_vectors F
  refine ⟨V, fun i j ↦ (hV i j).trans ?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hm i).coeFn_toLp, (hm j).coeFn_toLp] with θ hi hj
  change inner ℝ (((hm i).toLp (f i)) θ) (((hm j).toLp (f j)) θ) = _
  rw [hi, hj, Complex.inner]
  simp only [Complex.star_def, mul_comm]

theorem continuous_historySymbol (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    {T : ℕ} (i : FocusedLower.HistoryLabel T) :
    Continuous (FocusedLower.historySymbol s q i) := by
  have hz := continuous_z q
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hd : Continuous (fun θ : Angle ↦ nagIterateCoefficient (s : ℂ) (z q θ)) := by
    unfold nagIterateCoefficient
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro θ
      exact mul_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ (z_ne_zero hq θ))
  cases i with
  | inl k => exact hz.zpow₀ _ (fun θ ↦ Or.inl (z_ne_zero hq θ))
  | inr k => exact hd.mul (hz.pow k.val)

/-- The actual finite-history Gram realization in exactly 2T+2 real coordinates.
This produces the Gram premise of the finite-history interpolation contract. -/
theorem finite_history_gram_exists (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (ν : ProbabilityMeasure Angle) (T : ℕ) :
    ∃ V : FocusedLower.HistoryVectors T, FocusedLower.HistoryGram s q ν V := by
  classical
  obtain ⟨V, hV⟩ := continuous_probability_gram_exists ν
    (FocusedLower.historySymbol s q (T := T)) (continuous_historySymbol s q hs hq)
  have hc : Fintype.card (FocusedLower.HistoryLabel T) = 2*T+2 := by
    simp only [FocusedLower.HistoryLabel, Fintype.card_sum, Fintype.card_fin]
    omega
  let e := (Fintype.equivFin (FocusedLower.HistoryLabel T)).trans (finCongr hc)
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  refine ⟨fun i ↦ L (V i), ?_⟩
  intro i j
  rw [L.inner_map_map]
  exact hV i j

/-- Equal Gram entries preserve every real finite linear relation. -/
theorem gram_preserves_linear_relation {ι E H : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ι → E) (W : ι → H) (h : ∀ i j, inner ℝ (V i) (V j) = inner ℝ (W i) (W j))
    (a : ι → ℝ) (ha : ∑ i, a i • W i = 0) : ∑ i, a i • V i = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc
    _ = inner ℝ (∑ i, a i • W i) (∑ i, a i • W i) := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
    _ = 0 := by rw [ha]; simp

/-- A pointwise linear identity between continuous symbols holds in EVERY
real realization of their probability Gram matrix. -/
theorem probability_gram_preserves_relation {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : ProbabilityMeasure Angle) (f : ι → Angle → ℂ) (hf : ∀ i, Continuous (f i))
    (V : ι → E) (hV : ∀ i j, inner ℝ (V i) (V j) =
      ∫ θ, (star (f i θ) * f j θ).re ∂(ν : Measure Angle))
    (a : ι → ℝ) (hz : ∀ θ, ∑ i, a i • f i θ = 0) : ∑ i, a i • V i = 0 := by
  let fC (i : ι) : C(Angle, ℂ) := ⟨f i, hf i⟩
  let L : C(Angle, ℂ) →L[ℝ] Lp ℂ 2 (ν : Measure Angle) :=
    ContinuousMap.toLp 2 (ν : Measure Angle) ℝ
  have hinner (i j : ι) : inner ℝ (V i) (V j) = inner ℝ (L (fC i)) (L (fC j)) := by
    rw [hV, L2.inner_def]
    symm
    apply integral_congr_ae
    filter_upwards [(fC i).coeFn_toLp (p := 2) (𝕜 := ℝ) (ν : Measure Angle),
      (fC j).coeFn_toLp (p := 2) (𝕜 := ℝ) (ν : Measure Angle)] with θ hi hj
    change inner ℝ ((ContinuousMap.toLp 2 (ν : Measure Angle) ℝ (fC i)) θ)
      ((ContinuousMap.toLp 2 (ν : Measure Angle) ℝ (fC j)) θ) = _
    rw [hi, hj, Complex.inner]
    simp only [fC, ContinuousMap.coe_mk, Complex.star_def, mul_comm]
  apply gram_preserves_linear_relation V (fun i ↦ L (fC i)) hinner a
  have hzero : ∑ i, a i • fC i = 0 := by
    ext θ
    simpa [fC] using hz θ
  simp_rw [← map_smul L]
  rw [← map_sum, hzero, map_zero]

end NAGRelative

end

end Lemmata.NesterovExactRate
