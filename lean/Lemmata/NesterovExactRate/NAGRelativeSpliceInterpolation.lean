module

public import Lemmata.NesterovExactRate.NAGRelativeProductSamples

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! One fixed positive scale, every ordered combined constraint, and one actual
objective for the entire frozen countable splice. No finite-window inference
or assumed compatibility is used. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace NAGRelative
open FocusedLower

theorem splice_scale_bounds (s B : ℝ) (hs : 1 < s) (hB : 0 ≤ B) :
    0 < spliceScale s B ∧ (spliceScale s B)^2*B < bufferMargin s := by
  have hm := (buffer_margin_pos s hs).2.2
  have hd : 0 < 2*(B+1) := by linarith
  have hf : 0 < bufferMargin s/(2*(B+1)) := div_pos hm hd
  constructor
  · exact Real.sqrt_pos.mpr hf
  · rw [spliceScale, Real.sq_sqrt hf.le, div_mul_eq_mul_div]
    apply (div_lt_iff₀ hd).mpr
    nlinarith [mul_nonneg hm.le hB]

theorem splice_initial_ne_zero (s q B : ℝ) (A : Atoms) : spliceX s q B A 0 ≠ 0 := by
  unfold spliceX
  apply join_ne_zero_of_first
  simp [bufferU, bufferState]

/-- A complete decomposition of the frozen list, including its separately
indexed optimum. This is not a change of the list or its physical time indices. -/
theorem splice_sample_cases (s q φ B : ℝ) (A : Atoms) (i : ℕ) :
    spliceSamples s q φ B A i = productSample s (spliceScale s B) 1 (prefixSample s q A) ∨
      ∃ k : ℕ, spliceSamples s q φ B A i =
        productSample s (spliceScale s B) (bufferTailQuery s k) (tailSamples s q φ A k) := by
  cases i with
  | zero =>
    right
    refine ⟨0, ?_⟩
    simp only [spliceSamples, bufferTailQuery, tailSamples, productSample_origin]
  | succ i =>
    cases i with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨i+1, rfl⟩

theorem splice_all_pair_residuals (s q φ : ℝ) (hs : 1 < s) (hq : 0 < q) (hq1 : q < 1)
    (ν : ProbabilityMeasure Angle) (hν : allLags s q ν φ) (A : Atoms) (hA : AtomicData ν A)
    (B : ℝ) (hB : PrefixBound s q φ A B) :
    ∀ i j : ℕ, FocusedLower.residual s (spliceSamples s q φ B A i)
      (spliceSamples s q φ B A j) ≤ 0 := by
  let ε := spliceScale s B
  let P := productSample s ε 1 (prefixSample s q A)
  let T (i : ℕ) := productSample s ε (bufferTailQuery s i) (tailSamples s q φ A i)
  have hχ := (buffer_margin_pos s hs).2.1.le
  have hscale := (splice_scale_bounds s B hs hB.1).2.le
  have htail := spectral_all_pair_residuals s q φ hs hq hq1 ν hν A hA
  have hTT (i j : ℕ) : FocusedLower.residual s (T i) (T j) ≤ 0 := by
    rw [productSample_residual s ε _ _ hs]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hχ (sq_nonneg _))
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) (htail i j))
  have hPT (i : ℕ) : FocusedLower.residual s P (T i) ≤ 0 ∧
      FocusedLower.residual s (T i) P ≤ 0 := by
    have hm := buffer_prefix_residual_margin s hs i
    rw [scalar_sample_residual s hs, scalar_sample_residual s hs] at hm
    rw [productSample_residual s ε _ _ hs, productSample_residual s ε _ _ hs]
    exact ⟨coldStartResidualSplice_nonpos _ _ ε _ B hm.1 (hB.2 i).1 hscale,
      coldStartResidualSplice_nonpos _ _ ε _ B hm.2 (hB.2 i).2 hscale⟩
  intro i j
  rcases splice_sample_cases s q φ B A i with hi | ⟨ki, hi⟩
  · rw [hi]
    rcases splice_sample_cases s q φ B A j with hj | ⟨kj, hj⟩
    · rw [hj, sample_residual_self]
    · rw [hj]; exact (hPT kj).1
  · rw [hi]
    rcases splice_sample_cases s q φ B A j with hj | ⟨kj, hj⟩
    · rw [hj]; exact (hPT ki).2
    · rw [hj]; exact hTT ki kj

theorem buffer_tail_query_abs_le_one (s : ℝ) (hs : 1 < s) (i : ℕ) :
    |bufferTailQuery s i| ≤ 1 := by
  cases i with
  | zero => simp [bufferTailQuery]
  | succ i =>
    exact ((buffer_query_uniform_bounds s hs (i+1) (by omega)).2).trans
      (buffer_max_bounds s hs).2.le

/-- A single box for all combined query/gradient data, including the prefix.
The constant may depend on the fixed spectral data and scale, never on time. -/
theorem splice_uniform_box (s q φ B : ℝ) (hs : 1 < s) (hq : 0 ≤ q) (hq1 : q < 1)
    (ν : ProbabilityMeasure Angle) (A : Atoms) (hA : AtomicData ν A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ,
      ‖(spliceSamples s q φ B A i).y‖ ≤ K ∧ ‖(spliceSamples s q φ B A i).g‖ ≤ K := by
  obtain ⟨K, hK, ht⟩ := tail_samples_uniform_box s q φ hs hq hq1 ν A hA
  let p := prefixSample s q A
  let H := K+‖p.y‖+‖p.g‖
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hKH : K ≤ H := by dsimp [H]; linarith [norm_nonneg p.y, norm_nonneg p.g]
  have hp : ‖p.y‖ ≤ H ∧ ‖p.g‖ ≤ H := by
    dsimp [H]
    constructor <;> linarith [norm_nonneg p.y, norm_nonneg p.g]
  let ε := spliceScale s B
  let J := 1+|bufferCurvature s|+|ε| * H
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hb (v : ℝ) (a : Sample (modeDimension A)) (hv : |v| ≤ 1)
      (hay : ‖a.y‖ ≤ H) (hag : ‖a.g‖ ≤ H) :
      ‖(productSample s ε v a).y‖ ≤ J ∧ ‖(productSample s ε v a).g‖ ≤ J := by
    constructor
    · calc
        _ ≤ |v|+‖ε • a.y‖ := join_norm_le _ _
        _ = |v|+|ε| * ‖a.y‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1+|ε| * H := by gcongr
        _ ≤ J := by dsimp [J]; linarith [abs_nonneg (bufferCurvature s)]
    · calc
        _ ≤ |bufferCurvature s*v|+‖ε • a.g‖ := join_norm_le _ _
        _ = |bufferCurvature s| * |v|+|ε| * ‖a.g‖ := by
          rw [abs_mul, norm_smul, Real.norm_eq_abs]
        _ ≤ |bufferCurvature s| * 1+|ε| * H := by gcongr
        _ ≤ J := by dsimp [J]; linarith
  refine ⟨J, hJ, ?_⟩
  intro i
  rcases splice_sample_cases s q φ B A i with hi | ⟨k, hi⟩
  · rw [hi]
    exact hb 1 p (by norm_num) hp.1 hp.2
  · rw [hi]
    exact hb _ _ (buffer_tail_query_abs_le_one s hs k)
      ((ht k).1.trans hKH) ((ht k).2.1.trans hKH)

theorem splice_dual_bounds (s q φ B : ℝ) (hs : 1 < s) (hq : 0 < q) (hq1 : q < 1)
    (ν : ProbabilityMeasure Angle) (hν : allLags s q ν φ) (A : Atoms) (hA : AtomicData ν A)
    (hB : PrefixBound s q φ A B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i : ℕ,
      ‖dualSlope s (spliceSamples s q φ B A i)‖ ≤ R ∧
        dualIntercept s (spliceSamples s q φ B A i) ≤ 0 := by
  obtain ⟨K, hK, ht⟩ := splice_uniform_box s q φ B hs hq.le hq1 ν A hA
  have hD : 0 < s^2-1 := by nlinarith
  refine ⟨K+(1/(s^2-1))*(2*K), by positivity, ?_⟩
  intro i
  refine ⟨sample_dualSlope_box s K hs _ (ht i).1 (ht i).2, ?_⟩
  have h := splice_all_pair_residuals s q φ hs hq hq1 ν hν A hA B hB i 0
  simpa only [spliceSamples, sample_residual_origin_intercept s hs] using h

/-- Exact saved D06 producer: one fixed scale and one interpolant for all
samples of the same list, with every compatibility and boundedness input proved. -/
theorem splice_countable_interpolant : FocusedLower.SpliceCountableInterpolant := by
  intro s q φ hs hgap hq1 ν hν A hA B hB
  have hq : 0 < q := (sq_nonneg (1-1/s)).trans_lt hgap
  have he := splice_scale_bounds s B hs hB.1
  have hr := splice_all_pair_residuals s q φ hs hq hq1 ν hν A hA B hB
  obtain ⟨R, hR, hd⟩ := splice_dual_bounds s q φ B hs hq hq1 ν hν A hA hB
  refine ⟨he.1, he.2, splice_initial_ne_zero s q B A, hr,
    ⟨R, 0, hR, le_rfl, hd⟩, ?_⟩
  exact countable_samples_interpolate s hs (spliceSamples s q φ B A) rfl R 0
    (fun i ↦ (hd i).1) (fun i ↦ (hd i).2) hr

end NAGRelative

end

end Lemmata.NesterovExactRate
