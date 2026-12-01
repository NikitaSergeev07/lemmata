module

public import Lemmata.InfoNonnegRank.Proof.Dual
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

/-!
# The common information of the disjointness matrix of one element

The matrix with rows and columns `∅`, `{1}` and entries `1, 1, 1, 0` has common information
`(2/3) log 2`. The upper bound is a factorization with two terms. The lower bound is the dual
bound for the matrices `L = diag (log 2, C)` with `C → ∞`.
-/

namespace Lemmata.InfoNonnegRank

open Real Lemmata.ExtendedFormulations

/-- The binary entropy lies below its tangent at `a`. -/
theorem binEntropy_le_tangent {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binEntropy x ≤ binEntropy a + (log (1 - a) - log a) * (x - a) := by
  have h1a : 0 < 1 - a := by linarith
  have hrhs : binEntropy a + (log (1 - a) - log a) * (x - a) =
      -(x * log a) - (1 - x) * log (1 - a) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
    ring
  rw [hrhs]
  rcases hx0.eq_or_lt with h0 | h0
  · rw [← h0, binEntropy_zero]
    have := log_nonpos h1a.le (by linarith)
    linarith
  rcases hx1.eq_or_lt with h1 | h1
  · rw [h1, binEntropy_one]
    have := log_nonpos ha0.le ha1.le
    linarith
  have h1x : 0 < 1 - x := by linarith
  have e1 : log (a / x) ≤ a / x - 1 := log_le_sub_one_of_pos (div_pos ha0 h0)
  rw [log_div ha0.ne' h0.ne'] at e1
  have e1' : x * (log a - log x) ≤ a - x := by
    have := mul_le_mul_of_nonneg_left e1 h0.le
    have e : x * (a / x - 1) = a - x := by field_simp
    linarith
  have e2 : log ((1 - a) / (1 - x)) ≤ (1 - a) / (1 - x) - 1 :=
    log_le_sub_one_of_pos (div_pos h1a h1x)
  rw [log_div h1a.ne' h1x.ne'] at e2
  have e2' : (1 - x) * (log (1 - a) - log (1 - x)) ≤ x - a := by
    have := mul_le_mul_of_nonneg_left e2 h1x.le
    have e : (1 - x) * ((1 - a) / (1 - x) - 1) = x - a := by field_simp; ring
    linarith
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  linarith

/-- The value of the binary entropy at `1/3`. -/
theorem binEntropy_one_third : binEntropy (1 / 3) = log 3 - 2 / 3 * log 2 := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, log_div (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num), log_one]
  ring

/-- **The dual witness.** For every `ε > 0` there is `C ≥ 0` such that
`h(x) + h(y) - log 2 · x y - C (1 - x)(1 - y) ≤ h(1/3) + ε - log 2 / 3` on the unit square. -/
theorem exists_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      binEntropy x + binEntropy y - log 2 * (x * y) - C * ((1 - x) * (1 - y)) ≤
        binEntropy (1 / 3) + ε - log 2 * (1 / 3) := by
  have hL : 0 < log 2 := log_pos one_lt_two
  have hL1 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hd : log (1 - 1 / 3 : ℝ) - log (1 / 3) = log 2 := by
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, log_div (by norm_num) (by norm_num),
      log_div (by norm_num) (by norm_num), log_one]
    ring
  -- a small `δ`
  have hcont := binEntropy_continuous.continuousAt (x := 0)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := hcont (ε / 2) (by linarith)
  set δ := min (δ₀ / 2) (min (1 / 2) (ε / (2 * log 2))) with hδdef
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by norm_num) (by positivity))
  have hδ1 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : log 2 * δ ≤ ε / 2 := by
    have h := (min_le_right (δ₀ / 2) (min (1 / 2) (ε / (2 * log 2)))).trans (min_le_right _ _)
    have h' := mul_le_mul_of_nonneg_left h hL.le
    have e : log 2 * (ε / (2 * log 2)) = ε / 2 := by field_simp
    linarith
  have hsmall : ∀ z : ℝ, 0 ≤ z → z ≤ δ → binEntropy z ≤ ε / 2 := by
    intro z hz0 hzδ
    have hdist : dist z 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hz0]
      have := min_le_left (δ₀ / 2) (min (1 / 2) (ε / (2 * log 2)))
      linarith
    have h := hδ₀' hdist
    rw [Real.dist_eq, binEntropy_zero, sub_zero] at h
    exact (le_abs_self _).trans h.le
  refine ⟨(2 + log 2 * (1 / 3)) / δ ^ 2, by positivity, fun x y hx0 hx1 hy0 hy1 => ?_⟩
  have hx := binEntropy_le_tangent (a := 1 / 3) (by norm_num) (by norm_num) hx0 hx1
  have hy := binEntropy_le_tangent (a := 1 / 3) (by norm_num) (by norm_num) hy0 hy1
  rw [hd] at hx hy
  have hhx : binEntropy x ≤ 1 := binEntropy_le_log_two.trans hL1
  have hhy : binEntropy y ≤ 1 := binEntropy_le_log_two.trans hL1
  have h3 : 0 ≤ binEntropy (1 / 3 : ℝ) := binEntropy_nonneg (by norm_num) (by norm_num)
  have hC : 0 ≤ (2 + log 2 * (1 / 3)) / δ ^ 2 := by positivity
  have hprod : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
  by_cases hxδ : x ≤ 1 - δ
  · by_cases hyδ : y ≤ 1 - δ
    · -- both far from one
      have h1 : δ ^ 2 ≤ (1 - x) * (1 - y) := by nlinarith
      have h2 : 2 + log 2 * (1 / 3) ≤ (2 + log 2 * (1 / 3)) / δ ^ 2 * ((1 - x) * (1 - y)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : 0 ≤ log 2 * (x * y) := mul_nonneg hL.le (mul_nonneg hx0 hy0)
      linarith
    · -- `y` close to one
      have hyδ' : 1 - y ≤ δ := by linarith
      have hy2 : binEntropy y ≤ ε / 2 := by
        rw [← binEntropy_one_sub]
        exact hsmall (1 - y) (by linarith) hyδ'
      have h4 : log 2 * x - log 2 * δ ≤ log 2 * (x * y) := by
        have : x * (1 - δ) ≤ x * y := mul_le_mul_of_nonneg_left (by linarith) hx0
        have h5 : log 2 * (x * (1 - δ)) ≤ log 2 * (x * y) := mul_le_mul_of_nonneg_left this hL.le
        have h6 : log 2 * (x * δ) ≤ log 2 * δ :=
          mul_le_mul_of_nonneg_left (by nlinarith) hL.le
        nlinarith
      have h5 : 0 ≤ (2 + log 2 * (1 / 3)) / δ ^ 2 * ((1 - x) * (1 - y)) := mul_nonneg hC hprod
      linarith
  · -- `x` close to one
    have hxδ' : 1 - x ≤ δ := by linarith
    have hx2 : binEntropy x ≤ ε / 2 := by
      rw [← binEntropy_one_sub]
      exact hsmall (1 - x) (by linarith) hxδ'
    have h4 : log 2 * y - log 2 * δ ≤ log 2 * (x * y) := by
      have : (1 - δ) * y ≤ x * y := mul_le_mul_of_nonneg_right (by linarith) hy0
      have h5 : log 2 * ((1 - δ) * y) ≤ log 2 * (x * y) := mul_le_mul_of_nonneg_left this hL.le
      have h6 : log 2 * (δ * y) ≤ log 2 * δ :=
        mul_le_mul_of_nonneg_left (by nlinarith) hL.le
      nlinarith
    have h5 : 0 ≤ (2 + log 2 * (1 / 3)) / δ ^ 2 * ((1 - x) * (1 - y)) := mul_nonneg hC hprod
    linarith

/-- The disjointness matrix of one element: rows and columns are `false` (the empty set) and
`true` (the whole set), and the entry is `0` only for the pair of the two whole sets. -/
def disjTwo : Matrix Bool Bool ℝ :=
  fun a b => if a = true ∧ b = true then 0 else 1

theorem disjTwo_nonneg (a b : Bool) : 0 ≤ disjTwo a b := by
  unfold disjTwo
  split_ifs <;> norm_num

theorem sum_disjTwo : ∑ a, ∑ b, disjTwo a b = 3 := by
  norm_num [Fintype.sum_bool, disjTwo]

theorem negMulLog_one_third : negMulLog (1 / 3 : ℝ) = 1 / 3 * log 3 := by
  rw [negMulLog, one_div, log_inv]
  ring

theorem negMulLog_half : negMulLog (1 / 2 : ℝ) = 1 / 2 * log 2 := by
  rw [negMulLog, one_div, log_inv]
  ring

theorem negMulLog_three_halves : negMulLog (3 / 2 : ℝ) = -(3 / 2) * (log 3 - log 2) := by
  rw [negMulLog, log_div (by norm_num) (by norm_num)]

/-- The entropy of the induced distribution: three entries of probability `1/3`. -/
theorem entropy_inducedLaw_disjTwo : entropy (inducedLaw disjTwo) = log 3 := by
  have e : ∀ x : Bool × Bool, inducedLaw disjTwo x = disjTwo x.1 x.2 / 3 := fun x => by
    rw [inducedLaw, sum_disjTwo]
  simp only [entropy, e, Fintype.sum_prod_type, Fintype.sum_bool, disjTwo]
  norm_num
  rw [negMulLog_one_third]
  ring

/-- The lower bound, from the dual witnesses. -/
theorem commonInfo_disjTwo_ge : 2 / 3 * log 2 ≤ commonInfo disjTwo := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨C, -, hwit⟩ := exists_witness hε
  set L : Matrix Bool Bool ℝ :=
    fun a b => if a = true then (if b = true then C else 0) else (if b = true then 0 else log 2)
    with hL
  have hβ : ∀ (p q : Bool → ℝ), IsDistribution p → IsDistribution q →
      entropy p + entropy q - ∑ a, ∑ b, L a b * p a * q b ≤
        binEntropy (1 / 3) + ε - log 2 * (1 / 3) := by
    intro p q hp hq
    have hp1 : p true = 1 - p false := by
      have := hp.2
      rw [Fintype.sum_bool] at this
      linarith
    have hq1 : q true = 1 - q false := by
      have := hq.2
      rw [Fintype.sum_bool] at this
      linarith
    have ep : entropy p = binEntropy (p false) := by
      rw [entropy, Fintype.sum_bool, hp1, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring
    have eq' : entropy q = binEntropy (q false) := by
      rw [entropy, Fintype.sum_bool, hq1, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring
    have eL : ∑ a, ∑ b, L a b * p a * q b =
        log 2 * (p false * q false) + C * ((1 - p false) * (1 - q false)) := by
      simp only [Fintype.sum_bool, hL, hp1, hq1]
      simp
      ring
    rw [ep, eq', eL]
    have := hwit (p false) (q false) (hp.1 _) (by linarith [hp.1 true]) (hq.1 _)
      (by linarith [hq.1 true])
    linarith
  have hd := Proof.dual_bound disjTwo L _ disjTwo_nonneg (by rw [sum_disjTwo]; norm_num) hβ
  have eLM : ∑ a, ∑ b, L a b * disjTwo a b = log 2 := by
    simp only [Fintype.sum_bool, hL, disjTwo]
    simp
  rw [entropy_inducedLaw_disjTwo, eLM, sum_disjTwo, binEntropy_one_third] at hd
  linarith

/-- The first factor of the optimal factorization. -/
noncomputable def twoT : Matrix Bool Bool ℝ :=
  fun a k => if k = true then (if a = true then 1 else 1 / 2) else (if a = true then 0 else 1)

/-- The second factor of the optimal factorization. -/
noncomputable def twoU : Matrix Bool Bool ℝ :=
  fun k b => if k = true then (if b = true then 0 else 1) else (if b = true then 1 else 1 / 2)

theorem isNonnegFactorization_two : IsNonnegFactorization disjTwo twoT twoU := by
  refine ⟨fun a k => ?_, fun k b => ?_, fun a b => ?_⟩
  · unfold twoT
    split_ifs <;> norm_num
  · unfold twoU
    split_ifs <;> norm_num
  · cases a <;> cases b <;> norm_num [disjTwo, twoT, twoU]

/-- The upper bound, from the factorization with two terms. -/
theorem commonInfo_disjTwo_le : commonInfo disjTwo ≤ 2 / 3 * log 2 := by
  have h := commonInfoGiven_le (ω := trivialCondition (I := Bool) (J := Bool))
    (fun _ _ _ => zero_le_one) isNonnegFactorization_two
  rw [seedInfo_trivial_eq isNonnegFactorization_two (by rw [sum_disjTwo]; norm_num),
    entropy_inducedLaw_disjTwo, sum_disjTwo] at h
  have e : ∑ k, ((∑ b, twoU k b) * entropyMass (fun a => twoT a k) +
      (∑ a, twoT a k) * entropyMass fun b => twoU k b) = 3 * log 3 - 2 * log 2 := by
    simp only [Fintype.sum_bool, entropyMass, twoT, twoU]
    norm_num
    rw [negMulLog_half, negMulLog_three_halves]
    ring
  rw [e] at h
  unfold commonInfo
  linarith

namespace Proof

/-- **The common information of the disjointness matrix of one element** is `(2/3) log 2`. -/
theorem commonInfo_disjTwo : commonInfo disjTwo = 2 / 3 * log 2 :=
  le_antisymm commonInfo_disjTwo_le commonInfo_disjTwo_ge

end Proof

end Lemmata.InfoNonnegRank
