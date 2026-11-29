module

public import Lemmata.NesterovExactRate.NAGRelativeFocusedUpperIQC
public import Lemmata.NesterovExactRate.NAGRelativeFocusedFourier

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The exact strictly proper real-rational plant. The double pole, summable
impulse and Fourier sum are constructed from the frozen coefficients. -/
noncomputable section
open scoped BigOperators Topology
namespace NAGRelative
open FocusedUpper SignalAnalysis

theorem upper_c_pos (s : ℝ) (hs : 1 < s) : 0 < c s := by
  exact inv_pos.mpr (by nlinarith)

theorem upper_root_pos (s : ℝ) (hs : 1 < s) : 0 < root s := by
  dsimp [root]
  have h : 1/s < 1 := (div_lt_one (by linarith : 0 < s)).mpr hs
  linarith

theorem upper_pole_bounds (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) : 0 < pole s q ∧ pole s q < 1 := by
  have hr := upper_root_pos s hs
  have hρ := Real.sqrt_pos.mpr hq
  have hsq := Real.sq_sqrt hq.le
  have hlt : root s < Real.sqrt q := by
    change (root s)^2 < q at hgap
    nlinarith
  exact ⟨div_pos hr hρ, (div_lt_one hρ).mpr hlt⟩

theorem circle_point_neg_inv (θ : ℝ) : circlePoint (-θ) = (circlePoint θ)⁻¹ := by
  simp only [circlePoint, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

/-- The complete series, with the zero-time coefficient removed explicitly. -/
theorem impulse_hasSum (s q : ℝ) (hr0 : 0 ≤ pole s q) (hr1 : pole s q < 1)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    HasSum (fun n ↦ (impulse s q n : ℂ) * (ζ⁻¹)^n)
      ((c s : ℂ) - (c s : ℂ)/(1-(pole s q : ℂ)/ζ)^2) := by
  have hr : ‖(pole s q : ℂ)*ζ⁻¹‖ < 1 := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      norm_inv, hζ, inv_one, mul_one] using hr1
  have hbase : HasSum (fun n : ℕ ↦ ((n : ℂ)+1)*((pole s q : ℂ)*ζ⁻¹)^n)
      (1/(1-(pole s q : ℂ)*ζ⁻¹)^2) := by
    simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 hr
  have h := (hbase.mul_left (-(c s : ℂ))).add (hasSum_ite_eq (0 : ℕ) (c s : ℂ))
  have he : (c s : ℂ) - (c s : ℂ)/(1-(pole s q : ℂ)/ζ)^2 =
      -(c s : ℂ)*(1/(1-(pole s q : ℂ)*ζ⁻¹)^2)+(c s : ℂ) := by
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  apply h.congr_fun
  intro n
  by_cases hn : n = 0
  · simp [hn, impulse]
  · simp only [impulse, hn, ite_false, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
      Complex.ofReal_pow, mul_pow]
    ring

theorem impulse_summable_abs (s q : ℝ) (hs : 1 < s)
    (hr0 : 0 ≤ pole s q) (hr1 : pole s q < 1) :
    Summable (fun n ↦ |impulse s q n|) := by
  have hc := upper_c_pos s hs
  have hr : ‖pole s q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ)+1)*pole s q^n) := by
    simpa using (hasSum_choose_mul_geometric_of_norm_lt_one 1 hr).summable
  apply (hbase.mul_left (c s)).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
  intro n
  by_cases hn : n = 0
  · simp only [impulse, hn, ite_true, abs_zero]
    positivity
  · simp only [impulse, hn, ite_false, abs_mul, abs_neg,
      abs_of_nonneg (upper_c_pos s hs).le, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1),
      abs_of_nonneg (pow_nonneg hr0 n)]
    exact le_of_eq (by ring)

theorem denominator_degree (s q : ℝ) : (denominator s q).natDegree = 2 := by
  simp [denominator, Polynomial.natDegree_pow]

theorem numerator_proper (s q : ℝ) :
    (numerator s q).natDegree ≤ (denominator s q).natDegree := by
  rw [denominator_degree]
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp only [numerator, neg_mul, Polynomial.coeff_C_mul, Polynomial.coeff_add,
    Polynomial.coeff_neg, Polynomial.coeff_C, Polynomial.coeff_X,
    ite_eq_right h0, ite_eq_right h1.symm, mul_zero, add_zero, neg_zero]

theorem rational_plant_formula (s q : ℝ) (ζ : ℂ) :
    Polynomial.aeval ζ (numerator s q) / Polynomial.aeval ζ (denominator s q) =
      (c s : ℂ)*(-2*(pole s q : ℂ)*ζ+(pole s q : ℂ)^2)/(ζ-(pole s q : ℂ))^2 := by
  simp only [numerator, denominator, map_mul, map_add, map_sub, map_neg, map_pow,
    Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap, Complex.ofReal_ofNat]
  ring

theorem plant_pole_ne_circle (s q : ℝ) (hr0 : 0 ≤ pole s q) (hr1 : pole s q < 1)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ζ-(pole s q : ℂ) ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [hζ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] at he
  linarith

/-- A kernel inhabitant with exactly the saved computational fields. -/
def nagKernel (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (hgap : qZero s < q) :
    StableRationalKernel where
  impulse := impulse s q
  summable_impulse := impulse_summable_abs s q hs
    (upper_pole_bounds s q hs hq hgap).1.le (upper_pole_bounds s q hs hq hgap).2
  numerator := numerator s q
  denominator := denominator s q
  denominator_ne_zero := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  proper := numerator_proper s q
  poles_stable := by
    intro ζ hζ
    have he : (ζ-(pole s q : ℂ))^2 = 0 := by simpa [denominator] using hζ
    have heq := sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)
    rw [heq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (upper_pole_bounds s q hs hq hgap).1.le]
    exact (upper_pole_bounds s q hs hq hgap).2
  frequency_agrees := by
    intro θ
    have hp := upper_pole_bounds s q hs hq hgap
    have hζ := SourceFourier.circlePoint_norm θ
    have hz : circlePoint θ ≠ 0 := by intro h; simp [h] at hζ
    have hd := plant_pole_ne_circle s q hp.1.le hp.2 _ hζ
    rw [circle_point_neg_inv, rational_plant_formula]
    convert impulse_hasSum s q hp.1.le hp.2 _ hζ using 1
    field_simp
    ring

theorem nag_kernel_matches (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) : KernelMatches s q (nagKernel s q hs hq hgap) :=
  ⟨rfl, rfl, rfl⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
