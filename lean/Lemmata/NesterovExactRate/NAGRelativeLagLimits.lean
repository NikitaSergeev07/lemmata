module

public import Lemmata.NesterovExactRate.NAGRelativeGram
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The missing origin inequalities follow from ALL lags by dominated
convergence, rather than being imposed as extra feasibility conditions. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace NAGRelative

theorem continuous_iterate_coefficient (s q : ℝ) (hs : 1 < s) (hq : 0 < q) :
    Continuous (fun θ : Angle ↦ nagIterateCoefficient (s : ℂ) (z q θ)) := by
  have hz := continuous_z q
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  unfold nagIterateCoefficient
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro θ
    exact mul_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ (z_ne_zero hq θ))

theorem norm_z_lt_one (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (θ : Angle) :
    ‖z q θ‖ < 1 := by nlinarith [norm_z_sq q hq θ, norm_nonneg (z q θ)]

/-- One integrable dominating function works for every pair of indices. -/
theorem edge_uniform_norm_bound (s q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (i j : ℕ) (θ : Angle) :
    ‖edge s q i j θ‖ ≤ 2 * ‖nagIterateCoefficient (s : ℂ) (z q θ)‖ := by
  have hi : ‖z q θ‖^i ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_z_lt_one q hq hq1 θ).le
  have hj : ‖z q θ‖^j ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_z_lt_one q hq hq1 θ).le
  unfold edge
  calc
    _ ≤ ‖star (nagIterateCoefficient (s : ℂ) (z q θ)) * z q θ ^ i *
        (star (z q θ) ^ i - star (z q θ) ^ j)‖ := by simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm _
    _ ≤ ‖nagIterateCoefficient (s : ℂ) (z q θ)‖ * ‖z q θ‖^i *
        (‖z q θ‖^i + ‖z q θ‖^j) := by
      rw [norm_mul, norm_mul, norm_star, norm_pow]
      gcongr
      simpa only [norm_pow, norm_star] using norm_sub_le (star (z q θ)^i) (star (z q θ)^j)
    _ ≤ ‖nagIterateCoefficient (s : ℂ) (z q θ)‖ * 1 * (1+1) := by gcongr
    _ = _ := by ring

/-- Both limiting star-edge costs, with the original probability measure. -/
theorem averageEdge_limits (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (hq1 : q < 1)
    (ν : ProbabilityMeasure Angle) :
    Tendsto (fun n : ℕ ↦ averageEdge s q ν n 0) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ ↦ averageEdge s q ν 0 n) atTop
      (nhds (∫ θ, (nagIterateCoefficient (s : ℂ) (z q θ)).re ∂(ν : Measure Angle))) := by
  have hd := continuous_iterate_coefficient s q hs hq
  have hb : Integrable (fun θ : Angle ↦ 2 * ‖nagIterateCoefficient (s : ℂ) (z q θ)‖)
      (ν : Measure Angle) :=
    (continuous_const.mul hd.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp (θ : Angle) : Tendsto (fun n : ℕ ↦ z q θ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_z_lt_one q hq.le hq1 θ)
  have hp' (θ : Angle) : Tendsto (fun n : ℕ ↦ star (z q θ) ^ n) atTop (nhds 0) := by
    simpa only [star_pow, star_zero] using (hp θ).star
  constructor
  · have h := tendsto_integral_of_dominated_convergence (f := fun _ : Angle ↦ (0 : ℝ))
      (fun θ : Angle ↦ 2 * ‖nagIterateCoefficient (s : ℂ) (z q θ)‖)
      (fun n ↦ (continuous_edge s q hs hq n 0).aestronglyMeasurable) hb
      (fun n ↦ Filter.Eventually.of_forall (edge_uniform_norm_bound s q hq.le hq1 n 0))
      (Filter.Eventually.of_forall fun θ ↦ by
        have ht := ((tendsto_const_nhds (x := star (nagIterateCoefficient (s : ℂ) (z q θ)))).mul
          (hp θ)).mul ((hp' θ).sub (tendsto_const_nhds (x := (1 : ℂ))))
        simpa [edge, Function.comp_def] using! (Complex.continuous_re.tendsto _).comp ht)
    simpa only [averageEdge, integral_zero] using h
  · exact tendsto_integral_of_dominated_convergence
      (fun θ : Angle ↦ 2 * ‖nagIterateCoefficient (s : ℂ) (z q θ)‖)
      (fun n ↦ (continuous_edge s q hs hq 0 n).aestronglyMeasurable) hb
      (fun n ↦ Filter.Eventually.of_forall (edge_uniform_norm_bound s q hq.le hq1 0 n))
      (Filter.Eventually.of_forall fun θ ↦ by
        have ht := (tendsto_const_nhds (x := star (nagIterateCoefficient (s : ℂ) (z q θ)))).mul
          ((tendsto_const_nhds (x := (1 : ℂ))).sub (hp' θ))
        simpa [edge, Complex.star_def, Function.comp_def] using!
          (Complex.continuous_re.tendsto _).comp ht)

/-- Origin inequalities are consequences, not new hypotheses of the model. -/
theorem allLags_origin_bounds (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (hq1 : q < 1)
    (ν : ProbabilityMeasure Angle) (φ : ℝ) (h : allLags s q ν φ) :
    0 ≤ φ ∧ φ ≤ ∫ θ, (nagIterateCoefficient (s : ℂ) (z q θ)).re ∂(ν : Measure Angle) := by
  have hlim := averageEdge_limits s q hs hq hq1 ν
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have ha : Tendsto (fun n : ℕ ↦ -averageEdge s q ν n 0 / (1-q^n)) atTop (nhds 0) := by
    simpa using! hlim.1.neg.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hp) (by norm_num)
  have hb : Tendsto (fun n : ℕ ↦ averageEdge s q ν 0 n / (1-q^n)) atTop
      (nhds (∫ θ, (nagIterateCoefficient (s : ℂ) (z q θ)).re ∂(ν : Measure Angle))) := by
    simpa using! hlim.2.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hp) (by norm_num)
  exact ⟨le_of_tendsto ha (eventually_atTop.mpr ⟨1, fun n hn ↦ (h n hn).1⟩),
    ge_of_tendsto hb (eventually_atTop.mpr ⟨1, fun n hn ↦ (h n hn).2⟩)⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
