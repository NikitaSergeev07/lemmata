module

public import Lemmata.NesterovExactRate.NAGRelativeStrictFrequency
public import Lemmata.NesterovExactRate.NAGRelativeFocusedUpperPerformance

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! A quantitative scalar performance inequality from the actual strict graph
margin. The explicit constants depend only on s, q and the finite separator. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis

theorem performance_constants_positive (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (S : SeparatorData) (hS : Separates s q S) :
    0 < alpha s q S ∧ 0 ≤ crossBound s q S ∧ 0 ≤ gamma s q S := by
  have hc := frequency_constants_positive s q hs hq hgap S hS
  have hδ := hc.2.1
  have hM := hc.2.2
  have hE := (multiplier_entry_bound s q S).1
  have hα : 0 < alpha s q S := by unfold alpha; positivity
  have hC : 0 ≤ crossBound s q S := by unfold crossBound; positivity
  refine ⟨hα, hC, ?_⟩
  unfold gamma
  positivity

theorem scalar_b_formula (s q : ℝ) (S : SeparatorData) (G : StableRationalKernel)
    (ζ : ℂ) : scalarB s q S G ζ = star (laurent q S ζ)/2 := by
  simp [scalarB, multiplier]

theorem scalar_d_zero (s q : ℝ) (S : SeparatorData) (ζ : ℂ) :
    scalarD s q S ζ = 0 := by simp [scalarD, multiplier]

theorem scalar_a_formula (s q : ℝ) (S : SeparatorData) (G : StableRationalKernel)
    (ζ : ℂ) : scalarA s q S G ζ =
      (star (transfer G ζ-(c s : ℂ))*laurent q S ζ).re := by
  simp only [scalarA, multiplier_quadratic, Fin.sum_univ_one, mul_one]

theorem scalar_performance_blocks (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (S : SeparatorData) (hS : Separates s q S)
    (G : StableRationalKernel) (hG : KernelMatches s q G) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    scalarA s q S G ζ+alpha s q S*(‖transfer G ζ‖^2+1) ≤
        -3*strictMargin s q S/4 ∧
      ‖scalarB s q S G ζ+(alpha s q S : ℂ)*star (transfer G ζ)‖ ≤
        crossBound s q S ∧
      scalarD s q S ζ+alpha s q S ≤ entryBound s q S+alpha s q S := by
  have hα := (performance_constants_positive s q hs hq hgap S hS).1
  have hδ := (frequency_constants_positive s q hs hq hgap S hS).2.1
  have hM := (frequency_constants_positive s q hs hq hgap S hS).2.2
  have hE := (multiplier_entry_bound s q S).1
  have hg := transfer_uniform_bound s q hs hq hgap G hG ζ hζ
  have ha : scalarA s q S G ζ ≤ -strictMargin s q S := by
    simpa only [scalarA, Fin.sum_univ_one, norm_one, one_pow, mul_one] using
      multiplier_graph_strict_bound s q hs hq hgap S hS G hG ζ hζ (fun _ : Fin 1 ↦ 1)
  have hbudget : alpha s q S*(transferBound s q^2+1) = strictMargin s q S/4 := by
    unfold alpha
    field_simp
  have hbudget' : alpha s q S*(‖transfer G ζ‖^2+1) ≤ strictMargin s q S/4 := by
    rw [← hbudget]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hg 2) (le_refl 1)) hα.le
  have hb : ‖scalarB s q S G ζ‖ ≤ entryBound s q S := by
    simpa only [scalar_b_formula, multiplier, ite_true] using
      (multiplier_entry_bound s q S).2 1 ζ hζ (.inr 0) (.inl 0)
  refine ⟨by linarith, ?_, by rw [scalar_d_zero]; linarith⟩
  calc
    _ ≤ ‖scalarB s q S G ζ‖+‖(alpha s q S : ℂ)*star (transfer G ζ)‖ := norm_add_le _ _
    _ = ‖scalarB s q S G ζ‖+alpha s q S*‖transfer G ζ‖ := by
      rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
    _ ≤ entryBound s q S+alpha s q S*transferBound s q :=
      add_le_add hb (mul_le_mul_of_nonneg_left hg hα.le)
    _ ≤ crossBound s q S := by unfold crossBound; nlinarith

theorem complex_forced_supply (c : ℝ) (L G w e : ℂ) :
    (star (G*w+e-(c : ℂ)*w)*L*w).re =
      (star (G-(c : ℂ))*L).re*‖w‖^2+2*(star w*(star L/2)*e).re := by
  simp [Complex.mul_re, Complex.mul_im, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem complex_forced_energy (G w e : ℂ) :
    ‖G*w+e‖^2+‖w‖^2 = (‖G‖^2+1)*‖w‖^2+
      2*(star w*star G*e).re+‖e‖^2 := by
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem scalar_forced_quadratic (s q : ℝ) (S : SeparatorData) (G : StableRationalKernel)
    (ζ w e : ℂ) :
    quadraticForm (multiplier s q S 1) ζ (fun _ ↦ transfer G ζ*w+e) (fun _ ↦ w) =
      scalarA s q S G ζ*‖w‖^2+2*(star w*scalarB s q S G ζ*e).re+
        scalarD s q S ζ*‖e‖^2 := by
  simp only [multiplier_quadratic, Fin.sum_univ_one, scalar_a_formula, scalar_b_formula,
    scalar_d_zero, zero_mul, add_zero]
  exact complex_forced_supply _ _ _ _ _

theorem scalar_augmented_quadratic (s q : ℝ) (S : SeparatorData) (G : StableRationalKernel)
    (ζ w e : ℂ) :
    quadraticForm (multiplier s q S 1) ζ (fun _ ↦ transfer G ζ*w+e) (fun _ ↦ w)+
        alpha s q S*(‖transfer G ζ*w+e‖^2+‖w‖^2) =
      (scalarA s q S G ζ+alpha s q S*(‖transfer G ζ‖^2+1))*‖w‖^2+
        2*(star w*(scalarB s q S G ζ+(alpha s q S : ℂ)*star (transfer G ζ))*e).re+
        (scalarD s q S ζ+alpha s q S)*‖e‖^2 := by
  rw [scalar_forced_quadratic, complex_forced_energy]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Young's inequality with the exact coefficient used by the frozen gain. -/
theorem scalar_young_bound (δ C x y : ℝ) (hδ : 0 < δ) :
    2*C*x*y ≤ δ/2*x^2+(2*C^2/δ)*y^2 := by
  have hid : (δ/2*x^2+(2*C^2/δ)*y^2-2*C*x*y)*(2*δ) = (δ*x-2*C*y)^2 := by
    field_simp
    ring
  have hprod : 0 ≤ (δ/2*x^2+(2*C^2/δ)*y^2-2*C*x*y)*(2*δ) := by
    rw [hid]
    exact sq_nonneg _
  have h := (mul_nonneg_iff_of_pos_right (by linarith : 0 < 2*δ)).mp hprod
  linarith

theorem complex_cross_bound (δ C : ℝ) (hδ : 0 < δ) (B w e : ℂ) (hB : ‖B‖ ≤ C) :
    2*(star w*B*e).re ≤ δ/2*‖w‖^2+(2*C^2/δ)*‖e‖^2 := by
  have hr := (Complex.re_le_norm (star w*B*e)).trans_eq
    (show ‖star w*B*e‖ = ‖w‖*‖B‖*‖e‖ by simp only [norm_mul, norm_star])
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB (norm_nonneg w)) (norm_nonneg e)
  have hy := scalar_young_bound δ C ‖w‖ ‖e‖ hδ
  nlinarith

/-- The exact saved scalar FDI; no qualitative stability assumption is used. -/
theorem scalar_performance_fdi : FocusedUpper.scalar_performance_fdi := by
  intro s hs q hq hgap _hq1 S hS G hG
  have hc := performance_constants_positive s q hs hq hgap S hS
  have hδ := (frequency_constants_positive s q hs hq hgap S hS).2.1
  refine ⟨hc.1, hc.2.2, ?_⟩
  intro ζ hζ
  have hb := scalar_performance_blocks s q hs hq hgap S hS G hG ζ hζ
  refine ⟨hb.1, hb.2.1, hb.2.2, scalar_forced_quadratic s q S G ζ, ?_⟩
  intro w e
  have hx := complex_cross_bound (strictMargin s q S) (crossBound s q S) hδ
    (scalarB s q S G ζ+(alpha s q S : ℂ)*star (transfer G ζ)) w e hb.2.1
  have ha := mul_le_mul_of_nonneg_right hb.1 (sq_nonneg ‖w‖)
  have hd := mul_le_mul_of_nonneg_right hb.2.2 (sq_nonneg ‖e‖)
  rw [scalar_augmented_quadratic]
  unfold gamma
  nlinarith

end NAGRelative

end

end Lemmata.NesterovExactRate
