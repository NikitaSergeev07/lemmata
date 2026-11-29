module

public import Lemmata.NesterovExactRate.NAGRelativeFullCircle
public import Lemmata.NesterovExactRate.NAGRelativeFrequencyBounds

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The causal FIR phase cancels on the unit circle. The resulting graph supply
is the original separator symbol times the squared reciprocal coefficient, with
an explicit positive lower bound giving the same strict margin in every dimension. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis

theorem complex_star_mul_self (v : ℂ) : star v*v = ((‖v‖^2 : ℝ) : ℂ) := by
  calc
    _ = (Complex.normSq v : ℂ) := Complex.normSq_eq_conj_mul_self.symm
    _ = _ := congrArg Complex.ofReal (Complex.normSq_eq_norm_sq v)

theorem fir_row_phase (q : ℝ) (γ : Cycle) (ζ : ℂ) (hζ : ζ ≠ 0)
    (j : Fin (γ.1+1)) :
    firRow q γ ζ j = (ζ^radius γ)⁻¹*((Real.sqrt q : ℂ)*ζ)^γ.2 j := by
  rw [firRow, inv_pow_sub₀ hζ (cycle_vertex_le_radius γ j)]
  push_cast
  rw [mul_pow]
  ring

theorem cycle_laurent_monomials (q : ℝ) (γ : Cycle) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    cycleLaurent q γ ζ = ∑ j : Fin (γ.1+1),
      star (((Real.sqrt q : ℂ)*ζ)^γ.2 j)*
        (((Real.sqrt q : ℂ)*ζ)^γ.2 j-((Real.sqrt q : ℂ)*ζ)^γ.2 (j+1)) := by
  have hz : ζ ≠ 0 := by intro h; simp [h] at hζ
  let p : ℂ := (ζ^radius γ)⁻¹
  have hp : star p*p = 1 := by
    rw [complex_star_mul_self]
    simp [p, norm_inv, norm_pow, hζ]
  unfold cycleLaurent
  apply Finset.sum_congr rfl
  intro j _
  rw [fir_row_phase q γ ζ hz j, fir_row_phase q γ ζ hz (j+1)]
  change star (p*((Real.sqrt q : ℂ)*ζ)^γ.2 j)*
      (p*((Real.sqrt q : ℂ)*ζ)^γ.2 j-p*((Real.sqrt q : ℂ)*ζ)^γ.2 (j+1)) = _
  calc
    _ = (star p*p)*(star (((Real.sqrt q : ℂ)*ζ)^γ.2 j)*
        (((Real.sqrt q : ℂ)*ζ)^γ.2 j-((Real.sqrt q : ℂ)*ζ)^γ.2 (j+1))) := by
      rw [star_mul]
      ring
    _ = _ := by rw [hp, one_mul]

theorem conjugate_edge_real (d z : ℂ) (i j : ℕ) :
    (star d*z^i*(star z^i-star z^j)).re =
      (d*star (z^i)*(z^i-z^j)).re := by
  have hre (v : ℂ) : (star v).re = v.re := Complex.conj_re v
  conv_lhs => rw [← hre]
  congr 1
  simp only [star_mul, star_sub, star_pow, star_star]
  ring

theorem full_cycle_laurent (s q : ℝ) (γ : Cycle) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    fullCycle s q γ ζ =
      (nagIterateCoefficient (s : ℂ) ((Real.sqrt q : ℂ)*ζ)*cycleLaurent q γ ζ).re := by
  rw [cycle_laurent_monomials q γ ζ hζ, Finset.mul_sum, Complex.re_sum]
  unfold fullCycle
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [fullEdge]
  rw [conjugate_edge_real, mul_assoc]

theorem symbol_laurent (s q : ℝ) (S : SeparatorData) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    symbol s q S ζ =
      (nagIterateCoefficient (s : ℂ) ((Real.sqrt q : ℂ)*ζ)*laurent q S ζ).re := by
  unfold symbol laurent
  rw [Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro γ _
  rw [full_cycle_laurent s q γ.val ζ hζ,
    show nagIterateCoefficient (s : ℂ) ((Real.sqrt q : ℂ)*ζ)*
      ((S.weight γ : ℂ)*cycleLaurent q γ.val ζ) =
      (S.weight γ : ℂ)*(nagIterateCoefficient (s : ℂ) ((Real.sqrt q : ℂ)*ζ)*
        cycleLaurent q γ.val ζ) by ring]
  simp

theorem reciprocal_graph_supply (p d L w : ℂ) (hpd : p*d = 1) :
    (star (p*w)*L*w).re = ‖p‖^2*(d*L).re*‖w‖^2 := by
  have hp : star p = ((‖p‖^2 : ℝ) : ℂ)*d := by
    calc
      star p = star p*(p*d) := by rw [hpd, mul_one]
      _ = (star p*p)*d := by ring
      _ = _ := by rw [complex_star_mul_self]
  rw [star_mul, hp]
  rw [show star w*(((‖p‖^2 : ℝ) : ℂ)*d)*L*w =
    ((‖p‖^2 : ℝ) : ℂ)*(d*L)*(star w*w) by ring, complex_star_mul_self]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_mul, sub_zero]

theorem multiplier_graph_identity (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (S : SeparatorData) (G : StableRationalKernel)
    (hG : KernelMatches s q G) (ζ : ℂ) (hζ : ‖ζ‖ = 1) {d : ℕ} (w : CVector d) :
    quadraticForm (multiplier s q S d) ζ (fun i ↦ transfer G ζ*w i) w =
      ‖reciprocalCoefficient s q ζ‖^2*symbol s q S ζ*(∑ i, ‖w i‖^2) := by
  have hpd : reciprocalCoefficient s q ζ*
      nagIterateCoefficient (s : ℂ) ((Real.sqrt q : ℂ)*ζ) = 1 :=
    inv_mul_cancel₀ (coefficient_ne_zero_on_circle s q hs hq hgap ζ hζ)
  rw [multiplier_quadratic, symbol_laurent s q S ζ hζ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [matching_transfer_reciprocal s q hs hq hgap G hG ζ hζ,
    show (reciprocalCoefficient s q ζ+(c s : ℂ))*w i-(c s : ℂ)*w i =
      reciprocalCoefficient s q ζ*w i by ring]
  exact reciprocal_graph_supply _ _ _ _ hpd

theorem multiplier_graph_strict_bound (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hgap : qZero s < q) (S : SeparatorData) (hS : Separates s q S)
    (G : StableRationalKernel) (hG : KernelMatches s q G)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) {d : ℕ} (w : CVector d) :
    quadraticForm (multiplier s q S d) ζ (fun i ↦ transfer G ζ*w i) w ≤
      -strictMargin s q S*(∑ i, ‖w i‖^2) := by
  have hsum : 0 ≤ ∑ i, ‖w i‖^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hl := reciprocal_lower_bound s q hs hq hgap ζ hζ
  have hm := hS.2.1
  rw [multiplier_graph_identity s q hs hq hgap S G hG ζ hζ w]
  calc
    _ ≤ ‖reciprocalCoefficient s q ζ‖^2*(-S.margin)*(∑ i, ‖w i‖^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (separator_full_circle s q S hS ζ hζ) (sq_nonneg _)) hsum
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hsum
      unfold strictMargin
      nlinarith

/-- The saved full-circle contract with its literal, dimension-independent strict margin. -/
theorem cycle_full_circle_frequency_identity :
    FocusedUpper.cycle_full_circle_frequency_identity := by
  intro s hs q hq hgap _hq1 S hS G hG
  have hc := frequency_constants_positive s q hs hq hgap S hS
  have hr := upper_pole_bounds s q hs hq hgap
  refine ⟨hc.1, hc.2.1, hc.2.2, symbol_on_angle s q S,
    fun ζ ↦ ⟨symbol_conj s q S ζ, laurent_conj q S ζ⟩, ?_, ?_, ?_⟩
  · intro θ
    rw [circle_point_periodic]
  · intro ζ hζ
    refine ⟨by linarith, (pole_circle_distance_bounds s q hr.1.le ζ hζ).1,
      coefficient_ne_zero_on_circle s q hs hq hgap ζ hζ,
      reciprocal_lower_bound s q hs hq hgap ζ hζ,
      transfer_uniform_bound s q hs hq hgap G hG ζ hζ,
      separator_full_circle s q S hS ζ hζ, ?_⟩
    intro d w
    exact ⟨multiplier_graph_identity s q hs hq hgap S G hG ζ hζ w,
      multiplier_graph_strict_bound s q hs hq hgap S hS G hG ζ hζ w⟩
  · intro d
    exact ⟨strictMargin s q S, hc.2.1,
      fun ζ hζ w ↦ multiplier_graph_strict_bound s q hs hq hgap S hS G hG ζ hζ w⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
