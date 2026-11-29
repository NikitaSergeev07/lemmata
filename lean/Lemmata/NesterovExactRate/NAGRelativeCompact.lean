module

public import Lemmata.NesterovExactRate.NAGRelativeFiniteHistory
public import Lemmata.NesterovExactRate.NAGRelativeCycleCompleteness
public import Lemmata.NesterovExactRate.NAGRelativeProbabilityContinuity

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The classical cap follows directly from the second forward star inequality.
The finite-history energy estimate remains available independently. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace NAGRelative

/-- Finite histories satisfy the geometric energy estimate with the SAME cap. -/
theorem finite_history_energy_geometric (s q φ : ℝ) (hs : 1 < s) (hq : 0 < q) (hq1 : q < 1)
    (ν : ProbabilityMeasure Angle) (h : allLags s q ν φ) (T : ℕ) :
    (FocusedLower.iterateFactor s)^2 * q^((T : ℤ)-1)/2 ≤
      (1-1/s)^T * FocusedLower.initialEnergyCap s q := by
  obtain ⟨V, F, hV, hF, _, _, _, hrec, hnorm⟩ :=
    finite_history_interpolation_bridge s q hs hq hq1 ν φ h T
  have hbound := (finite_history_uniform_initial_energy_bound s q hs hq hq1).2 T ν V hV F hF
  have hs0 : 0 < s := by linarith
  have hc : 0 < FocusedLower.iterateFactor s := div_pos (by nlinarith) (sq_pos_of_pos hs0)
  have hr : 0 ≤ 1-1/s := sub_nonneg.mpr ((div_le_one hs0).mpr hs.le)
  have hnz : FocusedLower.historyX s V ⟨0, by omega⟩ ≠ 0 := by
    intro he
    have heq := hnorm ⟨0, by omega⟩
    rw [he, norm_zero, zero_pow (by omega)] at heq
    have hp : 0 < (FocusedLower.iterateFactor s)^2 * q^((0 : ℤ)-2) := by positivity
    exact (ne_of_gt hp) heq.symm
  let a : Instance (s^2) := ⟨2*T+2, by omega, F, hF.1, hF.2.1, hF.2.2.1,
    0, hF.2.2.2.2.2, FocusedLower.historyX s V ⟨0, by omega⟩, hnz⟩
  have hstep (k : Fin T) : FocusedLower.historyEnergy s V F ⟨k.val+1, by omega⟩ ≤
      (1-1/s) * FocusedLower.historyEnergy s V F ⟨k.val, by omega⟩ := by
    have he := arbitrary_history_energy (s^2) (by nlinarith) a
      (FocusedLower.historyX s V ⟨k.val, by omega⟩)
      (FocusedLower.historyX s V ⟨k.val+1, by omega⟩)
    dsimp only at he
    change F _ - F 0 + _ ≤ (1-1/Real.sqrt (s^2)) * (F _ - F 0 + _) at he
    rw [Real.sqrt_sq hs0.le, ← (hrec k).1, ← (hrec k).2] at he
    simpa [a, FocusedLower.historyEnergy, Nat.add_assoc] using he
  have hgeo (n : ℕ) (hn : n ≤ T) : FocusedLower.historyEnergy s V F ⟨n, by omega⟩ ≤
      (1-1/s)^n * FocusedLower.initialEnergyCap s q := by
    induction n with
    | zero => simpa using hbound.1
    | succ n ih =>
      calc
        _ ≤ (1-1/s) * FocusedLower.historyEnergy s V F ⟨n, by omega⟩ := hstep ⟨n, by omega⟩
        _ ≤ (1-1/s) * ((1-1/s)^n * FocusedLower.initialEnergyCap s q) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hr
        _ = _ := by rw [pow_succ]; ring
  exact hbound.2.trans (hgeo T le_rfl)

/-- The second forward edge in the manuscript's original normalization. -/
theorem edge_zero_two_eq (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (θ : Angle) :
    edge s q 0 2 θ = (s^2-1) *
      ((1-1/s)^2-1 + (2*(1-1/s)*(1-q)/q) * (z q θ).re +
        ((q^2-(1-1/s)^2)/q^2) * ((z q θ)^2).re) := by
  let a : ℝ := 1-1/s
  let w : ℂ := z q θ
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hw : w ≠ 0 := z_ne_zero hq θ
  have hstar : star w ≠ 0 := by simpa using hw
  have hmul : w * star w = (q : ℂ) := z_mul_star q hq.le θ
  have hinv : (star w)⁻¹ = w/(q : ℂ) := by
    apply (eq_div_iff hqC).mpr
    rw [← hmul]
    field_simp
  have hraw : star (nagIterateCoefficient (s : ℂ) w) * (1-star w^2) =
      ((s^2-1 : ℝ) : ℂ) *
        (((a^2-1 : ℝ) : ℂ) + 2*(a : ℂ)*((star w)⁻¹-star w) +
          (star w)^2 - (a : ℂ)^2*((star w)⁻¹)^2) := by
    simp [nagIterateCoefficient, a]
    field_simp [hsC, show (starRingEnd ℂ) w ≠ 0 from hstar]
    ring
  simp only [edge, pow_zero, mul_one]
  change (star (nagIterateCoefficient (s : ℂ) w) * (1-star w^2)).re = _
  rw [hraw, hinv]
  have hstarre (u : ℂ) : (star u).re = u.re := rfl
  simp only [div_pow, ← star_pow, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.add_re, Complex.sub_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, hstarre, zero_mul, mul_zero, sub_zero]
  dsimp [a, w]
  field_simp
  ring

/-- At or above the classical cap, the second forward edge has a uniform bound. -/
theorem edge_zero_two_le (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hq1 : q < 1) (hqa : 1-1/s ≤ q) (θ : Angle) :
    edge s q 0 2 θ ≤
      -(s^2-1)*(1-q)*(Real.sqrt q-(1-1/s))^2/q := by
  let a : ℝ := 1-1/s
  let r : ℝ := Real.sqrt q
  have hs0 : 0 < s := by linarith
  have ha : 0 < a := sub_pos.mpr ((div_lt_one hs0).mpr hs)
  have hK : 0 ≤ s^2-1 := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg q
  have hr2 : r^2 = q := Real.sq_sqrt hq.le
  have hnorm : ‖z q θ‖ = r := by
    have hn := norm_z_sq q hq.le θ
    have hn0 := norm_nonneg (z q θ)
    nlinarith
  have hre : (z q θ).re ≤ r := (Complex.re_le_norm _).trans_eq hnorm
  have hre2 : (z q θ ^ 2).re ≤ q := by
    calc
      _ ≤ ‖z q θ ^ 2‖ := Complex.re_le_norm _
      _ = ‖z q θ‖^2 := norm_pow _ _
      _ = q := norm_z_sq q hq.le θ
  have hfirst : 0 ≤ 2*a*(1-q)/q := by positivity
  have hsecond : 0 ≤ (q^2-a^2)/q^2 := by
    apply div_nonneg _ (sq_nonneg q)
    dsimp [a] at *
    nlinarith
  rw [edge_zero_two_eq s q hs hq θ]
  change (s^2-1)*(a^2-1+2*a*(1-q)/q*(z q θ).re+
      (q^2-a^2)/q^2*(z q θ ^ 2).re) ≤ -(s^2-1)*(1-q)*(r-a)^2/q
  calc
    _ ≤ (s^2-1)*(a^2-1+2*a*(1-q)/q*r+(q^2-a^2)/q^2*q) := by gcongr
    _ = _ := by
      rw [sub_sq r a, hr2]
      field_simp
      ring

/-- The cap follows from the origin lower limit and the second forward star. -/
theorem feasible_factor_le_classical (s q : ℝ) (hs : 1 < s) (h : Feasible s q) : q ≤ 1-1/s := by
  rcases h with ⟨hq, hq1, ν, φ, hlag⟩
  by_contra hbad
  have hqa : 1-1/s ≤ q := (lt_of_not_ge hbad).le
  have hφ : 0 ≤ φ := (allLags_origin_bounds s q hs hq hq1 ν φ hlag).1
  have hden : 0 < 1-q^2 := lag_denominator_pos q hq.le hq1 2 (by omega)
  have hlag2 : 0 ≤ averageEdge s q ν 0 2 :=
    (mul_nonneg hφ hden.le).trans ((le_div_iff₀ hden).mp (hlag 2 (by omega)).2)
  have hi := (continuous_edge s q hs hq 0 2).integrable_of_hasCompactSupport
    (μ := (ν : Measure Angle)) (HasCompactSupport.of_compactSpace _)
  have hb : averageEdge s q ν 0 2 ≤
      -(s^2-1)*(1-q)*(Real.sqrt q-(1-1/s))^2/q := by
    have hm := integral_mono hi
      (integrable_const (-(s^2-1)*(1-q)*(Real.sqrt q-(1-1/s))^2/q))
      (edge_zero_two_le s q hs hq hq1 hqa)
    simpa [averageEdge] using hm
  have hs0 : 0 < s := by linarith
  have ha : 0 < 1-1/s := sub_pos.mpr ((div_lt_one hs0).mpr hs)
  have ha1 : 1-1/s < 1 := by have := one_div_pos.mpr hs0; linarith
  have har : 1-1/s < Real.sqrt q := by
    have hr := Real.sqrt_nonneg q
    have hr2 := Real.sq_sqrt hq.le
    nlinarith
  have hn : -(s^2-1)*(1-q)*(Real.sqrt q-(1-1/s))^2/q < 0 := by
    apply div_neg_of_neg_of_pos _ hq
    have hK : 0 < s^2-1 := by nlinarith
    have hd : 0 < Real.sqrt q-(1-1/s) := sub_pos.mpr har
    have hp : 0 < (s^2-1)*(1-q)*(Real.sqrt q-(1-1/s))^2 := by positivity
    nlinarith
  exact (not_lt_of_ge hlag2) (hb.trans_lt hn)

/-- Compactness uses probability measures, not a finite-support assumption.
The resulting measure is not yet claimed to have finite support. -/
theorem variational_optimum_attained (s : ℝ) (hs : 1 < s) :
    Feasible s (qStar s) ∧ (∀ q : ℝ, Feasible s q → q ≤ qStar s) ∧
      qZero s ≤ qStar s ∧ qStar s ≤ 1-1/s := by
  have hzero := quadratic_factor_feasible s hs
  have hr : 1-1/s < 1 := by
    have hi : 0 < 1/s := one_div_pos.mpr (lt_trans zero_lt_one hs)
    linarith
  let B := Set.Icc (qZero s) (1-1/s)
  let K : Set (B × ProbabilityMeasure Angle) :=
    {p | ∀ γ : Cycle, 0 ≤ cycleMoment s p.1.val γ p.2}
  have hclosed : IsClosed K := by
    simp only [K, Set.ofPred_forall]
    exact isClosed_iInter fun γ ↦ isClosed_le continuous_const
      (continuous_cycleMoment_interval s (qZero s) (1-1/s) hs hzero.1 γ)
  have hne : K.Nonempty := by
    obtain ⟨ν, φ, hφ⟩ := hzero.2.2
    refine ⟨(⟨qZero s, le_rfl, feasible_factor_le_classical s _ hs hzero⟩, ν), ?_⟩
    intro γ
    exact allLags_nonnegative_cycles s _ hs hzero.1 hzero.2.1 ν φ hφ γ
  obtain ⟨p, hp, hmax⟩ := hclosed.isCompact.exists_isMaxOn hne
    (continuous_subtype_val.comp continuous_fst).continuousOn
  have hp0 : 0 < p.1.val := hzero.1.trans_le p.1.property.1
  have hp1 : p.1.val < 1 := p.1.property.2.trans_lt hr
  have hpf : Feasible s p.1.val := ⟨hp0, hp1, p.2,
    (all_cycles_iff_all_lags s _ hs hp0 hp1 p.2).mp (fun n v ↦ hp ⟨n, v⟩)⟩
  have hupper (q : ℝ) (hq : Feasible s q) : q ≤ p.1.val := by
    by_cases hlo : qZero s ≤ q
    · have hcap := feasible_factor_le_classical s q hs hq
      obtain ⟨hq0, hq1, ν, φ, hφ⟩ := hq
      apply (isMaxOn_iff.mp hmax) (⟨⟨q, hlo, hcap⟩, ν⟩ : B × ProbabilityMeasure Angle)
      intro γ
      exact allLags_nonnegative_cycles s q hs hq0 hq1 ν φ hφ γ
    · exact (le_of_not_ge hlo).trans p.1.property.1
  have heq : qStar s = p.1.val := by
    apply le_antisymm _ (feasible_le_qStar s _ hs hpf)
    rw [qStar, ite_eq_right (ne_of_gt hs)]
    exact csSup_le ⟨qZero s, hzero⟩ hupper
  refine ⟨?_, fun q hq ↦ feasible_le_qStar s q hs hq, qZero_le_qStar s hs, ?_⟩
  · rwa [heq]
  · rw [heq]
    exact p.1.property.2

end NAGRelative

end

end Lemmata.NesterovExactRate
