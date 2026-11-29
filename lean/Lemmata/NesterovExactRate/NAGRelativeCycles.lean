module

public import Lemmata.NesterovExactRate.NAGRelativeCycleSlice

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Actual all-lag spectral algebra. Geometric potentials and finite cycles use
the frozen edge definition and the same probability measure. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace NAGRelative

theorem norm_z_sq (q : ℝ) (hq : 0 ≤ q) (θ : Angle) : ‖z q θ‖ ^ 2 = q := by
  simp [z, Complex.norm_exp, Complex.mul_re, Real.sq_sqrt hq,
    Real.norm_of_nonneg (Real.sqrt_nonneg q)]

theorem z_mul_star (q : ℝ) (hq : 0 ≤ q) (θ : Angle) :
    z q θ * star (z q θ) = (q : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, norm_z_sq q hq θ]

theorem edge_shift (s q : ℝ) (hq : 0 ≤ q) (i j k : ℕ) (θ : Angle) :
    edge s q (i + k) (j + k) θ = q ^ k * edge s q i j θ := by
  have he : star (nagIterateCoefficient (s : ℂ) (z q θ)) * z q θ ^ (i + k) *
      (star (z q θ) ^ (i + k) - star (z q θ) ^ (j + k)) =
      (z q θ * star (z q θ)) ^ k *
        (star (nagIterateCoefficient (s : ℂ) (z q θ)) * z q θ ^ i *
          (star (z q θ) ^ i - star (z q θ) ^ j)) := by
    simp only [pow_add, mul_pow]
    ring
  unfold edge
  rw [he, z_mul_star q hq θ, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem averageEdge_shift (s q : ℝ) (hq : 0 ≤ q) (ν : ProbabilityMeasure Angle)
    (i j k : ℕ) : averageEdge s q ν (i + k) (j + k) = q ^ k * averageEdge s q ν i j := by
  simp only [averageEdge, edge_shift s q hq]
  exact integral_const_mul _ _

@[simp] theorem averageEdge_self (s q : ℝ) (ν : ProbabilityMeasure Angle) (i : ℕ) :
    averageEdge s q ν i i = 0 := by simp [averageEdge, edge]

theorem lag_denominator_pos (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (t : ℕ) (ht : 1 ≤ t) :
    0 < 1 - q ^ t := sub_pos.mpr (pow_lt_one₀ hq hq1 (by omega))

/-- All lag inequalities are exactly the complete geometric-potential inequalities,
not just a finite subset or one orientation. -/
theorem allLags_iff_geometric_potential (s q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (ν : ProbabilityMeasure Angle) (φ : ℝ) :
    allLags s q ν φ ↔ ∀ i j : ℕ, φ * q ^ i - φ * q ^ j ≤ averageEdge s q ν i j := by
  constructor
  · intro h i j
    rcases le_total i j with hij | hji
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
      by_cases ht : t = 0
      · simp [ht]
      have hdiv := (le_div_iff₀ (lag_denominator_pos q hq hq1 t (by omega))).mp (h t (by omega)).2
      calc
        φ * q ^ i - φ * q ^ (i + t) = q ^ i * (φ * (1 - q ^ t)) := by rw [pow_add]; ring
        _ ≤ q ^ i * averageEdge s q ν 0 t := mul_le_mul_of_nonneg_left hdiv (pow_nonneg hq _)
        _ = averageEdge s q ν i (i + t) := by
          simpa only [zero_add, Nat.add_comm] using (averageEdge_shift s q hq ν 0 t i).symm
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hji
      by_cases ht : t = 0
      · simp [ht]
      have hdiv := (div_le_iff₀ (lag_denominator_pos q hq hq1 t (by omega))).mp (h t (by omega)).1
      have hh : -(φ * (1 - q ^ t)) ≤ averageEdge s q ν t 0 := by linarith
      calc
        φ * q ^ (j + t) - φ * q ^ j = q ^ j * (-(φ * (1 - q ^ t))) := by rw [pow_add]; ring
        _ ≤ q ^ j * averageEdge s q ν t 0 := mul_le_mul_of_nonneg_left hh (pow_nonneg hq _)
        _ = averageEdge s q ν (j + t) j := by
          simpa only [zero_add, Nat.add_comm] using (averageEdge_shift s q hq ν t 0 j).symm
  · intro h t ht
    have h0t := h 0 t
    have ht0 := h t 0
    simp only [pow_zero, mul_one] at h0t ht0
    constructor
    · apply (div_le_iff₀ (lag_denominator_pos q hq hq1 t ht)).mpr
      nlinarith
    · apply (le_div_iff₀ (lag_denominator_pos q hq hq1 t ht)).mpr
      nlinarith

theorem cycleMoment_eq_sum_averageEdge (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (ν : ProbabilityMeasure Angle) (γ : Cycle) :
    cycleMoment s q γ ν = ∑ k : Fin (γ.1 + 1), averageEdge s q ν (γ.2 k) (γ.2 (k + 1)) := by
  unfold cycleMoment cycleCost averageEdge
  exact integral_finsetSum _ (fun k _ ↦ (continuous_edge s q hs hq _ _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

/-- Every finite closed walk, including repeated vertices and self-loops. -/
theorem allLags_nonnegative_cycles (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (hq1 : q < 1)
    (ν : ProbabilityMeasure Angle) (φ : ℝ) (h : allLags s q ν φ) (γ : Cycle) :
    0 ≤ cycleMoment s q γ ν := by
  have hp := (allLags_iff_geometric_potential s q hq.le hq1 ν φ).mp h
  have hsum : (∑ k : Fin (γ.1 + 1), (φ * q ^ (γ.2 k) - φ * q ^ (γ.2 (k + 1)))) = 0 := by
    rw [Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    symm
    exact Fintype.sum_equiv (Equiv.addRight (1 : Fin (γ.1 + 1))) _ _ (fun k ↦ rfl)
  rw [cycleMoment_eq_sum_averageEdge s q hs hq ν γ, ← hsum]
  exact Finset.sum_le_sum (fun k _ ↦ hp _ _)

/-- At the critical quadratic factor, the θ=0 iterate coefficient is exactly zero. -/
theorem quadratic_factor_feasible (s : ℝ) (hs : 1 < s) : Feasible s (qZero s) := by
  have hs0 : 0 < s := by linarith
  have hr : 0 < 1 - 1 / s := sub_pos.mpr ((div_lt_one hs0).mpr hs)
  have hr1 : 1 - 1 / s < 1 := by
    have : 0 < 1 / s := by positivity
    linarith
  have hq : 0 < qZero s := sq_pos_of_pos hr
  have hq1 : qZero s < 1 := by unfold qZero; nlinarith
  let θ0 : Angle := ⟨0, le_rfl, Real.pi_pos.le⟩
  have hz : z (qZero s) θ0 = ((1 - 1 / s : ℝ) : ℂ) := by
    simp only [z, qZero, Real.sqrt_sq hr.le, θ0, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one]
  have hd : nagIterateCoefficient (s : ℂ) (z (qZero s) θ0) = 0 := by
    rw [hz]
    have hlin : (s : ℂ) * ((1 - 1 / s : ℝ) : ℂ) - ((s : ℂ) - 1) = 0 := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hs0)]
      ring
    simp only [nagIterateCoefficient, hlin, zero_pow (by decide : 2 ≠ 0),
      mul_zero, neg_zero, zero_div]
  refine ⟨hq, hq1, diracProbability θ0, 0, ?_⟩
  intro t ht
  simp [averageEdge, diracProbability, edge, hd]

/-- The independent variational set is nonempty and bounded above; no rate equality is used. -/
theorem feasible_le_qStar (s q : ℝ) (hs : 1 < s) (h : Feasible s q) : q ≤ qStar s := by
  rw [qStar, ite_eq_right (ne_of_gt hs)]
  apply le_csSup
  · exact ⟨1, fun r hr ↦ hr.2.1.le⟩
  · exact h

theorem qZero_le_qStar (s : ℝ) (hs : 1 < s) : qZero s ≤ qStar s :=
  feasible_le_qStar s _ hs (quadratic_factor_feasible s hs)

theorem strict_trial_not_feasible (s q : ℝ) (hs : 1 < s) (hq : qStar s < q) :
    ¬ Feasible s q := fun h ↦ (not_lt_of_ge (feasible_le_qStar s q hs h)) hq

end NAGRelative

end

end Lemmata.NesterovExactRate
