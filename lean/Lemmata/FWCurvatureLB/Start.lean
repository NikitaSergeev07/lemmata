module

public import Lemmata.FWCurvatureLB.Dynamics

@[expose] public section

/-!
# The slow start is feasible (Lemma 11)

For `u ∈ (0, 1]`, `(1 - u)^p ≤ 1 - u`, and the second coordinate contributes
`|C_p + D_p u|^p u^{2p-1} ≤ K u · u^{2p-2}`, which is less than `u` once `u^{2p-2} < 1/(2(K + 1))`.
-/

namespace Lemmata.FWCurvatureLB

theorem slowStart_apply (p : ℝ) (n : ℕ) (u : ℝ) (i : Fin (n + 2)) :
    slowStart p n u i = (if i = 0 then 1 - u else 0) +
      (if i = 1 then (cP p + dP p * u) * u ^ (1 + (p - 1) / p) else 0) := by
  simp [slowStart, e1_apply, e2_apply]

namespace Proof

theorem slow_start_feasible : SlowStartFeasible := by
  intro n p hp
  have hp0 : 0 < p := by linarith
  have hr : 0 < 2 * p - 2 := by linarith
  set K := (|cP p| + |dP p|) ^ p with hK
  have hK0 : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  set uF := min (1 / 2) ((1 / (2 * (K + 1))) ^ (1 / (2 * p - 2))) with huF
  have huF0 : 0 < uF := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨uF, huF0, fun u hu => ?_⟩
  obtain ⟨hu0, huF⟩ := hu
  have hu1 : u ≤ 1 / 2 := huF.trans (min_le_left _ _)
  -- the sum has two terms
  have hsum : ∑ i, |slowStart p n u i| ^ p = (1 - u) ^ p +
      |(cP p + dP p * u) * u ^ (1 + (p - 1) / p)| ^ p := by
    rw [Finset.sum_eq_add_of_mem (0 : Fin (n + 2)) 1 (Finset.mem_univ _) (Finset.mem_univ _)
      (by simp)]
    · rw [slowStart_apply, slowStart_apply]
      simp only [ite_true, show (1 : Fin (n + 2)) ≠ 0 by simp,
        show (0 : Fin (n + 2)) ≠ 1 by simp, ite_false, add_zero, zero_add]
      rw [abs_of_nonneg (by linarith)]
    · intro i _ hi
      rw [slowStart_apply]
      simp [hi.1, hi.2, Real.zero_rpow hp0.ne']
  rw [hsum]
  -- `(1 - u)^p ≤ 1 - u`
  have h1 : (1 - u) ^ p ≤ 1 - u := by
    have := Real.rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1 - u) (by linarith) hp.le
    rwa [Real.rpow_one] at this
  -- the second coordinate
  have hcoef : |cP p + dP p * u| ≤ |cP p| + |dP p| := by
    calc |cP p + dP p * u| ≤ |cP p| + |dP p * u| := abs_add_le _ _
      _ = |cP p| + |dP p| * u := by rw [abs_mul, abs_of_pos hu0]
      _ ≤ |cP p| + |dP p| := by nlinarith [abs_nonneg (dP p)]
  have hpow : (u ^ (1 + (p - 1) / p)) ^ p = u ^ (2 * p - 2) * u := by
    rw [← Real.rpow_mul hu0.le, ← Real.rpow_add_one hu0.ne']
    congr 1
    field_simp
    ring
  have h2 : |(cP p + dP p * u) * u ^ (1 + (p - 1) / p)| ^ p ≤ K * (u ^ (2 * p - 2) * u) := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _), Real.mul_rpow (abs_nonneg _)
      (Real.rpow_nonneg hu0.le _), hpow, hK]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hcoef hp0.le)
      (by positivity)
  have h3 : u ^ (2 * p - 2) ≤ 1 / (2 * (K + 1)) := by
    calc u ^ (2 * p - 2) ≤ uF ^ (2 * p - 2) := Real.rpow_le_rpow hu0.le huF hr.le
      _ ≤ ((1 / (2 * (K + 1))) ^ (1 / (2 * p - 2))) ^ (2 * p - 2) :=
          Real.rpow_le_rpow huF0.le (min_le_right _ _) hr.le
      _ = 1 / (2 * (K + 1)) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
  have h4 : K * u ^ (2 * p - 2) < 1 := by
    calc K * u ^ (2 * p - 2) ≤ K * (1 / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h3 hK0
      _ < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]
          linarith
  nlinarith

end Proof

end Lemmata.FWCurvatureLB
