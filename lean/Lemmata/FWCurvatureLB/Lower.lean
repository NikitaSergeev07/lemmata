module

public import Lemmata.FWCurvatureLB.Rate
public import Lemmata.FWCurvatureLB.ThreeTrack

@[expose] public section

/-!
# Theorems 4 and 5 for `p ≥ 3`

Theorem 4 combines the tracking of the slow regime, the feasibility of the slow start and the rate.
Theorem 5 transfers it through the power transform: the runs for `g = μ^{-1/θ} f^{1/(2θ)}` are the
runs for `f`, and `g(x_T) T^{p/(2θ(p-1))} = μ^{-1/θ} (f(x_T) T^{p/(p-1)})^{1/(2θ)}`.
-/

namespace Lemmata.FWCurvatureLB

open Filter Topology

variable {p : ℝ}

theorem lbConst_pos (hp : 1 < p) : 0 < lbConst p := by
  unfold lbConst
  have : 0 < p / (4 * (p - 1)) := div_pos (by linarith) (by linarith)
  have : 0 < (p / (4 * (p - 1))) ^ (p / (p - 1)) := Real.rpow_pos_of_pos this _
  have : 0 < (p + 1) / p := div_pos (by linarith) (by linarith)
  positivity

theorem hebConst_eq (hp : 1 < p) {μ θ : ℝ} (hθ : 0 < θ) :
    μ ^ (-1 / θ) * lbConst p ^ (1 / (2 * θ)) = hebConst p μ θ := by
  have hA : 0 < (p + 1) / p := div_pos (by linarith) (by linarith)
  have hB : 0 < p / (4 * (p - 1)) := div_pos (by linarith) (by linarith)
  unfold lbConst hebConst
  rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hB _).le, ← Real.rpow_natCast,
    ← Real.rpow_mul hA.le, ← Real.rpow_mul hB.le]
  have e1 : ((2 : ℕ) : ℝ) * (1 / (2 * θ)) = 1 / θ := by
    push_cast
    field_simp
  have e2 : p / (p - 1) * (1 / (2 * θ)) = p / (2 * θ * (p - 1)) := by
    have : p - 1 ≠ 0 := by linarith
    field_simp
  rw [e1, e2]
  ring

namespace Proof

theorem lower_bound : LowerBound := by
  intro n p hp
  have hp1 : 1 < p := by linarith
  obtain ⟨uT, huT, htrack⟩ := tracking_ge hp n
  obtain ⟨uF, huF, hfeas⟩ := slow_start_feasible n p hp1
  refine ⟨min uT uF, lt_min huT huF, fun u₀ hu₀ => ⟨?_, fun x v γ hrun hx0 => ?_⟩⟩
  · exact (hfeas u₀ ⟨hu₀.1, hu₀.2.trans (min_le_right _ _)⟩).le
  · obtain ⟨uu, yy, hpos, hypos, hh, hdec, hu, hy⟩ :=
      htrack u₀ ⟨hu₀.1, hu₀.2.trans (min_le_left _ _)⟩ x v γ hrun hx0
    have he1 : projObj n (e1 n) = 0 := by simp [projObj]
    have hlim := rate_of_tracking (h := fun t => projObj n (x t)) hp1 hpos hypos hh hdec hu hy
    simp only [he1, sub_zero]
    refine ⟨hlim, omega_of_tendsto (fun T _ => ?_) (lbConst_pos hp1) hlim⟩
    rw [hh T]
    have := Real.rpow_nonneg (hpos T).le (2 * ((p - 1) / p))
    have := hpos T
    positivity

theorem heb_lower_bound : HEBLowerBound := by
  intro n p μ θ hp hμ hθ hθ2
  have hp1 : 1 < p := by linarith
  obtain ⟨u₁, hu₁, hLB⟩ := lower_bound n p hp
  refine ⟨u₁, hu₁, fun u₀ hu₀ => ⟨(hLB u₀ hu₀).1, fun x v γ hrun hx0 => ?_⟩⟩
  have hrun' := (power_extension n μ θ hμ hθ hθ2 _ x v γ).mpr hrun
  obtain ⟨hlim, c, hc, hΩ⟩ := (hLB u₀ hu₀).2 x v γ hrun' hx0
  have he1 : projObj n (e1 n) = 0 := by simp [projObj]
  have hge1 : hebObj μ θ n (e1 n) = 0 := by
    rw [hebObj_eq hθ, he1, Real.zero_rpow (by positivity), mul_zero]
  have hf0 : ∀ z, 0 ≤ projObj n z := fun z => by unfold projObj; positivity
  have hr : 0 < 1 / (2 * θ) := by positivity
  simp only [he1, sub_zero] at hlim hΩ
  simp only [hge1, sub_zero]
  constructor
  · have h1 := (hlim.rpow_const (p := 1 / (2 * θ)) (Or.inr hr.le)).const_mul (μ ^ (-1 / θ))
    rw [hebConst_eq hp1 hθ] at h1
    refine h1.congr' (Eventually.of_forall fun T => ?_)
    simp only
    rw [hebObj_eq hθ, Real.mul_rpow (hf0 _) (Real.rpow_nonneg (Nat.cast_nonneg T) _),
      ← Real.rpow_mul (Nat.cast_nonneg T)]
    have e : p / (p - 1) * (1 / (2 * θ)) = p / (2 * θ * (p - 1)) := by
      have : p - 1 ≠ 0 := by linarith
      field_simp
    rw [e]
    ring
  · refine ⟨μ ^ (-1 / θ) * c ^ (1 / (2 * θ)), by positivity, fun T hT => ?_⟩
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    have h1 := hΩ T hT
    have h2 := Real.rpow_le_rpow (by positivity) h1 hr.le
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hT0.le _), ← Real.rpow_mul hT0.le] at h2
    have e : -(p / (p - 1)) * (1 / (2 * θ)) = -(p / (2 * θ * (p - 1))) := by
      have : p - 1 ≠ 0 := by linarith
      field_simp
    rw [e] at h2
    rw [hebObj_eq hθ, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hμ.le _)

end Proof

end Lemmata.FWCurvatureLB
