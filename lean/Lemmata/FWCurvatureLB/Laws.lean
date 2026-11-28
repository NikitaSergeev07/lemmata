module

public import Lemmata.FWCurvatureLB.Lower

@[expose] public section

/-!
# Propositions 13 and 14 for `p ≥ 3`

Proposition 13 restates the invariance of the slow regime. For Proposition 14, with
`h = r² = u²(1 + y² u^κ)` and `h' = h(1 - δ)`, `δ = u^κ R`,
`(1 - r'/r)/r^κ = R/((1 + √(1 - δ))(1 + y² u^κ)^α)`, which tends to `R₀/2 = 2 C_p²`.
-/

namespace Lemmata.FWCurvatureLB

open Filter Topology

variable {p : ℝ}

theorem R0_eq (hp : 1 < p) :
    (cP p ^ conj p * ((p - 1) / p) + 1) ^ 2 / cP p ^ (2 * conj p - 2) = 4 * cP p ^ 2 := by
  have ha : 0 < (p - 1) / p := div_pos (by linarith) (by linarith)
  have h1 := psiRate_eq hp
  unfold psiRate at h1
  have hc2 : cP p ^ 2 = (p / (p + 1)) ^ (2 * ((p - 1) / p)) := by
    unfold cP
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← alpha_eq hp]
    push_cast
    ring_nf
  rw [hc2]
  have : (p - 1) / p ≠ 0 := ha.ne'
  have h2 := mul_left_cancel₀ this (h1.trans (by ring : 4 * ((p - 1) / p) *
    (p / (p + 1)) ^ (2 * ((p - 1) / p)) = (p - 1) / p * (4 * (p / (p + 1)) ^ (2 * ((p - 1) / p)))))
  exact h2

namespace Proof

theorem slow_tracking : SlowTracking := by
  intro n p hp
  rcases hp.lt_or_eq with hp | hp
  swap
  · subst hp
    obtain ⟨u₁, hu₁, hS⟩ := start3_exists
    refine ⟨u₁, hu₁, fun u₀ hu₀ x v γ hrun hx0 => ?_⟩
    obtain ⟨u₃, K, u₅, S⟩ := hS u₀ hu₀
    have hinv := S.inv hrun hx0
    refine ⟨fun t => ⟨?_, ?_, (hinv t).2.2.2.1⟩, S.u_lim hrun hx0, S.y_lim hrun hx0⟩
    · rw [(hinv t).1]
      intro i hi
      have h0 : i ≠ 0 := by
        intro h
        rw [h] at hi
        simp at hi
      have h1 : i ≠ 1 := by
        intro h
        rw [h] at hi
        simp at hi
      simp [e1_apply, e2_apply, h0, h1]
    · have := (hinv t).2.1
      unfold uOf at this
      linarith
  obtain ⟨δ, u₂, R⟩ := regime_exists hp
  refine ⟨min u₂ (δ / (|dP p| + 1)), lt_min R.u₂pos (by have := R.δpos; positivity),
    fun u₀ hu₀ x v γ hrun hx0 => ?_⟩
  have hu₀2 : u₀ ≤ u₂ := hu₀.2.trans (min_le_left _ _)
  have hu₀s : u₀ ≤ δ / (|dP p| + 1) := hu₀.2.trans (min_le_right _ _)
  have hinv := regime_inv R hu₀.1 hu₀2 hu₀s hrun hx0
  refine ⟨fun t => ⟨?_, ?_, (hinv t).2.2.2.1⟩, regime_u_lim R hu₀.1 hu₀2 hu₀s hrun hx0,
    regime_y_lim R hu₀.1 hu₀2 hu₀s hrun hx0⟩
  · rw [(hinv t).1]
    intro i hi
    have h0 : i ≠ 0 := by
      intro h
      rw [h] at hi
      simp at hi
    have h1 : i ≠ 1 := by
      intro h
      rw [h] at hi
      simp at hi
    simp [e1_apply, e2_apply, h0, h1]
  · have := (hinv t).2.1
    unfold uOf at this
    linarith

theorem contraction_law : ContractionLaw := by
  intro n p hp
  have hp1 : 1 < p := by linarith
  obtain ⟨uT, huT, htrack⟩ := tracking_ge hp n
  refine ⟨uT, huT, fun u₀ hu₀ x v γ hrun hx0 => ?_⟩
  obtain ⟨uu, yy, hpos, hypos, hh, hdec, hu, hy⟩ := htrack u₀ hu₀ x v γ hrun hx0
  set a := (p - 1) / p with ha
  have ha0 : 0 < a := div_pos (by linarith) (by linarith)
  have hS : SeqHyp uu yy (cP p) := ⟨hpos, hu, hypos, hy, cP_pos hp1⟩
  have hB : ∀ t, 0 < 1 + yy t ^ 2 * uu t ^ (2 * a) := fun t => by
    have := Real.rpow_nonneg (hpos t).le (2 * a)
    positivity
  have hH : ∀ t, 0 < projObj n (x t) := fun t => by
    rw [hh]
    exact mul_pos (pow_pos (hpos t) 2) (hB t)
  have hratio : ∀ t, 0 < ratio p (uu t) (yy t) := fun t => by
    unfold ratio
    have := nN_ge_one hp1 (hpos t) (hypos t)
    have := dDen_pos hp1 (hpos t) (hypos t)
    have := hB t
    positivity
  set δ : ℕ → ℝ := fun t => uu t ^ (2 * a) * ratio p (uu t) (yy t) with hδdef
  have hδ1 : ∀ t, 0 < 1 - δ t := by
    intro t
    have h1 := hH (t + 1)
    rw [hdec t] at h1
    exact pos_of_mul_pos_right h1 (hH t).le
  have hnorm : ∀ t, ‖x t - e1 n‖ = Real.sqrt (projObj n (x t)) := fun t => by
    unfold projObj
    rw [Real.sqrt_sq (norm_nonneg _)]
  -- the expression in closed form
  have hexpr : ∀ t, (1 - ‖x (t + 1) - e1 n‖ / ‖x t - e1 n‖) / ‖x t - e1 n‖ ^ (2 * a) =
      ratio p (uu t) (yy t) /
        ((1 + Real.sqrt (1 - δ t)) * (1 + yy t ^ 2 * uu t ^ (2 * a)) ^ a) := by
    intro t
    have hHt := hH t
    have hs := Real.sqrt_nonneg (1 - δ t)
    have hsq : Real.sqrt (1 - δ t) * Real.sqrt (1 - δ t) = 1 - δ t :=
      Real.mul_self_sqrt (hδ1 t).le
    have h1 : ‖x (t + 1) - e1 n‖ / ‖x t - e1 n‖ = Real.sqrt (1 - δ t) := by
      rw [hnorm, hnorm, hdec t, Real.sqrt_mul hHt.le]
      have : 0 < Real.sqrt (projObj n (x t)) := Real.sqrt_pos.mpr hHt
      field_simp
      rfl
    have h2 : ‖x t - e1 n‖ ^ (2 * a) = uu t ^ (2 * a) * (1 + yy t ^ 2 * uu t ^ (2 * a)) ^ a := by
      rw [hnorm, Real.sqrt_eq_rpow, ← Real.rpow_mul hHt.le, hh t,
        show 1 / 2 * (2 * a) = a by ring, Real.mul_rpow (pow_pos (hpos t) 2).le (hB t).le,
        ← Real.rpow_natCast, ← Real.rpow_mul (hpos t).le]
      push_cast
      ring_nf
    have h3 : 1 - Real.sqrt (1 - δ t) = δ t / (1 + Real.sqrt (1 - δ t)) := by
      field_simp
      nlinarith
    rw [h1, h2, h3]
    have hup : 0 < uu t ^ (2 * a) := Real.rpow_pos_of_pos (hpos t) _
    have hBa : 0 < (1 + yy t ^ 2 * uu t ^ (2 * a)) ^ a := Real.rpow_pos_of_pos (hB t) _
    simp only [hδdef]
    field_simp
  -- the limits
  have hR := hS.ratio_lim hp1
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa using (hS.ur (kappa_pos hp1)).mul hR
  have hsqrt : Tendsto (fun t => 1 + Real.sqrt (1 - δ t)) atTop (𝓝 2) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hδlim).sqrt
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using (tendsto_const_nhds (x := (1 : ℝ))).add this
  have hA : Tendsto (fun t => (1 + yy t ^ 2 * uu t ^ (2 * a)) ^ a) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t => 1 + yy t ^ 2 * uu t ^ (2 * a)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((hy.pow 2).mul (hS.ur (kappa_pos hp1)))
    simpa using h1.rpow_const (p := a) (Or.inl one_ne_zero)
  have := tendsto_div' hR (hsqrt.mul hA) (by norm_num)
  rw [R0_eq hp1, show 4 * cP p ^ 2 / (2 * 1) = 2 * cP p ^ 2 by ring] at this
  exact this.congr' (Eventually.of_forall fun t => (hexpr t).symm)

end Proof

end Lemmata.FWCurvatureLB
