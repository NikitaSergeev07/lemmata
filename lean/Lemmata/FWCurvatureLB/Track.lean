module

public import Lemmata.FWCurvatureLB.Interval

@[expose] public section

/-!
# Tracking the slow regime for `p > 3`

Started at the slow initialization with small `u₀`, every iterate has the form
`(1 - u_t) e₁ + w_t e₂` with `u_t > 0`, `w_t ≠ 0` and scaled variable `y_t = |w_t|/u_t^{1+α}` in
the invariant interval `J`: on `J` and for small `u`, the scaled one-step map is within `(1 - λ)δ`
of the contraction `F`. The decrement `u_t - u_{t+1} = u_t η_t` is at least a multiple of
`u_t^{1+κ}`, so `u_t → 0`, and then `y_t → C_p` because the perturbation of `F` vanishes. One step
multiplies `h = u² + w²` by `1 - u^κ N²/((1 + y² u^κ) D)`.
-/

namespace Lemmata.FWCurvatureLB

open Filter Topology

variable {p : ℝ}

theorem pt_apply0 {n : ℕ} (u w : ℝ) : ((1 - u) • e1 n + w • e2 n) 0 = 1 - u := by
  simp [e1_apply, e2_apply]

theorem pt_apply1 {n : ℕ} (u w : ℝ) : ((1 - u) • e1 n + w • e2 n) 1 = w := by
  simp [e1_apply, e2_apply]

theorem nN_ge_one (hp : 1 < p) {u y : ℝ} (hu : 0 < u) (hy : 0 < y) : 1 ≤ nN p u y := by
  have hz : 0 < y ^ conj p := Real.rpow_pos_of_pos hy _
  have ha : 0 < y ^ conj p * u := mul_pos hz hu
  have hg : 0 ≤ gTwo p (y ^ conj p * u) := by
    unfold gTwo
    apply div_nonneg _ ha.le
    have : 1 ≤ (1 + y ^ conj p * u) ^ ((p - 1) / p) :=
      Real.one_le_rpow (by linarith) (div_nonneg (by linarith) (by linarith))
    linarith
  unfold nN
  have : 0 ≤ y ^ 2 * u ^ (2 * ((p - 1) / p)) := by positivity
  nlinarith

/-- The next point in the scaled variables. -/
theorem next_scaled (hp : 1 < p) {u y w : ℝ} (hu : 0 < u) (hy : 0 < y)
    (hw : |w| = y * u ^ (1 + (p - 1) / p)) (hD : 0 < dD p u y) (hη : eta p u y < 1) :
    u - gammaStar p u w * dOne p u w = u * (1 - eta p u y) ∧
    |w + gammaStar p u w * dTwo p u w| =
      phiMap p u y * (u * (1 - eta p u y)) ^ (1 + (p - 1) / p) := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, abs_zero] at hw
    have : 0 < y * u ^ (1 + (p - 1) / p) := by positivity
    linarith
  have hγ := gammaStar_scaled hp hu hy hw
  have hd1 := dOne_scaled hp hu hy hw
  have h1 : u - gammaStar p u w * dOne p u w = u * (1 - eta p u y) := by
    rw [hγ, hd1]
    unfold eta
    ring
  refine ⟨h1, ?_⟩
  obtain ⟨hP, hu', hw', -⟩ := Proof.ratio_identity p hp u w hu hw0
  have hden := denom_pos hp hu w
  have hB : 0 < bB p u y := Real.rpow_pos_of_pos (by positivity) _
  have hE : 0 ≤ eE p u y := by unfold eE; positivity
  have hd2 := abs_dTwo_scaled hp hu hy hw
  have hd2pos : 0 < |dTwo p u w| := by
    rw [hd2]
    have : 0 < y ^ (conj p - 1) := Real.rpow_pos_of_pos hy _
    have : 0 < u ^ (1 / p) := Real.rpow_pos_of_pos hu _
    positivity
  have key : |w + gammaStar p u w * dTwo p u w| =
      (u - gammaStar p u w * dOne p u w) * |dOne p u w| / |dTwo p u w| := by
    rw [hw', hu']
    field_simp
  have hη0 : 0 < 1 - eta p u y := by linarith
  rw [key, h1, hd1, abs_of_pos (by positivity), hd2]
  unfold phiMap
  have hsplit : u ^ (1 / p) * u ^ ((p - 1) / p) = u := by
    rw [← Real.rpow_add hu]
    have : p ≠ 0 := by linarith
    rw [show 1 / p + (p - 1) / p = 1 by field_simp; ring, Real.rpow_one]
  rw [Real.rpow_add (by positivity), Real.rpow_one, Real.mul_rpow hu.le hη0.le]
  have hy1 : 0 < y ^ (conj p - 1) := Real.rpow_pos_of_pos hy _
  have hup : 0 < u ^ (1 / p) := Real.rpow_pos_of_pos hu _
  have hua : 0 < u ^ ((p - 1) / p) := Real.rpow_pos_of_pos hu _
  have hηa : 0 < (1 - eta p u y) ^ ((p - 1) / p) := Real.rpow_pos_of_pos hη0 _
  field_simp
  exact hsplit.symm

/-- One step multiplies `h = u² + w²` by `1 - u^κ ratio`. -/
theorem decrease_scaled (hp : 1 < p) {u y w : ℝ} (hu : 0 < u) (hy : 0 < y)
    (hw : |w| = y * u ^ (1 + (p - 1) / p)) :
    (u - gammaStar p u w * dOne p u w) ^ 2 + (w + gammaStar p u w * dTwo p u w) ^ 2 =
      (u ^ 2 + w ^ 2) * (1 - u ^ (2 * ((p - 1) / p)) * ratio p u y) := by
  have hden := denom_pos hp hu w
  have hnum := numer_identity hp hu w
  have hD := dDen_pos hp hu hy
  -- `u'² + w'² = h - num²/den`
  have h1 : (u - gammaStar p u w * dOne p u w) ^ 2 + (w + gammaStar p u w * dTwo p u w) ^ 2 =
      (u ^ 2 + w ^ 2) - (mQ p u w - u + u ^ 2 + w ^ 2) ^ 2 /
        (dOne p u w ^ 2 + dTwo p u w ^ 2) := by
    unfold gammaStar
    rw [← hnum]
    field_simp
    ring
  rw [h1, numer_scaled hp hu hy hw, denom_scaled hp hu hy hw]
  have hw2 : w ^ 2 = u ^ 2 * (y ^ 2 * u ^ (2 * ((p - 1) / p))) := by
    rw [← sq_abs, hw, mul_pow, ← Real.rpow_natCast (u ^ (1 + (p - 1) / p)),
      ← Real.rpow_mul hu.le]
    rw [show (1 + (p - 1) / p) * ((2 : ℕ) : ℝ) = 2 + 2 * ((p - 1) / p) by push_cast; ring,
      Real.rpow_add hu, Real.rpow_two]
    ring
  have h4 : u ^ (2 : ℕ) * u ^ (2 : ℕ) = u ^ (2 / p) * (u ^ (2 : ℕ) * u ^ (2 * ((p - 1) / p))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hu, ← Real.rpow_add hu, ← Real.rpow_add hu]
    have : p ≠ 0 := by linarith
    congr 1
    push_cast
    field_simp
    ring
  rw [hw2]
  unfold ratio
  have hpos : 0 < 1 + y ^ 2 * u ^ (2 * ((p - 1) / p)) := by positivity
  have hup : 0 < u ^ (2 / p) := Real.rpow_pos_of_pos hu _
  field_simp
  have h5 : u ^ 2 = u ^ (2 / p) * u ^ (2 * (p - 1) / p) := by
    rw [← Real.rpow_add hu]
    have : p ≠ 0 := by linarith
    rw [show 2 / p + 2 * (p - 1) / p = 2 by field_simp; ring]
    norm_num
  rw [h5]
  ring

end Lemmata.FWCurvatureLB
