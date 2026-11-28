module

public import Lemmata.FWCurvatureLB.Tracking

@[expose] public section

/-!
# The case `p = 3`: exact algebra

For `p = 3` we have `q = 3/2`, `α = 2/3` and `κ = 4/3`, and with `c = (1 + y^{3/2} u)^{1/3}` the
removable singularities disappear: `(1 - (1 + a)^{-1/3})/a = 1/(c(c² + c + 1))` and
`((1 + a)^{2/3} - 1)/a = (c + 1)/(c² + c + 1)` for `a = y^{3/2} u = c³ - 1`. The scaled one-step map
factors as `Φ = Φ₀ R` with `Φ₀ = y^{-1/2} c - y/(c² + c + 1)` and
`R = 1/((1 + E)(1 - η)^{2/3})`, and with `Y = y^{1/2}` the first-order parts are exact:
`Φ₀ - F = u Γᵥ` and `∂_y Φ₀ - F' = u Γ_d`, where `Γᵥ → G(y) = y/3 + y^{5/2}/9` and
`Γ_d → G'(y) = 1/3 + 5 y^{3/2}/18` as `u → 0`.
-/

namespace Lemmata.FWCurvatureLB

open Filter Topology

theorem conj_three : conj 3 = 3 / 2 := by unfold conj; norm_num

/-- `c = (1 + y^{3/2} u)^{1/3}`. -/
noncomputable def c3 (u y : ℝ) : ℝ := (1 + y ^ (3 / 2 : ℝ) * u) ^ (1 / 3 : ℝ)

/-- The main part `Φ₀ = y^{-1/2} c - y/(c² + c + 1)` of the scaled one-step map for `p = 3`. -/
noncomputable def phi0 (u y : ℝ) : ℝ :=
  y ^ (-(1 / 2) : ℝ) * c3 u y - y / (c3 u y ^ 2 + c3 u y + 1)

/-- The correction factor `R = 1/((1 + E)(1 - η)^{2/3})` for `p = 3`. -/
noncomputable def rr3 (u y : ℝ) : ℝ :=
  1 / ((1 + eE 3 u y) * (1 - eta 3 u y) ^ ((3 - 1) / 3 : ℝ))

/-- `Γᵥ = (Φ₀ - F)/u` in terms of `c` and `Y = y^{1/2}`. -/
noncomputable def gamV (c Y : ℝ) : ℝ :=
  Y ^ 2 / (c ^ 2 + c + 1) + Y ^ 5 * (c + 2) / (3 * (c ^ 2 + c + 1) ^ 2)

/-- `Γ_d = (∂_y Φ₀ - F')/u` in terms of `c` and `Y = y^{1/2}`. -/
noncomputable def gamD (c Y : ℝ) : ℝ :=
  -(1 / (2 * (c ^ 2 + c + 1))) + 1 / (2 * c ^ 2) + Y ^ 3 * (c + 2) / (3 * (c ^ 2 + c + 1) ^ 2) +
    Y ^ 3 * (2 * c + 1) / (2 * c ^ 2 * (c ^ 2 + c + 1) ^ 2)

/-- The `y`-derivative of `Φ₀`, in terms of `c`, `Y = y^{1/2}` and `u`. -/
noncomputable def g3 (u c Y : ℝ) : ℝ :=
  -(c / (2 * Y ^ 3)) + u / (2 * c ^ 2) -
    ((c ^ 2 + c + 1) - Y ^ 3 * u * (2 * c + 1) / (2 * c ^ 2)) / (c ^ 2 + c + 1) ^ 2

section Basic

variable {u y : ℝ}

theorem c3_pos (hu : 0 ≤ u) (hy : 0 < y) : 0 < c3 u y := by
  unfold c3
  apply Real.rpow_pos_of_pos
  have := Real.rpow_nonneg hy.le (3 / 2 : ℝ)
  nlinarith

theorem c3_cube (hu : 0 ≤ u) (hy : 0 < y) : c3 u y ^ 3 = 1 + y ^ (3 / 2 : ℝ) * u := by
  unfold c3
  have h : 0 ≤ 1 + y ^ (3 / 2 : ℝ) * u := by
    have := Real.rpow_nonneg hy.le (3 / 2 : ℝ)
    nlinarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

theorem one_le_c3 (hu : 0 ≤ u) (hy : 0 < y) : 1 ≤ c3 u y := by
  unfold c3
  apply Real.one_le_rpow _ (by norm_num)
  have := Real.rpow_nonneg hy.le (3 / 2 : ℝ)
  nlinarith

/-- `y^{1/2}` and its powers. -/
theorem sqrt_pow3 (hy : 0 < y) : (y ^ (1 / 2 : ℝ)) ^ 3 = y ^ (3 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
  norm_num

theorem sqrt_pow2 (hy : 0 < y) : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
  norm_num

theorem rpow_neg_half (hy : 0 < y) : y ^ (-(1 / 2) : ℝ) = 1 / y ^ (1 / 2 : ℝ) := by
  rw [Real.rpow_neg hy.le, inv_eq_one_div]

theorem bB_three (hu : 0 ≤ u) (hy : 0 < y) : bB 3 u y = 1 / c3 u y := by
  unfold bB c3
  rw [conj_three]
  have h : 0 ≤ 1 + y ^ (3 / 2 : ℝ) * u := by
    have := Real.rpow_nonneg hy.le (3 / 2 : ℝ)
    nlinarith
  rw [Real.rpow_neg h, inv_eq_one_div]

theorem gOne_three (hu : 0 < u) (hy : 0 < y) :
    gOne 3 (y ^ conj 3 * u) = 1 / (c3 u y * (c3 u y ^ 2 + c3 u y + 1)) := by
  have hc := c3_pos hu.le hy
  have hcube := c3_cube hu.le hy
  have hc1 : 1 < c3 u y := by
    have h1 := one_le_c3 hu.le hy
    rcases eq_or_lt_of_le h1 with h | h
    · exfalso
      rw [← h] at hcube
      have : 0 < y ^ (3 / 2 : ℝ) * u := mul_pos (Real.rpow_pos_of_pos hy _) hu
      linarith
    · exact h
  unfold gOne
  rw [conj_three]
  have hb : (1 + y ^ (3 / 2 : ℝ) * u) ^ (-(1 / 3) : ℝ) = 1 / c3 u y := by
    unfold c3
    rw [Real.rpow_neg (by have := Real.rpow_nonneg hy.le (3 / 2 : ℝ); nlinarith),
      inv_eq_one_div]
  rw [show -(1 / (3 : ℝ)) = -(1 / 3 : ℝ) by norm_num, hb]
  have ha : y ^ (3 / 2 : ℝ) * u = c3 u y ^ 3 - 1 := by linarith
  rw [ha]
  have : c3 u y ^ 2 + c3 u y + 1 ≠ 0 := by positivity
  have hfac : c3 u y ^ 3 - 1 = (c3 u y - 1) * (c3 u y ^ 2 + c3 u y + 1) := by ring
  have : c3 u y - 1 ≠ 0 := by linarith
  rw [hfac]
  field_simp

theorem gTwo_three (hu : 0 < u) (hy : 0 < y) :
    gTwo 3 (y ^ conj 3 * u) = (c3 u y + 1) / (c3 u y ^ 2 + c3 u y + 1) := by
  have hc := c3_pos hu.le hy
  have hcube := c3_cube hu.le hy
  have hc1 : 1 < c3 u y := by
    have h1 := one_le_c3 hu.le hy
    rcases eq_or_lt_of_le h1 with h | h
    · exfalso
      rw [← h] at hcube
      have : 0 < y ^ (3 / 2 : ℝ) * u := mul_pos (Real.rpow_pos_of_pos hy _) hu
      linarith
    · exact h
  unfold gTwo
  rw [conj_three]
  have hb : (1 + y ^ (3 / 2 : ℝ) * u) ^ ((3 - 1) / 3 : ℝ) = c3 u y ^ 2 := by
    unfold c3
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by
      have := Real.rpow_nonneg hy.le (3 / 2 : ℝ); nlinarith)]
    norm_num
  rw [hb]
  have ha : y ^ (3 / 2 : ℝ) * u = c3 u y ^ 3 - 1 := by linarith
  rw [ha]
  have : c3 u y ^ 2 + c3 u y + 1 ≠ 0 := by positivity
  have hfac : c3 u y ^ 3 - 1 = (c3 u y - 1) * (c3 u y ^ 2 + c3 u y + 1) := by ring
  have : c3 u y - 1 ≠ 0 := by linarith
  rw [hfac]
  field_simp
  ring

theorem dD_three (hu : 0 < u) (hy : 0 < y) :
    dD 3 u y = 1 - y ^ (3 / 2 : ℝ) / (c3 u y * (c3 u y ^ 2 + c3 u y + 1)) := by
  unfold dD
  rw [gOne_three hu hy, conj_three]
  ring

theorem phi0_alg {c Y : ℝ} (hc : 0 < c) (hY : 0 < Y) :
    (1 - Y ^ 3 / (c * (c ^ 2 + c + 1))) / (Y * (1 / c)) = 1 / Y * c - Y ^ 2 / (c ^ 2 + c + 1) := by
  have : c ^ 2 + c + 1 ≠ 0 := by positivity
  field_simp

theorem phi0_eq (hy : 0 < y) :
    phi0 u y =
      1 / y ^ (1 / 2 : ℝ) * c3 u y - (y ^ (1 / 2 : ℝ)) ^ 2 / (c3 u y ^ 2 + c3 u y + 1) := by
  unfold phi0
  rw [rpow_neg_half hy, sqrt_pow2 hy]

theorem phiMap_three (hu : 0 < u) (hy : 0 < y) : phiMap 3 u y = phi0 u y * rr3 u y := by
  have hc := c3_pos hu.le hy
  have hY : 0 < y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hy _
  have key : dD 3 u y / (y ^ (conj 3 - 1) * bB 3 u y) = phi0 u y := by
    rw [dD_three hu hy, bB_three hu.le hy, conj_three, phi0_eq hy,
      show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, ← sqrt_pow3 hy]
    exact phi0_alg hc hY
  unfold phiMap rr3
  rw [← key, mul_one_div, div_div]
  congr 1
  ring

theorem fMap_three (hy : 0 < y) :
    fMap 3 y = 1 / y ^ (1 / 2 : ℝ) - (y ^ (1 / 2 : ℝ)) ^ 2 / 3 := by
  unfold fMap
  rw [conj_three, show (1 - 3 / 2 : ℝ) = -(1 / 2) by norm_num, rpow_neg_half hy, sqrt_pow2 hy]

/-- The algebra behind `Φ₀ - F = u Γᵥ`. -/
theorem gamV_alg {c Y u : ℝ} (hc : 0 < c) (hY : 0 < Y) (hcube : c ^ 3 = 1 + Y ^ 3 * u) :
    (1 / Y * c - Y ^ 2 / (c ^ 2 + c + 1)) - (1 / Y - Y ^ 2 / 3) = u * gamV c Y := by
  have hu : u = (c ^ 3 - 1) / Y ^ 3 := by
    rw [hcube]
    field_simp
    ring
  rw [hu]
  unfold gamV
  have : c ^ 2 + c + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem gamV_identity (hu : 0 < u) (hy : 0 < y) :
    phi0 u y - fMap 3 y = u * gamV (c3 u y) (y ^ (1 / 2 : ℝ)) := by
  rw [phi0_eq hy, fMap_three hy]
  exact gamV_alg (c3_pos hu.le hy) (Real.rpow_pos_of_pos hy _)
    (by rw [c3_cube hu.le hy, sqrt_pow3 hy])

/-- The algebra behind `∂_y Φ₀ - F' = u Γ_d`. -/
theorem gamD_alg {c Y u : ℝ} (hc : 0 < c) (hY : 0 < Y) (hcube : c ^ 3 = 1 + Y ^ 3 * u) :
    g3 u c Y - (-(1 / (2 * Y ^ 3)) - 1 / 3) = u * gamD c Y := by
  have hu : u = (c ^ 3 - 1) / Y ^ 3 := by
    rw [hcube]
    field_simp
    ring
  rw [hu]
  unfold g3 gamD
  have : c ^ 2 + c + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- `Γ_d ≥ 1/4` for `1 ≤ c ≤ 21/20`. -/
theorem gamD_ge {c Y : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 21 / 20) (hY : 0 ≤ Y) : 1 / 4 ≤ gamD c Y := by
  unfold gamD
  have h3 : 3 ≤ c ^ 2 + c + 1 := by nlinarith
  have hA : -(1 / 6 : ℝ) ≤ -(1 / (2 * (c ^ 2 + c + 1))) := by
    rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hB : 200 / 441 ≤ 1 / (2 * c ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hC : 0 ≤ Y ^ 3 * (c + 2) / (3 * (c ^ 2 + c + 1) ^ 2) := by positivity
  have hD : 0 ≤ Y ^ 3 * (2 * c + 1) / (2 * c ^ 2 * (c ^ 2 + c + 1) ^ 2) := by positivity
  linarith

/-- `Γ_d ≤ 1/2 + Y³/2` for `c ≥ 1`. -/
theorem gamD_le {c Y : ℝ} (hc1 : 1 ≤ c) (hY : 0 ≤ Y) : gamD c Y ≤ 1 / 2 + Y ^ 3 / 2 := by
  unfold gamD
  have h3 : 3 ≤ c ^ 2 + c + 1 := by nlinarith
  have hY3 : 0 ≤ Y ^ 3 := by positivity
  have hA : -(1 / (2 * (c ^ 2 + c + 1))) ≤ 0 := by
    have : 0 ≤ 1 / (2 * (c ^ 2 + c + 1)) := by positivity
    linarith
  have hB : 1 / (2 * c ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hC : Y ^ 3 * (c + 2) / (3 * (c ^ 2 + c + 1) ^ 2) ≤ Y ^ 3 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (c + 2) * 6 ≤ 3 * (c ^ 2 + c + 1) ^ 2 := by nlinarith
    nlinarith
  have hD : Y ^ 3 * (2 * c + 1) / (2 * c ^ 2 * (c ^ 2 + c + 1) ^ 2) ≤ Y ^ 3 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 * c + 1) * 3 ≤ 2 * c ^ 2 * (c ^ 2 + c + 1) ^ 2 := by
      have e1 : 2 * c + 1 ≤ c ^ 2 + c + 1 := by nlinarith
      have e2 : 1 ≤ c ^ 2 := by nlinarith
      have e3 : 3 * (c ^ 2 + c + 1) ≤ (c ^ 2 + c + 1) ^ 2 := by nlinarith
      have e4 : (c ^ 2 + c + 1) ^ 2 ≤ c ^ 2 * (c ^ 2 + c + 1) ^ 2 :=
        le_mul_of_one_le_left (by positivity) e2
      have e5 : 0 ≤ c ^ 2 * (c ^ 2 + c + 1) ^ 2 := by positivity
      nlinarith
    nlinarith
  linarith

theorem hasDerivAt_phi0 (hu : 0 ≤ u) (hy : 0 < y) :
    HasDerivAt (fun y => phi0 u y) (g3 u (c3 u y) (y ^ (1 / 2 : ℝ))) y := by
  have hb : 0 < 1 + y ^ (3 / 2 : ℝ) * u := by
    have := Real.rpow_nonneg hy.le (3 / 2 : ℝ)
    nlinarith
  have hA := Real.hasDerivAt_rpow_const (x := y) (p := -(1 / 2)) (Or.inl hy.ne')
  have hin : HasDerivAt (fun y => 1 + y ^ (3 / 2 : ℝ) * u) (3 / 2 * y ^ (3 / 2 - 1 : ℝ) * u) y :=
    ((Real.hasDerivAt_rpow_const (x := y) (p := 3 / 2) (Or.inl hy.ne')).mul_const u).const_add 1
  have hc : HasDerivAt (fun y => c3 u y)
      (3 / 2 * y ^ (3 / 2 - 1 : ℝ) * u * (1 / 3) * (1 + y ^ (3 / 2 : ℝ) * u) ^ (1 / 3 - 1 : ℝ)) y :=
    hin.rpow_const (Or.inl hb.ne')
  have hcpos := c3_pos hu hy
  have hD : c3 u y ^ 2 + c3 u y + 1 ≠ 0 := by positivity
  have hden := ((hc.pow 2).add hc).add_const 1
  have h := (hA.mul hc).sub ((hasDerivAt_id y).div hden hD)
  convert h using 1
  · funext z
    simp only [phi0, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.pow_apply, id]
  -- the derivative in closed form
  have hY : 0 < y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hy _
  have e1 : y ^ (-(1 / 2) - 1 : ℝ) = 1 / (y ^ (1 / 2 : ℝ)) ^ 3 := by
    rw [sqrt_pow3 hy, show (-(1 / 2) - 1 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg hy.le,
      inv_eq_one_div]
  have e2 : y ^ (3 / 2 - 1 : ℝ) = y ^ (1 / 2 : ℝ) := by norm_num
  have e3 : (1 + y ^ (3 / 2 : ℝ) * u) ^ (1 / 3 - 1 : ℝ) = 1 / c3 u y ^ 2 := by
    unfold c3
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, show (1 / 3 - 1 : ℝ) = -(1 / 3 * ((2 : ℕ) : ℝ))
      by norm_num, Real.rpow_neg hb.le, inv_eq_one_div]
  rw [e1, e2, e3, rpow_neg_half hy]
  have hyY : y = (y ^ (1 / 2 : ℝ)) ^ 2 := (sqrt_pow2 hy).symm
  simp only [id, Pi.add_apply, Pi.pow_apply, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
    Nat.cast_ofNat]
  set c := c3 u y
  set Y := y ^ (1 / 2 : ℝ)
  rw [hyY]
  unfold g3
  field_simp

end Basic

end Lemmata.FWCurvatureLB
