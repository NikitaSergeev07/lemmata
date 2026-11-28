module

public import Lemmata.FWCurvatureLB.Heb

@[expose] public section

/-!
# The step in the scaled variables

With `|w| = y u^{1+α}`, `α = (p-1)/p = 1/q` and `a = y^q u`, all quantities of one step are
explicit in `(u, y)`: `M = u (1 + a)^α`, `v₁ = B = (1 + a)^{-1/p}`, `|v₂| = y^{q-1} u^{1/p} B`,
`d₁ = u D₁` with `D₁ = 1 - y^q (1 - B)/a`, `|d₂| = y^{q-1} u^{1/p} B (1 + E)` with
`E = y^{2-q} u^κ / B`, `M - u + u² + w² = u² N` and `d₁² + d₂² = u^{2/p} D`, so that
`γ⋆ = u^κ N/D`, `u' = u(1 - η)` with `η = γ⋆ D₁`, and the next scaled variable is
`Φ = D₁/(y^{q-1} B (1 + E)(1 - η)^α)`. Here `κ = 2α` and `1 + α - 1/p = κ`.
-/

namespace Lemmata.FWCurvatureLB

section Scaled

variable (p : ℝ)

/-- `(1 - (1 + a)^{-1/p})/a`, which tends to `1/p`. -/
noncomputable def gOne (a : ℝ) : ℝ := (1 - (1 + a) ^ (-(1 / p))) / a

/-- `((1 + a)^α - 1)/a`, which tends to `α = (p-1)/p`. -/
noncomputable def gTwo (a : ℝ) : ℝ := ((1 + a) ^ ((p - 1) / p) - 1) / a

/-- `B = (1 + y^q u)^{-1/p}`, the first coordinate of the atom. -/
noncomputable def bB (u y : ℝ) : ℝ := (1 + y ^ conj p * u) ^ (-(1 / p))

/-- `D₁ = d₁/u`. -/
noncomputable def dD (u y : ℝ) : ℝ := 1 - y ^ conj p * gOne p (y ^ conj p * u)

/-- `E = |w|/|v₂|`. -/
noncomputable def eE (u y : ℝ) : ℝ := y ^ (2 - conj p) * u ^ (2 * ((p - 1) / p)) / bB p u y

/-- `N = (M - u + u² + w²)/u²`. -/
noncomputable def nN (u y : ℝ) : ℝ :=
  y ^ conj p * gTwo p (y ^ conj p * u) + 1 + y ^ 2 * u ^ (2 * ((p - 1) / p))

/-- `D = (d₁² + d₂²)/u^{2/p}`. -/
noncomputable def dDen (u y : ℝ) : ℝ :=
  y ^ (2 * conj p - 2) * bB p u y ^ 2 * (1 + eE p u y) ^ 2 +
    u ^ (2 * ((p - 1) / p)) * dD p u y ^ 2

/-- `γ⋆ = u^κ N/D`. -/
noncomputable def gam (u y : ℝ) : ℝ := u ^ (2 * ((p - 1) / p)) * nN p u y / dDen p u y

/-- `η = γ⋆ D₁ = 1 - u'/u`. -/
noncomputable def eta (u y : ℝ) : ℝ := gam p u y * dD p u y

/-- The scaled one-step map `Φ(u, y)`. -/
noncomputable def phiMap (u y : ℝ) : ℝ :=
  dD p u y / (y ^ (conj p - 1) * bB p u y * (1 + eE p u y) * (1 - eta p u y) ^ ((p - 1) / p))

/-- The limit map `F(y) = y^{1-q} - y/p`. -/
noncomputable def fMap (y : ℝ) : ℝ := y ^ (1 - conj p) - y / p

/-- `(1 - h'/h)/u^κ = N²/((1 + y² u^κ) D)`. -/
noncomputable def ratio (u y : ℝ) : ℝ :=
  nN p u y ^ 2 / ((1 + y ^ 2 * u ^ (2 * ((p - 1) / p))) * dDen p u y)

end Scaled

variable {p : ℝ}

theorem alpha_eq (hp : 1 < p) : (p - 1) / p = 1 / conj p := by
  unfold conj
  have : p - 1 ≠ 0 := by linarith
  have : p ≠ 0 := by linarith
  field_simp

theorem conj_mul_alpha (hp : 1 < p) : conj p * ((p - 1) / p) = 1 := by
  rw [alpha_eq hp]
  have := (conj_gt_one hp)
  field_simp

theorem conj_sub_one_div (hp : 1 < p) : (conj p - 1) / conj p = 1 / p := by
  unfold conj
  have : p - 1 ≠ 0 := by linarith
  have : p ≠ 0 := by linarith
  field_simp
  ring

theorem kappa_eq (hp : 1 < p) : 1 + (p - 1) / p - 1 / p = 2 * ((p - 1) / p) := by
  have : p ≠ 0 := by linarith
  field_simp
  ring

section Identities

variable {u y w : ℝ}

theorem abs_w_rpow (hp : 1 < p) (hu : 0 < u) (hy : 0 < y)
    (hw : |w| = y * u ^ (1 + (p - 1) / p)) :
    |w| ^ conj p = u ^ conj p * (y ^ conj p * u) := by
  rw [hw, Real.mul_rpow hy.le (by positivity), ← Real.rpow_mul hu.le,
    show (1 + (p - 1) / p) * conj p = conj p + 1 by
      rw [add_mul, one_mul, mul_comm ((p - 1) / p), conj_mul_alpha hp],
    Real.rpow_add hu, Real.rpow_one]
  ring

theorem mQ_scaled (hp : 1 < p) (hu : 0 < u) (hy : 0 < y)
    (hw : |w| = y * u ^ (1 + (p - 1) / p)) :
    mQ p u w = u * (1 + y ^ conj p * u) ^ (1 / conj p) := by
  have hq := conj_gt_one hp
  unfold mQ
  rw [abs_w_rpow hp hu hy hw, show u ^ conj p + u ^ conj p * (y ^ conj p * u) =
      u ^ conj p * (1 + y ^ conj p * u) by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu.le,
    mul_one_div_cancel (by linarith), Real.rpow_one]

theorem vOne_scaled (hp : 1 < p) (hu : 0 < u) (hy : 0 < y)
    (hw : |w| = y * u ^ (1 + (p - 1) / p)) : vOne p u w = bB p u y := by
  have hq := conj_gt_one hp
  have ha : 0 < 1 + y ^ conj p * u := by positivity
  unfold vOne bB
  rw [mQ_scaled hp hu hy hw, Real.mul_rpow hu.le (by positivity), ← Real.rpow_mul ha.le,
    show 1 / conj p * (conj p - 1) = 1 / p by rw [← conj_sub_one_div hp]; ring,
    div_mul_cancel_left₀ (Real.rpow_pos_of_pos hu _).ne', Real.rpow_neg ha.le]

theorem abs_vTwo_scaled (hp : 1 < p) (hu : 0 < u) (hy : 0 < y)
    (hw : |w| = y * u ^ (1 + (p - 1) / p)) :
    |vTwo p u w| = y ^ (conj p - 1) * u ^ (1 / p) * bB p u y := by
  have hq := conj_gt_one hp
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, abs_zero] at hw
    have : 0 < y * u ^ (1 + (p - 1) / p) := by positivity
    linarith
  have ha : 0 < 1 + y ^ conj p * u := by positivity
  rw [abs_vTwo hp hu hw0, mQ_scaled hp hu hy hw, hw, Real.mul_rpow hy.le (by positivity),
    Real.mul_rpow hu.le (by positivity), ← Real.rpow_mul hu.le, ← Real.rpow_mul ha.le,
    show 1 / conj p * (conj p - 1) = 1 / p by rw [← conj_sub_one_div hp]; ring]
  unfold bB
  rw [Real.rpow_neg ha.le]
  have hu1 : u ^ ((1 + (p - 1) / p) * (conj p - 1)) = u ^ (conj p - 1) * u ^ (1 / p) := by
    rw [← Real.rpow_add hu]
    congr 1
    rw [add_mul, one_mul, show (p - 1) / p * (conj p - 1) = 1 / p by
      rw [alpha_eq hp, ← conj_sub_one_div hp]; ring]
  rw [hu1]
  have : 0 < u ^ (conj p - 1) := Real.rpow_pos_of_pos hu _
  have : 0 < (1 + y ^ conj p * u) ^ (1 / p) := Real.rpow_pos_of_pos ha _
  field_simp

theorem dOne_scaled (hp : 1 < p) (hu : 0 < u) (hy : 0 < y)
    (hw : |w| = y * u ^ (1 + (p - 1) / p)) : dOne p u w = u * dD p u y := by
  have hz : 0 < y ^ conj p := Real.rpow_pos_of_pos hy _
  unfold dOne dD gOne
  rw [vOne_scaled hp hu hy hw]
  unfold bB
  field_simp
  ring

theorem abs_dTwo_eq (hp : 1 < p) (hu : 0 < u) {w : ℝ} (hw : w ≠ 0) :
    |dTwo p u w| = |vTwo p u w| + |w| := by
  have hM := mQ_pos hp hu w
  set A := |w| ^ (conj p - 1) / mQ p u w ^ (conj p - 1) with hAdef
  have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hM.le _)
  have hv : vTwo p u w = -A * Real.sign w := by unfold vTwo; rw [hAdef]
  have habs : |vTwo p u w| = A := by
    rw [hv]
    rcases Real.sign_apply_eq_of_ne_zero w hw with h | h <;> rw [h] <;> simp [abs_of_nonneg hA]
  unfold dTwo
  rw [habs, hv]
  rcases lt_or_gt_of_ne hw with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, abs_of_nonneg (by linarith)]
    ring
  · rw [Real.sign_of_pos h, abs_of_pos h, abs_of_nonpos (by linarith)]
    ring

theorem abs_dTwo_scaled (hp : 1 < p) (hu : 0 < u) (hy : 0 < y)
    (hw : |w| = y * u ^ (1 + (p - 1) / p)) :
    |dTwo p u w| = y ^ (conj p - 1) * u ^ (1 / p) * bB p u y * (1 + eE p u y) := by
  have hq := conj_gt_one hp
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, abs_zero] at hw
    have : 0 < y * u ^ (1 + (p - 1) / p) := by positivity
    linarith
  have hB : 0 < bB p u y := Real.rpow_pos_of_pos (by positivity) _
  rw [abs_dTwo_eq hp hu hw0, abs_vTwo_scaled hp hu hy hw, hw]
  unfold eE
  -- `y u^{1+α} = y^{q-1} u^{1/p} · y^{2-q} u^κ`
  have hyy : y = y ^ (conj p - 1) * y ^ (2 - conj p) := by
    rw [← Real.rpow_add hy, show conj p - 1 + (2 - conj p) = 1 by ring, Real.rpow_one]
  have huu : u ^ (1 + (p - 1) / p) = u ^ (1 / p) * u ^ (2 * ((p - 1) / p)) := by
    rw [← Real.rpow_add hu, ← kappa_eq hp]
    ring_nf
  rw [huu]
  have e : y ^ (conj p - 1) * u ^ (1 / p) * bB p u y *
      (1 + y ^ (2 - conj p) * u ^ (2 * ((p - 1) / p)) / bB p u y) =
      y ^ (conj p - 1) * u ^ (1 / p) * bB p u y +
        (y ^ (conj p - 1) * y ^ (2 - conj p)) * (u ^ (1 / p) * u ^ (2 * ((p - 1) / p))) := by
    field_simp
  rw [e, ← hyy]

theorem numer_scaled (hp : 1 < p) (hu : 0 < u) (hy : 0 < y)
    (hw : |w| = y * u ^ (1 + (p - 1) / p)) :
    mQ p u w - u + u ^ 2 + w ^ 2 = u ^ 2 * nN p u y := by
  have hz : 0 < y ^ conj p := Real.rpow_pos_of_pos hy _
  have hw2 : w ^ 2 = u ^ 2 * (y ^ 2 * u ^ (2 * ((p - 1) / p))) := by
    rw [← sq_abs, hw, mul_pow, ← Real.rpow_natCast (u ^ (1 + (p - 1) / p)),
      ← Real.rpow_mul hu.le]
    rw [show (1 + (p - 1) / p) * ((2 : ℕ) : ℝ) = 2 + 2 * ((p - 1) / p) by push_cast; ring,
      Real.rpow_add hu, Real.rpow_two]
    ring
  rw [mQ_scaled hp hu hy hw, hw2, ← alpha_eq hp]
  unfold nN gTwo
  field_simp

theorem denom_scaled (hp : 1 < p) (hu : 0 < u) (hy : 0 < y)
    (hw : |w| = y * u ^ (1 + (p - 1) / p)) :
    dOne p u w ^ 2 + dTwo p u w ^ 2 = u ^ (2 / p) * dDen p u y := by
  have hy1 : 0 < y ^ (conj p - 1) := Real.rpow_pos_of_pos hy _
  rw [dOne_scaled hp hu hy hw, ← sq_abs (dTwo p u w), abs_dTwo_scaled hp hu hy hw]
  unfold dDen
  have h1 : (y ^ (conj p - 1)) ^ 2 = y ^ (2 * conj p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
    ring_nf
  have h2 : (u ^ (1 / p)) ^ 2 = u ^ (2 / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    norm_num
    ring_nf
  have h3 : u ^ 2 = u ^ (2 / p) * u ^ (2 * ((p - 1) / p)) := by
    rw [← Real.rpow_add hu]
    have : p ≠ 0 := by linarith
    rw [show 2 / p + 2 * ((p - 1) / p) = 2 by field_simp; ring]
    norm_num
  simp only [mul_pow]
  rw [h1, h2, h3]
  ring

theorem gammaStar_scaled (hp : 1 < p) (hu : 0 < u) (hy : 0 < y)
    (hw : |w| = y * u ^ (1 + (p - 1) / p)) : gammaStar p u w = gam p u y := by
  have hden := denom_pos hp hu w
  rw [denom_scaled hp hu hy hw] at hden
  have hD : 0 < dDen p u y := by
    by_contra h
    push Not at h
    have : u ^ (2 / p) * dDen p u y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hu.le _) h
    linarith
  unfold gammaStar gam
  rw [numer_scaled hp hu hy hw, denom_scaled hp hu hy hw]
  have h3 : u ^ 2 = u ^ (2 / p) * u ^ (2 * ((p - 1) / p)) := by
    rw [← Real.rpow_add hu]
    have : p ≠ 0 := by linarith
    rw [show 2 / p + 2 * ((p - 1) / p) = 2 by field_simp; ring]
    norm_num
  rw [h3]
  have : 0 < u ^ (2 / p) := Real.rpow_pos_of_pos hu _
  field_simp

theorem dDen_pos (hp : 1 < p) (hu : 0 < u) (hy : 0 < y) : 0 < dDen p u y := by
  have hw : |y * u ^ (1 + (p - 1) / p)| = y * u ^ (1 + (p - 1) / p) :=
    abs_of_pos (by positivity)
  have hden := denom_pos hp hu (y * u ^ (1 + (p - 1) / p))
  rw [denom_scaled hp hu hy hw] at hden
  by_contra h
  push Not at h
  have : u ^ (2 / p) * dDen p u y ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hu.le _) h
  linarith

end Identities

end Lemmata.FWCurvatureLB
