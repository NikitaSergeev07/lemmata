module

public import Lemmata.FWCurvatureLB.ThreeSmooth
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# The case `p = 3`: the step map near the slow curve

On `J₃ = [(3/5)^{2/3}, (9/10)^{2/3}]`, where `y^{3/2} ∈ [3/5, 9/10]`, the derivative of `Φ₀` is
`F'(ξ) + u Γ_d` with `F'(ξ) = -1/(2ξ^{3/2}) - 1/3 ∈ [-7/6, -8/9]` and `Γ_d ∈ [1/4, 1]`. Since `F'`
increases and `F'(C₃) = -1`, the derivative lies in `[-1 + u/4, -3/4]` to the right of `C₃`.
Together with the bounds on the correction factor, the step map `Φ(u, ·)` decreases with slope at
most `-1/2` on `J₃` and contracts by `1 - u/8` on `[C₃, (9/10)^{2/3}]`.
-/

namespace Lemmata.FWCurvatureLB

open Filter Topology Set

/-- The left end `(3/5)^{2/3}` of `J₃`. -/
noncomputable def ja : ℝ := (3 / 5 : ℝ) ^ (2 / 3 : ℝ)

/-- The right end `(9/10)^{2/3}` of `J₃`. -/
noncomputable def jb : ℝ := (9 / 10 : ℝ) ^ (2 / 3 : ℝ)

/-- `F'(y) = -1/(2 y^{3/2}) - 1/3` for `p = 3`. -/
noncomputable def fD (y : ℝ) : ℝ := -(1 / (2 * y ^ (3 / 2 : ℝ))) - 1 / 3

theorem ja_pos : 0 < ja := Real.rpow_pos_of_pos (by norm_num) _

theorem rpow32_of_rpow23 {x : ℝ} (hx : 0 ≤ x) : (x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = x := by
  rw [← Real.rpow_mul hx]
  norm_num

theorem rpow32_mono {y y' : ℝ} (hy : 0 ≤ y) (h : y ≤ y') : y ^ (3 / 2 : ℝ) ≤ y' ^ (3 / 2 : ℝ) :=
  Real.rpow_le_rpow hy h (by norm_num)

theorem J3_rpow {y : ℝ} (hy : y ∈ Icc ja jb) :
    3 / 5 ≤ y ^ (3 / 2 : ℝ) ∧ y ^ (3 / 2 : ℝ) ≤ 9 / 10 := by
  constructor
  · have := rpow32_mono ja_pos.le hy.1
    rwa [ja, rpow32_of_rpow23 (by norm_num)] at this
  · have := rpow32_mono (ja_pos.le.trans hy.1) hy.2
    rwa [jb, rpow32_of_rpow23 (by norm_num)] at this

theorem J3_pos {y : ℝ} (hy : y ∈ Icc ja jb) : 0 < y := lt_of_lt_of_le ja_pos hy.1

theorem cP3_rpow : cP 3 ^ (3 / 2 : ℝ) = 3 / 4 := by
  have := cP_rpow (p := 3) (by norm_num)
  rw [conj_three] at this
  rw [this]
  norm_num

/-- `y ↦ y^{3/2}` is strictly monotone on `[0, ∞)`. -/
theorem rpow32_lt {y y' : ℝ} (hy : 0 ≤ y) (h : y < y') : y ^ (3 / 2 : ℝ) < y' ^ (3 / 2 : ℝ) :=
  Real.rpow_lt_rpow hy h (by norm_num)

theorem cP3_mem : cP 3 ∈ Ioo ja jb := by
  have hc := cP_pos (p := 3) (by norm_num)
  constructor
  · by_contra h
    push Not at h
    have := rpow32_mono hc.le h
    rw [cP3_rpow, ja, rpow32_of_rpow23 (by norm_num)] at this
    norm_num at this
  · by_contra h
    push Not at h
    have := rpow32_mono (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) (2 / 3 : ℝ)) h
    rw [cP3_rpow, rpow32_of_rpow23 (by norm_num)] at this
    norm_num at this

theorem fD_cP3 : fD (cP 3) = -1 := by
  unfold fD
  rw [cP3_rpow]
  norm_num

theorem fD_mono {y y' : ℝ} (hy : 0 < y) (h : y ≤ y') : fD y ≤ fD y' := by
  unfold fD
  have h1 : 0 < y ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hy _
  have h2 := rpow32_mono hy.le h
  have : 1 / (2 * y' ^ (3 / 2 : ℝ)) ≤ 1 / (2 * y ^ (3 / 2 : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

theorem fD_bounds {y : ℝ} (hy : y ∈ Icc ja jb) : -(7 / 6) ≤ fD y ∧ fD y ≤ -(8 / 9) := by
  obtain ⟨h1, h2⟩ := J3_rpow hy
  unfold fD
  constructor
  · have : 1 / (2 * y ^ (3 / 2 : ℝ)) ≤ 5 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  · have : 5 / 9 ≤ 1 / (2 * y ^ (3 / 2 : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    linarith

theorem c3_le {u y : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 10) (hy : y ∈ Icc ja jb) :
    c3 u y ≤ 21 / 20 := by
  have hcube := c3_cube hu (J3_pos hy)
  have hc := c3_pos hu (J3_pos hy)
  obtain ⟨-, h2⟩ := J3_rpow hy
  have : c3 u y ^ 3 ≤ (21 / 20) ^ 3 := by
    rw [hcube]
    nlinarith
  by_contra h
  push Not at h
  have : (21 / 20 : ℝ) ^ 3 < c3 u y ^ 3 := by
    apply pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  linarith

/-- The derivative of `Φ₀` on `J₃` in closed form. -/
theorem g3_eq {u y : ℝ} (hu : 0 ≤ u) (hy : 0 < y) :
    g3 u (c3 u y) (y ^ (1 / 2 : ℝ)) = fD y + u * gamD (c3 u y) (y ^ (1 / 2 : ℝ)) := by
  have h := gamD_alg (c3_pos hu hy) (Real.rpow_pos_of_pos hy _)
    (by rw [c3_cube hu hy, sqrt_pow3 hy])
  unfold fD
  rw [← sqrt_pow3 hy]
  linarith

theorem g3_bounds {u y : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 10) (hy : y ∈ Icc ja jb) :
    -(7 / 6) ≤ g3 u (c3 u y) (y ^ (1 / 2 : ℝ)) ∧ g3 u (c3 u y) (y ^ (1 / 2 : ℝ)) ≤ -(3 / 4) ∧
      (cP 3 ≤ y → -1 + u / 4 ≤ g3 u (c3 u y) (y ^ (1 / 2 : ℝ))) := by
  have hy0 := J3_pos hy
  rw [g3_eq hu hy0]
  obtain ⟨hF1, hF2⟩ := fD_bounds hy
  have hc1 := one_le_c3 hu hy0
  have hc2 := c3_le hu hu1 hy
  have hY : 0 ≤ y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
  have hG1 := gamD_ge hc1 hc2 hY
  have hG2 := gamD_le hc1 hY
  have hY3 : (y ^ (1 / 2 : ℝ)) ^ 3 ≤ 9 / 10 := by rw [sqrt_pow3 hy0]; exact (J3_rpow hy).2
  have hG3 : gamD (c3 u y) (y ^ (1 / 2 : ℝ)) ≤ 1 := by linarith
  refine ⟨by nlinarith, by nlinarith, fun hC => ?_⟩
  have := fD_mono (cP_pos (p := 3) (by norm_num)) hC
  rw [fD_cP3] at this
  nlinarith

/-- The mean value form of the difference of `Φ₀`. -/
theorem phi0_mvt {u y y' : ℝ} (hu : 0 ≤ u) (hy' : 0 < y') (h : y' < y) :
    ∃ ξ ∈ Ioo y' y, phi0 u y - phi0 u y' = g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ)) * (y - y') := by
  have hd : ∀ ξ ∈ Ioo y' y, HasDerivAt (fun z => phi0 u z) (g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ))) ξ :=
    fun ξ hξ => hasDerivAt_phi0 hu (hy'.trans hξ.1)
  have hc : ContinuousOn (fun z => phi0 u z) (Icc y' y) := fun z hz =>
    (hasDerivAt_phi0 hu (lt_of_lt_of_le hy' hz.1)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope (fun z => phi0 u z)
    (fun ξ => g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ))) h hc hd
  refine ⟨ξ, hξ, ?_⟩
  rw [heq]
  field_simp [sub_ne_zero.mpr h.ne']

/-- `Y = y^{1/2} ∈ [4/5, 1]` on `J₃`. -/
theorem J3_sqrt {y : ℝ} (hy : y ∈ Icc ja jb) :
    4 / 5 ≤ y ^ (1 / 2 : ℝ) ∧ y ^ (1 / 2 : ℝ) ≤ 1 := by
  have hy0 := J3_pos hy
  have hY : 0 ≤ y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
  have h3 := sqrt_pow3 hy0
  obtain ⟨h1, h2⟩ := J3_rpow hy
  constructor
  · by_contra hc
    push Not at hc
    have : (y ^ (1 / 2 : ℝ)) ^ 3 < (4 / 5) ^ 3 := pow_lt_pow_left₀ hc hY (by norm_num)
    rw [h3] at this
    norm_num at this
    linarith
  · by_contra hc
    push Not at hc
    have : (1 : ℝ) ^ 3 < (y ^ (1 / 2 : ℝ)) ^ 3 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    rw [h3] at this
    norm_num at this
    linarith

theorem gamV_bound {c Y : ℝ} (hc1 : 1 ≤ c) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) :
    0 ≤ gamV c Y ∧ gamV c Y ≤ 1 := by
  unfold gamV
  have h3 : 3 ≤ c ^ 2 + c + 1 := by nlinarith
  have hA : Y ^ 2 / (c ^ 2 + c + 1) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hB : Y ^ 5 * (c + 2) / (3 * (c ^ 2 + c + 1) ^ 2) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : Y ^ 5 ≤ 1 := pow_le_one₀ hY0 hY1
    nlinarith
  exact ⟨by positivity, by linarith⟩

theorem fMap3_bound {y : ℝ} (hy : y ∈ Icc ja jb) : |fMap 3 y| ≤ 2 := by
  have hy0 := J3_pos hy
  obtain ⟨h1, h2⟩ := J3_sqrt hy
  rw [fMap_three hy0, abs_le]
  have hY : 0 < y ^ (1 / 2 : ℝ) := by linarith
  have e1 : 1 / y ^ (1 / 2 : ℝ) ≤ 5 / 4 := by
    rw [div_le_div_iff₀ hY (by norm_num)]
    linarith
  have e2 : 0 ≤ 1 / y ^ (1 / 2 : ℝ) := by positivity
  have e3 : (y ^ (1 / 2 : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ hY.le h2
  constructor <;> nlinarith [sq_nonneg (y ^ (1 / 2 : ℝ))]

theorem phiMap3_split {u y y' : ℝ} (hu : 0 < u) (hy : y ∈ Icc ja jb) (hy' : y' ∈ Icc ja jb) :
    phiMap 3 u y - phiMap 3 u y' =
      (phi0 u y - phi0 u y') * rr3 u y + phi0 u y' * (rr3 u y - rr3 u y') := by
  rw [phiMap_three hu (J3_pos hy), phiMap_three hu (J3_pos hy')]
  ring

/-- The constants of the slow regime for `p = 3`. -/
structure Regime3 (u₃ K : ℝ) : Prop where
  u₃pos : 0 < u₃
  u₃small : u₃ ≤ 1 / 10
  Kpos : 0 < K
  rr_one : ∀ u ∈ Ioc (0 : ℝ) u₃, ∀ y ∈ Icc ja jb, |rr3 u y - 1| ≤ K * u ^ (2 * ((3 - 1) / 3) : ℝ)
  rr_lip : ∀ u ∈ Ioc (0 : ℝ) u₃, ∀ y ∈ Icc ja jb, ∀ y' ∈ Icc ja jb,
    |rr3 u y - rr3 u y'| ≤ K * u ^ (2 * ((3 - 1) / 3) : ℝ) * |y - y'|
  phi_lip : ∀ u ∈ Ioc (0 : ℝ) u₃, ∀ u' ∈ Ioc (0 : ℝ) u₃, ∀ y ∈ Icc ja jb,
    |phiMap 3 u y - phiMap 3 u' y| ≤ K * |u - u'|
  phi0_bd : ∀ u ∈ Ioc (0 : ℝ) u₃, ∀ y ∈ Icc ja jb, |phi0 u y| ≤ K
  eta_bd : ∀ u ∈ Ioc (0 : ℝ) u₃, ∀ y ∈ Icc ja jb, eta 3 u y ≤ K * u ^ (2 * ((3 - 1) / 3) : ℝ)
  small1 : ∀ u ∈ Ioc (0 : ℝ) u₃, K * u ^ (2 * ((3 - 1) / 3) : ℝ) ≤ 1 / 16
  small2 : ∀ u ∈ Ioc (0 : ℝ) u₃, (K + K ^ 2) * u ^ (2 * ((3 - 1) / 3) : ℝ) ≤ u / 8
  general : ∀ u ∈ Ioc (0 : ℝ) u₃, ∀ y ∈ Icc ja jb,
    gam 3 u y ≤ 1 / 2 ∧ 1 / 4 ≤ dD 3 u y ∧ eta 3 u y ≤ 1 / 2 ∧
      dDen 3 u y ≤ y ^ (2 * conj 3 - 2) + 1

section Regime

variable {u₃ K : ℝ} (R : Regime3 u₃ K)
include R

theorem Regime3.u_pow_le {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) u₃) :
    u ^ (2 * ((3 - 1) / 3) : ℝ) ≤ u := by
  have hu1 : u ≤ 1 := hu.2.trans (R.u₃small.trans (by norm_num))
  have := Real.rpow_le_rpow_of_exponent_ge hu.1 hu1 (show (1 : ℝ) ≤ 2 * ((3 - 1) / 3) by norm_num)
  rwa [Real.rpow_one] at this

/-- `Φ(u, ·)` decreases with slope at most `-1/2` on `J₃`. -/
theorem Regime3.decr {u y y' : ℝ} (hu : u ∈ Ioc (0 : ℝ) u₃) (hy : y ∈ Icc ja jb)
    (hy' : y' ∈ Icc ja jb) (h : y' < y) :
    phiMap 3 u y - phiMap 3 u y' ≤ -(1 / 2) * (y - y') := by
  have hy0 := J3_pos hy
  have hy0' := J3_pos hy'
  obtain ⟨ξ, hξ, hmvt⟩ := phi0_mvt hu.1.le hy0' h
  have hξJ : ξ ∈ Icc ja jb := ⟨hy'.1.trans hξ.1.le, hξ.2.le.trans hy.2⟩
  obtain ⟨-, hg, -⟩ := g3_bounds hu.1.le (hu.2.trans R.u₃small) hξJ
  have hR1 := R.rr_one u hu y hy
  have hR2 := R.rr_lip u hu y hy y' hy'
  have hP := R.phi0_bd u hu y' hy'
  have hs := R.small1 u hu
  have hτ : 0 ≤ u ^ (2 * ((3 - 1) / 3) : ℝ) := Real.rpow_nonneg hu.1.le _
  have hΔ : 0 < y - y' := by linarith
  rw [phiMap_three hu.1 hy0, phiMap_three hu.1 hy0']
  have hsplit : phi0 u y * rr3 u y - phi0 u y' * rr3 u y' =
      (phi0 u y - phi0 u y') * rr3 u y + phi0 u y' * (rr3 u y - rr3 u y') := by ring
  rw [hsplit, hmvt]
  have hRy : 3 / 4 ≤ rr3 u y := by
    have := neg_abs_le (rr3 u y - 1)
    nlinarith
  have e1 : g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ)) * (y - y') * rr3 u y ≤ -(9 / 16) * (y - y') := by
    have : g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ)) * rr3 u y ≤ -(3 / 4) * (3 / 4) := by
      have := mul_le_mul_of_nonneg_left hRy (show 0 ≤ -(g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ))) by
        linarith)
      nlinarith
    nlinarith
  have e2 : phi0 u y' * (rr3 u y - rr3 u y') ≤ 1 / 16 * (y - y') := by
    calc phi0 u y' * (rr3 u y - rr3 u y') ≤ |phi0 u y'| * |rr3 u y - rr3 u y'| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ K * (K * u ^ (2 * ((3 - 1) / 3) : ℝ) * |y - y'|) :=
          mul_le_mul hP hR2 (abs_nonneg _) R.Kpos.le
      _ = (K * u ^ (2 * ((3 - 1) / 3) : ℝ)) * K * (y - y') := by
          rw [abs_of_pos hΔ]; ring
      _ ≤ 1 / 16 * (y - y') := by
          have : K * u ^ (2 * ((3 - 1) / 3) : ℝ) * K ≤ 1 / 16 := by
            have h2 := R.small2 u hu
            have h3 := R.u_pow_le hu
            have hK2 : K ^ 2 * u ^ (2 * ((3 - 1) / 3) : ℝ) ≤ 1 / 80 := by
              have : K ^ 2 * u ^ (2 * ((3 - 1) / 3) : ℝ) ≤ u / 8 := by
                nlinarith [mul_nonneg R.Kpos.le hτ]
              linarith [hu.2.trans R.u₃small]
            nlinarith
          nlinarith
  linarith

theorem Regime3.rr_le {u y : ℝ} (hu : u ∈ Ioc (0 : ℝ) u₃) (hy : y ∈ Icc ja jb) :
    3 / 4 ≤ rr3 u y ∧ rr3 u y ≤ 1 + K * u ^ (2 * ((3 - 1) / 3) : ℝ) := by
  have h1 := R.rr_one u hu y hy
  have h2 := R.small1 u hu
  constructor
  · have := neg_abs_le (rr3 u y - 1)
    linarith
  · have := le_abs_self (rr3 u y - 1)
    linarith

/-- `Φ(u, ·)` contracts by `1 - u/8` on `[C₃, (9/10)^{2/3}]`. -/
theorem Regime3.contract_lt {u y y' : ℝ} (hu : u ∈ Ioc (0 : ℝ) u₃) (hy : y ∈ Icc (cP 3) jb)
    (hy' : y' ∈ Icc (cP 3) jb) (h : y' < y) :
    |phiMap 3 u y - phiMap 3 u y'| ≤ (1 - u / 8) * |y - y'| := by
  have hC := cP3_mem
  have hyJ : y ∈ Icc ja jb := ⟨hC.1.le.trans hy.1, hy.2⟩
  have hyJ' : y' ∈ Icc ja jb := ⟨hC.1.le.trans hy'.1, hy'.2⟩
  obtain ⟨ξ, hξ, hmvt⟩ := phi0_mvt hu.1.le (J3_pos hyJ') h
  have hξJ : ξ ∈ Icc ja jb := ⟨hyJ'.1.trans hξ.1.le, hξ.2.le.trans hy.2⟩
  obtain ⟨-, hg2, hg3⟩ := g3_bounds hu.1.le (hu.2.trans R.u₃small) hξJ
  have hg1 := hg3 (hy'.1.trans hξ.1.le)
  have hΔ : 0 < y - y' := by linarith
  obtain ⟨hR0, hR1⟩ := R.rr_le hu hyJ
  have hR2 := R.rr_lip u hu y hyJ y' hyJ'
  have hP := R.phi0_bd u hu y' hyJ'
  have hs := R.small2 u hu
  have hτ : 0 ≤ u ^ (2 * ((3 - 1) / 3) : ℝ) := Real.rpow_nonneg hu.1.le _
  have hu8 : u ≤ 1 / 10 := hu.2.trans R.u₃small
  rw [phiMap3_split hu.1 hyJ hyJ', hmvt, abs_of_pos hΔ]
  have e1 : |g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ)) * (y - y') * rr3 u y| ≤
      (1 - u / 4) * (1 + K * u ^ (2 * ((3 - 1) / 3) : ℝ)) * (y - y') := by
    rw [abs_mul, abs_mul, abs_of_pos hΔ, abs_of_pos (by linarith : (0 : ℝ) < rr3 u y),
      abs_of_nonpos (by linarith : g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ)) ≤ 0)]
    have h1 : -g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ)) ≤ 1 - u / 4 := by linarith
    calc -g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ)) * (y - y') * rr3 u y
        = (-g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ))) * rr3 u y * (y - y') := by ring
      _ ≤ (1 - u / 4) * (1 + K * u ^ (2 * ((3 - 1) / 3) : ℝ)) * (y - y') := by
          apply mul_le_mul_of_nonneg_right _ hΔ.le
          exact mul_le_mul h1 hR1 (by linarith) (by linarith)
  have e2 : |phi0 u y' * (rr3 u y - rr3 u y')| ≤
      K ^ 2 * u ^ (2 * ((3 - 1) / 3) : ℝ) * (y - y') := by
    rw [abs_mul]
    calc |phi0 u y'| * |rr3 u y - rr3 u y'| ≤ K * (K * u ^ (2 * ((3 - 1) / 3) : ℝ) * |y - y'|) :=
          mul_le_mul hP hR2 (abs_nonneg _) R.Kpos.le
      _ = K ^ 2 * u ^ (2 * ((3 - 1) / 3) : ℝ) * (y - y') := by rw [abs_of_pos hΔ]; ring
  calc |g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ)) * (y - y') * rr3 u y + phi0 u y' * (rr3 u y - rr3 u y')|
      ≤ |g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ)) * (y - y') * rr3 u y| +
          |phi0 u y' * (rr3 u y - rr3 u y')| := abs_add_le _ _
    _ ≤ (1 - u / 4) * (1 + K * u ^ (2 * ((3 - 1) / 3) : ℝ)) * (y - y') +
          K ^ 2 * u ^ (2 * ((3 - 1) / 3) : ℝ) * (y - y') := add_le_add e1 e2
    _ ≤ (1 - u / 8) * (y - y') := by
        have : (1 - u / 4) * (1 + K * u ^ (2 * ((3 - 1) / 3) : ℝ)) +
            K ^ 2 * u ^ (2 * ((3 - 1) / 3) : ℝ) ≤ 1 - u / 8 := by
          have hKτ : 0 ≤ K * u ^ (2 * ((3 - 1) / 3) : ℝ) := mul_nonneg R.Kpos.le hτ
          nlinarith [mul_nonneg hu.1.le hKτ]
        nlinarith

theorem Regime3.contract {u y y' : ℝ} (hu : u ∈ Ioc (0 : ℝ) u₃) (hy : y ∈ Icc (cP 3) jb)
    (hy' : y' ∈ Icc (cP 3) jb) :
    |phiMap 3 u y - phiMap 3 u y'| ≤ (1 - u / 8) * |y - y'| := by
  rcases lt_trichotomy y' y with h | h | h
  · exact R.contract_lt hu hy hy' h
  · subst h
    simp
  · rw [abs_sub_comm, abs_sub_comm y]
    exact R.contract_lt hu hy' hy h

/-- `|Φ(u, y) - F(y)| ≤ (5/4 + 2K) u` on `J₃`. -/
theorem Regime3.close {u y : ℝ} (hu : u ∈ Ioc (0 : ℝ) u₃) (hy : y ∈ Icc ja jb) :
    |phiMap 3 u y - fMap 3 y| ≤ (5 / 4 + 2 * K) * u := by
  have hy0 := J3_pos hy
  obtain ⟨hY1, hY2⟩ := J3_sqrt hy
  obtain ⟨hG0, hG1⟩ := gamV_bound (one_le_c3 hu.1.le hy0) (by linarith) hY2
  obtain ⟨hR0, hR1⟩ := R.rr_le hu hy
  have hR2 := R.rr_one u hu y hy
  have hF := fMap3_bound hy
  have hτu := R.u_pow_le hu
  have hs := R.small1 u hu
  have hid : phiMap 3 u y - fMap 3 y =
      u * gamV (c3 u y) (y ^ (1 / 2 : ℝ)) * rr3 u y + fMap 3 y * (rr3 u y - 1) := by
    rw [phiMap_three hu.1 hy0]
    have := gamV_identity hu.1 hy0
    linear_combination rr3 u y * this
  rw [hid]
  calc |u * gamV (c3 u y) (y ^ (1 / 2 : ℝ)) * rr3 u y + fMap 3 y * (rr3 u y - 1)|
      ≤ |u * gamV (c3 u y) (y ^ (1 / 2 : ℝ)) * rr3 u y| + |fMap 3 y * (rr3 u y - 1)| :=
        abs_add_le _ _
    _ ≤ u * 1 * (5 / 4) + 2 * (K * u) := by
        apply add_le_add
        · rw [abs_mul, abs_mul, abs_of_pos hu.1, abs_of_nonneg hG0,
            abs_of_pos (by linarith : (0 : ℝ) < rr3 u y)]
          have : rr3 u y ≤ 5 / 4 := by linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left hG1 hu.1.le) this (by linarith)
            (mul_nonneg hu.1.le zero_le_one)
        · rw [abs_mul]
          exact mul_le_mul hF (hR2.trans (mul_le_mul_of_nonneg_left hτu R.Kpos.le))
            (abs_nonneg _) (by norm_num)
    _ = (5 / 4 + 2 * K) * u := by ring

/-- A Lipschitz bound in `y`, for continuity. -/
theorem Regime3.lip {u y y' : ℝ} (hu : u ∈ Ioc (0 : ℝ) u₃) (hy : y ∈ Icc ja jb)
    (hy' : y' ∈ Icc ja jb) :
    |phiMap 3 u y - phiMap 3 u y'| ≤ (2 + K ^ 2) * |y - y'| := by
  wlog h : y' < y generalizing y y'
  · rcases eq_or_lt_of_le (not_lt.mp h) with h' | h'
    · subst h'
      simp
    · rw [abs_sub_comm, abs_sub_comm y]
      exact this hy' hy h'
  obtain ⟨ξ, hξ, hmvt⟩ := phi0_mvt hu.1.le (J3_pos hy') h
  have hξJ : ξ ∈ Icc ja jb := ⟨hy'.1.trans hξ.1.le, hξ.2.le.trans hy.2⟩
  obtain ⟨hg1, hg2, -⟩ := g3_bounds hu.1.le (hu.2.trans R.u₃small) hξJ
  obtain ⟨hR0, hR1⟩ := R.rr_le hu hy
  have hR2 := R.rr_lip u hu y hy y' hy'
  have hP := R.phi0_bd u hu y' hy'
  have hs := R.small1 u hu
  have hΔ : 0 < y - y' := by linarith
  rw [phiMap3_split hu.1 hy hy', hmvt]
  calc |g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ)) * (y - y') * rr3 u y + phi0 u y' * (rr3 u y - rr3 u y')|
      ≤ |g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ)) * (y - y') * rr3 u y| +
          |phi0 u y' * (rr3 u y - rr3 u y')| := abs_add_le _ _
    _ ≤ (7 / 6) * (y - y') * (5 / 4) + K * (K * 1 * (y - y')) := by
        apply add_le_add
        · rw [abs_mul, abs_mul, abs_of_pos hΔ, abs_of_pos (by linarith : (0 : ℝ) < rr3 u y)]
          have : |g3 u (c3 u ξ) (ξ ^ (1 / 2 : ℝ))| ≤ 7 / 6 := abs_le.mpr ⟨by linarith, by linarith⟩
          exact mul_le_mul (mul_le_mul_of_nonneg_right this hΔ.le) (by linarith) (by linarith)
            (by positivity)
        · rw [abs_mul]
          apply mul_le_mul hP _ (abs_nonneg _) R.Kpos.le
          rw [abs_of_pos hΔ] at hR2
          have hτ1 : u ^ (2 * ((3 - 1) / 3) : ℝ) ≤ 1 :=
            (R.u_pow_le hu).trans ((hu.2.trans R.u₃small).trans (by norm_num))
          have : K * u ^ (2 * ((3 - 1) / 3) : ℝ) ≤ K * 1 :=
            mul_le_mul_of_nonneg_left hτ1 R.Kpos.le
          exact hR2.trans (mul_le_mul_of_nonneg_right this hΔ.le)
    _ ≤ (2 + K ^ 2) * |y - y'| := by
        rw [abs_of_pos hΔ]
        nlinarith

end Regime

/-- The bounds of the slow regime on a compact interval `J`, for every `p > 1`. -/
theorem general_bounds {p : ℝ} (hp1 : 1 < p) {J : Set ℝ} (hJc : IsCompact J)
    (hJpos : ∀ y ∈ J, 0 < y) (hzJ : ∀ y ∈ J, y ^ conj p < p / 2) :
    ∃ u₂ > 0, ∀ u ∈ Ioc (0 : ℝ) u₂, ∀ y ∈ J,
      gam p u y ≤ 1 / 2 ∧ 1 / 4 ≤ dD p u y ∧ eta p u y ≤ 1 / 2 ∧
        dDen p u y ≤ y ^ (2 * conj p - 2) + 1 := by
  obtain ⟨u_b, hub, hb⟩ := uniform_of_seq hJc hJpos (gam p) (fun _ => 0) continuousOn_const
    (fun u y y₀ hS _ _ => hS.gam_lim hp1) (1 / 2) (by norm_num)
  obtain ⟨u_c, huc, hc⟩ := uniform_of_seq hJc hJpos (dD p) (fun y => 1 - y ^ conj p / p)
    (continuousOn_const.sub ((continuousOn_rpow_J hJpos _).div_const p))
    (fun u y y₀ hS _ _ => hS.dD_lim (p := p)) (1 / 4) (by norm_num)
  obtain ⟨u_d, hud, hd⟩ := uniform_of_seq hJc hJpos (eta p) (fun _ => 0) continuousOn_const
    (fun u y y₀ hS _ _ => hS.eta_lim hp1) (1 / 2) (by norm_num)
  obtain ⟨u_e, hue, he⟩ := uniform_of_seq hJc hJpos (dDen p) (fun y => y ^ (2 * conj p - 2))
    (continuousOn_rpow_J hJpos _) (fun u y y₀ hS _ _ => hS.dDen_lim hp1) 1 one_pos
  refine ⟨min (min u_b u_c) (min u_d u_e), by positivity, fun u hu y hy => ?_⟩
  obtain ⟨hu0, hu1⟩ := hu
  have h1 := hb u ⟨hu0, hu1.trans ((min_le_left _ _).trans (min_le_left _ _))⟩ y hy
  have h2 := hc u ⟨hu0, hu1.trans ((min_le_left _ _).trans (min_le_right _ _))⟩ y hy
  have h3 := hd u ⟨hu0, hu1.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ y hy
  have h5 := he u ⟨hu0, hu1.trans ((min_le_right _ _).trans (min_le_right _ _))⟩ y hy
  have hz := hzJ y hy
  have hpz : y ^ conj p / p < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  refine ⟨by linarith [(le_abs_self _).trans h1], ?_, by linarith [(le_abs_self _).trans h3],
    by linarith [(le_abs_self _).trans h5]⟩
  have := neg_abs_le (dD p u y - (1 - y ^ conj p / p))
  linarith

theorem regime3_exists : ∃ u₃ K, Regime3 u₃ K := by
  obtain ⟨uS, huS, K, hK, hS1, hS2, hS3, hS4, hS5⟩ := smooth_bounds (y₂ := jb) ja_pos
  obtain ⟨u₂, hu₂, hgen⟩ :=
    general_bounds (p := 3) (by norm_num) (isCompact_Icc (a := ja) (b := jb))
    (fun y hy => J3_pos hy) (fun y hy => by rw [conj_three]; linarith [(J3_rpow hy).2])
  set a₁ := (1 / (16 * K)) ^ (3 / 4 : ℝ) with ha₁
  set a₂ := (1 / (8 * (K + K ^ 2))) ^ (3 : ℝ) with ha₂
  have ha₁0 : 0 < a₁ := Real.rpow_pos_of_pos (by positivity) _
  have ha₂0 : 0 < a₂ := Real.rpow_pos_of_pos (by positivity) _
  set u₃ := min (min (1 / 10) uS) (min u₂ (min a₁ a₂)) with hu₃
  have hu₃0 : 0 < u₃ := by positivity
  have hle : ∀ u ∈ Ioc (0 : ℝ) u₃, u ≤ 1 / 10 ∧ u ≤ uS ∧ u ≤ u₂ ∧ u ≤ a₁ ∧ u ≤ a₂ := by
    intro u hu
    have := hu.2
    refine ⟨this.trans ((min_le_left _ _).trans (min_le_left _ _)),
      this.trans ((min_le_left _ _).trans (min_le_right _ _)),
      this.trans ((min_le_right _ _).trans (min_le_left _ _)),
      this.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      this.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  refine ⟨u₃, K, ⟨hu₃0, (min_le_left _ _).trans (min_le_left _ _), hK,
    fun u hu y hy => hS1 u ⟨hu.1, (hle u hu).2.1⟩ y hy,
    fun u hu y hy y' hy' => hS2 u ⟨hu.1, (hle u hu).2.1⟩ y hy y' hy',
    fun u hu u' hu' y hy => hS3 u ⟨hu.1, (hle u hu).2.1⟩ u' ⟨hu'.1, (hle u' hu').2.1⟩ y hy,
    fun u hu y hy => hS4 u ⟨hu.1, (hle u hu).2.1⟩ y hy,
    fun u hu y hy => hS5 u ⟨hu.1, (hle u hu).2.1⟩ y hy, fun u hu => ?_, fun u hu => ?_,
    fun u hu y hy => hgen u ⟨hu.1, (hle u hu).2.2.1⟩ y hy⟩⟩
  · -- `K u^{4/3} ≤ 1/16`
    obtain ⟨-, -, -, h1, -⟩ := hle u hu
    have : u ^ (2 * ((3 - 1) / 3) : ℝ) ≤ 1 / (16 * K) := by
      calc u ^ (2 * ((3 - 1) / 3) : ℝ) ≤ a₁ ^ (2 * ((3 - 1) / 3) : ℝ) :=
            Real.rpow_le_rpow hu.1.le h1 (by norm_num)
        _ = 1 / (16 * K) := by rw [ha₁, ← Real.rpow_mul (by positivity)]; norm_num
    have := mul_le_mul_of_nonneg_left this hK.le
    rwa [show K * (1 / (16 * K)) = 1 / 16 by field_simp] at this
  · -- `(K + K²) u^{4/3} ≤ u/8`
    obtain ⟨-, -, -, -, h2⟩ := hle u hu
    have hsplit : u ^ (2 * ((3 - 1) / 3) : ℝ) = u * u ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_one_add' hu.1.le (by norm_num)]
      norm_num
    have h3 : u ^ (1 / 3 : ℝ) ≤ 1 / (8 * (K + K ^ 2)) := by
      calc u ^ (1 / 3 : ℝ) ≤ a₂ ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hu.1.le h2 (by norm_num)
        _ = 1 / (8 * (K + K ^ 2)) := by rw [ha₂, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hsplit]
    have hKK : 0 < K + K ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h3 hKK.le
    rw [show (K + K ^ 2) * (1 / (8 * (K + K ^ 2))) = 1 / 8 by field_simp] at this
    calc (K + K ^ 2) * (u * u ^ (1 / 3 : ℝ)) = u * ((K + K ^ 2) * u ^ (1 / 3 : ℝ)) := by ring
      _ ≤ u * (1 / 8) := mul_le_mul_of_nonneg_left this hu.1.le
      _ = u / 8 := by ring

end Lemmata.FWCurvatureLB
