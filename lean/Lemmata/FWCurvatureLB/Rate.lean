module

public import Lemmata.FWCurvatureLB.Tracking
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

@[expose] public section

/-!
# The rate (Proposition 14, Theorems 4 and 5 for `p > 3`)

One step multiplies `h = u² + w²` by `1 - δ` with `δ = u^κ N²/((1 + y²u^κ) D)`, so
`ψ = h^{-α}` grows by `ψ((1 - δ)^{-α} - 1)`, which factors as
`(1 + y² u^κ)^{-α} · N²/((1 + y²u^κ)D) · ((1 - δ)^{-α} - 1)/δ` and tends to
`1 · R₀ · α` along the slow regime, where `R₀ = (α C_p^q + 1)²/C_p^{2q-2} = 4 C_p²`. By Cesàro,
`ψ_T/T → αR₀`, that is `h_T T^{1/α} → (αR₀)^{-1/α}`, and this is the constant of Theorem 4.
-/

namespace Lemmata.FWCurvatureLB

open Filter Topology Finset

variable {p : ℝ}

/-- The growth rate `α R₀` of `h_t^{-α}`. -/
noncomputable def psiRate (p : ℝ) : ℝ :=
  (p - 1) / p * ((cP p ^ conj p * ((p - 1) / p) + 1) ^ 2 / cP p ^ (2 * conj p - 2))

theorem psiRate_eq (hp : 1 < p) :
    psiRate p = 4 * ((p - 1) / p) * (p / (p + 1)) ^ (2 * ((p - 1) / p)) := by
  have hq := conj_gt_one hp
  have hc := cP_pos hp
  have hX : 0 < p / (p + 1) := by positivity
  have h2 : cP p ^ (2 * conj p - 2) = (p / (p + 1)) ^ (2 / p) := by
    rw [show 2 * conj p - 2 = conj p * (2 / p) by
      have := conj_sub_one_div hp
      have hq0 : conj p ≠ 0 := by linarith
      field_simp at this ⊢
      linarith, Real.rpow_mul hc.le, cP_rpow hp]
  have h3 : p / (p + 1) * ((p - 1) / p) + 1 = 2 * (p / (p + 1)) := by
    have : p ≠ 0 := by linarith
    have : p + 1 ≠ 0 := by linarith
    field_simp
    ring
  unfold psiRate
  rw [cP_rpow hp, h3, h2]
  have h4 : (p / (p + 1)) ^ (2 * ((p - 1) / p)) =
      (p / (p + 1)) ^ (2 : ℝ) / (p / (p + 1)) ^ (2 / p) := by
    rw [← Real.rpow_sub hX]
    congr 1
    have : p ≠ 0 := by linarith
    field_simp
  rw [h4, Real.rpow_two]
  have : 0 < (p / (p + 1)) ^ (2 / p) := Real.rpow_pos_of_pos hX _
  field_simp
  ring

theorem psiRate_pos (hp : 1 < p) : 0 < psiRate p := by
  rw [psiRate_eq hp]
  have : 0 < (p - 1) / p := div_pos (by linarith) (by linarith)
  have : 0 < (p / (p + 1)) ^ (2 * ((p - 1) / p)) := Real.rpow_pos_of_pos (by positivity) _
  positivity

theorem lbConst_eq (hp : 1 < p) : psiRate p ^ (-(p / (p - 1))) = lbConst p := by
  have hX : 0 < p / (p + 1) := by positivity
  have ha : 0 < (p - 1) / p := div_pos (by linarith) (by linarith)
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith
  rw [psiRate_eq hp, Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hX _).le,
    ← Real.rpow_mul hX.le]
  unfold lbConst
  have e1 : 2 * ((p - 1) / p) * -(p / (p - 1)) = -2 := by field_simp
  have e2 : (p / (p + 1)) ^ (-2 : ℝ) = ((p + 1) / p) ^ 2 := by
    rw [Real.rpow_neg hX.le, Real.rpow_two, ← inv_pow, inv_div]
  have e3 : (4 * ((p - 1) / p)) ^ (-(p / (p - 1))) = (p / (4 * (p - 1))) ^ (p / (p - 1)) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp
  rw [e1, e2, e3]
  ring

/-- A positive sequence with `h_T T^r → c > 0` satisfies `h_T ≥ c' T^{-r}` for some `c' > 0`. -/
theorem omega_of_tendsto {h : ℕ → ℝ} {r c : ℝ} (hpos : ∀ T : ℕ, 1 ≤ T → 0 < h T) (hc : 0 < c)
    (hlim : Tendsto (fun T : ℕ => h T * (T : ℝ) ^ r) atTop (𝓝 c)) :
    ∃ c' > 0, ∀ T : ℕ, 1 ≤ T → c' * (T : ℝ) ^ (-r) ≤ h T := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds (half_lt_self hc)))
  set S := Finset.Icc 1 (max T₀ 1) with hS
  have hSne : S.Nonempty := ⟨1, by simp [hS]⟩
  set m := S.inf' hSne (fun T : ℕ => h T * (T : ℝ) ^ r) with hm
  have hm0 : 0 < m := by
    rw [hm, Finset.lt_inf'_iff]
    intro T hT
    have hT1 : 1 ≤ T := (Finset.mem_Icc.mp hT).1
    have : (0 : ℝ) < T := by exact_mod_cast hT1
    exact mul_pos (hpos T hT1) (Real.rpow_pos_of_pos this _)
  refine ⟨min (c / 2) m, lt_min (by positivity) hm0, fun T hT => ?_⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hkey : min (c / 2) m ≤ h T * (T : ℝ) ^ r := by
    rcases le_or_gt T (max T₀ 1) with h1 | h1
    · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hT, h1⟩))
    · exact (min_le_left _ _).trans (hT₀ T (le_of_lt (lt_of_le_of_lt (le_max_left _ _) h1))).le
  have hTr : 0 < (T : ℝ) ^ r := Real.rpow_pos_of_pos hTpos _
  calc min (c / 2) m * (T : ℝ) ^ (-r) ≤ h T * (T : ℝ) ^ r * (T : ℝ) ^ (-r) :=
        mul_le_mul_of_nonneg_right hkey (Real.rpow_nonneg hTpos.le _)
    _ = h T := by
        rw [mul_assoc, ← Real.rpow_add hTpos, add_neg_cancel, Real.rpow_zero, mul_one]

/-- **Proposition 14** and the summation: along the slow regime, `h_T T^{p/(p-1)}` tends to the
constant of Theorem 4. -/
theorem rate_of_tracking (hp : 1 < p) {uu yy h : ℕ → ℝ} (hpos : ∀ t, 0 < uu t)
    (hypos : ∀ t, 0 < yy t)
    (hh : ∀ t, h t = uu t ^ 2 * (1 + yy t ^ 2 * uu t ^ (2 * ((p - 1) / p))))
    (hdec : ∀ t, h (t + 1) = h t * (1 - uu t ^ (2 * ((p - 1) / p)) * ratio p (uu t) (yy t)))
    (hu : Tendsto uu atTop (𝓝 0)) (hy : Tendsto yy atTop (𝓝 (cP p))) :
    Tendsto (fun T : ℕ => h T * (T : ℝ) ^ (p / (p - 1))) atTop (𝓝 (lbConst p)) := by
  set a := (p - 1) / p with ha
  have ha0 : 0 < a := div_pos (by linarith) (by linarith)
  have hκ0 : 0 < 2 * a := by linarith
  have hS : SeqHyp uu yy (cP p) := ⟨hpos, hu, hypos, hy, cP_pos hp⟩
  have hB : ∀ t, 0 < 1 + yy t ^ 2 * uu t ^ (2 * a) := fun t => by
    have := Real.rpow_nonneg (hpos t).le (2 * a)
    positivity
  have hhpos : ∀ t, 0 < h t := fun t => by
    rw [hh]
    exact mul_pos (pow_pos (hpos t) 2) (hB t)
  have hratio : ∀ t, 0 < ratio p (uu t) (yy t) := fun t => by
    unfold ratio
    have := nN_ge_one hp (hpos t) (hypos t)
    have := dDen_pos hp (hpos t) (hypos t)
    have := hB t
    positivity
  set δ : ℕ → ℝ := fun t => uu t ^ (2 * a) * ratio p (uu t) (yy t) with hδdef
  have hδpos : ∀ t, 0 < δ t := fun t => mul_pos (Real.rpow_pos_of_pos (hpos t) _) (hratio t)
  have hδ1 : ∀ t, 0 < 1 - δ t := by
    intro t
    have h1 := hhpos (t + 1)
    rw [hdec t] at h1
    exact pos_of_mul_pos_right h1 (hhpos t).le
  set ψ : ℕ → ℝ := fun t => h t ^ (-a) with hψdef
  -- the increments of `ψ`
  have hinc : ∀ t, ψ (t + 1) - ψ t = (1 + yy t ^ 2 * uu t ^ (2 * a)) ^ (-a) *
      ratio p (uu t) (yy t) * (((1 - δ t) ^ (-a) - 1) / δ t) := by
    intro t
    have hu2 : (uu t ^ 2) ^ (-a) * uu t ^ (2 * a) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos t).le, ← Real.rpow_add (hpos t)]
      norm_num
    simp only [hψdef]
    rw [hdec t, Real.mul_rpow (hhpos t).le (hδ1 t).le, hh t,
      Real.mul_rpow (pow_pos (hpos t) 2).le (hB t).le]
    have hδt : δ t = uu t ^ (2 * a) * ratio p (uu t) (yy t) := rfl
    have hinv : (uu t ^ 2) ^ (-a) = (uu t ^ (2 * a))⁻¹ := eq_inv_of_mul_eq_one_left hu2
    have hup : 0 < uu t ^ (2 * a) := Real.rpow_pos_of_pos (hpos t) _
    have hr := hratio t
    rw [hinv, hδt]
    field_simp
  -- the limits of the three factors
  have hA : Tendsto (fun t => (1 + yy t ^ 2 * uu t ^ (2 * a)) ^ (-a)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t => 1 + yy t ^ 2 * uu t ^ (2 * a)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((hy.pow 2).mul (hS.ur hκ0))
    simpa using h1.rpow_const (p := -a) (Or.inl one_ne_zero)
  have hR := hS.ratio_lim hp
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa using (hS.ur hκ0).mul hR
  have hslope : Tendsto (fun t => ((1 - δ t) ^ (-a) - 1) / δ t) atTop (𝓝 a) := by
    have h1 : Tendsto (fun t => -δ t) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa using hδlim.neg, Eventually.of_forall fun t => (neg_neg_iff_pos.mpr
        (hδpos t)).ne⟩
    have h2 := ((tendsto_slope_rpow (-a)).comp h1).neg
    simp only [neg_neg] at h2
    refine h2.congr' (Eventually.of_forall fun t => ?_)
    simp only [Function.comp]
    rw [show 1 + -δ t = 1 - δ t by ring, div_neg, neg_neg]
  have hinc_lim : Tendsto (fun t => ψ (t + 1) - ψ t) atTop (𝓝 (psiRate p)) := by
    have := (hA.mul hR).mul hslope
    have hval : 1 * ((cP p ^ conj p * ((p - 1) / p) + 1) ^ 2 / cP p ^ (2 * conj p - 2)) * a =
        psiRate p := by
      unfold psiRate
      ring
    rw [hval] at this
    exact this.congr' (Eventually.of_forall fun t => (hinc t).symm)
  -- Cesàro
  have hces := hinc_lim.cesaro
  have htel : ∀ T : ℕ, ∑ i ∈ range T, (ψ (i + 1) - ψ i) = ψ T - ψ 0 :=
    fun T => Finset.sum_range_sub ψ T
  have hψT : Tendsto (fun T : ℕ => ψ T / T) atTop (𝓝 (psiRate p)) := by
    have h0 : Tendsto (fun T : ℕ => ψ 0 / (T : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (ψ 0)
    have := hces.add h0
    rw [add_zero] at this
    refine this.congr' (eventually_atTop.mpr ⟨1, fun T hT => ?_⟩)
    rw [htel]
    have : (0 : ℝ) < T := by exact_mod_cast hT
    field_simp
    ring
  -- back to `h`
  have hfin := hψT.rpow_const (p := -(p / (p - 1))) (Or.inl (psiRate_pos hp).ne')
  rw [lbConst_eq hp] at hfin
  refine hfin.congr' (eventually_atTop.mpr ⟨1, fun T hT => ?_⟩)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hψpos : 0 < ψ T := Real.rpow_pos_of_pos (hhpos T) _
  simp only [hψdef]
  rw [Real.div_rpow (Real.rpow_pos_of_pos (hhpos T) _).le hT0.le, ← Real.rpow_mul (hhpos T).le,
    show -a * -(p / (p - 1)) = 1 by
      rw [ha]
      have : p ≠ 0 := by linarith
      have : p - 1 ≠ 0 := by linarith
      field_simp,
    Real.rpow_one, Real.rpow_neg hT0.le, div_inv_eq_mul]

end Lemmata.FWCurvatureLB
