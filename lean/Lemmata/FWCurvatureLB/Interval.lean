module

public import Lemmata.FWCurvatureLB.Limits

@[expose] public section

/-!
# The limit map and an invariant interval

The limit map `F(y) = y^{1-q} - y/p` has the fixed point `C_p = (p/(p+1))^{1/q}`, where
`|F'(C_p)| = 2/(p-1)`. For `p > 3` this is less than `1`, so `F` is a contraction with factor
`λ = (p+1)/(2(p-1)) < 1` on a small interval `J` around `C_p`, which it maps into itself with room
`(1 - λ)δ` to spare.
-/

namespace Lemmata.FWCurvatureLB

open Filter Topology

variable {p : ℝ}

theorem cP_pos (hp : 1 < p) : 0 < cP p := Real.rpow_pos_of_pos (by positivity) _

theorem cP_rpow (hp : 1 < p) : cP p ^ conj p = p / (p + 1) := by
  have hq := conj_gt_one hp
  unfold cP
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]

theorem fMap_cP (hp : 1 < p) : fMap p (cP p) = cP p := by
  have hc := cP_pos hp
  have h1 : cP p ^ (1 - conj p) = cP p * (cP p ^ conj p)⁻¹ := by
    rw [Real.rpow_sub hc, Real.rpow_one, div_eq_mul_inv]
  unfold fMap
  rw [h1, cP_rpow hp]
  have : p ≠ 0 := by linarith
  have : p + 1 ≠ 0 := by linarith
  field_simp
  ring

theorem hasDerivAt_fMap {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fMap p) ((1 - conj p) * y ^ (-conj p) - 1 / p) y := by
  have h1 := Real.hasDerivAt_rpow_const (x := y) (p := 1 - conj p) (Or.inl hy.ne')
  have h2 := (hasDerivAt_id y).div_const p
  have h3 := h1.sub h2
  rw [show 1 - conj p - 1 = -conj p by ring] at h3
  exact h3

/-- The invariant interval for `p > 3`. -/
theorem interval_exists (hp : 3 < p) :
    ∃ δ > 0, 0 < cP p - δ ∧
      (∀ y ∈ Set.Icc (cP p - δ) (cP p + δ), y ^ conj p < p / 2) ∧
      ∀ y₁ ∈ Set.Icc (cP p - δ) (cP p + δ), ∀ y₂ ∈ Set.Icc (cP p - δ) (cP p + δ),
        |fMap p y₁ - fMap p y₂| ≤ (p + 1) / (2 * (p - 1)) * |y₁ - y₂| := by
  have hp1 : 1 < p := by linarith
  have hq := conj_gt_one hp1
  have hc := cP_pos hp1
  set lam := (p + 1) / (2 * (p - 1)) with hlam
  -- the derivative bound near `C_p`
  have hk : ContinuousAt (fun y : ℝ => (conj p - 1) * y ^ (-conj p) + 1 / p) (cP p) :=
    ((continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hc.ne'))).add
      continuousAt_const)
  have hkval : (conj p - 1) * cP p ^ (-conj p) + 1 / p < lam := by
    rw [Real.rpow_neg hc.le, cP_rpow hp1, hlam]
    unfold conj
    have : p - 1 ≠ 0 := by linarith
    have : p ≠ 0 := by linarith
    have e : (p / (p - 1) - 1) * (p / (p + 1))⁻¹ + 1 / p = 2 / (p - 1) := by
      field_simp
      ring
    rw [e, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.mp (hk.eventually (gt_mem_nhds hkval))
  have hz : ContinuousAt (fun y : ℝ => y ^ conj p) (cP p) :=
    Real.continuousAt_rpow_const _ _ (Or.inl hc.ne')
  have hzval : cP p ^ conj p < p / 2 := by
    rw [cP_rpow hp1, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.mp (hz.eventually (gt_mem_nhds hzval))
  set δ := min (min δ₁ δ₂) (cP p) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < δ₁ := by
    have := min_le_left (min δ₁ δ₂) (cP p)
    have := min_le_left δ₁ δ₂
    linarith
  have hδ2 : δ < δ₂ := by
    have := min_le_left (min δ₁ δ₂) (cP p)
    have := min_le_right δ₁ δ₂
    linarith
  have hδc : δ < cP p := by
    have := min_le_right (min δ₁ δ₂) (cP p)
    linarith
  have hdist : ∀ y ∈ Set.Icc (cP p - δ) (cP p + δ), dist y (cP p) ≤ δ := by
    intro y hy
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  refine ⟨δ, hδ0, by linarith, fun y hy => h2 (lt_of_le_of_lt (hdist y hy) hδ2), ?_⟩
  -- Lipschitz bound by the mean value theorem
  intro y₁ hy₁ y₂ hy₂
  have hpos : ∀ y ∈ Set.Icc (cP p - δ) (cP p + δ), 0 < y := fun y hy => by linarith [hy.1]
  have hderiv : ∀ y ∈ Set.Icc (cP p - δ) (cP p + δ),
      HasDerivWithinAt (fMap p) ((1 - conj p) * y ^ (-conj p) - 1 / p)
        (Set.Icc (cP p - δ) (cP p + δ)) y :=
    fun y hy => (hasDerivAt_fMap (hpos y hy)).hasDerivWithinAt
  have hbound : ∀ y ∈ Set.Icc (cP p - δ) (cP p + δ),
      ‖(1 - conj p) * y ^ (-conj p) - 1 / p‖ ≤ lam := by
    intro y hy
    have hk' := h1 (lt_of_le_of_lt (hdist y hy) hδ1)
    have hy0 := hpos y hy
    have : 0 ≤ y ^ (-conj p) := Real.rpow_nonneg hy0.le _
    rw [Real.norm_eq_abs, abs_of_nonpos (by
      have : 0 ≤ (conj p - 1) * y ^ (-conj p) := mul_nonneg (by linarith) this
      have : 0 < 1 / p := by positivity
      nlinarith)]
    have hk'' : (conj p - 1) * y ^ (-conj p) + 1 / p < lam := hk'
    linarith
  have := (convex_Icc (cP p - δ) (cP p + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound hy₂ hy₁
  simpa [Real.norm_eq_abs] using this

/-- A perturbed contraction tends to zero. -/
theorem tendsto_zero_of_contract {e b : ℕ → ℝ} {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (he : ∀ t, 0 ≤ e t) (hb : Tendsto b atTop (𝓝 0)) (hrec : ∀ t, e (t + 1) ≤ lam * e t + b t) :
    Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- eventually `b t ≤ (1 - lam) ε/2`
  obtain ⟨t₀, ht₀⟩ := (Metric.tendsto_atTop.mp hb) ((1 - lam) * ε / 2) (by
    have : 0 < 1 - lam := by linarith
    positivity)
  -- `e (t₀ + k) - ε/2 ≤ lam^k (e t₀ - ε/2)`
  have hk : ∀ k, e (t₀ + k) - ε / 2 ≤ lam ^ k * (e t₀ - ε / 2) ∨ e (t₀ + k) ≤ ε / 2 := by
    intro k
    induction k with
    | zero => left; simp
    | succ k ih =>
      have hbk : b (t₀ + k) ≤ (1 - lam) * ε / 2 := by
        have := ht₀ (t₀ + k) (by omega)
        rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans this.le
      have hstep := hrec (t₀ + k)
      rw [show t₀ + (k + 1) = t₀ + k + 1 by ring]
      rcases ih with ih | ih
      · rcases le_or_gt (e (t₀ + k)) (ε / 2) with h | h
        · right
          nlinarith
        · left
          have : lam * (e (t₀ + k) - ε / 2) ≤ lam * (lam ^ k * (e t₀ - ε / 2)) :=
            mul_le_mul_of_nonneg_left ih hl0
          rw [pow_succ]
          nlinarith
      · right
        nlinarith
  have hpow : Tendsto (fun k => lam ^ k * (e t₀ - ε / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hl0 hl1).mul_const (e t₀ - ε / 2)
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp hpow) (ε / 2) (by positivity)
  refine ⟨t₀ + k₀, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = t₀ + k := ⟨t - t₀, by omega⟩
  have hk1 := hk₀ k (by omega)
  rw [Real.dist_eq, sub_zero] at hk1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he _)]
  rcases hk k with h | h
  · have := (le_abs_self _).trans_lt hk1
    linarith
  · linarith

end Lemmata.FWCurvatureLB
