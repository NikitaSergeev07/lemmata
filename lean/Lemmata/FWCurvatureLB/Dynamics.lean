module

public import Lemmata.FWCurvatureLB.Model

@[expose] public section

/-!
# One Frank–Wolfe step in the plane (Proposition 7, Corollary 8)

At `x = (1 - u, w)` the gradient is `(-2u, 2w)`, so Lemma 6 gives the atom
`(u^{q-1}, -sign(w) |w|^{q-1})/M^{q-1}` with `M = (u^q + |w|^q)^{1/q}`, and `u v₁ - w v₂ = M`. The
exact line search on the quadratic objective takes the unconstrained minimizer
`(u d₁ - w d₂)/(d₁² + d₂²)` whenever it is at most `1`. Writing `w = s |w|` with `s = ±1`, the
atom has `v₂ = -s |v₂|`, so `w d₁ + u d₂ = -s P` and `d₂ = -s |d₂|`, which gives Corollary 8.
-/

namespace Lemmata.FWCurvatureLB

open Lemmata.FrankWolfe

section Real

variable {p : ℝ}

theorem conj_gt_one (hp : 1 < p) : 1 < conj p := (holder_conj hp).symm.lt

theorem mQ_pos (hp : 1 < p) {u : ℝ} (hu : 0 < u) (w : ℝ) : 0 < mQ p u w := by
  have hq := conj_gt_one hp
  unfold mQ
  apply Real.rpow_pos_of_pos
  have := Real.rpow_pos_of_pos hu (conj p)
  have := Real.rpow_nonneg (abs_nonneg w) (conj p)
  linarith

theorem mQ_rpow (hp : 1 < p) {u : ℝ} (hu : 0 < u) (w : ℝ) :
    mQ p u w ^ conj p = u ^ conj p + |w| ^ conj p := by
  have hq := conj_gt_one hp
  unfold mQ
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]

theorem u_le_mQ (hp : 1 < p) {u : ℝ} (hu : 0 < u) (w : ℝ) : u ≤ mQ p u w := by
  have hq := conj_gt_one hp
  unfold mQ
  calc u = (u ^ conj p) ^ (1 / conj p) := by
        rw [← Real.rpow_mul hu.le, mul_one_div_cancel (by linarith), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
        (by linarith [Real.rpow_nonneg (abs_nonneg w) (conj p)]) (by positivity)

theorem u_lt_mQ (hp : 1 < p) {u : ℝ} (hu : 0 < u) {w : ℝ} (hw : w ≠ 0) : u < mQ p u w := by
  have hq := conj_gt_one hp
  unfold mQ
  calc u = (u ^ conj p) ^ (1 / conj p) := by
        rw [← Real.rpow_mul hu.le, mul_one_div_cancel (by linarith), Real.rpow_one]
    _ < _ := Real.rpow_lt_rpow (by positivity)
        (by linarith [Real.rpow_pos_of_pos (abs_pos.mpr hw) (conj p)]) (by positivity)

/-- The key identity `u v₁ - w v₂ = M`. -/
theorem key_identity (hp : 1 < p) {u : ℝ} (hu : 0 < u) (w : ℝ) :
    u * vOne p u w - w * vTwo p u w = mQ p u w := by
  have hq := conj_gt_one hp
  have hM := mQ_pos hp hu w
  have hMq : 0 < mQ p u w ^ (conj p - 1) := Real.rpow_pos_of_pos hM _
  have h1 : u * vOne p u w = u ^ conj p / mQ p u w ^ (conj p - 1) := by
    unfold vOne
    rw [mul_div_assoc', ← Real.rpow_one_add' hu.le (by linarith), add_sub_cancel]
  have h2 : -(w * vTwo p u w) = |w| ^ conj p / mQ p u w ^ (conj p - 1) := by
    unfold vTwo
    rw [show -(w * (-(|w| ^ (conj p - 1) / mQ p u w ^ (conj p - 1)) * Real.sign w)) =
      (Real.sign w * w) * |w| ^ (conj p - 1) / mQ p u w ^ (conj p - 1) by ring,
      sign_mul_self_eq_abs, abs_mul_rpow_sub_one _ _ hq]
  have h3 : (u ^ conj p + |w| ^ conj p) / mQ p u w ^ (conj p - 1) = mQ p u w := by
    rw [← mQ_rpow hp hu w, ← Real.rpow_sub hM, sub_sub_cancel, Real.rpow_one]
  rw [← h3, add_div, ← h1, ← h2]
  ring

theorem vOne_lt_one (hp : 1 < p) {u : ℝ} (hu : 0 < u) {w : ℝ} (hw : w ≠ 0) :
    vOne p u w < 1 := by
  have hq := conj_gt_one hp
  have hM := mQ_pos hp hu w
  unfold vOne
  rw [div_lt_one (Real.rpow_pos_of_pos hM _)]
  exact Real.rpow_lt_rpow hu.le (u_lt_mQ hp hu hw) (by linarith)

theorem vOne_nonneg (hp : 1 < p) {u : ℝ} (hu : 0 < u) (w : ℝ) : 0 ≤ vOne p u w := by
  have hM := mQ_pos hp hu w
  unfold vOne
  exact div_nonneg (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg hM.le _)

theorem abs_vTwo (hp : 1 < p) {u : ℝ} (hu : 0 < u) {w : ℝ} (hw : w ≠ 0) :
    |vTwo p u w| = |w| ^ (conj p - 1) / mQ p u w ^ (conj p - 1) := by
  have hM := mQ_pos hp hu w
  unfold vTwo
  rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg hM.le _))]
  rcases Real.sign_apply_eq_of_ne_zero w hw with h | h <;> rw [h] <;> simp

/-- The numerator of `γ⋆` is `u d₁ - w d₂ = M - u + u² + w²`. -/
theorem numer_identity (hp : 1 < p) {u : ℝ} (hu : 0 < u) (w : ℝ) :
    u * dOne p u w - w * dTwo p u w = mQ p u w - u + u ^ 2 + w ^ 2 := by
  have := key_identity hp hu w
  unfold dOne dTwo
  linarith [show u * (vOne p u w - 1 + u) - w * (vTwo p u w - w) =
    (u * vOne p u w - w * vTwo p u w) - u + u ^ 2 + w ^ 2 by ring]

theorem denom_pos (hp : 1 < p) {u : ℝ} (hu : 0 < u) (w : ℝ) :
    0 < dOne p u w ^ 2 + dTwo p u w ^ 2 := by
  have h := numer_identity hp hu w
  have hM := u_le_mQ hp hu w
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg (dOne p u w)) (sq_nonneg (dTwo p u w))) with
    h0 | h0
  · exfalso
    have h1 : dOne p u w = 0 := by nlinarith [sq_nonneg (dOne p u w), sq_nonneg (dTwo p u w)]
    have h2 : dTwo p u w = 0 := by nlinarith [sq_nonneg (dOne p u w), sq_nonneg (dTwo p u w)]
    rw [h1, h2] at h
    nlinarith [sq_nonneg w]
  · exact h0

theorem gammaStar_pos (hp : 1 < p) {u : ℝ} (hu : 0 < u) (w : ℝ) : 0 < gammaStar p u w := by
  have hM := u_le_mQ hp hu w
  unfold gammaStar
  apply div_pos _ (denom_pos hp hu w)
  nlinarith [sq_nonneg w]

end Real

section Plane

variable {n : ℕ}

theorem inner_e (a b c d : ℝ) :
    inner ℝ (a • e1 n + b • e2 n) (c • e1 n + d • e2 n) = a * c + b * d := by
  rw [inner_eq_sum]
  rw [Finset.sum_eq_add_of_mem (0 : Fin (n + 2)) 1 (Finset.mem_univ _) (Finset.mem_univ _)
    (by simp)]
  · simp [e1_apply, e2_apply]
  · intro i _ hi
    simp [e1_apply, e2_apply, hi.1, hi.2]

theorem norm_sq_e (a b : ℝ) : ‖a • e1 n + b • e2 n‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e]
  ring

end Plane

namespace Proof

theorem one_step : OneStep := by
  intro n p hp u w hu
  have hq := conj_gt_one hp
  have hM := mQ_pos hp hu w
  -- the atom
  have hvertex : lmoVertex p (2 • ((1 - u) • e1 n + w • e2 n - e1 n)) =
      vOne p u w • e1 n + vTwo p u w • e2 n := by
    set g : EuclideanSpace ℝ (Fin (n + 2)) := 2 • ((1 - u) • e1 n + w • e2 n - e1 n) with hg
    have hgi : ∀ i, g i = if i = 0 then -2 * u else if i = 1 then 2 * w else 0 := by
      intro i
      rw [hg]
      by_cases h0 : i = 0
      · subst h0
        simp [e1_apply, e2_apply]
      · by_cases h1 : i = 1
        · subst h1
          simp [e1_apply, e2_apply]
        · simp [e1_apply, e2_apply, h0, h1]
    have hN : ∑ j, |g j| ^ conj p = 2 ^ conj p * (u ^ conj p + |w| ^ conj p) := by
      rw [Finset.sum_eq_add_of_mem (0 : Fin (n + 2)) 1 (Finset.mem_univ _) (Finset.mem_univ _)
        (by simp)]
      · rw [hgi, hgi]
        simp only [ite_true, show (1 : Fin (n + 2)) ≠ 0 by simp, ite_false]
        rw [abs_mul, abs_mul, abs_neg, abs_two, Real.mul_rpow (by norm_num) (abs_nonneg _),
          Real.mul_rpow (by norm_num) (abs_nonneg _), abs_of_pos hu]
        ring
      · intro i _ hi
        rw [hgi]
        simp [hi.1, hi.2, Real.zero_rpow (by linarith : conj p ≠ 0)]
    have hD : (∑ j, |g j| ^ conj p) ^ ((conj p - 1) / conj p) =
        2 ^ (conj p - 1) * mQ p u w ^ (conj p - 1) := by
      rw [hN, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
        mul_div_cancel₀ _ (by linarith : conj p ≠ 0)]
      congr 1
      unfold mQ
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      field_simp
    have h2 : (0 : ℝ) < 2 ^ (conj p - 1) := by positivity
    have hMq : 0 < mQ p u w ^ (conj p - 1) := Real.rpow_pos_of_pos hM _
    ext i
    simp only [lmoVertex, PiLp.toLp_apply, hD]
    rw [hgi]
    by_cases h0 : i = 0
    · subst h0
      simp only [ite_true, PiLp.add_apply, PiLp.smul_apply, e1_apply, e2_apply, smul_eq_mul]
      rw [Real.sign_of_neg (by linarith), abs_mul, abs_neg, abs_two, abs_of_pos hu,
        Real.mul_rpow (by norm_num) hu.le]
      simp only [show (0 : Fin (n + 2)) ≠ 1 by simp, ite_false, mul_one, mul_zero, add_zero]
      unfold vOne
      field_simp
    · by_cases h1 : i = 1
      · subst h1
        simp only [h0, ite_false, ite_true, PiLp.add_apply, PiLp.smul_apply, e1_apply, e2_apply,
          smul_eq_mul, mul_zero, zero_add, mul_one]
        rw [abs_mul, abs_two, Real.mul_rpow (by norm_num) (abs_nonneg _)]
        have hs : Real.sign (2 * w) = Real.sign w := by
          rcases lt_trichotomy w 0 with h | h | h
          · rw [Real.sign_of_neg h, Real.sign_of_neg (by linarith)]
          · subst h; simp
          · rw [Real.sign_of_pos h, Real.sign_of_pos (by linarith)]
        rw [hs]
        unfold vTwo
        field_simp
      · simp [h0, h1, e1_apply, e2_apply]
  refine ⟨hvertex, numer_identity hp hu w, gammaStar_pos hp hu w,
    fun x v γ t hrun hxt hγ1 => ?_⟩
  obtain ⟨⟨-, hstep⟩, hels⟩ := hrun
  obtain ⟨hvC, hlmo, hγ, hupd⟩ := hstep t
  -- the atom is the vertex of Lemma 6
  set g : EuclideanSpace ℝ (Fin (n + 2)) := (2 : ℝ) • (x t - e1 n) with hg
  have hne : x t ≠ e1 n := by
    intro h
    rw [hxt] at h
    have := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 2)) => z 0) h
    simp [e1_apply, e2_apply] at this
    linarith
  have hg0 : g ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
  have hfd : ∀ y, fderiv ℝ (projObj n) (x t) y = inner ℝ g y := by
    intro y
    rw [fderiv_projObj_apply, hg, real_inner_smul_left]
  obtain ⟨hmem, -, -, huniq⟩ := lmo_closed_form (n + 2) p hp g hg0
  have hv : v t = vOne p u w • e1 n + vTwo p u w • e2 n := by
    rw [huniq (v t) hvC (by have := hlmo (lmoVertex p g) hmem; rwa [hfd, hfd] at this)]
    rw [← hvertex, hg, hxt]
    congr 1
    rw [two_smul, two_smul]
  -- the step size: exact line search equals the short step `γ⋆`
  have hxv : x t ≠ v t := by
    intro h
    have h1 := numer_identity hp hu w
    have hM' := u_le_mQ hp hu w
    rw [hxt, hv] at h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 2)) => z 0) h
    have h1' := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 2)) => z 1) h
    simp [e1_apply, e2_apply] at h0 h1'
    have hd1 : dOne p u w = 0 := by unfold dOne; linarith
    have hd2 : dTwo p u w = 0 := by unfold dTwo; linarith
    rw [hd1, hd2] at h1
    nlinarith [sq_nonneg w]
  have hdiff : x t - v t = (-dOne p u w) • e1 n + (-dTwo p u w) • e2 n := by
    rw [hxt, hv]
    unfold dOne dTwo
    module
  have hxe : x t - e1 n = (-u) • e1 n + w • e2 n := by
    rw [hxt]
    module
  have hG : fderiv ℝ (projObj n) (x t) (x t - v t) =
      2 * (mQ p u w - u + u ^ 2 + w ^ 2) := by
    rw [fderiv_projObj_apply, hxe, hdiff, inner_e, ← numer_identity hp hu w]
    ring
  have hNn : ‖x t - v t‖ ^ 2 = dOne p u w ^ 2 + dTwo p u w ^ 2 := by
    rw [hdiff, norm_sq_e]
    ring
  have hshort : min 1 (fderiv ℝ (projObj n) (x t) (x t - v t) / (2 * ‖x t - v t‖ ^ 2)) =
      gammaStar p u w := by
    rw [hG, hNn]
    unfold gammaStar
    rw [show 2 * (mQ p u w - u + u ^ 2 + w ^ 2) / (2 * (dOne p u w ^ 2 + dTwo p u w ^ 2)) =
      (mQ p u w - u + u ^ 2 + w ^ 2) / (dOne p u w ^ 2 + dTwo p u w ^ 2) by
        field_simp]
    exact min_eq_right hγ1
  have hG0 : 0 ≤ fderiv ℝ (projObj n) (x t) (x t - v t) := by
    rw [hG]
    nlinarith [u_le_mQ hp hu w, sq_nonneg w]
  obtain ⟨hmin, huniq'⟩ := short_step_exact n (x t) (v t) hxv hG0
  have hγt : γ t = gammaStar p u w := by
    have hmemγ : min 1 (fderiv ℝ (projObj n) (x t) (x t - v t) / (2 * ‖x t - v t‖ ^ 2)) ∈
        Set.Icc (0 : ℝ) 1 := by
      rw [hshort]
      exact ⟨(gammaStar_pos hp hu w).le, hγ1⟩
    rw [huniq' (γ t) hγ (hels t _ hmemγ), hshort]
  refine ⟨hv, hγt, ?_⟩
  rw [hupd, hγt, hxt, hv]
  unfold dOne dTwo
  module

theorem ratio_identity : RatioIdentity := by
  intro p hp u w hu hw
  have hq := conj_gt_one hp
  have hv1 := vOne_lt_one hp hu hw
  have hv2 := abs_vTwo hp hu hw
  have hM := mQ_pos hp hu w
  have hv2pos : 0 < |vTwo p u w| := by
    rw [hv2]
    exact div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hw) _) (Real.rpow_pos_of_pos hM _)
  set P := |w| * (1 - vOne p u w) + u * |vTwo p u w| with hP
  have hPpos : 0 < P := by
    have : 0 < |w| * (1 - vOne p u w) := mul_pos (abs_pos.mpr hw) (by linarith)
    have : 0 ≤ u * |vTwo p u w| := mul_nonneg hu.le (abs_nonneg _)
    linarith
  have hden := denom_pos hp hu w
  set D := dOne p u w ^ 2 + dTwo p u w ^ 2 with hD
  have hγ : gammaStar p u w = (u * dOne p u w - w * dTwo p u w) / D := by
    unfold gammaStar
    rw [numer_identity hp hu w]
  -- write `w = s |w|` with `s = ±1`
  set A := |w| ^ (conj p - 1) / mQ p u w ^ (conj p - 1) with hA
  have hApos : 0 < A := by rw [← hv2]; exact hv2pos
  obtain ⟨s, hs1, hws, hv2s⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ w = s * |w| ∧
      vTwo p u w = -s * |vTwo p u w| := by
    rcases lt_or_gt_of_ne hw with h | h
    · have hvT : vTwo p u w = A := by
        unfold vTwo
        rw [Real.sign_of_neg h, hA]
        ring
      refine ⟨-1, by norm_num, by rw [abs_of_neg h]; ring, ?_⟩
      rw [hvT, abs_of_pos hApos]
      ring
    · have hvT : vTwo p u w = -A := by
        unfold vTwo
        rw [Real.sign_of_pos h, hA]
        ring
      refine ⟨1, by norm_num, by rw [abs_of_pos h]; ring, ?_⟩
      rw [hvT, abs_neg, abs_of_pos hApos]
      ring
  have habs_s : |s| = 1 := by
    have : |s| ^ 2 = 1 := by rw [sq_abs]; exact hs1
    nlinarith [abs_nonneg s]
  have hcross : w * dOne p u w + u * dTwo p u w = -s * P := by
    have e : w * dOne p u w + u * dTwo p u w = w * (vOne p u w - 1) + u * vTwo p u w := by
      unfold dOne dTwo
      ring
    rw [e, hP]
    linear_combination (vOne p u w - 1) * hws + u * hv2s
  have hd2 : dTwo p u w = -s * (|vTwo p u w| + |w|) := by
    unfold dTwo
    linear_combination hv2s - hws
  have habsd2 : |dTwo p u w| = |vTwo p u w| + |w| := by
    rw [hd2, abs_mul, abs_neg, habs_s, one_mul, abs_of_nonneg (by positivity)]
  have hu' : u - gammaStar p u w * dOne p u w = |dTwo p u w| * P / D := by
    rw [hγ, show u - (u * dOne p u w - w * dTwo p u w) / D * dOne p u w =
      (u * D - (u * dOne p u w - w * dTwo p u w) * dOne p u w) / D by field_simp]
    congr 1
    rw [habsd2]
    linear_combination u * hD + dTwo p u w * hcross - s * P * hd2 +
      P * (|vTwo p u w| + |w|) * hs1
  have hw' : w + gammaStar p u w * dTwo p u w = dOne p u w * (-s * P) / D := by
    rw [hγ, show w + (u * dOne p u w - w * dTwo p u w) / D * dTwo p u w =
      (w * D + (u * dOne p u w - w * dTwo p u w) * dTwo p u w) / D by field_simp]
    congr 1
    linear_combination w * hD + dOne p u w * hcross
  have habsw' : |w + gammaStar p u w * dTwo p u w| = |dOne p u w| * P / D := by
    rw [hw', abs_div, abs_of_pos hden, abs_mul, abs_mul, abs_neg, habs_s, one_mul,
      abs_of_pos hPpos]
  refine ⟨hPpos, hu', habsw', fun hd1 h0 => ?_⟩
  have : |w + gammaStar p u w * dTwo p u w| = 0 := by rw [h0, abs_zero]
  rw [habsw'] at this
  have : 0 < |dOne p u w| * P / D := div_pos (mul_pos (abs_pos.mpr hd1) hPpos) hden
  linarith

end Proof

end Lemmata.FWCurvatureLB
