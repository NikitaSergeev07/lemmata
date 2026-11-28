module

public import Lemmata.FWCurvatureLB.Lmo
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

/-!
# `ℓ^p` balls are `p`-uniformly convex

For `p ≥ 2`, Clarkson's inequality `|(a+b)/2|^p + |(a-b)/2|^p ≤ (|a|^p + |b|^p)/2` bounds the
midpoint gap of `t ↦ |t|^p` from below by `2^{-p} |a - b|^p`, and splitting a convex combination
through the midpoint gives the gap `2^{1-p} η (1 - η) |a - b|^p`. Summed over the coordinates, a
convex combination of two points of `B_p` lies in `B_p` with room `δ` in `∑ |·|^p`, and by
Minkowski's inequality a step of length `δ/p` in any direction of Euclidean length one stays in
`B_p`. The `ℓ^p` and Euclidean norms are compared by Jensen's inequality.
-/

namespace Lemmata.FWCurvatureLB

open Finset

theorem abs_rpow_eq_sq_rpow (a p : ℝ) : |a| ^ p = (a ^ 2) ^ (p / 2) := by
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg a)]
  congr 1
  push_cast
  ring

/-- Clarkson's inequality for real numbers, `p ≥ 2`. -/
theorem clarkson {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) :
    |(a + b) / 2| ^ p + |(a - b) / 2| ^ p ≤ (|a| ^ p + |b| ^ p) / 2 := by
  have hr : 1 ≤ p / 2 := by linarith
  rw [abs_rpow_eq_sq_rpow, abs_rpow_eq_sq_rpow ((a - b) / 2), abs_rpow_eq_sq_rpow a,
    abs_rpow_eq_sq_rpow b]
  have h1 := Real.add_rpow_le_rpow_add (sq_nonneg ((a + b) / 2)) (sq_nonneg ((a - b) / 2)) hr
  have e : ((a + b) / 2) ^ 2 + ((a - b) / 2) ^ 2 = 1 / 2 * a ^ 2 + 1 / 2 * b ^ 2 := by ring
  rw [e] at h1
  have h2 := (convexOn_rpow hr).2 (Set.mem_Ici.mpr (sq_nonneg a)) (Set.mem_Ici.mpr (sq_nonneg b))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h2
  linarith

theorem abs_rpow_convex {p : ℝ} (hp : 1 ≤ p) {a b c s : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hsc : s + c = 1) : |s * a + c * b| ^ p ≤ s * |a| ^ p + c * |b| ^ p := by
  have h1 : |s * a + c * b| ≤ s * |a| + c * |b| := by
    calc |s * a + c * b| ≤ |s * a| + |c * b| := abs_add_le _ _
      _ = s * |a| + c * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hc]
  have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith : (0 : ℝ) ≤ p)
  have h3 := (convexOn_rpow hp).2 (Set.mem_Ici.mpr (abs_nonneg a))
    (Set.mem_Ici.mpr (abs_nonneg b)) hs hc hsc
  simp only [smul_eq_mul] at h3
  linarith

/-- The convexity gap of `t ↦ |t|^p`, `p ≥ 2`: at least `2^{1-p} η (1 - η) |a - b|^p`. -/
theorem abs_rpow_gap {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    |η * a + (1 - η) * b| ^ p ≤
      η * |a| ^ p + (1 - η) * |b| ^ p - 2 ^ (1 - p) * (η * (1 - η)) * |a - b| ^ p := by
  have hp1 : 1 ≤ p := by linarith
  have hmid := clarkson hp a b
  have hhalf : |(a - b) / 2| ^ p = 2 ^ (-p) * |a - b| ^ p := by
    rw [abs_div, abs_two, Real.div_rpow (abs_nonneg _) (by norm_num), Real.rpow_neg (by norm_num)]
    ring
  rw [hhalf] at hmid
  have h2 : (2 : ℝ) ^ (1 - p) = 2 * 2 ^ (-p) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_neg (by norm_num)]
    ring
  have hg : 0 ≤ 2 ^ (-p) * |a - b| ^ p :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _)
  set G := 2 ^ (-p) * |a - b| ^ p with hG
  have hfin : 2 ^ (1 - p) * (η * (1 - η)) * |a - b| ^ p = 2 * (η * (1 - η)) * G := by
    rw [h2, hG]; ring
  rw [hfin]
  have hηG : 0 ≤ η * η * G := mul_nonneg (mul_nonneg h0 h0) hg
  have hηG' : 0 ≤ (1 - η) * (1 - η) * G :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hg
  rcases le_total η (1 / 2) with hη | hη
  · -- `η a + (1 - η) b = 2η · (a + b)/2 + (1 - 2η) · b`
    have e : η * a + (1 - η) * b = (2 * η) * ((a + b) / 2) + (1 - 2 * η) * b := by ring
    rw [e]
    have hc := abs_rpow_convex hp1 (a := (a + b) / 2) (b := b) (by linarith : (0 : ℝ) ≤ 2 * η)
      (by linarith : (0 : ℝ) ≤ 1 - 2 * η) (by ring)
    have hk : 2 * η * (|(a + b) / 2| ^ p) ≤ 2 * η * ((|a| ^ p + |b| ^ p) / 2 - G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    calc |2 * η * ((a + b) / 2) + (1 - 2 * η) * b| ^ p
        ≤ 2 * η * |(a + b) / 2| ^ p + (1 - 2 * η) * |b| ^ p := hc
      _ ≤ 2 * η * ((|a| ^ p + |b| ^ p) / 2 - G) + (1 - 2 * η) * |b| ^ p := by linarith
      _ = η * |a| ^ p + (1 - η) * |b| ^ p - 2 * (η * (1 - η)) * G - 2 * (η * η * G) := by ring
      _ ≤ η * |a| ^ p + (1 - η) * |b| ^ p - 2 * (η * (1 - η)) * G := by linarith
  · -- `η a + (1 - η) b = (2η - 1) · a + (2 - 2η) · (a + b)/2`
    have e : η * a + (1 - η) * b = (2 * η - 1) * a + (2 - 2 * η) * ((a + b) / 2) := by ring
    rw [e]
    have hc := abs_rpow_convex hp1 (a := a) (b := (a + b) / 2)
      (by linarith : (0 : ℝ) ≤ 2 * η - 1) (by linarith : (0 : ℝ) ≤ 2 - 2 * η) (by ring)
    have hk : (2 - 2 * η) * (|(a + b) / 2| ^ p) ≤ (2 - 2 * η) * ((|a| ^ p + |b| ^ p) / 2 - G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    calc |(2 * η - 1) * a + (2 - 2 * η) * ((a + b) / 2)| ^ p
        ≤ (2 * η - 1) * |a| ^ p + (2 - 2 * η) * |(a + b) / 2| ^ p := hc
      _ ≤ (2 * η - 1) * |a| ^ p + (2 - 2 * η) * ((|a| ^ p + |b| ^ p) / 2 - G) := by linarith
      _ = η * |a| ^ p + (1 - η) * |b| ^ p - 2 * (η * (1 - η)) * G -
            2 * ((1 - η) * (1 - η) * G) := by ring
      _ ≤ η * |a| ^ p + (1 - η) * |b| ^ p - 2 * (η * (1 - η)) * G := by linarith

variable {d : ℕ}

/-- `‖a‖₂^p ≤ (d + 1)^{p/2 - 1} ∑ |a_i|^p` for `p ≥ 2`. -/
theorem norm_rpow_le_sum {p : ℝ} (hp : 2 ≤ p) (a : EuclideanSpace ℝ (Fin d)) :
    ((d : ℝ) + 1) ^ (1 - p / 2) * ‖a‖ ^ p ≤ ∑ i, |a i| ^ p := by
  have hr : 1 ≤ p / 2 := by linarith
  have hnorm : ‖a‖ ^ p = (∑ i, a i ^ 2) ^ (p / 2) := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul
      (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  rw [hnorm]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [Real.zero_rpow (by linarith)]
    simp
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  -- Jensen with weights `1/d`
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ : Fin d => 1 / (d : ℝ))
    (fun i => a i ^ 2) (fun _ _ => by positivity) (by simp [Finset.card_univ]; field_simp)
    (fun i _ => sq_nonneg _) hr
  rw [← Finset.mul_sum, ← Finset.mul_sum, Real.mul_rpow (by positivity)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hJ
  have hterm : ∀ i, (a i ^ 2) ^ (p / 2) = |a i| ^ p := fun i => (abs_rpow_eq_sq_rpow _ _).symm
  simp only [hterm] at hJ
  -- `(1/d)^{p/2} S ≤ (1/d) T` gives `d^{1 - p/2} S ≤ T`
  set S := (∑ i, a i ^ 2) ^ (p / 2) with hS
  set T := ∑ i, |a i| ^ p with hT
  have hS0 : 0 ≤ S := Real.rpow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _
  have h1 : (d : ℝ) ^ (1 - p / 2) * S ≤ T := by
    have e1 : (1 / (d : ℝ)) ^ (p / 2) = (d : ℝ) ^ (1 - p / 2) * (1 / d) := by
      rw [one_div, Real.inv_rpow hd0.le, Real.rpow_sub hd0, Real.rpow_one]
      field_simp
    rw [e1] at hJ
    have e2 : (d : ℝ) ^ (1 - p / 2) * (1 / d) * S = 1 / d * ((d : ℝ) ^ (1 - p / 2) * S) := by
      ring
    rw [e2] at hJ
    exact le_of_mul_le_mul_left hJ (by positivity)
  have h2 : ((d : ℝ) + 1) ^ (1 - p / 2) ≤ (d : ℝ) ^ (1 - p / 2) :=
    Real.rpow_le_rpow_of_nonpos hd0 (by linarith) (by linarith)
  nlinarith

/-- A Euclidean unit vector has `∑ |z_i|^p ≤ 1` for `p ≥ 2`. -/
theorem sum_rpow_le_one {p : ℝ} (hp : 2 ≤ p) {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ = 1) :
    ∑ i, |z i| ^ p ≤ 1 := by
  have hsq : ∑ i, z i ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq z
    rw [hz] at this
    have h2 := congrArg (· ^ 2) this
    simp only [one_pow, Real.norm_eq_abs, sq_abs] at h2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h2
    exact h2.symm
  calc ∑ i, |z i| ^ p ≤ ∑ i, z i ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hzi : |z i| ≤ 1 := by
          have := Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _)
            (Finset.mem_univ i)
          rw [hsq] at this
          rw [← sq_abs] at this
          nlinarith [abs_nonneg (z i)]
        rw [← sq_abs, ← Real.rpow_natCast]
        push_cast
        rcases eq_or_lt_of_le (abs_nonneg (z i)) with h | h
        · rw [← h, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
        · exact Real.rpow_le_rpow_of_exponent_ge h hzi hp
    _ = 1 := hsq

namespace Proof

theorem lp_ball_uniformly_convex : LpBallUniformlyConvex := by
  intro d p hp
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  set α := 2 ^ (1 - p) * ((d : ℝ) + 1) ^ (1 - p / 2) / p with hα
  refine ⟨α, by positivity, fun x hx y hy η hη z hz => ?_⟩
  obtain ⟨hη0, hη1⟩ := hη
  set m := η • x + (1 - η) • y with hm
  set δ := 2 ^ (1 - p) * (η * (1 - η)) * ∑ i, |x i - y i| ^ p with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hη0 (by linarith)))
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  -- `∑ |m_i|^p ≤ 1 - δ`
  have hmS : ∑ i, |m i| ^ p ≤ 1 - δ := by
    have hx' : ∑ i, |x i| ^ p ≤ 1 := hx
    have hy' : ∑ i, |y i| ^ p ≤ 1 := hy
    have : ∀ i, |m i| ^ p ≤ η * |x i| ^ p + (1 - η) * |y i| ^ p -
        2 ^ (1 - p) * (η * (1 - η)) * |x i - y i| ^ p := by
      intro i
      have := abs_rpow_gap hp (x i) (y i) hη0 hη1
      simpa [hm] using this
    calc ∑ i, |m i| ^ p ≤ ∑ i, (η * |x i| ^ p + (1 - η) * |y i| ^ p -
          2 ^ (1 - p) * (η * (1 - η)) * |x i - y i| ^ p) := Finset.sum_le_sum fun i _ => this i
      _ = η * ∑ i, |x i| ^ p + (1 - η) * ∑ i, |y i| ^ p - δ := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
      _ ≤ 1 - δ := by nlinarith
  have hδ1 : δ ≤ 1 := by
    have : 0 ≤ ∑ i, |m i| ^ p := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
    linarith
  -- the step length is at most `δ/p`
  set ε := η * (1 - η) * α * ‖x - y‖ ^ p with hε
  have hε0 : 0 ≤ ε := mul_nonneg (mul_nonneg (mul_nonneg hη0 (by linarith)) (by positivity))
    (Real.rpow_nonneg (norm_nonneg _) _)
  have hεδ : ε ≤ δ / p := by
    have hcmp := norm_rpow_le_sum hp (x - y)
    have hxy : ∑ i, |(x - y) i| ^ p = ∑ i, |x i - y i| ^ p := by simp
    rw [hxy] at hcmp
    have hc : 0 ≤ 2 ^ (1 - p) * (η * (1 - η)) / p :=
      div_nonneg (mul_nonneg (by positivity) (mul_nonneg hη0 (by linarith))) hp0.le
    calc ε = 2 ^ (1 - p) * (η * (1 - η)) / p * (((d : ℝ) + 1) ^ (1 - p / 2) * ‖x - y‖ ^ p) := by
          rw [hε, hα]; ring
      _ ≤ 2 ^ (1 - p) * (η * (1 - η)) / p * ∑ i, |x i - y i| ^ p :=
          mul_le_mul_of_nonneg_left hcmp hc
      _ = δ / p := by rw [hδ]; ring
  -- Minkowski's inequality
  have hMk := Real.Lp_add_le Finset.univ (fun i => m i) (fun i => ε * z i) hp1
  have hz' : (∑ i, |ε * z i| ^ p) ^ (1 / p) ≤ ε := by
    have e : ∑ i, |ε * z i| ^ p = ε ^ p * ∑ i, |z i| ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_of_nonneg hε0, Real.mul_rpow hε0 (abs_nonneg _)]
    have hz0 : 0 ≤ ∑ i, |z i| ^ p := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
    rw [e, Real.mul_rpow (Real.rpow_nonneg hε0 _) hz0, ← Real.rpow_mul hε0,
      mul_one_div_cancel hp0.ne', Real.rpow_one]
    have h2 : (∑ i, |z i| ^ p) ^ (1 / p) ≤ 1 :=
      Real.rpow_le_one hz0 (sum_rpow_le_one hp hz) (by positivity)
    have h3 : 0 ≤ (∑ i, |z i| ^ p) ^ (1 / p) := Real.rpow_nonneg hz0 _
    nlinarith
  have hm' : (∑ i, |m i| ^ p) ^ (1 / p) ≤ 1 - δ / p := by
    calc (∑ i, |m i| ^ p) ^ (1 / p) ≤ (1 - δ) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) hmS
            (by positivity)
      _ = (1 + -δ) ^ (1 / p) := by ring_nf
      _ ≤ 1 + 1 / p * -δ := rpow_one_add_le_one_add_mul_self (by linarith) (by positivity)
          (by rw [div_le_one hp0]; exact hp1)
      _ = 1 - δ / p := by ring
  have htot : (∑ i, |m i + ε * z i| ^ p) ^ (1 / p) ≤ 1 := by linarith
  have hsum : ∑ i, |m i + ε * z i| ^ p ≤ 1 := by
    by_contra h
    push Not at h
    have := Real.one_lt_rpow h (by positivity : (0 : ℝ) < 1 / p)
    linarith
  show ∑ i, |(m + ε • z) i| ^ p ≤ 1
  simpa [PiLp.add_apply, PiLp.smul_apply] using hsum

end Proof

end Lemmata.FWCurvatureLB
