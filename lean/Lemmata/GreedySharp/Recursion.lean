module

public import Lemmata.GreedySharp.Statement
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# The sharpness recursion

The values `x_i = f(S_i)` of the greedy algorithm satisfy
`x_{i+1} ≥ h(x_i) = x_i + (a - x_i)^{1-θ} a^θ/(kc)` while `x_i < a = f(S⋆)`. The comparison
sequence `b_i = a(1 - (1 - θi/(ck))^{1/θ})` satisfies `h(b_i) ≥ b_{i+1}` by Bernoulli's inequality
for the exponent `1/θ ≥ 1`, and `h` is increasing up to `a(1 - ((1-θ)/(kc))^{1/θ})`, which bounds
all `b_i`, by Bernoulli's inequality for the exponent `1 - θ ≤ 1`. So `x_i ≥ b_i` by induction: if
`x_i` is beyond the range where `h` increases, then `x_{i+1} ≥ x_i ≥ b_{i+1}` anyway.
-/

namespace Lemmata.GreedySharp

/-- The comparison sequence `b_i = a(1 - (1 - θi/(ck))^{1/θ})`. -/
noncomputable def bSeq (a c θ : ℝ) (k i : ℕ) : ℝ := a * (1 - (1 - θ * i / (c * k)) ^ (1 / θ))

section Recursion

variable {a c θ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
include hk hc hθ0 hθ1

omit hθ0 hθ1 in
theorem kc_pos : 0 < c * (k : ℝ) := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : (0 : ℝ) < c := by linarith
  positivity

/-- `1 - θi/(ck) ≥ (1 - θ)/(kc) ≥ 0` for `i ≤ k`. -/
theorem base_ge {i : ℕ} (hi : i ≤ k) : (1 - θ) / (c * k) ≤ 1 - θ * i / (c * k) := by
  have hkc := kc_pos hk hc
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hi' : (i : ℝ) ≤ k := by exact_mod_cast hi
  rw [div_le_iff₀ hkc, sub_mul, div_mul_cancel₀ _ hkc.ne', one_mul]
  nlinarith

theorem base_nonneg {i : ℕ} (hi : i ≤ k) : 0 ≤ 1 - θ * i / (c * k) :=
  (div_nonneg (by linarith) (kc_pos hk hc).le).trans (base_ge hk hc hθ0 hθ1 hi)

/-- All `b_i` lie below `a(1 - ((1-θ)/(kc))^{1/θ})`, where `h` stops increasing. -/
theorem bSeq_le_xmax (ha : 0 ≤ a) {i : ℕ} (hi : i ≤ k) :
    bSeq a c θ k i ≤ a * (1 - ((1 - θ) / (c * k)) ^ (1 / θ)) := by
  unfold bSeq
  have hkc := kc_pos hk hc
  have h1 : ((1 - θ) / (c * k)) ^ (1 / θ) ≤ (1 - θ * i / (c * k)) ^ (1 / θ) :=
    Real.rpow_le_rpow (div_nonneg (by linarith) hkc.le) (base_ge hk hc hθ0 hθ1 hi)
      (by positivity)
  nlinarith

theorem bSeq_le (ha : 0 ≤ a) {i : ℕ} (hi : i ≤ k) : bSeq a c θ k i ≤ a := by
  unfold bSeq
  have := Real.rpow_nonneg (base_nonneg hk hc hθ0 hθ1 hi) (1 / θ)
  nlinarith

/-- `h` is increasing up to `a(1 - ((1-θ)/(kc))^{1/θ})`: the concavity of `t ↦ t^{1-θ}`. -/
theorem h_mono (ha : 0 < a) {y₁ y₂ : ℝ} (h12 : y₁ ≤ y₂) (h2a : y₂ < a)
    (h2 : y₂ ≤ a * (1 - ((1 - θ) / (c * k)) ^ (1 / θ))) :
    y₁ + (a - y₁) ^ (1 - θ) * a ^ θ / (k * c) ≤ y₂ + (a - y₂) ^ (1 - θ) * a ^ θ / (k * c) := by
  have hkc := kc_pos hk hc
  set t := a - y₂ with ht
  set s := a - y₁ with hs
  have ht0 : 0 < t := by linarith
  have hst : t ≤ s := by linarith
  -- Bernoulli: `s^{1-θ} ≤ t^{1-θ} + (1-θ) t^{-θ} (s - t)`
  have hB : s ^ (1 - θ) ≤ t ^ (1 - θ) + (1 - θ) * t ^ (-θ) * (s - t) := by
    have hb := rpow_one_add_le_one_add_mul_self (s := (s - t) / t)
      (by have : 0 ≤ (s - t) / t := div_nonneg (by linarith) ht0.le; linarith)
      (p := 1 - θ) (by linarith) (by linarith)
    have e1 : 1 + (s - t) / t = s / t := by field_simp; ring
    rw [e1, Real.div_rpow (by linarith) ht0.le] at hb
    have htp : 0 < t ^ (1 - θ) := Real.rpow_pos_of_pos ht0 _
    rw [div_le_iff₀ htp] at hb
    have e2 : t ^ (-θ) = t ^ (1 - θ) / t := by
      rw [show -θ = (1 - θ) - 1 by ring, Real.rpow_sub_one ht0.ne']
    rw [e2]
    have : (1 + (1 - θ) * ((s - t) / t)) * t ^ (1 - θ) =
        t ^ (1 - θ) + (1 - θ) * (t ^ (1 - θ) / t) * (s - t) := by
      field_simp
    linarith
  -- `a^θ (1-θ)/(kc) ≤ t^θ`
  have hq : 0 ≤ (1 - θ) / (c * k) := div_nonneg (by linarith) hkc.le
  have htθ : a ^ θ * ((1 - θ) / (c * k)) ≤ t ^ θ := by
    have h1 : a * ((1 - θ) / (c * k)) ^ (1 / θ) ≤ t := by rw [ht]; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 hθ0.le
    rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_mul hq, one_div_mul_cancel hθ0.ne',
      Real.rpow_one] at h2
    exact h2
  have hcoef : a ^ θ * (1 - θ) * t ^ (-θ) / (k * c) ≤ 1 := by
    rw [div_le_one (by rw [mul_comm]; exact hkc)]
    have htn : t ^ (-θ) = (t ^ θ)⁻¹ := Real.rpow_neg ht0.le θ
    have htp : 0 < t ^ θ := Real.rpow_pos_of_pos ht0 θ
    rw [htn]
    have : a ^ θ * (1 - θ) = a ^ θ * ((1 - θ) / (c * k)) * (k * c) := by
      field_simp
    rw [this]
    calc a ^ θ * ((1 - θ) / (c * k)) * (k * c) * (t ^ θ)⁻¹ ≤ t ^ θ * (k * c) * (t ^ θ)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr htp.le)
          exact mul_le_mul_of_nonneg_right htθ (by rw [mul_comm]; exact hkc.le)
      _ = k * c := by field_simp
  have hpos : 0 ≤ a ^ θ / (k * c) := div_nonneg (Real.rpow_nonneg ha.le _)
    (by rw [mul_comm]; exact hkc.le)
  have key : (s ^ (1 - θ) - t ^ (1 - θ)) * a ^ θ / (k * c) ≤ s - t := by
    calc (s ^ (1 - θ) - t ^ (1 - θ)) * a ^ θ / (k * c) = (s ^ (1 - θ) - t ^ (1 - θ)) *
          (a ^ θ / (k * c)) := by ring
      _ ≤ ((1 - θ) * t ^ (-θ) * (s - t)) * (a ^ θ / (k * c)) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos
      _ = (a ^ θ * (1 - θ) * t ^ (-θ) / (k * c)) * (s - t) := by ring
      _ ≤ 1 * (s - t) := mul_le_mul_of_nonneg_right hcoef (by linarith)
      _ = s - t := one_mul _
  have e3 : y₂ - y₁ = s - t := by rw [hs, ht]; ring
  have e4 : (a - y₁) ^ (1 - θ) * a ^ θ / (k * c) - (a - y₂) ^ (1 - θ) * a ^ θ / (k * c) =
      (s ^ (1 - θ) - t ^ (1 - θ)) * a ^ θ / (k * c) := by rw [hs, ht]; ring
  linarith

/-- `h(b_i) ≥ b_{i+1}`: Bernoulli's inequality for the exponent `1/θ ≥ 1`. -/
theorem h_bSeq (ha : 0 < a) {i : ℕ} (hi : i < k) :
    bSeq a c θ k (i + 1) ≤
      bSeq a c θ k i + (a - bSeq a c θ k i) ^ (1 - θ) * a ^ θ / (k * c) := by
  have hkc := kc_pos hk hc
  set u := 1 - θ * i / (c * k) with hu
  set δ := θ / (c * k) with hδ
  have hu1 : 1 - θ * ((i + 1 : ℕ) : ℝ) / (c * k) = u - δ := by
    rw [hu, hδ]; push_cast; ring
  have huδ : 0 ≤ u - δ := by rw [← hu1]; exact base_nonneg hk hc hθ0 hθ1 hi
  have hδ0 : 0 < δ := div_pos hθ0 hkc
  have hu0 : 0 < u := by linarith
  have hb : bSeq a c θ k i = a * (1 - u ^ (1 / θ)) := rfl
  have hb1 : bSeq a c θ k (i + 1) = a * (1 - (u - δ) ^ (1 / θ)) := by
    unfold bSeq; rw [hu1]
  rw [hb, hb1]
  -- `(a - b_i)^{1-θ} a^θ = a u^{(1-θ)/θ}`
  have hup : 0 < u ^ (1 / θ) := Real.rpow_pos_of_pos hu0 _
  have e1 : (a - a * (1 - u ^ (1 / θ))) ^ (1 - θ) * a ^ θ = a * u ^ (1 / θ - 1) := by
    have : a - a * (1 - u ^ (1 / θ)) = a * u ^ (1 / θ) := by ring
    rw [this, Real.mul_rpow ha.le hup.le, ← Real.rpow_mul hu0.le]
    have e : 1 / θ * (1 - θ) = 1 / θ - 1 := by field_simp
    rw [e]
    have : a ^ (1 - θ) * a ^ θ = a := by
      rw [← Real.rpow_add ha, show 1 - θ + θ = 1 by ring, Real.rpow_one]
    calc a ^ (1 - θ) * u ^ (1 / θ - 1) * a ^ θ = (a ^ (1 - θ) * a ^ θ) * u ^ (1 / θ - 1) := by
          ring
      _ = a * u ^ (1 / θ - 1) := by rw [this]
  rw [e1]
  -- Bernoulli
  have hB := one_add_mul_self_le_rpow_one_add (s := -(δ / u))
    (by have : δ / u ≤ 1 := by rw [div_le_one hu0]; linarith
        linarith) (p := 1 / θ) (by rw [le_div_iff₀ hθ0]; linarith)
  have e2 : (1 + -(δ / u)) = (u - δ) / u := by field_simp; ring
  rw [e2, Real.div_rpow huδ hu0.le, le_div_iff₀ hup] at hB
  have e3 : u ^ (1 / θ - 1) = u ^ (1 / θ) / u := Real.rpow_sub_one hu0.ne' _
  rw [e3]
  have e4 : 1 / θ * (δ / u) * u ^ (1 / θ) = u ^ (1 / θ) / u / (k * c) := by
    rw [hδ]
    field_simp
  have : u ^ (1 / θ) - u ^ (1 / θ) / u / (k * c) ≤ (u - δ) ^ (1 / θ) := by
    have := hB
    nlinarith [e4]
  have hka : a * (u ^ (1 / θ) / u) / (k * c) = a * (u ^ (1 / θ) / u / (k * c)) := by ring
  rw [hka]
  nlinarith

/-- **The sharpness recursion.** -/
theorem sharp_recursion (ha : 0 ≤ a) {x : ℕ → ℝ} (hx0 : 0 ≤ x 0)
    (hmono : ∀ i < k, x i ≤ x (i + 1))
    (hstep : ∀ i < k, x i < a → x i + (a - x i) ^ (1 - θ) * a ^ θ / (k * c) ≤ x (i + 1)) :
    ∀ i ≤ k, bSeq a c θ k i ≤ x i := by
  rcases ha.lt_or_eq with ha | ha
  · intro i
    induction i with
    | zero =>
      intro _
      unfold bSeq
      simp
      exact hx0
    | succ i ih =>
      intro hi
      have hik : i < k := by omega
      have ih' := ih hik.le
      rcases le_or_gt a (x i) with hxa | hxa
      · exact (bSeq_le hk hc hθ0 hθ1 ha.le hi).trans (hxa.trans (hmono i hik))
      · have hs := hstep i hik hxa
        rcases le_or_gt (x i) (a * (1 - ((1 - θ) / (c * k)) ^ (1 / θ))) with hxm | hxm
        · have h1 := h_mono hk hc hθ0 hθ1 ha ih' hxa hxm
          have h2 := h_bSeq hk hc hθ0 hθ1 ha hik
          linarith
        · have := bSeq_le_xmax hk hc hθ0 hθ1 ha.le hi
          linarith [hmono i hik]
  · intro i hi
    rw [← ha]
    unfold bSeq
    simp only [zero_mul]
    -- `x` is nondecreasing from `x 0 ≥ 0`
    have : ∀ j ≤ k, 0 ≤ x j := by
      intro j
      induction j with
      | zero => intro _; exact hx0
      | succ j ih => intro hj; exact (ih (by omega)).trans (hmono j (by omega))
    exact this i hi

end Recursion

end Lemmata.GreedySharp
