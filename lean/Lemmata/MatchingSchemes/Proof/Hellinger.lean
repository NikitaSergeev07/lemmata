module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# A lower bound on mutual information

The mutual information of two random variables is at least the squared Hellinger-type distance
`∑ (√P[x, k] - √(P[x] P[k]))²` between their joint law and the product of the marginals. In terms
of nonnegative weights, with a uniform first marginal, every value `k` of the second variable at
which some weight deviates from the average by a factor `δ` contributes at least a `δ² / 9`
fraction of its mass.

This replaces Pinsker's inequality in the proof of Braun and Pokutta; the constants are different
but any positive constant serves.
-/

namespace Lemmata.MatchingSchemes

open Real Lemmata.ExtendedFormulations

/-- `log y ≤ 2 (√y - 1)` for positive `y`. -/
theorem log_le_two_mul_sqrt_sub {y : ℝ} (hy : 0 < y) : log y ≤ 2 * (√y - 1) := by
  have h1 := log_le_sub_one_of_pos (sqrt_pos.mpr hy)
  rw [log_sqrt hy.le] at h1
  linarith

/-- A deviation by a factor `δ` forces a gap between the square roots. -/
theorem sqrt_sub_sq_ge {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : δ * b ≤ |a - b|) : δ ^ 2 * b / 9 ≤ (√a - √b) ^ 2 := by
  have hsb : 0 ≤ √b := sqrt_nonneg b
  have hsa : 0 ≤ √a := sqrt_nonneg a
  have hb2 : √b ^ 2 = b := sq_sqrt hb
  have ha2 : √a ^ 2 = a := sq_sqrt ha
  rcases le_total b a with hab | hab
  · rw [abs_of_nonneg (by linarith)] at h
    -- `a ≥ (1 + δ) b`, so `√a ≥ (1 + δ/3) √b`
    have h1 : (1 + δ / 3) * √b ≤ √a := by
      apply le_sqrt_of_sq_le
      rw [mul_pow, hb2]
      nlinarith [mul_nonneg hδ0 hb, mul_nonneg (mul_nonneg hδ0 hδ0) hb]
    have h2 : δ / 3 * √b ≤ √a - √b := by linarith
    have h3 : (δ / 3 * √b) ^ 2 ≤ (√a - √b) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) hsb) h2 2
    rw [mul_pow, hb2] at h3
    linarith
  · rw [abs_of_nonpos (by linarith)] at h
    -- `a ≤ (1 - δ) b`, so `√a ≤ (1 - δ/2) √b`
    have h1 : √a ≤ (1 - δ / 2) * √b := by
      apply sqrt_le_iff.mpr
      refine ⟨mul_nonneg (by linarith) hsb, ?_⟩
      rw [mul_pow, hb2]
      nlinarith [mul_nonneg (mul_nonneg hδ0 hδ0) hb]
    have h2 : δ / 2 * √b ≤ √b - √a := by linarith
    have h3 : (δ / 2 * √b) ^ 2 ≤ (√b - √a) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) hsb) h2 2
    rw [mul_pow, hb2] at h3
    have h4 : (√b - √a) ^ 2 = (√a - √b) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg hδ0 hδ0) hb]

section Joint

variable {X K : Type*} [Fintype X] [Fintype K]

/-- **Mutual information and the Hellinger distance to the product.** For a distribution `P` on
a product, `I[X; Π] ≥ ∑ (√P[x, k] - √(P[x] P[k]))²`. -/
theorem mutualInfo_ge_sum_sq (P : X × K → ℝ) (hP : IsDistribution P) :
    ∑ x, ∑ k, (√(P (x, k)) - √(law P Prod.fst x * law P Prod.snd k)) ^ 2 ≤
      mutualInfo P Prod.fst Prod.snd := by
  have hX : ∀ x, law P Prod.fst x = ∑ k, P (x, k) := fun x => law_fst P x
  have hK : ∀ k, law P Prod.snd k = ∑ x, P (x, k) := fun k => law_snd P k
  have hX0 : ∀ x, 0 ≤ law P Prod.fst x := law_nonneg hP.1 _
  have hK0 : ∀ k, 0 ≤ law P Prod.snd k := law_nonneg hP.1 _
  have hsumX : ∑ x, law P Prod.fst x = 1 := by rw [sum_law, hP.2]
  have hsumK : ∑ k, law P Prod.snd k = 1 := by rw [sum_law, hP.2]
  have hsumP : ∑ x, ∑ k, P (x, k) = 1 := by rw [← Fintype.sum_prod_type]; exact hP.2
  -- the mutual information as a sum of logarithms
  have e1 : entropy (law P Prod.fst) = -∑ x, ∑ k, P (x, k) * log (law P Prod.fst x) := by
    rw [entropy_eq_neg_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hX x, Finset.sum_mul]
  have e2 : entropy (law P Prod.snd) = -∑ x, ∑ k, P (x, k) * log (law P Prod.snd k) := by
    rw [entropy_eq_neg_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hK k, Finset.sum_mul]
  have e3 : entropy (law P fun ω : X × K => (Prod.fst ω, Prod.snd ω)) =
      -∑ x, ∑ k, P (x, k) * log (P (x, k)) := by
    have hid : law P (fun ω : X × K => (Prod.fst ω, Prod.snd ω)) = P := law_id P
    rw [hid, entropy_eq_neg_sum, Fintype.sum_prod_type]
  have hmi : mutualInfo P Prod.fst Prod.snd =
      ∑ x, ∑ k, P (x, k) *
        (log (P (x, k)) - log (law P Prod.fst x) - log (law P Prod.snd k)) := by
    rw [mutualInfo, e1, e2, e3]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  -- the termwise bound
  have hterm : ∀ x k, 2 * P (x, k) - 2 * √(P (x, k) * (law P Prod.fst x * law P Prod.snd k)) ≤
      P (x, k) * (log (P (x, k)) - log (law P Prod.fst x) - log (law P Prod.snd k)) := by
    intro x k
    rcases (hP.1 (x, k)).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · have hx : 0 < law P Prod.fst x := by
        rw [hX]
        exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun k => P (x, k))
          (fun k _ => hP.1 _) (Finset.mem_univ k))
      have hk : 0 < law P Prod.snd k := by
        rw [hK]
        exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun x => P (x, k))
          (fun x _ => hP.1 _) (Finset.mem_univ x))
      set q := law P Prod.fst x * law P Prod.snd k with hq
      have hq0 : 0 < q := mul_pos hx hk
      have hlog := log_le_two_mul_sqrt_sub (div_pos hq0 h0)
      rw [log_div hq0.ne' h0.ne', hq, log_mul hx.ne' hk.ne'] at hlog
      have hs : P (x, k) * √(q / P (x, k)) = √(P (x, k) * q) := by
        rw [show P (x, k) * q = P (x, k) ^ 2 * (q / P (x, k)) by field_simp,
          sqrt_mul (sq_nonneg _), sqrt_sq h0.le]
      have := mul_le_mul_of_nonneg_left hlog h0.le
      nlinarith
  have hsq : ∀ x k, (√(P (x, k)) - √(law P Prod.fst x * law P Prod.snd k)) ^ 2 =
      P (x, k) + law P Prod.fst x * law P Prod.snd k -
        2 * √(P (x, k) * (law P Prod.fst x * law P Prod.snd k)) := by
    intro x k
    have h1 := sq_sqrt (hP.1 (x, k))
    have h2 := sq_sqrt (mul_nonneg (hX0 x) (hK0 k))
    rw [sqrt_mul (hP.1 (x, k))]
    nlinarith
  rw [hmi]
  calc ∑ x, ∑ k, (√(P (x, k)) - √(law P Prod.fst x * law P Prod.snd k)) ^ 2
      = ∑ x, ∑ k, (2 * P (x, k) -
          2 * √(P (x, k) * (law P Prod.fst x * law P Prod.snd k))) := by
        simp only [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsumP]
        simp only [hsumK, mul_one, hsumX]
        ring
    _ ≤ _ := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun k _ => hterm x k

end Joint

end Lemmata.MatchingSchemes
