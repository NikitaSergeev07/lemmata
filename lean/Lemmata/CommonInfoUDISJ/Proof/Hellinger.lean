module

public import Lemmata.CommonInfoUDISJ.Proof.Lin
public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Mutual information and Hellinger distance

For a random bit `S`, a random variable `Y` and a condition `Z`, Lin's inequality bounds the
conditional mutual information `I[S; Y | Z]` from below by the entropy of the bit minus
`2 log 2` times the sum of the square roots `√(P[S = 0, Y = k, Z = c] · P[S = 1, Y = k, Z = c])`.
For a uniform bit this is `log 2` times the squared Hellinger distance of the two conditional
distributions of `Y`. The second lemma is the cut-and-paste argument for a seed of a `2 × 2`
matrix in the form needed for unique disjointness.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

/-- Relabeling the values of a random variable by an injective map relabels its law. -/
theorem law_comp_injective {Ω β γ : Type*} [Fintype Ω] [Fintype β] (P : Ω → ℝ) (X : Ω → β)
    {f : β → γ} (hf : Function.Injective f) (a : β) :
    law P (fun ω => f (X ω)) (f a) = law P X a := by
  have h := law_comp P X f
  have h2 := law_of_injective (law P X) hf a
  rw [← h2, ← h]
  rfl

section Bit

variable {Ω K Λ : Type*} [Fintype Ω] [Fintype K] [Fintype Λ]

/-- **Mutual information of a bit.** The conditional mutual information of a random bit `S`
and a random variable `Y` given `Z` is at least the conditional entropy of the bit minus
`2 log 2 · ∑ √(P[S = 0, Y = k, Z = c] · P[S = 1, Y = k, Z = c])`. -/
theorem condMutualInfo_bit_ge (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (S : Ω → Bool) (Y : Ω → K)
    (Z : Ω → Λ) :
    ∑ c, (negMulLog (law P (fun ω => (S ω, Z ω)) (false, c)) +
        negMulLog (law P (fun ω => (S ω, Z ω)) (true, c)) - negMulLog (law P Z c)) -
      2 * log 2 * ∑ c, ∑ k, √(law P (fun ω => (S ω, Y ω, Z ω)) (false, k, c) *
        law P (fun ω => (S ω, Y ω, Z ω)) (true, k, c)) ≤ condMutualInfo P S Y Z := by
  set w := law P (fun ω => (S ω, Y ω, Z ω)) with hw
  have hw0 : ∀ t, 0 ≤ w t := fun t => law_nonneg hP _ t
  have hYZ : ∀ k c, law P (fun ω => (Y ω, Z ω)) (k, c) = w (false, k, c) + w (true, k, c) := by
    intro k c
    have h := sum_law_pair_fst P S (fun ω => (Y ω, Z ω)) (k, c)
    rw [Fintype.sum_bool] at h
    rw [← h]
    ring
  have e1 : entropy (law P fun ω => (S ω, Z ω)) =
      ∑ c, (negMulLog (law P (fun ω => (S ω, Z ω)) (false, c)) +
        negMulLog (law P (fun ω => (S ω, Z ω)) (true, c))) := by
    rw [entropy, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => add_comm _ _
  have e2 : entropy (law P fun ω => (Y ω, Z ω)) =
      ∑ c, ∑ k, negMulLog (w (false, k, c) + w (true, k, c)) := by
    rw [entropy, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by rw [hYZ]
  have e3 : entropy w = ∑ c, ∑ k, (negMulLog (w (false, k, c)) + negMulLog (w (true, k, c))) := by
    rw [entropy, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type,
      Fintype.sum_prod_type, ← Finset.sum_add_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => add_comm _ _
  have e4 : entropy (law P Z) = ∑ c, negMulLog (law P Z c) := rfl
  have hlin : ∀ c k, negMulLog (w (false, k, c)) + negMulLog (w (true, k, c)) -
      negMulLog (w (false, k, c) + w (true, k, c)) ≤
        2 * log 2 * √(w (false, k, c) * w (true, k, c)) := fun c k =>
    negMulLog_add_le (hw0 _) (hw0 _)
  have hsum : ∑ c, ∑ k, (negMulLog (w (false, k, c)) + negMulLog (w (true, k, c)) -
      negMulLog (w (false, k, c) + w (true, k, c))) ≤
        2 * log 2 * ∑ c, ∑ k, √(w (false, k, c) * w (true, k, c)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hlin c k
  unfold condMutualInfo
  rw [e1, e2, ← hw, e3, e4]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum ⊢
  linarith

end Bit

/-- **Cut and paste for a `2 × 2` pattern.** Let `τ₀, τ₁, υ₀, υ₁` be nonnegative functions on a
finite set such that the sums of `τ₀ υ₀`, `τ₀ υ₁` and `τ₁ υ₀` are `N` and the sum of `τ₁ υ₁` is
`(1 - ε) N`. Then
`∑ √(τ₀ υ₀ · τ₀ υ₁) + ∑ √(τ₀ υ₀ · τ₁ υ₀) ≤ 2 N - ε N / 4`. -/
theorem hellinger_core {K : Type*} [Fintype K] (τ₀ τ₁ υ₀ υ₁ : K → ℝ) (hτ₀ : ∀ k, 0 ≤ τ₀ k)
    (hτ₁ : ∀ k, 0 ≤ τ₁ k) (hυ₀ : ∀ k, 0 ≤ υ₀ k) (hυ₁ : ∀ k, 0 ≤ υ₁ k) {N ε : ℝ}
    (hε1 : ε ≤ 1) (h00 : ∑ k, τ₀ k * υ₀ k = N) (h01 : ∑ k, τ₀ k * υ₁ k = N)
    (h10 : ∑ k, τ₁ k * υ₀ k = N) (h11 : ∑ k, τ₁ k * υ₁ k = (1 - ε) * N) :
    ∑ k, √(τ₀ k * υ₀ k * (τ₀ k * υ₁ k)) + ∑ k, √(τ₀ k * υ₀ k * (τ₁ k * υ₀ k)) ≤
      2 * N - ε * N / 4 := by
  have hN : 0 ≤ N := by
    rw [← h00]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hτ₀ k) (hυ₀ k)
  set p : K → ℝ := fun k => √(τ₀ k * υ₀ k) with hp
  set q : K → ℝ := fun k => √(τ₀ k * υ₁ k) with hq
  set r : K → ℝ := fun k => √(τ₁ k * υ₀ k) with hr
  set t : K → ℝ := fun k => √(τ₁ k * υ₁ k) with ht
  have hp2 : ∀ k, p k ^ 2 = τ₀ k * υ₀ k := fun k => sq_sqrt (mul_nonneg (hτ₀ k) (hυ₀ k))
  have hq2 : ∀ k, q k ^ 2 = τ₀ k * υ₁ k := fun k => sq_sqrt (mul_nonneg (hτ₀ k) (hυ₁ k))
  have hr2 : ∀ k, r k ^ 2 = τ₁ k * υ₀ k := fun k => sq_sqrt (mul_nonneg (hτ₁ k) (hυ₀ k))
  have ht2 : ∀ k, t k ^ 2 = τ₁ k * υ₁ k := fun k => sq_sqrt (mul_nonneg (hτ₁ k) (hυ₁ k))
  have hpq : ∀ k, √(τ₀ k * υ₀ k * (τ₀ k * υ₁ k)) = p k * q k := fun k =>
    sqrt_mul (mul_nonneg (hτ₀ k) (hυ₀ k)) _
  have hpr : ∀ k, √(τ₀ k * υ₀ k * (τ₁ k * υ₀ k)) = p k * r k := fun k =>
    sqrt_mul (mul_nonneg (hτ₀ k) (hυ₀ k)) _
  have hqr : ∀ k, q k * r k = p k * t k := fun k => by
    rw [hq, hr, hp, ht]
    simp only
    rw [← sqrt_mul (mul_nonneg (hτ₀ k) (hυ₁ k)), ← sqrt_mul (mul_nonneg (hτ₀ k) (hυ₀ k))]
    congr 1
    ring
  -- the triangle inequality, pointwise
  have hpt : ∀ k, 4 * (p k * q k) + 4 * (p k * r k) ≤
      q k ^ 2 + r k ^ 2 + 4 * p k ^ 2 + 2 * (p k * t k) := fun k => by
    rw [← hqr k]
    nlinarith [sq_nonneg (q k + r k - 2 * p k)]
  have hsum : 4 * ∑ k, p k * q k + 4 * ∑ k, p k * r k ≤ 6 * N + 2 * ∑ k, p k * t k := by
    have h := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    have eq1 : ∑ k, q k ^ 2 = N := by rw [← h01]; exact Finset.sum_congr rfl fun k _ => hq2 k
    have er1 : ∑ k, r k ^ 2 = N := by rw [← h10]; exact Finset.sum_congr rfl fun k _ => hr2 k
    have ep1 : ∑ k, p k ^ 2 = N := by rw [← h00]; exact Finset.sum_congr rfl fun k _ => hp2 k
    rw [eq1, er1, ep1] at h
    linarith
  -- Cauchy-Schwarz
  have hcs : ∑ k, p k * t k ≤ N * (1 - ε / 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p t
    have ep1 : ∑ k, p k ^ 2 = N := by rw [← h00]; exact Finset.sum_congr rfl fun k _ => hp2 k
    have et1 : ∑ k, t k ^ 2 = (1 - ε) * N := by
      rw [← h11]
      exact Finset.sum_congr rfl fun k _ => ht2 k
    rw [ep1, et1] at h
    have h0 : 0 ≤ ∑ k, p k * t k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    by_contra hcon
    have hlt : N * (1 - ε / 2) < ∑ k, p k * t k := not_le.mp hcon
    have hnn : 0 ≤ N * (1 - ε / 2) := mul_nonneg hN (by linarith)
    nlinarith [mul_self_lt_mul_self hnn hlt, sq_nonneg (N * ε)]
  rw [Finset.sum_congr rfl fun k _ => hpq k, Finset.sum_congr rfl fun k _ => hpr k]
  nlinarith

theorem negMulLog_double {m : ℝ} (hm : 0 ≤ m) :
    negMulLog m + negMulLog m - negMulLog (m + m) = 2 * m * log 2 := by
  rcases eq_or_lt_of_le hm with h | h
  · simp [← h]
  · have e : m + m = 2 * m := by ring
    rw [e, negMulLog, negMulLog, log_mul (by norm_num) h.ne']
    ring

/-- **One coordinate.** Let the condition `Z` consist of a coin and a remaining part `c`, and let
the joint law of a bit `S`, a variable `Y` and `Z` be `τ₀ υ_s / W` for heads and `τ_s υ₀ / W` for
tails, where for every `c` the sums of `τ₀ υ₀`, `τ₀ υ₁`, `τ₁ υ₀` over the values of `Y` are
`N c` and the sum of `τ₁ υ₁` is `(1 - ε) N c`. Then `I[S; Y | Z] ≥ log 2 · ε / 8`. -/
theorem coordinate_bound {Ω K Λ Λ' : Type*} [Fintype Ω] [Fintype K] [Fintype Λ] [Fintype Λ']
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1) (S : Ω → Bool) (Y : Ω → K)
    (Z : Ω → Λ) (e : Λ ≃ Bool × Λ') (τ υ : Bool → Λ' → K → ℝ) (hτ : ∀ s c k, 0 ≤ τ s c k)
    (hυ : ∀ s c k, 0 ≤ υ s c k) (N : Λ' → ℝ) {W ε : ℝ} (hW : 0 < W) (hε1 : ε ≤ 1)
    (hN : ∀ s t c, ∑ k, τ s c k * υ t c k = (if s = true ∧ t = true then 1 - ε else 1) * N c)
    (hheads : ∀ s k c, law P (fun ω => (S ω, Y ω, Z ω)) (s, k, e.symm (true, c)) =
      τ false c k * υ s c k / W)
    (htails : ∀ s k c, law P (fun ω => (S ω, Y ω, Z ω)) (s, k, e.symm (false, c)) =
      τ s c k * υ false c k / W) :
    log 2 * ε / 8 ≤ condMutualInfo P S Y Z := by
  have hbit := condMutualInfo_bit_ge P hP S Y Z
  have hL : 0 < log 2 := log_pos one_lt_two
  have h00 : ∀ c, ∑ k, τ false c k * υ false c k = N c := fun c => by
    simpa using hN false false c
  have h01 : ∀ c, ∑ k, τ false c k * υ true c k = N c := fun c => by
    simpa using hN false true c
  have h10 : ∀ c, ∑ k, τ true c k * υ false c k = N c := fun c => by
    simpa using hN true false c
  have h11 : ∀ c, ∑ k, τ true c k * υ true c k = (1 - ε) * N c := fun c => by
    simpa using hN true true c
  have hN0 : ∀ c, 0 ≤ N c := fun c => by
    rw [← h00 c]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hτ _ c k) (hυ _ c k)
  -- the laws of `(S, Z)` and of `Z`
  have hSZ : ∀ s cj c, law P (fun ω => (S ω, Z ω)) (s, e.symm (cj, c)) = N c / W := by
    intro s cj c
    rw [← sum_law_triple_mid P S Y Z s (e.symm (cj, c))]
    cases cj
    · rw [Finset.sum_congr rfl fun k _ => htails s k c, ← Finset.sum_div]
      cases s
      · rw [h00]
      · rw [h10]
    · rw [Finset.sum_congr rfl fun k _ => hheads s k c, ← Finset.sum_div]
      cases s
      · rw [h00]
      · rw [h01]
  have hZ : ∀ cj c, law P Z (e.symm (cj, c)) = N c / W + N c / W := by
    intro cj c
    rw [← sum_law_pair_fst P S Z (e.symm (cj, c)), Fintype.sum_bool, hSZ, hSZ]
  -- the total mass
  have hNW : ∑ c, N c = W / 4 := by
    have h1 : ∑ c, law P Z c = 1 := by rw [sum_law, hP1]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool] at h1
    simp only [hZ] at h1
    rw [← Finset.sum_add_distrib] at h1
    have h2 : ∑ c, (N c / W + N c / W + (N c / W + N c / W)) = 4 / W * ∑ c, N c := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [h2] at h1
    field_simp at h1
    linarith
  -- the entropy terms
  have hfirst : ∑ c, (negMulLog (law P (fun ω => (S ω, Z ω)) (false, c)) +
      negMulLog (law P (fun ω => (S ω, Z ω)) (true, c)) - negMulLog (law P Z c)) =
        4 * log 2 / W * ∑ c, N c := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [hSZ, hZ, negMulLog_double (div_nonneg (hN0 _) hW.le)]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  -- the square roots
  have hsqrt : ∀ x y : ℝ, √(x / W * (y / W)) = √(x * y) / W := by
    intro x y
    rw [show x / W * (y / W) = x * y / W ^ 2 by ring, sqrt_div', sqrt_sq hW.le]
    positivity
  have hsecond : ∑ c, ∑ k, √(law P (fun ω => (S ω, Y ω, Z ω)) (false, k, c) *
      law P (fun ω => (S ω, Y ω, Z ω)) (true, k, c)) ≤
        (1 / W) * ∑ c, (2 * N c - ε * N c / 4) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [hheads, htails, hsqrt]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have h := hellinger_core (τ false c) (τ true c) (υ false c) (υ true c) (hτ _ c) (hτ _ c)
      (hυ _ c) (hυ _ c) hε1 (h00 c) (h01 c) (h10 c) (h11 c)
    rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h hW.le
  rw [hfirst] at hbit
  have hsumN : ∑ c, (2 * N c - ε * N c / 4) = (2 - ε / 4) * ∑ c, N c := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hsumN] at hsecond
  rw [hNW] at hbit hsecond
  have h1 : 4 * log 2 / W * (W / 4) = log 2 := by field_simp
  have h2 : 1 / W * ((2 - ε / 4) * (W / 4)) = (2 - ε / 4) / 4 := by field_simp
  rw [h1] at hbit
  rw [h2] at hsecond
  nlinarith

end Lemmata.CommonInfoUDISJ
