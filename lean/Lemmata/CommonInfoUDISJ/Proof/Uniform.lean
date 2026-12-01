module

public import Lemmata.CommonInfoUDISJ.Proof.CutPaste

@[expose] public section

/-!
# Entropy, mutual information and Hellinger distance for many values

Lin's inequality for a bit extends to distributions on finitely many points: the entropy is at
most `log 2` times the sum of `√(p i * p j)` over the ordered pairs of distinct points. For a
uniform random variable `Z` this bounds the mutual information of `Z` and another random variable
from below through the Hellinger distances of the conditional distributions.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

/-- The square root is subadditive. -/
theorem sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y := by
  rw [sqrt_le_iff]
  refine ⟨add_nonneg (sqrt_nonneg _) (sqrt_nonneg _), ?_⟩
  nlinarith [sq_sqrt hx, sq_sqrt hy, mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]

/-- The square root of a sum of nonnegative numbers is at most the sum of the square roots. -/
theorem sqrt_sum_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    √(∑ i ∈ s, x i) ≤ ∑ i ∈ s, √(x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sqrt_add_le (hx a) (Finset.sum_nonneg fun i _ => hx i)).trans
      (add_le_add_right ih _)

/-- **Lin's inequality for many values**, homogeneous form: for nonnegative numbers `q i` the
entropy of the split of their sum is at most `log 2` times the sum of `√(q i * q j)` over the
ordered pairs of distinct indices. -/
theorem sum_negMulLog_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) :
    ∑ i ∈ s, negMulLog (q i) - negMulLog (∑ i ∈ s, q i) ≤
      log 2 * ∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else √(q i * q j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hL : 0 < log 2 := log_pos one_lt_two
    have hQ : 0 ≤ ∑ i ∈ s, q i := Finset.sum_nonneg fun i _ => hq i
    have hlin := negMulLog_add_le (hq a) hQ
    have hsq : √(q a * ∑ i ∈ s, q i) ≤ ∑ i ∈ s, √(q a * q i) := by
      rw [Finset.mul_sum]
      exact sqrt_sum_le s _ fun i => mul_nonneg (hq a) (hq i)
    have hne : ∀ i ∈ s, i ≠ a := fun i hi h => ha (h ▸ hi)
    have e1 : ∑ j ∈ s, (if a = j then 0 else √(q a * q j)) = ∑ j ∈ s, √(q a * q j) :=
      Finset.sum_congr rfl fun j hj => by
        simp only [(hne j hj).symm, ↓reduceIte]
    have e2 : ∑ i ∈ s, (if i = a then 0 else √(q i * q a)) = ∑ i ∈ s, √(q a * q i) :=
      Finset.sum_congr rfl fun i hi => by
        simp only [hne i hi, ↓reduceIte, mul_comm]
    have erhs : ∑ i ∈ insert a s, ∑ j ∈ insert a s, (if i = j then 0 else √(q i * q j)) =
        2 * ∑ i ∈ s, √(q a * q i) + ∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else √(q i * q j) := by
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      simp only [↓reduceIte, zero_add]
      rw [e1]
      have e3 : ∀ i ∈ s, ∑ j ∈ insert a s, (if i = j then 0 else √(q i * q j)) =
          (if i = a then 0 else √(q i * q a)) +
            ∑ j ∈ s, if i = j then 0 else √(q i * q j) := fun i _ => Finset.sum_insert ha
      rw [Finset.sum_congr rfl e3, Finset.sum_add_distrib, e2]
      ring
    rw [Finset.sum_insert ha, Finset.sum_insert ha, erhs]
    nlinarith [mul_le_mul_of_nonneg_left hsq hL.le]

section Uniform

variable {Ω ι K : Type*} [Fintype Ω] [Fintype ι] [Fintype K]

/-- **Entropy and square roots.** The entropy of a distribution on a finite type is at most
`log 2` times the sum of `√(p i * p j)` over the ordered pairs of distinct points. -/
theorem entropy_le_sum_sqrt [DecidableEq ι] (p : ι → ℝ) (hp : IsDistribution p) :
    entropy p ≤ log 2 * ∑ i, ∑ j, if i = j then 0 else √(p i * p j) := by
  have h := sum_negMulLog_sub_le Finset.univ p hp.1
  rw [hp.2, negMulLog_one, sub_zero] at h
  exact h

/-- **Conditional entropy and square roots.** The conditional entropy of `Z` given `Y` is at
most `log 2` times the sum over the ordered pairs `i ≠ j` of values of `Z` of
`∑ √(P[Z = i, Y = k] · P[Z = j, Y = k])`. -/
theorem condEntropy_le_sum_sqrt [DecidableEq ι] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (Z : Ω → ι)
    (Y : Ω → K) :
    condEntropy P Z Y ≤ log 2 * ∑ i, ∑ j, if i = j then 0 else
      ∑ k, √(law P (fun ω => (Z ω, Y ω)) (i, k) * law P (fun ω => (Z ω, Y ω)) (j, k)) := by
  set w := law P (fun ω => (Z ω, Y ω)) with hw
  have hw0 : ∀ t, 0 ≤ w t := fun t => law_nonneg hP _ t
  have hY : ∀ k, law P Y k = ∑ i, w (i, k) := fun k => (sum_law_pair_fst P Z Y k).symm
  have e1 : entropy w = ∑ k, ∑ i, negMulLog (w (i, k)) := by
    rw [entropy, Fintype.sum_prod_type, Finset.sum_comm]
  have e2 : entropy (law P Y) = ∑ k, negMulLog (∑ i, w (i, k)) := by
    rw [entropy]
    exact Finset.sum_congr rfl fun k _ => by rw [hY]
  have hk : ∀ k, ∑ i, negMulLog (w (i, k)) - negMulLog (∑ i, w (i, k)) ≤
      log 2 * ∑ i, ∑ j, if i = j then 0 else √(w (i, k) * w (j, k)) := fun k =>
    sum_negMulLog_sub_le Finset.univ (fun i => w (i, k)) fun i => hw0 _
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have eswap : ∑ k, ∑ i, ∑ j, (if i = j then 0 else √(w (i, k) * w (j, k))) =
      ∑ i, ∑ j, if i = j then 0 else ∑ k, √(w (i, k) * w (j, k)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  unfold condEntropy
  rw [← hw, e1, e2, ← eswap]
  exact hsum

end Uniform

namespace Proof

variable {Ω ι K : Type*} [Fintype Ω] [Fintype ι] [Fintype K] [DecidableEq ι]

/-- **Mutual information of a uniform random variable.** If `Z` is uniform on `m` values, then
`I[Z; Y] ≥ log m - (log 2 / m) · ∑ (1 - h²(Y_i; Y_j))`, the sum over the ordered pairs of distinct
values, where `Y_i` is the distribution of `Y` given `Z = i`. -/
theorem mutualInfo_uniform (P : Ω → ℝ) (Z : Ω → ι) (Y : Ω → K) (hP : IsDistribution P)
    (hZ : ∀ i, law P Z i = 1 / Fintype.card ι) :
    log (Fintype.card ι) - log 2 / Fintype.card ι *
        ∑ i, ∑ j, (if i = j then 0 else
          1 - hellingerSq (law (condOn P (Z ⁻¹' {i})) Y) (law (condOn P (Z ⁻¹' {j})) Y)) ≤
      mutualInfo P Z Y := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := sum_law P Z
    rw [hP.2] at h1
    simp at h1
  have hm : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hswap : ∀ i k, law P (fun ω => (Y ω, Z ω)) (k, i) = law P (fun ω => (Z ω, Y ω)) (i, k) :=
    fun i k => law_comp_injective P (fun ω => (Z ω, Y ω)) Prod.swap_injective (i, k)
  have hc : ∀ i k, law (condOn P (Z ⁻¹' {i})) Y k =
      Fintype.card ι * law P (fun ω => (Z ω, Y ω)) (i, k) := by
    intro i k
    rw [law_condOn_fiber, hswap, hZ]
    field_simp
  have hent : entropy (law P Z) = log (Fintype.card ι) := by
    rw [entropy]
    simp only [hZ]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, negMulLog, one_div, log_inv]
    field_simp
  have hb := condEntropy_le_sum_sqrt P hP.1 Z Y
  have hterm : ∀ i j, (1 - hellingerSq (law (condOn P (Z ⁻¹' {i})) Y)
      (law (condOn P (Z ⁻¹' {j})) Y)) = Fintype.card ι *
        ∑ k, √(law P (fun ω => (Z ω, Y ω)) (i, k) * law P (fun ω => (Z ω, Y ω)) (j, k)) := by
    intro i j
    rw [hellingerSq, sub_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hc, hc, show (Fintype.card ι : ℝ) * law P (fun ω => (Z ω, Y ω)) (i, k) *
      (Fintype.card ι * law P (fun ω => (Z ω, Y ω)) (j, k)) = (Fintype.card ι : ℝ) ^ 2 *
        (law P (fun ω => (Z ω, Y ω)) (i, k) * law P (fun ω => (Z ω, Y ω)) (j, k)) by ring,
      sqrt_mul (sq_nonneg _), sqrt_sq hm.le]
  have hsum : ∑ i, ∑ j, (if i = j then 0 else
      1 - hellingerSq (law (condOn P (Z ⁻¹' {i})) Y) (law (condOn P (Z ⁻¹' {j})) Y)) =
        Fintype.card ι * ∑ i, ∑ j, if i = j then 0 else
          ∑ k, √(law P (fun ω => (Z ω, Y ω)) (i, k) * law P (fun ω => (Z ω, Y ω)) (j, k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, hterm]
  rw [mutualInfo_eq_sub, hent, hsum]
  have e : log 2 / Fintype.card ι * (Fintype.card ι * ∑ i, ∑ j, if i = j then 0 else
      ∑ k, √(law P (fun ω => (Z ω, Y ω)) (i, k) * law P (fun ω => (Z ω, Y ω)) (j, k))) =
        log 2 * ∑ i, ∑ j, if i = j then 0 else
          ∑ k, √(law P (fun ω => (Z ω, Y ω)) (i, k) * law P (fun ω => (Z ω, Y ω)) (j, k)) := by
    field_simp
  rw [e]
  linarith

end Proof

end Lemmata.CommonInfoUDISJ
