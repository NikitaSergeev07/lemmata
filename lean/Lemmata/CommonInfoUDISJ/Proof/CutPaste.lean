module

public import Lemmata.CommonInfoUDISJ.Proof.Hellinger
public import Lemmata.CommonInfoUDISJ.Defs

@[expose] public section

/-!
# Entropy of a bit, Hellinger distance, and cut and paste

The entropy of a random bit given another random variable is bounded by the Hellinger affinity of
the two conditional distributions, by Lin's inequality. For the seed of a nonnegative
factorization the Hellinger affinities of the conditional distributions of the seed satisfy the
cut-and-paste identity.
-/

namespace Lemmata.CommonInfoUDISJ

open Real Lemmata.ExtendedFormulations

namespace Proof

section Bit

variable {Ω K : Type*} [Fintype Ω] [Fintype K]

/-- **Entropy of a bit.** The conditional entropy of a random bit `S` given `Y` is at most
`2 log 2 · ∑ √(P[S = 0, Y = k] · P[S = 1, Y = k])`. -/
theorem entropy_hellinger (P : Ω → ℝ) (S : Ω → Bool) (Y : Ω → K) (hP : ∀ ω, 0 ≤ P ω) :
    condEntropy P S Y ≤ 2 * log 2 *
      ∑ k, √(law P (fun ω => (S ω, Y ω)) (false, k) * law P (fun ω => (S ω, Y ω)) (true, k)) := by
  set w := law P (fun ω => (S ω, Y ω)) with hw
  have hw0 : ∀ t, 0 ≤ w t := fun t => law_nonneg hP _ t
  have hY : ∀ k, law P Y k = w (false, k) + w (true, k) := by
    intro k
    have h := sum_law_pair_fst P S Y k
    rw [Fintype.sum_bool] at h
    rw [← h]
    ring
  have e1 : entropy w = ∑ k, (negMulLog (w (false, k)) + negMulLog (w (true, k))) := by
    rw [entropy, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => add_comm _ _
  have e2 : entropy (law P Y) = ∑ k, negMulLog (w (false, k) + w (true, k)) := by
    rw [entropy]
    exact Finset.sum_congr rfl fun k _ => by rw [hY]
  unfold condEntropy
  rw [← hw, e1, e2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => negMulLog_add_le (hw0 _) (hw0 _)

/-- **Mutual information and Hellinger distance.** For a uniform random bit `S`, the mutual
information of `S` and `Y` is at least `log 2` times the squared Hellinger distance of the two
conditional distributions of `Y`. -/
theorem mutualInfo_hellinger (P : Ω → ℝ) (S : Ω → Bool) (Y : Ω → K) (hP : IsDistribution P)
    (hS : law P S false = 1 / 2) :
    log 2 * hellingerSq (law (condOn P (S ⁻¹' {false})) Y) (law (condOn P (S ⁻¹' {true})) Y) ≤
      mutualInfo P S Y := by
  have hS' : law P S true = 1 / 2 := by
    have h := sum_law P S
    rw [Fintype.sum_bool, hP.2, hS] at h
    linarith
  have hswap : ∀ s k, law P (fun ω => (Y ω, S ω)) (k, s) = law P (fun ω => (S ω, Y ω)) (s, k) :=
    fun s k => law_comp_injective P (fun ω => (S ω, Y ω)) Prod.swap_injective (s, k)
  have hc : ∀ s k, law (condOn P (S ⁻¹' {s})) Y k = 2 * law P (fun ω => (S ω, Y ω)) (s, k) := by
    intro s k
    rw [law_condOn_fiber, hswap]
    cases s
    · rw [hS]
      ring
    · rw [hS']
      ring
  have hent : entropy (law P S) = log 2 := by
    rw [entropy, Fintype.sum_bool, hS, hS']
    have h := negMulLog_double (m := 1 / 2) (by norm_num)
    norm_num at h
    simp only [negMulLog] at h ⊢
    norm_num
    linarith
  have hb := entropy_hellinger P S Y hP.1
  have hsq : ∑ k, √(law (condOn P (S ⁻¹' {false})) Y k * law (condOn P (S ⁻¹' {true})) Y k) =
      2 * ∑ k, √(law P (fun ω => (S ω, Y ω)) (false, k) *
        law P (fun ω => (S ω, Y ω)) (true, k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hc, hc, show 2 * law P (fun ω => (S ω, Y ω)) (false, k) *
      (2 * law P (fun ω => (S ω, Y ω)) (true, k)) = 2 ^ 2 *
        (law P (fun ω => (S ω, Y ω)) (false, k) * law P (fun ω => (S ω, Y ω)) (true, k)) by ring,
      sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have hmi : mutualInfo P S Y = entropy (law P S) - condEntropy P S Y := by
    rw [mutualInfo, condEntropy]
    ring
  rw [hellingerSq, hsq, hmi, hent]
  linarith

end Bit

section Factorization

variable {I J K : Type*} [Fintype K] {M : Matrix I J ℝ} {T : Matrix I K ℝ} {U : Matrix K J ℝ}

/-- **Cut and paste.** The sum of the square roots of the products of two terms of a
factorization does not change when the two columns are exchanged, and it is at most the square
root of the product of the two exchanged entries. -/
theorem cut_and_paste (h : IsNonnegFactorization M T U) (a₁ a₂ : I) (b₁ b₂ : J) :
    ∑ k, √(T a₁ k * U k b₁ * (T a₂ k * U k b₂)) = ∑ k, √(T a₁ k * U k b₂ * (T a₂ k * U k b₁)) ∧
      ∑ k, √(T a₁ k * U k b₁ * (T a₂ k * U k b₂)) ≤ √(M a₁ b₂ * M a₂ b₁) := by
  have e : ∑ k, √(T a₁ k * U k b₁ * (T a₂ k * U k b₂)) =
      ∑ k, √(T a₁ k * U k b₂ * (T a₂ k * U k b₁)) :=
    Finset.sum_congr rfl fun k _ => by
      congr 1
      ring
  refine ⟨e, ?_⟩
  rw [e, h.2.2 a₁ b₂, h.2.2 a₂ b₁,
    sqrt_mul (Finset.sum_nonneg fun k _ => mul_nonneg (h.1 _ _) (h.2.1 _ _))]
  refine le_trans (le_of_eq ?_) (sum_sqrt_mul_sqrt_le Finset.univ
    (fun k => mul_nonneg (h.1 a₁ k) (h.2.1 k b₂)) fun k => mul_nonneg (h.1 a₂ k) (h.2.1 k b₁))
  exact Finset.sum_congr rfl fun k _ => sqrt_mul (mul_nonneg (h.1 _ _) (h.2.1 _ _)) _

/-- **Cut and paste, for the Hellinger distance.** The conditional distributions of the seed of a
factorization given two entries have squared Hellinger distance at least
`1 - √(M a₁ b₂ · M a₂ b₁ / (M a₁ b₁ · M a₂ b₂))`. -/
theorem cut_and_paste_hellinger (h : IsNonnegFactorization M T U) (a₁ a₂ : I) (b₁ b₂ : J)
    (h1 : 0 < M a₁ b₁) (h2 : 0 < M a₂ b₂) :
    1 - √(M a₁ b₂ * M a₂ b₁ / (M a₁ b₁ * M a₂ b₂)) ≤
      hellingerSq (fun k => T a₁ k * U k b₁ / M a₁ b₁) fun k => T a₂ k * U k b₂ / M a₂ b₂ := by
  have hpos : 0 < M a₁ b₁ * M a₂ b₂ := mul_pos h1 h2
  have e : ∑ k, √(T a₁ k * U k b₁ / M a₁ b₁ * (T a₂ k * U k b₂ / M a₂ b₂)) =
      (∑ k, √(T a₁ k * U k b₁ * (T a₂ k * U k b₂))) / √(M a₁ b₁ * M a₂ b₂) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sqrt_div' _ hpos.le]
    congr 1
    field_simp
  rw [hellingerSq, e, sqrt_div' _ hpos.le]
  have hle := (cut_and_paste h a₁ a₂ b₁ b₂).2
  have := div_le_div_of_nonneg_right hle (sqrt_nonneg (M a₁ b₁ * M a₂ b₂))
  linarith

end Factorization

end Proof

end Lemmata.CommonInfoUDISJ
