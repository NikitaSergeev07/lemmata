module

public import Lemmata.CommonInformationHsb.Units
public import Lemmata.InfoNonnegRank.Main

@[expose] public section

/-!
# Agreement with the core

The common information of this entry, the infimum of the costs of the finite product seeds of
the normalized matrix, is the common information of the entry `extended-formulations-core`, the
infimum of the information of the seeds of the nonnegative factorizations of the matrix. A
product seed and a nonnegative factorization determine each other up to the scaling of the two
factors, and by the formula for the information of a seed of the entry
`information-theoretic-nonnegative-rank` the cost of the one is the information of the other.
-/

namespace Lemmata.CommonInformationHsb

open Lemmata.SpanningTreeMinSplit
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The entropy mass of a nonnegative vector is its total mass times the entropy of the
normalized vector. -/
theorem sum_mul_entropy_normalizeVector {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i) * entropy (normalizeVector p) = InfoNonnegRank.entropyMass p := by
  classical
  by_cases hs : ∑ i, p i = 0
  · have h0 : ∀ i, p i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp i).mp hs i (Finset.mem_univ i)
    simp [InfoNonnegRank.entropyMass, h0]
  · have hpos : 0 < ∑ i, p i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hp i) (Ne.symm hs)
    have e : normalizeVector p = fun i => p i / ∑ j, p j := by
      funext i
      simp [normalizeVector, hs]
    have h1 := ExtendedFormulations.entropy_div p hp hpos rfl
    rw [e]
    change (∑ i, p i) * ExtendedFormulations.entropy (fun i => p i / ∑ j, p j) = _
    rw [h1, InfoNonnegRank.entropyMass, Real.negMulLog]
    field_simp
    ring

/-- The entropy mass of a multiple of a probability vector. -/
theorem entropyMass_mul_probability {p : I → ℝ} (hp : IsProbability p) (c : ℝ) :
    InfoNonnegRank.entropyMass (fun i => c * p i) = c * entropy p := by
  have e : ∀ i, Real.negMulLog (c * p i) = p i * Real.negMulLog c + c * Real.negMulLog (p i) :=
    fun i => Real.negMulLog_mul _ _
  unfold InfoNonnegRank.entropyMass entropy
  rw [← Finset.mul_sum, hp.2, mul_one, Finset.sum_congr rfl fun i _ => e i,
    Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul, ← Finset.mul_sum]
  ring

/-- The cost of the seed of a factorization is the information of the seed in the sense of the
core. -/
theorem cost_factorSeed [Nonempty I] [Nonempty J] {M : I → J → ℝ} {k : ℕ}
    (F : NonnegativeFactorization M k) (hmass : 0 < matrixMass M) :
    (factorSeed F hmass).cost =
      ExtendedFormulations.seedInfo (ExtendedFormulations.trivialCondition (I := I) (J := J))
        (fun i l => F.left l i) fun l j => F.right l j := by
  have hW : (∑ a, ∑ b, M a b) ≠ 0 := hmass.ne'
  rw [InfoNonnegRank.seedInfo_formula (M : Matrix I J ℝ) _ _ F.isNonnegFactorization hmass]
  have e : ∑ z, (factorSeed F hmass).weight z *
      (entropy ((factorSeed F hmass).left z) + entropy ((factorSeed F hmass).right z)) =
      (∑ z, ((∑ b, F.right z b) * InfoNonnegRank.entropyMass (fun a => F.left z a) +
        (∑ a, F.left z a) * InfoNonnegRank.entropyMass fun b => F.right z b)) /
          ∑ a, ∑ b, M a b := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← sum_mul_entropy_normalizeVector (F.left_nonneg z),
      ← sum_mul_entropy_normalizeVector (F.right_nonneg z)]
    change (∑ i, F.left z i) * (∑ j, F.right z j) / (∑ a, ∑ b, M a b) *
      (entropy (normalizeVector (F.left z)) + entropy (normalizeVector (F.right z))) = _
    field_simp
  unfold ProductSeed.cost
  rw [e]
  rfl

/-- Every seed of a nonnegative factorization costs at least the common information of this
entry. -/
theorem commonInformationNat_le_seedInfo {M : I → J → ℝ} (hmass : 0 < matrixMass M) {k : ℕ}
    {T : Matrix I (Fin k) ℝ} {U : Matrix (Fin k) J ℝ}
    (h : ExtendedFormulations.IsNonnegFactorization (M : Matrix I J ℝ) T U) :
    commonInformationNat M ≤
      ExtendedFormulations.seedInfo (ExtendedFormulations.trivialCondition (I := I) (J := J))
        T U := by
  have hne : Nonempty (I × J) :=
    (isProbability_normalize (NonnegativeFactorization.ofCore h).nonneg hmass).nonempty
  have : Nonempty I := ⟨(Classical.choice hne).1⟩
  have : Nonempty J := ⟨(Classical.choice hne).2⟩
  have h1 := commonInformationNat_le_cost (factorSeed (NonnegativeFactorization.ofCore h) hmass)
  rw [cost_factorSeed] at h1
  exact h1

/-- Every product seed of the normalized matrix costs at least the common information of the
core. -/
theorem commonInfo_le_cost {M : I → J → ℝ} (hmass : 0 < matrixMass M) {k : ℕ}
    (s : ProductSeed (normalize M) k) :
    ExtendedFormulations.commonInfo (M : Matrix I J ℝ) ≤ s.cost := by
  have hW : (∑ a, ∑ b, M a b) ≠ 0 := hmass.ne'
  set T : Matrix I (Fin k) ℝ := fun a z => matrixMass M * s.weight z * s.left z a with hT
  set U : Matrix (Fin k) J ℝ := fun z b => s.right z b with hU
  have hf : ExtendedFormulations.IsNonnegFactorization (M : Matrix I J ℝ) T U := by
    refine ⟨fun a z => mul_nonneg (mul_nonneg hmass.le (s.weight_prob.1 z)) ((s.left_prob z).1 a),
      fun z b => (s.right_prob z).1 b, fun a b => ?_⟩
    have h1 := s.reconstruct a b
    have h2 : M a b = matrixMass M * normalize M a b := by
      unfold normalize
      field_simp
    rw [h2, h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by simp only [hT, hU]; ring
  have h1 := ExtendedFormulations.commonInfoGiven_le
    (ω := ExtendedFormulations.trivialCondition (I := I) (J := J)) (fun _ _ _ => zero_le_one) hf
  rw [InfoNonnegRank.seedInfo_formula (M : Matrix I J ℝ) T U hf hmass] at h1
  have e1 : ∀ z, ∑ b, U z b = 1 := fun z => (s.right_prob z).2
  have e2 : ∀ z, ∑ a, T a z = matrixMass M * s.weight z := fun z => by
    simp only [hT]
    rw [← Finset.mul_sum, (s.left_prob z).2, mul_one]
  have e3 : ∀ z, InfoNonnegRank.entropyMass (fun a => T a z) =
      matrixMass M * s.weight z * entropy (s.left z) := fun z =>
    entropyMass_mul_probability (s.left_prob z) _
  have e4 : ∀ z, InfoNonnegRank.entropyMass (fun b => U z b) = entropy (s.right z) := fun z => by
    have h := entropyMass_mul_probability (s.right_prob z) 1
    simpa using h
  have e5 : (∑ z, ((∑ b, U z b) * InfoNonnegRank.entropyMass (fun a => T a z) +
      (∑ a, T a z) * InfoNonnegRank.entropyMass fun b => U z b)) / ∑ a, ∑ b, M a b =
      ∑ z, s.weight z * (entropy (s.left z) + entropy (s.right z)) := by
    simp only [e1, e2, e3, e4]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    change _ / matrixMass M = _
    field_simp
  rw [e5] at h1
  exact h1

/-- **Agreement with the core.** For an entrywise nonnegative matrix that is not zero, the common
information of this entry, in nats, is the common information of the core. -/
theorem commonInformationNat_eq_commonInfo {M : I → J → ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hmass : 0 < matrixMass M) :
    commonInformationNat M = ExtendedFormulations.commonInfo (M : Matrix I J ℝ) :=
  le_antisymm
    (ExtendedFormulations.le_commonInfoGiven hM fun _ _ _ h =>
      commonInformationNat_le_seedInfo hmass h)
    (le_commonInformationNat hM hmass fun _ s => commonInfo_le_cost hmass s)

end Lemmata.CommonInformationHsb
