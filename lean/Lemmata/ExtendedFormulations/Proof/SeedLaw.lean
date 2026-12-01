module

public import Lemmata.ExtendedFormulations.Proof.CommonInformation
public import Lemmata.ExtendedFormulations.Proof.DirectSum

@[expose] public section

/-!
# The seed distribution

Under the seed distribution of a factorization of `M`, the condition, the row and the column
have the distribution defined by `M` and the condition alone, whatever the factorization. If the
weights of the condition are products of a function of the row and a function of the column, the
row and the column are independent given the seed and the condition. For the trivial condition
this gives the bounds `I[A; B] ≤ C[M] ≤ min (H[A], H[B])`.
-/

namespace Lemmata.ExtendedFormulations

open Real

variable {I J K Λ : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype Λ]
variable {ω : Λ → Matrix I J ℝ} {T : Matrix I K ℝ} {U : Matrix K J ℝ} {M : Matrix I J ℝ}

/-- The total weight of a seed. -/
theorem sum_seedWeight (ω : Λ → Matrix I J ℝ) (T : Matrix I K ℝ) (U : Matrix K J ℝ) :
    ∑ x, seedWeight ω T U x = ∑ z, ∑ a, ∑ b, ω z a b * ∑ k, T a k * U k b := by
  simp only [seedWeight, Fintype.sum_prod_type, Finset.mul_sum]

/-- The total weight of a seed of `M` depends only on `M` and the condition. -/
theorem sum_seedWeight_of_factorization (ω : Λ → Matrix I J ℝ)
    (h : IsNonnegFactorization M T U) :
    ∑ x, seedWeight ω T U x = ∑ z, ∑ a, ∑ b, ω z a b * M a b := by
  rw [sum_seedWeight]
  simp_rw [← h.2.2]

/-- **A seed refines the matrix.** Under the seed distribution of a factorization of `M`, the
condition, the row and the column have the distribution proportional to `ω z a b * M a b`. -/
theorem law_seedLaw_condition (ω : Λ → Matrix I J ℝ) (h : IsNonnegFactorization M T U) (z : Λ)
    (a : I) (b : J) :
    law (seedLaw ω T U) (fun x => (x.1, x.2.1, x.2.2.1)) (z, a, b) =
      ω z a b * M a b / ∑ z', ∑ a', ∑ b', ω z' a' b' * M a' b' := by
  have hψ : Function.Injective fun x : Λ × I × J × K => ((x.1, x.2.1, x.2.2.1), x.2.2.2) := by
    rintro ⟨z₁, a₁, b₁, k₁⟩ ⟨z₂, a₂, b₂, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    rw [h1, h2, h3, h4]
  have e : (fun x : Λ × I × J × K => (x.1, x.2.1, x.2.2.1)) =
      Prod.fst ∘ fun x : Λ × I × J × K => ((x.1, x.2.1, x.2.2.1), x.2.2.2) := rfl
  rw [e, law_comp, law_fst]
  have e2 : ∀ k, law (seedLaw ω T U)
      (fun x : Λ × I × J × K => ((x.1, x.2.1, x.2.2.1), x.2.2.2)) ((z, a, b), k) =
      seedLaw ω T U (z, a, b, k) := fun k => law_of_injective _ hψ (z, a, b, k)
  simp_rw [e2]
  simp only [seedLaw]
  rw [← Finset.sum_div, sum_seedWeight_of_factorization ω h]
  simp only [seedWeight]
  rw [← Finset.mul_sum, ← h.2.2]

/-- The law of the four coordinates in another order. -/
theorem law_seedLaw_reorder (ω : Λ → Matrix I J ℝ) (T : Matrix I K ℝ) (U : Matrix K J ℝ)
    (z : Λ) (a : I) (b : J) (k : K) :
    law (seedLaw ω T U) (fun x => (x.2.1, x.2.2.1, x.2.2.2, x.1)) (a, b, k, z) =
      seedLaw ω T U (z, a, b, k) := by
  have hψ : Function.Injective fun x : Λ × I × J × K => (x.2.1, x.2.2.1, x.2.2.2, x.1) := by
    rintro ⟨z₁, a₁, b₁, k₁⟩ ⟨z₂, a₂, b₂, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [h1, h2, h3, h4]
  exact law_of_injective _ hψ (z, a, b, k)

/-- **Seeds make rows and columns independent.** If the weights of the condition are products of
a function of the row and a function of the column, then under the seed distribution the row and
the column are conditionally independent given the seed and the condition. -/
theorem condMutualInfo_seedLaw_eq_zero (hω : ∀ z a b, 0 ≤ ω z a b) (hT : ∀ a k, 0 ≤ T a k)
    (hU : ∀ k b, 0 ≤ U k b) (f : Λ → I → ℝ) (g : Λ → J → ℝ)
    (hprod : ∀ z a b, ω z a b = f z a * g z b) :
    condMutualInfo (seedLaw ω T U) (fun x => x.2.1) (fun x => x.2.2.1)
      (fun x => (x.2.2.2, x.1)) = 0 := by
  refine condMutualInfo_eq_zero_of_prod (seedLaw_nonneg hω hT hU) _ _ _
    (fun a kz => f kz.2 a * T a kz.1 / ∑ y, seedWeight ω T U y) (fun b kz => g kz.2 b * U kz.1 b)
    fun a b kz => ?_
  obtain ⟨k, z⟩ := kz
  rw [law_seedLaw_reorder, seedLaw, seedWeight, hprod]
  ring

/-- **The seed carries the dependence of rows and columns.** If the weights of the condition are
products of a function of the row and a function of the column, the information of a seed is at
least the conditional mutual information of the row and the column given the condition. -/
theorem condMutualInfo_le_seedInfo (hω : ∀ z a b, 0 ≤ ω z a b) (hT : ∀ a k, 0 ≤ T a k)
    (hU : ∀ k b, 0 ≤ U k b) (f : Λ → I → ℝ) (g : Λ → J → ℝ)
    (hprod : ∀ z a b, ω z a b = f z a * g z b) :
    condMutualInfo (seedLaw ω T U) (fun x => x.2.1) (fun x => x.2.2.1) (fun x => x.1) ≤
      seedInfo ω T U := by
  have hP := seedLaw_nonneg hω hT hU
  have h1 := condMutualInfo_comp_right_le hP (fun x : Λ × I × J × K => x.2.1)
    (fun x => (x.2.2.2, x.2.2.1)) Prod.snd fun x => x.1
  have h2 := condMutualInfo_pair_right hP (fun x : Λ × I × J × K => x.2.1) (fun x => x.2.2.2)
    (fun x => x.2.2.1) fun x => x.1
  have h3 := condMutualInfo_seedLaw_eq_zero hω hT hU f g hprod
  have h4 := condMutualInfo_comp_le hP (fun x : Λ × I × J × K => (x.2.1, x.2.2.1)) Prod.fst
    (fun x => x.2.2.2) fun x => x.1
  unfold seedInfo
  have e1 : (Prod.snd ∘ fun x : Λ × I × J × K => (x.2.2.2, x.2.2.1)) = fun x => x.2.2.1 := rfl
  have e2 : (Prod.fst ∘ fun x : Λ × I × J × K => (x.2.1, x.2.2.1)) = fun x => x.2.1 := rfl
  rw [e1] at h1
  rw [e2] at h4
  linarith

/-- Scaling the left factor does not change the seed distribution. -/
theorem seedLaw_smul_left (ω : Λ → Matrix I J ℝ) (T : Matrix I K ℝ) (U : Matrix K J ℝ) {c : ℝ}
    (hc : c ≠ 0) : seedLaw ω (c • T) U = seedLaw ω T U := by
  have hw : ∀ x, seedWeight ω (c • T) U x = c * seedWeight ω T U x := fun x => by
    simp only [seedWeight, Matrix.smul_apply, smul_eq_mul]
    ring
  funext x
  simp only [seedLaw, hw]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hc]

/-- Scaling the condition does not change the seed distribution. -/
theorem seedLaw_smul_condition (ω : Λ → Matrix I J ℝ) (T : Matrix I K ℝ) (U : Matrix K J ℝ)
    {c : ℝ} (hc : c ≠ 0) : seedLaw (c • ω) T U = seedLaw ω T U := by
  have hw : ∀ x, seedWeight (c • ω) T U x = c * seedWeight ω T U x := fun x => by
    simp only [seedWeight, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  funext x
  simp only [seedLaw, hw]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hc]

namespace Proof

/-- **Scaling.** The common information does not change when the matrix or the condition is
multiplied by a positive number. -/
theorem commonInfoGiven_smul (M : Matrix I J ℝ) (ω : Λ → Matrix I J ℝ) {c : ℝ} (hc : 0 < c) :
    commonInfoGiven (c • M) ω = commonInfoGiven M ω ∧
      commonInfoGiven M (c • ω) = commonInfoGiven M ω := by
  constructor
  · unfold commonInfoGiven
    congr 1
    ext v
    constructor
    · rintro ⟨k, T, U, hf, rfl⟩
      refine ⟨k, c⁻¹ • T, U, ⟨fun a i => ?_, hf.2.1, fun a b => ?_⟩, ?_⟩
      · exact mul_nonneg (inv_nonneg.mpr hc.le) (hf.1 a i)
      · have h1 : c * M a b = ∑ i, T a i * U i b := hf.2.2 a b
        have h2 : ∑ i, (c⁻¹ • T) a i * U i b = c⁻¹ * ∑ i, T a i * U i b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            simp only [Matrix.smul_apply, smul_eq_mul]
            ring
        rw [h2, ← h1, inv_mul_cancel_left₀ hc.ne']
      · rw [seedInfo, seedInfo, seedLaw_smul_left _ _ _ (inv_ne_zero hc.ne')]
    · rintro ⟨k, T, U, hf, rfl⟩
      refine ⟨k, c • T, U, ⟨fun a i => ?_, hf.2.1, fun a b => ?_⟩, ?_⟩
      · exact mul_nonneg hc.le (hf.1 a i)
      · have h2 : ∑ i, (c • T) a i * U i b = c * ∑ i, T a i * U i b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            simp only [Matrix.smul_apply, smul_eq_mul]
            ring
        rw [h2, ← hf.2.2 a b]
        rfl
      · rw [seedInfo, seedInfo, seedLaw_smul_left _ _ _ hc.ne']
  · unfold commonInfoGiven
    congr 1
    ext v
    simp only [seedInfo, seedLaw_smul_condition _ _ _ hc.ne']

end Proof

omit [Fintype Λ] in
/-- Under the seed distribution of a factorization of `M` with the trivial condition, the row
and the column have the induced distribution of `M`. -/
theorem law_seedLaw_pair (h : IsNonnegFactorization M T U) :
    law (seedLaw trivialCondition T U) (fun x => (x.2.1, x.2.2.1)) = inducedLaw M := by
  funext ab
  obtain ⟨a, b⟩ := ab
  rw [← sum_law_pair_fst (seedLaw trivialCondition T U) (fun x => x.1)
    (fun x => (x.2.1, x.2.2.1)) (a, b)]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [law_seedLaw_condition _ h]
  simp [inducedLaw, trivialCondition]

/-- Random variables that agree outside a set of mass zero have the same law. -/
theorem law_congr_of_ne_zero {Ω α : Type*} [Fintype Ω] (P : Ω → ℝ) {X Y : Ω → α}
    (h : ∀ ω, P ω ≠ 0 → X ω = Y ω) : law P X = law P Y := by
  classical
  funext a
  simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h0 : P ω = 0
  · simp [h0]
  · rw [h ω h0]

/-- The seed distribution vanishes if the total weight does. -/
theorem seedLaw_eq_zero_of_sum (h : ∑ y, seedWeight ω T U y = 0) :
    seedLaw ω T U = fun _ => 0 := by
  funext x
  rw [seedLaw, h, div_zero]

/-- The information of a seed with total weight zero is zero. -/
theorem seedInfo_eq_zero_of_sum (h : ∑ y, seedWeight ω T U y = 0) : seedInfo ω T U = 0 := by
  rw [seedInfo, seedLaw_eq_zero_of_sum h]
  unfold condMutualInfo
  simp only [law_zero, entropy_zero, add_zero, sub_zero]

namespace Proof

omit [Fintype Λ] in
/-- **The mutual information of the row and the column is a lower bound.** Every seed of `M` has
at least the information `I[A; B]` of the induced distribution of `M`. -/
theorem mutualInfo_le_seedInfo (h : IsNonnegFactorization M T U) :
    mutualInfo (inducedLaw M) Prod.fst Prod.snd ≤ seedInfo trivialCondition T U := by
  have hω : ∀ (z : Unit) (a : I) (b : J), 0 ≤ trivialCondition z a b := fun _ _ _ => zero_le_one
  have hle := condMutualInfo_le_seedInfo hω h.1 h.2.1 (fun _ _ => 1) (fun _ _ => 1)
    fun _ _ _ => by simp [trivialCondition]
  have e1 : mutualInfo (inducedLaw M) Prod.fst Prod.snd =
      mutualInfo (seedLaw trivialCondition T U) (fun x => x.2.1) fun x => x.2.2.1 := by
    rw [mutualInfo_eq_law (seedLaw trivialCondition T U), law_seedLaw_pair h]
  rw [e1]
  by_cases htot : ∑ y, seedWeight trivialCondition T U y = 0
  · rw [seedInfo_eq_zero_of_sum htot, seedLaw_eq_zero_of_sum htot]
    unfold mutualInfo
    simp only [law_zero, entropy_zero, add_zero, sub_zero]
    exact le_rfl
  · have hdist := isDistribution_seedLaw hω h.1 h.2.1 htot
    rw [← condMutualInfo_const hdist]
    exact hle

omit [Fintype Λ] in
/-- **The entropy of the row is an upper bound.** -/
theorem commonInfo_le_entropy_fst (hM : ∀ a b, 0 ≤ M a b) :
    commonInfo M ≤ entropy (law (inducedLaw M) Prod.fst) := by
  classical
  have hω : ∀ (z : Unit) (a : I) (b : J), 0 ≤ trivialCondition z a b := fun _ _ _ => zero_le_one
  have hf : IsNonnegFactorization M (1 : Matrix I I ℝ) M :=
    ⟨fun i k => by by_cases hik : i = k <;> simp [Matrix.one_apply, hik], hM, fun i j => by
      simp [Matrix.one_apply]⟩
  refine (commonInfoGiven_le hω hf).trans ?_
  have hP := seedLaw_nonneg hω hf.1 hf.2.1
  have h3 : law (seedLaw trivialCondition (1 : Matrix I I ℝ) M) (fun x => x.2.1) =
      law (inducedLaw M) Prod.fst := by
    rw [← law_seedLaw_pair hf, ← law_comp]
    rfl
  by_cases htot : ∑ y, seedWeight trivialCondition (1 : Matrix I I ℝ) M y = 0
  · rw [seedInfo_eq_zero_of_sum htot, ← h3, seedLaw_eq_zero_of_sum htot, law_zero, entropy_zero]
  · have hdist := isDistribution_seedLaw hω hf.1 hf.2.1 htot
    have h1 : seedInfo trivialCondition (1 : Matrix I I ℝ) M ≤
        entropy (law (seedLaw trivialCondition (1 : Matrix I I ℝ) M) fun x => x.2.2.2) := by
      unfold seedInfo
      rw [condMutualInfo_comm hP]
      exact (condMutualInfo_le_condEntropy hP _ _ _).trans (condEntropy_le_entropy hdist _ _)
    have h2 : law (seedLaw trivialCondition (1 : Matrix I I ℝ) M) (fun x => x.2.2.2) =
        law (seedLaw trivialCondition (1 : Matrix I I ℝ) M) fun x => x.2.1 := by
      refine law_congr_of_ne_zero _ fun x hx => ?_
      by_contra hne
      refine hx ?_
      have h0 : (1 : Matrix I I ℝ) x.2.1 x.2.2.2 = 0 := Matrix.one_apply_ne fun h => hne h.symm
      simp [seedLaw, seedWeight, h0]
    rw [h2, h3] at h1
    exact h1

omit [Fintype Λ] in
/-- **The entropy of the column is an upper bound.** -/
theorem commonInfo_le_entropy_snd (hM : ∀ a b, 0 ≤ M a b) :
    commonInfo M ≤ entropy (law (inducedLaw M) Prod.snd) := by
  classical
  have hω : ∀ (z : Unit) (a : I) (b : J), 0 ≤ trivialCondition z a b := fun _ _ _ => zero_le_one
  have hf : IsNonnegFactorization M M (1 : Matrix J J ℝ) :=
    ⟨hM, fun k j => by by_cases hkj : k = j <;> simp [Matrix.one_apply, hkj], fun i j => by
      simp [Matrix.one_apply]⟩
  refine (commonInfoGiven_le hω hf).trans ?_
  have hP := seedLaw_nonneg hω hf.1 hf.2.1
  have h3 : law (seedLaw trivialCondition M (1 : Matrix J J ℝ)) (fun x => x.2.2.1) =
      law (inducedLaw M) Prod.snd := by
    rw [← law_seedLaw_pair hf, ← law_comp]
    rfl
  by_cases htot : ∑ y, seedWeight trivialCondition M (1 : Matrix J J ℝ) y = 0
  · rw [seedInfo_eq_zero_of_sum htot, ← h3, seedLaw_eq_zero_of_sum htot, law_zero, entropy_zero]
  · have hdist := isDistribution_seedLaw hω hf.1 hf.2.1 htot
    have h1 : seedInfo trivialCondition M (1 : Matrix J J ℝ) ≤
        entropy (law (seedLaw trivialCondition M (1 : Matrix J J ℝ)) fun x => x.2.2.2) := by
      unfold seedInfo
      rw [condMutualInfo_comm hP]
      exact (condMutualInfo_le_condEntropy hP _ _ _).trans (condEntropy_le_entropy hdist _ _)
    have h2 : law (seedLaw trivialCondition M (1 : Matrix J J ℝ)) (fun x => x.2.2.2) =
        law (seedLaw trivialCondition M (1 : Matrix J J ℝ)) fun x => x.2.2.1 := by
      refine law_congr_of_ne_zero _ fun x hx => ?_
      by_contra hne
      refine hx ?_
      have h0 : (1 : Matrix J J ℝ) x.2.2.2 x.2.2.1 = 0 := Matrix.one_apply_ne hne
      simp [seedLaw, seedWeight, h0]
    rw [h2, h3] at h1
    exact h1

omit [Fintype Λ] in
/-- **Bounds on the common information.** For an entrywise nonnegative matrix,
`I[A; B] ≤ C[M] ≤ min (H[A], H[B])` for the row `A` and the column `B` of the induced
distribution. -/
theorem commonInfo_bounds (hM : ∀ a b, 0 ≤ M a b) :
    mutualInfo (inducedLaw M) Prod.fst Prod.snd ≤ commonInfo M ∧
      commonInfo M ≤ entropy (law (inducedLaw M) Prod.fst) ∧
      commonInfo M ≤ entropy (law (inducedLaw M) Prod.snd) :=
  ⟨le_commonInfoGiven hM fun _ _ _ hf => mutualInfo_le_seedInfo hf,
    commonInfo_le_entropy_fst hM, commonInfo_le_entropy_snd hM⟩

omit [Fintype J] [Fintype K] [Fintype Λ] in
/-- **The identity matrix.** The common information of the identity matrix on `n ≥ 1` points is
`log n`: the bound by the logarithm of the nonnegative rank is attained. -/
theorem commonInfo_one [DecidableEq I] [Nonempty I] :
    commonInfo (1 : Matrix I I ℝ) = log (Fintype.card I) := by
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hM : ∀ a b : I, 0 ≤ (1 : Matrix I I ℝ) a b := fun a b => by
    by_cases h : a = b <;> simp [Matrix.one_apply, h]
  have hω : ∀ (z : Unit) (a b : I), 0 ≤ trivialCondition z a b := fun _ _ _ => zero_le_one
  refine le_antisymm
    (commonInfoGiven_le_log_rank hω _ _ (nonnegRank_le_card_rows _ hM)) ?_
  refine le_trans (le_of_eq ?_) (commonInfo_bounds hM).1
  have htot : ∑ a : I, ∑ b : I, (1 : Matrix I I ℝ) a b = Fintype.card I := by
    simp [Matrix.one_apply]
  have hq : ∀ a b : I, inducedLaw (1 : Matrix I I ℝ) (a, b) =
      if a = b then (Fintype.card I : ℝ)⁻¹ else 0 := fun a b => by
    rw [inducedLaw, htot]
    by_cases h : a = b <;> simp [Matrix.one_apply, h]
  have hval : negMulLog (Fintype.card I : ℝ)⁻¹ = (Fintype.card I : ℝ)⁻¹ * log (Fintype.card I) := by
    rw [negMulLog, log_inv]
    ring
  have h1 : entropy (law (inducedLaw (1 : Matrix I I ℝ)) Prod.fst) = log (Fintype.card I) := by
    have e : law (inducedLaw (1 : Matrix I I ℝ)) Prod.fst = fun _ => (Fintype.card I : ℝ)⁻¹ := by
      funext a
      rw [law_fst]
      simp [hq]
    rw [e, entropy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hval, ← mul_assoc,
      mul_inv_cancel₀ hn.ne', one_mul]
  have h2 : entropy (law (inducedLaw (1 : Matrix I I ℝ)) Prod.snd) = log (Fintype.card I) := by
    have e : law (inducedLaw (1 : Matrix I I ℝ)) Prod.snd = fun _ => (Fintype.card I : ℝ)⁻¹ := by
      funext b
      rw [law_snd]
      simp [hq]
    rw [e, entropy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hval, ← mul_assoc,
      mul_inv_cancel₀ hn.ne', one_mul]
  have h3 : entropy (law (inducedLaw (1 : Matrix I I ℝ)) fun x => (x.1, x.2)) =
      log (Fintype.card I) := by
    rw [show (fun x : I × I => (x.1, x.2)) = id from rfl, law_id, entropy,
      Fintype.sum_prod_type]
    simp_rw [hq]
    simp only [apply_ite negMulLog, negMulLog_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hval, ← mul_assoc,
      mul_inv_cancel₀ hn.ne', one_mul]
  rw [mutualInfo, h1, h2, h3]
  ring

end Proof

end Lemmata.ExtendedFormulations
