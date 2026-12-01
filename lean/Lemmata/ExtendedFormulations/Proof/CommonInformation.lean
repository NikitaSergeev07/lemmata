module

public import Lemmata.ExtendedFormulations.Defs.CommonInformation
public import Lemmata.ExtendedFormulations.Proof.Conditioning
public import Lemmata.ExtendedFormulations.Proof.RankAlgebra

@[expose] public section

/-!
# Common information and the nonnegative rank

The information of a seed is at most the logarithm of the number of its values, so the common
information of a matrix given any condition is at most the logarithm of its nonnegative rank.
-/

namespace Lemmata.ExtendedFormulations

open Real

variable {I J K K' Λ : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype K'] [Fintype Λ]
variable {ω : Λ → Matrix I J ℝ} {T : Matrix I K ℝ} {U : Matrix K J ℝ} {M : Matrix I J ℝ}

omit [Fintype I] [Fintype J] [Fintype K] [Fintype Λ] in
theorem seedWeight_nonneg (hω : ∀ z a b, 0 ≤ ω z a b) (hT : ∀ a k, 0 ≤ T a k)
    (hU : ∀ k b, 0 ≤ U k b) (x : Λ × I × J × K) : 0 ≤ seedWeight ω T U x :=
  mul_nonneg (hω _ _ _) (mul_nonneg (hT _ _) (hU _ _))

theorem seedLaw_nonneg (hω : ∀ z a b, 0 ≤ ω z a b) (hT : ∀ a k, 0 ≤ T a k)
    (hU : ∀ k b, 0 ≤ U k b) (x : Λ × I × J × K) : 0 ≤ seedLaw ω T U x :=
  div_nonneg (seedWeight_nonneg hω hT hU x)
    (Finset.sum_nonneg fun y _ => seedWeight_nonneg hω hT hU y)

/-- The seed distribution is a distribution, unless all weights vanish. -/
theorem isDistribution_seedLaw (hω : ∀ z a b, 0 ≤ ω z a b) (hT : ∀ a k, 0 ≤ T a k)
    (hU : ∀ k b, 0 ≤ U k b) (h : ∑ y, seedWeight ω T U y ≠ 0) :
    IsDistribution (seedLaw ω T U) :=
  ⟨seedLaw_nonneg hω hT hU, by
    simp only [seedLaw]
    rw [← Finset.sum_div, div_self h]⟩

/-- The information of a seed is nonnegative. -/
theorem seedInfo_nonneg (hω : ∀ z a b, 0 ≤ ω z a b) (hT : ∀ a k, 0 ≤ T a k)
    (hU : ∀ k b, 0 ≤ U k b) : 0 ≤ seedInfo ω T U :=
  condMutualInfo_nonneg (seedLaw_nonneg hω hT hU) _ _ _

/-- The law of any random variable under the zero function is zero. -/
theorem law_zero {Ω α : Type*} [Fintype Ω] (X : Ω → α) : law (fun _ : Ω => (0 : ℝ)) X = 0 := by
  funext a
  simp [law]

/-- The entropy of the zero function is zero. -/
theorem entropy_zero {α : Type*} [Fintype α] : entropy (0 : α → ℝ) = 0 := by
  simp [entropy]

/-- **The information of a seed is at most the logarithm of the number of its values.** -/
theorem seedInfo_le_log_card (hω : ∀ z a b, 0 ≤ ω z a b) (hT : ∀ a k, 0 ≤ T a k)
    (hU : ∀ k b, 0 ≤ U k b) : seedInfo ω T U ≤ log (Fintype.card K) := by
  by_cases h : ∑ y, seedWeight ω T U y = 0
  · have e : seedLaw ω T U = fun _ => 0 := by
      funext x
      rw [seedLaw, h, div_zero]
    rw [seedInfo, e]
    unfold condMutualInfo
    simp only [law_zero, entropy_zero, add_zero, sub_zero]
    exact log_natCast_nonneg _
  · rw [seedInfo, condMutualInfo_comm (seedLaw_nonneg hω hT hU)]
    exact condMutualInfo_le_log_card (isDistribution_seedLaw hω hT hU h) _ _ _

/-- The information of a seed does not depend on the names of its values. -/
theorem seedInfo_reindex (hω : ∀ z a b, 0 ≤ ω z a b) (hT : ∀ a k, 0 ≤ T a k)
    (hU : ∀ k b, 0 ≤ U k b) (e : K' ≃ K) :
    seedInfo ω (fun a k => T a (e k)) (fun k b => U (e k) b) = seedInfo ω T U := by
  let φ : Λ × I × J × K' ≃ Λ × I × J × K :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.refl _) e))
  have hw : seedWeight ω (fun a k => T a (e k)) (fun k b => U (e k) b) =
      seedWeight ω T U ∘ φ := rfl
  have hl : seedLaw ω (fun a k => T a (e k)) (fun k b => U (e k) b) = seedLaw ω T U ∘ φ := by
    funext x
    simp only [seedLaw, Function.comp_apply, hw]
    rw [Equiv.sum_comp φ (seedWeight ω T U)]
  have h0 : ∀ x, 0 ≤ (seedLaw ω T U ∘ φ) x := fun x => seedLaw_nonneg hω hT hU (φ x)
  unfold seedInfo
  rw [hl, ← condMutualInfo_equiv φ (seedLaw ω T U)]
  exact (condMutualInfo_congr_right h0 (Y := fun x : Λ × I × J × K' => x.2.2.2)
    (Y' := (fun x : Λ × I × J × K => x.2.2.2) ∘ φ) e e.symm (fun _ => rfl)
    (fun x => (e.symm_apply_apply _).symm) _ _).symm

/-- The set of the values of the information of the seeds of `M` is bounded below. -/
theorem bddBelow_seedInfo (hω : ∀ z a b, 0 ≤ ω z a b) (M : Matrix I J ℝ) :
    BddBelow {v | ∃ (k : ℕ) (T : Matrix I (Fin k) ℝ) (U : Matrix (Fin k) J ℝ),
      IsNonnegFactorization M T U ∧ seedInfo ω T U = v} := by
  refine ⟨0, ?_⟩
  rintro v ⟨k, T, U, hf, rfl⟩
  exact seedInfo_nonneg hω hf.1 hf.2.1

/-- **Seeds bound the common information from above.** Every nonnegative factorization of `M`,
with any finite index set, has at least the information `commonInfoGiven M ω`. -/
theorem commonInfoGiven_le (hω : ∀ z a b, 0 ≤ ω z a b) (h : IsNonnegFactorization M T U) :
    commonInfoGiven M ω ≤ seedInfo ω T U := by
  have h' : IsNonnegFactorization M (fun a k => T a ((Fintype.equivFin K).symm k))
      (fun k b => U ((Fintype.equivFin K).symm k) b) :=
    isNonnegFactorization_iff.mpr ((isNonnegFactorization_iff.mp h).reindex _)
  rw [← seedInfo_reindex hω h.1 h.2.1 (Fintype.equivFin K).symm]
  exact csInf_le (bddBelow_seedInfo hω M) ⟨_, _, _, h', rfl⟩

/-- **Lower bounds on the common information.** If `M` is entrywise nonnegative and every seed
has information at least `c`, then the common information is at least `c`. -/
theorem le_commonInfoGiven (hM : ∀ a b, 0 ≤ M a b) {c : ℝ}
    (h : ∀ (k : ℕ) (T : Matrix I (Fin k) ℝ) (U : Matrix (Fin k) J ℝ),
      IsNonnegFactorization M T U → c ≤ seedInfo ω T U) : c ≤ commonInfoGiven M ω := by
  have hr : nonnegRank M ≤ Fintype.card I := Proof.nonnegRank_le_card_rows M hM
  obtain ⟨T, U, hf⟩ := nonnegRank_le_iff.mp hr
  refine le_csInf ⟨_, _, T, U, hf, rfl⟩ ?_
  rintro v ⟨k, T, U, hf, rfl⟩
  exact h k T U hf

/-- The common information is nonnegative. -/
theorem commonInfoGiven_nonneg (hω : ∀ z a b, 0 ≤ ω z a b) (M : Matrix I J ℝ) :
    0 ≤ commonInfoGiven M ω := by
  refine Real.sInf_nonneg ?_
  rintro v ⟨k, T, U, hf, rfl⟩
  exact seedInfo_nonneg hω hf.1 hf.2.1

namespace Proof

/-- **Common information and the nonnegative rank.** For every condition, the common information
of a matrix is at most the logarithm of its nonnegative rank. -/
theorem commonInfoGiven_le_log_rank (hω : ∀ z a b, 0 ≤ ω z a b) (M : Matrix I J ℝ) (r : ℕ)
    (hr : nonnegRank M ≤ r) : commonInfoGiven M ω ≤ log r := by
  obtain ⟨T, U, hf⟩ := nonnegRank_le_iff.mp hr
  have h := (commonInfoGiven_le hω hf).trans (seedInfo_le_log_card hω hf.1 hf.2.1)
  simpa using h

end Proof

end Lemmata.ExtendedFormulations
