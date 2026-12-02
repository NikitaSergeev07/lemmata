module

public import Lemmata.ExtendedFormulations.Proof.SeedLaw
public import Lemmata.ExtendedFormulations.Proof.Laws

@[expose] public section

/-!
# Relabelling rows, columns and conditions

The information of a seed does not depend on the names of the rows, the columns and the values of
the condition. So the common information of a matrix is invariant under relabelling its rows and
columns.
-/

namespace Lemmata.ExtendedFormulations

open Real

variable {Λ I J K Λ' I' J' : Type*} [Fintype Λ] [Fintype I] [Fintype J] [Fintype K] [Fintype Λ']
  [Fintype I'] [Fintype J'] {ω : Λ → Matrix I J ℝ} {T : Matrix I K ℝ} {U : Matrix K J ℝ}

/-- The joint law of a function of the row and the column, the seed and the condition. -/
theorem law_fun_seed_condition {σ : Type*} [DecidableEq σ] (P : Λ × I × J × K → ℝ)
    (S : I → J → σ) (s : σ) (k : K) (c : Λ) :
    law P (fun x => (S x.2.1 x.2.2.1, x.2.2.2, x.1)) (s, k, c) =
      ∑ a, ∑ b, if S a b = s then P (c, a, b, k) else 0 := by
  classical
  simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
    Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [hk']
    · simp
  · intro z _ hz
    simp [hz]
  · simp

/-- The information of a seed does not depend on the names of the rows, the columns and the
values of the condition. -/
theorem seedInfo_reindex_index (hω : ∀ z a b, 0 ≤ ω z a b) (hT : ∀ a k, 0 ≤ T a k)
    (hU : ∀ k b, 0 ≤ U k b) (eΛ : Λ' ≃ Λ) (eI : I' ≃ I) (eJ : J' ≃ J) :
    seedInfo (fun z a b => ω (eΛ z) (eI a) (eJ b)) (fun a k => T (eI a) k)
      (fun k b => U k (eJ b)) = seedInfo ω T U := by
  let φ : Λ' × I' × J' × K ≃ Λ × I × J × K :=
    Equiv.prodCongr eΛ (Equiv.prodCongr eI (Equiv.prodCongr eJ (Equiv.refl _)))
  have hw : seedWeight (fun z a b => ω (eΛ z) (eI a) (eJ b)) (fun a k => T (eI a) k)
      (fun k b => U k (eJ b)) = seedWeight ω T U ∘ φ := rfl
  have hl : seedLaw (fun z a b => ω (eΛ z) (eI a) (eJ b)) (fun a k => T (eI a) k)
      (fun k b => U k (eJ b)) = seedLaw ω T U ∘ φ := by
    funext x
    simp only [seedLaw, Function.comp_apply, hw]
    rw [Equiv.sum_comp φ (seedWeight ω T U)]
  have h0 : ∀ x, 0 ≤ (seedLaw ω T U ∘ φ) x := fun x => seedLaw_nonneg hω hT hU (φ x)
  unfold seedInfo
  rw [hl, ← condMutualInfo_equiv φ (seedLaw ω T U)]
  have e1 := condMutualInfo_congr_left h0
    (X := fun x : Λ' × I' × J' × K => (x.2.1, x.2.2.1))
    (X' := (fun x : Λ × I × J × K => (x.2.1, x.2.2.1)) ∘ φ) (fun p => (eI p.1, eJ p.2))
    (fun p => (eI.symm p.1, eJ.symm p.2)) (fun _ => rfl)
    (fun x => Prod.ext (eI.symm_apply_apply _).symm (eJ.symm_apply_apply _).symm)
    ((fun x : Λ × I × J × K => x.2.2.2) ∘ φ) ((fun x : Λ × I × J × K => x.1) ∘ φ)
  have e2 := condMutualInfo_congr_cond h0 (Z := fun x : Λ' × I' × J' × K => x.1)
    (Z' := (fun x : Λ × I × J × K => x.1) ∘ φ) eΛ eΛ.symm (fun _ => rfl)
    (fun x => (eΛ.symm_apply_apply _).symm) (fun x : Λ' × I' × J' × K => (x.2.1, x.2.2.1))
    ((fun x : Λ × I × J × K => x.2.2.2) ∘ φ)
  exact (e1.trans e2).symm

/-- Renaming rows, columns and the values of the condition does not decrease the common
information. -/
theorem commonInfoGiven_le_reindex (M : Matrix I J ℝ) (ω : Λ → Matrix I J ℝ)
    (hM0 : ∀ a b, 0 ≤ M a b) (hω : ∀ z a b, 0 ≤ ω z a b) (eΛ : Λ' ≃ Λ) (eI : I' ≃ I)
    (eJ : J' ≃ J) :
    commonInfoGiven M ω ≤
      commonInfoGiven (M.submatrix eI eJ) fun z => (ω (eΛ z)).submatrix eI eJ := by
  refine le_commonInfoGiven (fun a b => hM0 _ _) fun k T' U' h' => ?_
  have h : IsNonnegFactorization M (fun a k => T' (eI.symm a) k) fun k b => U' k (eJ.symm b) :=
    ⟨fun a k => h'.1 _ _, fun k b => h'.2.1 _ _, fun a b => by
      have := h'.2.2 (eI.symm a) (eJ.symm b)
      simpa using this⟩
  have hre := seedInfo_reindex_index hω h.1 h.2.1 eΛ eI eJ
  have e1 : (fun (a : I') (k : Fin k) => T' (eI.symm (eI a)) k) = T' := by
    funext a k
    rw [Equiv.symm_apply_apply]
  have e2 : (fun (k : Fin k) (b : J') => U' k (eJ.symm (eJ b))) = U' := by
    funext k b
    rw [Equiv.symm_apply_apply]
  rw [e1, e2] at hre
  exact (commonInfoGiven_le hω h).trans (le_of_eq hre.symm)

/-- **Relabelling.** The common information given a condition does not depend on the names of
the rows, the columns and the values of the condition. -/
theorem commonInfoGiven_reindex (M : Matrix I J ℝ) (ω : Λ → Matrix I J ℝ)
    (hM0 : ∀ a b, 0 ≤ M a b) (hω : ∀ z a b, 0 ≤ ω z a b) (eΛ : Λ' ≃ Λ) (eI : I' ≃ I)
    (eJ : J' ≃ J) :
    commonInfoGiven (M.submatrix eI eJ) (fun z => (ω (eΛ z)).submatrix eI eJ) =
      commonInfoGiven M ω := by
  refine le_antisymm ?_ (commonInfoGiven_le_reindex M ω hM0 hω eΛ eI eJ)
  have h := commonInfoGiven_le_reindex (M.submatrix eI eJ)
    (fun z => (ω (eΛ z)).submatrix eI eJ) (fun a b => hM0 _ _) (fun z a b => hω _ _ _)
    eΛ.symm eI.symm eJ.symm
  have e : (M.submatrix eI eJ).submatrix eI.symm eJ.symm = M := by
    ext a b
    simp
  have e' : (fun z => ((fun z => (ω (eΛ z)).submatrix eI eJ) (eΛ.symm z)).submatrix
      eI.symm eJ.symm) = ω := by
    funext z
    ext a b
    simp
  rwa [e, e'] at h

/-- **The common information does not depend on the names of the rows and columns.** -/
theorem commonInfo_submatrix (M : Matrix I J ℝ) (hM0 : ∀ a b, 0 ≤ M a b) (eI : I' ≃ I)
    (eJ : J' ≃ J) : commonInfo (M.submatrix eI eJ) = commonInfo M :=
  commonInfoGiven_reindex M trivialCondition hM0 (fun _ _ _ => zero_le_one) (Equiv.refl Unit)
    eI eJ

/-- The induced distribution of a nonzero nonnegative matrix is a distribution. -/
theorem isDistribution_inducedLaw {M : Matrix I J ℝ} (hM0 : ∀ a b, 0 ≤ M a b)
    (hM : 0 < ∑ a, ∑ b, M a b) : IsDistribution (inducedLaw M) := by
  refine ⟨fun x => div_nonneg (hM0 _ _) hM.le, ?_⟩
  simp only [inducedLaw]
  rw [← Finset.sum_div, Fintype.sum_prod_type, div_self hM.ne']

end Lemmata.ExtendedFormulations
