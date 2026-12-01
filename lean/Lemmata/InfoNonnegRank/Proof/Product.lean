module

public import Lemmata.CommonInfoUDISJ.Main

@[expose] public section

/-!
# Product spaces and joint laws

On the product of two finite probability spaces, entropies of pairs of random variables that
depend on different factors add up, and so do conditional mutual informations. Conditional mutual
information depends only on the joint law of the three random variables.
-/

namespace Lemmata.InfoNonnegRank

open Real Lemmata.ExtendedFormulations

section JointLaw

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

theorem law_pair_left (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    law P (fun ω => (X ω, Z ω)) =
      law (law P fun ω => (X ω, Y ω, Z ω)) fun t => (t.1, t.2.2) :=
  law_comp P (fun ω => (X ω, Y ω, Z ω)) fun t => (t.1, t.2.2)

theorem law_pair_right (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    law P (fun ω => (Y ω, Z ω)) =
      law (law P fun ω => (X ω, Y ω, Z ω)) fun t => (t.2.1, t.2.2) :=
  law_comp P (fun ω => (X ω, Y ω, Z ω)) fun t => (t.2.1, t.2.2)

theorem law_cond (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    law P Z = law (law P fun ω => (X ω, Y ω, Z ω)) fun t => t.2.2 :=
  law_comp P (fun ω => (X ω, Y ω, Z ω)) fun t => t.2.2

/-- **Conditional mutual information depends only on the joint law.** -/
theorem condMutualInfo_eq_of_law {Ω' : Type*} [Fintype Ω'] (P : Ω → ℝ) (P' : Ω' → ℝ)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (X' : Ω' → α) (Y' : Ω' → β) (Z' : Ω' → γ)
    (h : law P (fun ω => (X ω, Y ω, Z ω)) = law P' fun ω => (X' ω, Y' ω, Z' ω)) :
    condMutualInfo P X Y Z = condMutualInfo P' X' Y' Z' := by
  unfold condMutualInfo
  rw [law_pair_left P X Y Z, law_pair_right P X Y Z, law_cond P X Y Z, law_pair_left P' X' Y' Z',
    law_pair_right P' X' Y' Z', law_cond P' X' Y' Z', h]

end JointLaw

section Product

variable {Ω Ω' α α' β β' γ γ' : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α] [Fintype α']
  [Fintype β] [Fintype β'] [Fintype γ] [Fintype γ']

/-- The product of two functions on a product space. -/
def prodLaw (P : Ω → ℝ) (P' : Ω' → ℝ) : Ω × Ω' → ℝ :=
  fun w => P w.1 * P' w.2

omit [Fintype Ω] [Fintype Ω'] in
theorem prodLaw_nonneg {P : Ω → ℝ} {P' : Ω' → ℝ} (hP : ∀ ω, 0 ≤ P ω) (hP' : ∀ ω, 0 ≤ P' ω)
    (w : Ω × Ω') : 0 ≤ prodLaw P P' w :=
  mul_nonneg (hP _) (hP' _)

omit [Fintype α] [Fintype α'] in
/-- The law of a pair of random variables on the two factors is the product of the laws. -/
theorem law_prodLaw (P : Ω → ℝ) (P' : Ω' → ℝ) (X : Ω → α) (X' : Ω' → α') (a : α) (a' : α') :
    law (prodLaw P P') (fun w => (X w.1, X' w.2)) (a, a') = law P X a * law P' X' a' := by
  classical
  simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
    Fintype.sum_prod_type, prodLaw]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
  by_cases h1 : X w = a <;> by_cases h2 : X' w' = a' <;> simp [h1, h2]

/-- The entropy of a pair of random variables on the two factors is the sum of the entropies. -/
theorem entropy_law_prodLaw {P : Ω → ℝ} {P' : Ω' → ℝ} (hP : IsDistribution P)
    (hP' : IsDistribution P') (X : Ω → α) (X' : Ω' → α') :
    entropy (law (prodLaw P P') fun w => (X w.1, X' w.2)) =
      entropy (law P X) + entropy (law P' X') := by
  have e : law (prodLaw P P') (fun w => (X w.1, X' w.2)) =
      fun x => law P X x.1 * law P' X' x.2 := by
    funext x
    exact law_prodLaw P P' X X' x.1 x.2
  rw [e]
  exact entropy_prod (by rw [sum_law, hP.2]) (by rw [sum_law, hP'.2])

/-- **Additivity of conditional mutual information.** For random variables on the two factors
of a product space, the conditional mutual information of the pairs is the sum of the conditional
mutual informations. -/
theorem condMutualInfo_prodLaw {P : Ω → ℝ} {P' : Ω' → ℝ} (hP : IsDistribution P)
    (hP' : IsDistribution P') (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (X' : Ω' → α') (Y' : Ω' → β')
    (Z' : Ω' → γ') :
    condMutualInfo (prodLaw P P') (fun w => (X w.1, X' w.2)) (fun w => (Y w.1, Y' w.2))
        (fun w => (Z w.1, Z' w.2)) =
      condMutualInfo P X Y Z + condMutualInfo P' X' Y' Z' := by
  have h0 : ∀ w, 0 ≤ prodLaw P P' w := prodLaw_nonneg hP.1 hP'.1
  unfold condMutualInfo
  rw [entropy_law_congr h0
      (X := fun w : Ω × Ω' => ((X w.1, Z w.1), (X' w.2, Z' w.2)))
      (Y := fun w : Ω × Ω' => ((X w.1, X' w.2), (Z w.1, Z' w.2)))
      (fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))) (fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2)))
      (fun _ => rfl) (fun _ => rfl),
    entropy_law_congr h0
      (X := fun w : Ω × Ω' => ((Y w.1, Z w.1), (Y' w.2, Z' w.2)))
      (Y := fun w : Ω × Ω' => ((Y w.1, Y' w.2), (Z w.1, Z' w.2)))
      (fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))) (fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2)))
      (fun _ => rfl) (fun _ => rfl),
    entropy_law_congr h0
      (X := fun w : Ω × Ω' => ((X w.1, Y w.1, Z w.1), (X' w.2, Y' w.2, Z' w.2)))
      (Y := fun w : Ω × Ω' => ((X w.1, X' w.2), (Y w.1, Y' w.2), (Z w.1, Z' w.2)))
      (fun t => ((t.1.1, t.2.1), (t.1.2.1, t.2.2.1), (t.1.2.2, t.2.2.2)))
      (fun t => ((t.1.1, t.2.1.1, t.2.2.1), (t.1.2, t.2.1.2, t.2.2.2)))
      (fun _ => rfl) (fun _ => rfl),
    entropy_law_prodLaw hP hP' (fun ω => (X ω, Z ω)) (fun ω => (X' ω, Z' ω)),
    entropy_law_prodLaw hP hP' (fun ω => (Y ω, Z ω)) (fun ω => (Y' ω, Z' ω)),
    entropy_law_prodLaw hP hP' (fun ω => (X ω, Y ω, Z ω)) (fun ω => (X' ω, Y' ω, Z' ω)),
    entropy_law_prodLaw hP hP' Z Z']
  ring

end Product

end Lemmata.InfoNonnegRank
