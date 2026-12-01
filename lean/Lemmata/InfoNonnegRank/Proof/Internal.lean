module

public import Lemmata.InfoNonnegRank.Proof.Product

@[expose] public section

/-!
# External and internal information

If `A` and `B` are independent given `Π`, the information `I[A, B; Π]` that `Π` has about the
pair exceeds the sum `I[A; Π | B] + I[B; Π | A]` by the mutual information of `A` and `B`.
-/

namespace Lemmata.InfoNonnegRank

open Real Lemmata.ExtendedFormulations

namespace Proof

variable {Ω α β κ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype κ]

/-- **External and internal information.** If `A` and `B` are conditionally independent given
`Π`, then `I[A, B; Π] = I[A; Π | B] + I[B; Π | A] + I[A; B]`. -/
theorem external_internal (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (A : Ω → α) (B : Ω → β) (S : Ω → κ)
    (h : condMutualInfo P A B S = 0) :
    mutualInfo P (fun ω => (A ω, B ω)) S =
      condMutualInfo P A S B + condMutualInfo P B S A + mutualInfo P A B := by
  unfold condMutualInfo at h ⊢
  unfold mutualInfo
  have e1 : entropy (law P fun ω => (S ω, B ω)) = entropy (law P fun ω => (B ω, S ω)) :=
    entropy_law_congr hP (X := fun ω => (B ω, S ω)) (Y := fun ω => (S ω, B ω)) Prod.swap
      Prod.swap (fun _ => rfl) fun _ => rfl
  have e2 : entropy (law P fun ω => (S ω, A ω)) = entropy (law P fun ω => (A ω, S ω)) :=
    entropy_law_congr hP (X := fun ω => (A ω, S ω)) (Y := fun ω => (S ω, A ω)) Prod.swap
      Prod.swap (fun _ => rfl) fun _ => rfl
  have e3 : entropy (law P fun ω => (B ω, A ω)) = entropy (law P fun ω => (A ω, B ω)) :=
    entropy_law_congr hP (X := fun ω => (A ω, B ω)) (Y := fun ω => (B ω, A ω)) Prod.swap
      Prod.swap (fun _ => rfl) fun _ => rfl
  have e4 : entropy (law P fun ω => (A ω, S ω, B ω)) =
      entropy (law P fun ω => (A ω, B ω, S ω)) :=
    entropy_law_congr hP (X := fun ω => (A ω, B ω, S ω)) (Y := fun ω => (A ω, S ω, B ω))
      (fun t => (t.1, t.2.2, t.2.1)) (fun t => (t.1, t.2.2, t.2.1)) (fun _ => rfl) fun _ => rfl
  have e5 : entropy (law P fun ω => (B ω, S ω, A ω)) =
      entropy (law P fun ω => (A ω, B ω, S ω)) :=
    entropy_law_congr hP (X := fun ω => (A ω, B ω, S ω)) (Y := fun ω => (B ω, S ω, A ω))
      (fun t => (t.2.1, t.2.2, t.1)) (fun t => (t.2.2, t.1, t.2.1)) (fun _ => rfl) fun _ => rfl
  have e6 : entropy (law P fun ω => ((A ω, B ω), S ω)) =
      entropy (law P fun ω => (A ω, B ω, S ω)) :=
    entropy_law_congr hP (X := fun ω => (A ω, B ω, S ω)) (Y := fun ω => ((A ω, B ω), S ω))
      (fun t => ((t.1, t.2.1), t.2.2)) (fun t => (t.1.1, t.1.2, t.2)) (fun _ => rfl) fun _ => rfl
  rw [e1, e2, e3, e4, e5, e6]
  linarith

end Proof

end Lemmata.InfoNonnegRank
