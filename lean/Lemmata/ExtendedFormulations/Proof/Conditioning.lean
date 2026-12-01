module

public import Lemmata.ExtendedFormulations.Proof.Information

@[expose] public section

/-!
# Conditioning on events

Conditioning a distribution on an event of positive mass gives a distribution. Conditional
entropy and conditional mutual information given a random variable `Z` are the averages, over
the values `c` of `Z`, of the entropy and the mutual information under the distribution
conditioned on the event `Z = c`.
-/

namespace Lemmata.ExtendedFormulations

open Real

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] {P : Ω → ℝ}

omit [Fintype Ω] in
/-- The indicator of a set applied to a nonnegative function is nonnegative. -/
theorem indicator_nonneg' (hP : ∀ ω, 0 ≤ P ω) (E : Set Ω) (ω : Ω) : 0 ≤ E.indicator P ω :=
  Set.indicator_nonneg (fun ω _ => hP ω) ω

/-- A conditioned distribution is nonnegative. -/
theorem condOn_nonneg (hP : ∀ ω, 0 ≤ P ω) (E : Set Ω) (ω : Ω) : 0 ≤ condOn P E ω :=
  div_nonneg (indicator_nonneg' hP E ω) (Finset.sum_nonneg fun ω _ => indicator_nonneg' hP E ω)

/-- Conditioning on an event of nonzero mass gives a distribution. -/
theorem isDistribution_condOn (hP : ∀ ω, 0 ≤ P ω) {E : Set Ω}
    (hE : ∑ ω, E.indicator P ω ≠ 0) : IsDistribution (condOn P E) :=
  ⟨condOn_nonneg hP E, by
    simp only [condOn]
    rw [← Finset.sum_div, div_self hE]⟩

omit [Fintype α] [Fintype γ] in
/-- The law of `X` under the distribution conditioned on the event `Z = c`. -/
theorem law_condOn_fiber (P : Ω → ℝ) (X : Ω → α) (Z : Ω → γ) (c : γ) (a : α) :
    law (condOn P (Z ⁻¹' {c})) X a = law P (fun ω => (X ω, Z ω)) (a, c) / law P Z c := by
  classical
  have e : ∀ ω, (X ⁻¹' {a}).indicator (condOn P (Z ⁻¹' {c})) ω =
      ((fun ω => (X ω, Z ω)) ⁻¹' {(a, c)}).indicator P ω / law P Z c := by
    intro ω
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
      condOn, law]
    by_cases h1 : X ω = a <;> by_cases h2 : Z ω = c <;> simp [h1, h2]
  simp only [law] at e ⊢
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_div]

/-- The contribution of one value of `Z` to the conditional entropy. -/
theorem law_mul_entropy_condOn (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Z : Ω → γ) (c : γ) :
    law P Z c * entropy (law (condOn P (Z ⁻¹' {c})) X) =
      ∑ a, negMulLog (law P (fun ω => (X ω, Z ω)) (a, c)) - negMulLog (law P Z c) := by
  by_cases hc : law P Z c = 0
  · have h0 : ∀ a, law P (fun ω => (X ω, Z ω)) (a, c) = 0 := fun a =>
      le_antisymm (hc ▸ law_le_law_comp hP (fun ω => (X ω, Z ω)) Prod.snd (a, c))
        (law_nonneg hP _ _)
    simp [hc, h0]
  · have e : ∀ a, law P Z c * negMulLog (law (condOn P (Z ⁻¹' {c})) X a) =
        negMulLog (law P (fun ω => (X ω, Z ω)) (a, c)) +
          law P (fun ω => (X ω, Z ω)) (a, c) * log (law P Z c) := by
      intro a
      rw [law_condOn_fiber, div_eq_mul_inv, negMulLog_mul]
      have h1 : negMulLog (law P Z c)⁻¹ = (law P Z c)⁻¹ * log (law P Z c) := by
        rw [negMulLog, log_inv]
        ring
      rw [h1]
      field_simp
    rw [entropy, Finset.mul_sum, Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib,
      ← Finset.sum_mul, sum_law_pair_fst, negMulLog]
    ring

/-- **Conditional entropy as an average.** `H[X | Z]` is the average over the values `c` of `Z`
of the entropy of `X` under the distribution conditioned on `Z = c`. -/
theorem condEntropy_eq_sum_condOn (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Z : Ω → γ) :
    condEntropy P X Z = ∑ c, law P Z c * entropy (law (condOn P (Z ⁻¹' {c})) X) := by
  rw [Finset.sum_congr rfl fun c _ => law_mul_entropy_condOn hP X Z c, Finset.sum_sub_distrib,
    Finset.sum_comm, condEntropy, entropy, entropy, Fintype.sum_prod_type]

/-- **Conditional mutual information as an average.** `I[X; Y | Z]` is the average over the
values `c` of `Z` of the mutual information of `X` and `Y` under the distribution conditioned on
`Z = c`. -/
theorem condMutualInfo_eq_sum_condOn (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo P X Y Z = ∑ c, law P Z c * mutualInfo (condOn P (Z ⁻¹' {c})) X Y := by
  have e : ∀ c, law P Z c * mutualInfo (condOn P (Z ⁻¹' {c})) X Y =
      law P Z c * entropy (law (condOn P (Z ⁻¹' {c})) X) +
        law P Z c * entropy (law (condOn P (Z ⁻¹' {c})) Y) -
        law P Z c * entropy (law (condOn P (Z ⁻¹' {c})) fun ω => (X ω, Y ω)) := by
    intro c
    rw [mutualInfo]
    ring
  rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← condEntropy_eq_sum_condOn hP, ← condEntropy_eq_sum_condOn hP,
    ← condEntropy_eq_sum_condOn hP]
  unfold condMutualInfo condEntropy
  rw [entropy_law_congr hP (X := fun ω => (X ω, Y ω, Z ω)) (Y := fun ω => ((X ω, Y ω), Z ω))
    (fun t => ((t.1, t.2.1), t.2.2)) (fun t => (t.1.1, t.1.2, t.2)) (fun _ => rfl) fun _ => rfl]
  ring

/-- The entropy of a random variable is at most the logarithm of the number of its values. -/
theorem entropy_law_le_log_card (hP : IsDistribution P) (X : Ω → α) :
    entropy (law P X) ≤ log (Fintype.card α) :=
  entropy_le_log_card (hP.law X)

/-- Conditional mutual information is at most the logarithm of the number of values of the
first variable. -/
theorem condMutualInfo_le_log_card (hP : IsDistribution P) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) : condMutualInfo P X Y Z ≤ log (Fintype.card α) :=
  (condMutualInfo_le_condEntropy hP.1 X Y Z).trans
    ((condEntropy_le_entropy hP X Z).trans (entropy_law_le_log_card hP X))

end Lemmata.ExtendedFormulations
