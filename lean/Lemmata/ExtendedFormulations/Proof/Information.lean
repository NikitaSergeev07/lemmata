module

public import Lemmata.ExtendedFormulations.Proof.Entropy

@[expose] public section

/-!
# Conditional entropy and mutual information

Strong subadditivity of the entropy, proved from Gibbs' inequality, and its consequences: the
bounds on conditional entropy and on conditional mutual information, the chain rules, the data
processing inequality, the characterization of conditional independence, and the direct sum
inequality for two random variables.
-/

namespace Lemmata.ExtendedFormulations

open Real

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- The entropy as a sum of `p log p`. -/
theorem entropy_eq_neg_sum (p : α → ℝ) : entropy p = -∑ a, p a * log (p a) := by
  rw [entropy, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [negMulLog]; ring

/-- Two random variables that are functions of each other have the same entropy. -/
theorem entropy_law_congr {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {X : Ω → α} {Y : Ω → β} (f : α → β)
    (g : β → α) (h₁ : ∀ ω, Y ω = f (X ω)) (h₂ : ∀ ω, X ω = g (Y ω)) :
    entropy (law P Y) = entropy (law P X) := by
  have e₁ : Y = f ∘ X := funext h₁
  have e₂ : X = g ∘ Y := funext h₂
  refine le_antisymm ?_ ?_
  · rw [e₁]
    exact entropy_law_comp_le hP X f
  · rw [e₂]
    exact entropy_law_comp_le hP Y g

/-- A sum over triples, with the last component outermost. -/
theorem sum_triple (F : α → β → γ → ℝ) :
    ∑ t : α × β × γ, F t.1 t.2.1 t.2.2 = ∑ c, ∑ a, ∑ b, F a b c := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]

section Triple

variable (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)

/-- The product of the conditional laws of `X` and `Y` given `Z`, times the law of `Z`. -/
noncomputable def condProduct (t : α × β × γ) : ℝ :=
  law P (fun ω => (X ω, Z ω)) (t.1, t.2.2) * law P (fun ω => (Y ω, Z ω)) (t.2.1, t.2.2) /
    law P Z t.2.2

variable {P}

omit [Fintype α] [Fintype β] [Fintype γ] in
theorem condProduct_nonneg (hP : ∀ ω, 0 ≤ P ω) (t : α × β × γ) : 0 ≤ condProduct P X Y Z t :=
  div_nonneg (mul_nonneg (law_nonneg hP _ _) (law_nonneg hP _ _)) (law_nonneg hP _ _)

omit [Fintype α] [Fintype β] [Fintype γ] in
/-- The joint law vanishes where the product of the conditional laws does. -/
theorem law_eq_zero_of_condProduct (hP : ∀ ω, 0 ≤ P ω) (t : α × β × γ)
    (h : condProduct P X Y Z t = 0) : law P (fun ω => (X ω, Y ω, Z ω)) t = 0 := by
  have h0 := law_nonneg hP (fun ω => (X ω, Y ω, Z ω)) t
  have h1 : law P (fun ω => (X ω, Y ω, Z ω)) t ≤ law P (fun ω => (X ω, Z ω)) (t.1, t.2.2) :=
    law_le_law_comp hP (fun ω => (X ω, Y ω, Z ω)) (fun t => (t.1, t.2.2)) t
  have h2 : law P (fun ω => (X ω, Y ω, Z ω)) t ≤ law P (fun ω => (Y ω, Z ω)) (t.2.1, t.2.2) :=
    law_le_law_comp hP (fun ω => (X ω, Y ω, Z ω)) (fun t => (t.2.1, t.2.2)) t
  have h3 : law P (fun ω => (X ω, Y ω, Z ω)) t ≤ law P Z t.2.2 :=
    law_le_law_comp hP (fun ω => (X ω, Y ω, Z ω)) (fun t => t.2.2) t
  rcases div_eq_zero_iff.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact le_antisymm (h ▸ h1) h0
    · exact le_antisymm (h ▸ h2) h0
  · exact le_antisymm (h ▸ h3) h0

/-- The product of the conditional laws has the total mass of `P`. -/
theorem sum_condProduct (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    ∑ t, condProduct P X Y Z t = ∑ ω, P ω := by
  have e : ∑ t, condProduct P X Y Z t = ∑ c, ∑ a, ∑ b,
      law P (fun ω => (X ω, Z ω)) (a, c) * law P (fun ω => (Y ω, Z ω)) (b, c) / law P Z c :=
    sum_triple fun a b c =>
      law P (fun ω => (X ω, Z ω)) (a, c) * law P (fun ω => (Y ω, Z ω)) (b, c) / law P Z c
  rw [e, ← sum_law P Z]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_law_pair_fst, sum_law_pair_fst]
  exact mul_self_div_self _

/-- The expected logarithm of the product of the conditional laws. -/
theorem sum_law_mul_log_condProduct (hP : ∀ ω, 0 ≤ P ω) :
    ∑ t, law P (fun ω => (X ω, Y ω, Z ω)) t * log (condProduct P X Y Z t) =
      -entropy (law P fun ω => (X ω, Z ω)) - entropy (law P fun ω => (Y ω, Z ω)) +
        entropy (law P Z) := by
  have e1 : ∑ t, law P (fun ω => (X ω, Y ω, Z ω)) t *
      log (law P (fun ω => (X ω, Z ω)) (t.1, t.2.2)) = -entropy (law P fun ω => (X ω, Z ω)) :=
    sum_law_mul_log_law_comp P (fun ω => (X ω, Y ω, Z ω)) fun t => (t.1, t.2.2)
  have e2 : ∑ t, law P (fun ω => (X ω, Y ω, Z ω)) t *
      log (law P (fun ω => (Y ω, Z ω)) (t.2.1, t.2.2)) = -entropy (law P fun ω => (Y ω, Z ω)) :=
    sum_law_mul_log_law_comp P (fun ω => (X ω, Y ω, Z ω)) fun t => (t.2.1, t.2.2)
  have e3 : ∑ t, law P (fun ω => (X ω, Y ω, Z ω)) t * log (law P Z t.2.2) =
      -entropy (law P Z) :=
    sum_law_mul_log_law_comp P (fun ω => (X ω, Y ω, Z ω)) fun t => t.2.2
  have e4 : ∑ t, law P (fun ω => (X ω, Y ω, Z ω)) t * log (condProduct P X Y Z t) =
      ∑ t, law P (fun ω => (X ω, Y ω, Z ω)) t *
          log (law P (fun ω => (X ω, Z ω)) (t.1, t.2.2)) +
        ∑ t, law P (fun ω => (X ω, Y ω, Z ω)) t *
          log (law P (fun ω => (Y ω, Z ω)) (t.2.1, t.2.2)) -
        ∑ t, law P (fun ω => (X ω, Y ω, Z ω)) t * log (law P Z t.2.2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases (law_nonneg hP (fun ω => (X ω, Y ω, Z ω)) t).eq_or_lt with h | h
    · rw [← h]
      ring
    · have h1 : law P (fun ω => (X ω, Z ω)) (t.1, t.2.2) ≠ 0 :=
        (h.trans_le (law_le_law_comp hP (fun ω => (X ω, Y ω, Z ω))
          (fun t => (t.1, t.2.2)) t)).ne'
      have h2 : law P (fun ω => (Y ω, Z ω)) (t.2.1, t.2.2) ≠ 0 :=
        (h.trans_le (law_le_law_comp hP (fun ω => (X ω, Y ω, Z ω))
          (fun t => (t.2.1, t.2.2)) t)).ne'
      have h3 : law P Z t.2.2 ≠ 0 :=
        (h.trans_le (law_le_law_comp hP (fun ω => (X ω, Y ω, Z ω)) (fun t => t.2.2) t)).ne'
      rw [condProduct, log_div (mul_ne_zero h1 h2) h3, log_mul h1 h2]
      ring
  rw [e4, e1, e2, e3]
  ring

/-- **Strong subadditivity.** Conditional mutual information is nonnegative. -/
theorem condMutualInfo_nonneg (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    0 ≤ condMutualInfo P X Y Z := by
  have h := entropy_le_of_gibbs (law P fun ω => (X ω, Y ω, Z ω)) (condProduct P X Y Z)
    (law_nonneg hP _) (condProduct_nonneg X Y Z hP) (law_eq_zero_of_condProduct X Y Z hP)
    (by rw [sum_condProduct, sum_law])
  rw [sum_law_mul_log_condProduct X Y Z hP] at h
  unfold condMutualInfo
  linarith

end Triple

variable {P : Ω → ℝ}

/-- Conditional entropy is nonnegative. -/
theorem condEntropy_nonneg (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Z : Ω → γ) :
    0 ≤ condEntropy P X Z := by
  have h : entropy (law P Z) ≤ entropy (law P fun ω => (X ω, Z ω)) :=
    entropy_law_comp_le hP (fun ω => (X ω, Z ω)) Prod.snd
  unfold condEntropy
  linarith

/-- The entropy of a constant random variable under a distribution is zero. -/
theorem entropy_law_const (hP : IsDistribution P) : entropy (law P fun _ : Ω => ()) = 0 := by
  have h : law P (fun _ : Ω => ()) = fun _ => 1 := by
    funext u
    rw [← hP.2, ← sum_law P fun _ : Ω => ()]
    simp
  rw [h]
  simp [entropy]

/-- Conditioning on a constant is no conditioning: entropy. -/
theorem condEntropy_const (hP : IsDistribution P) (X : Ω → α) :
    condEntropy P X (fun _ => ()) = entropy (law P X) := by
  rw [condEntropy, entropy_law_const hP, sub_zero]
  exact entropy_law_congr hP.1 (fun a => (a, ())) Prod.fst (fun _ => rfl) fun _ => rfl

/-- Conditioning on a constant is no conditioning: mutual information. -/
theorem condMutualInfo_const (hP : IsDistribution P) (X : Ω → α) (Y : Ω → β) :
    condMutualInfo P X Y (fun _ => ()) = mutualInfo P X Y := by
  rw [condMutualInfo, mutualInfo, entropy_law_const hP, sub_zero,
    entropy_law_congr hP.1 (X := X) (Y := fun ω => (X ω, ())) (fun a => (a, ())) Prod.fst
      (fun _ => rfl) fun _ => rfl,
    entropy_law_congr hP.1 (X := Y) (Y := fun ω => (Y ω, ())) (fun a => (a, ())) Prod.fst
      (fun _ => rfl) fun _ => rfl,
    entropy_law_congr hP.1 (X := fun ω => (X ω, Y ω)) (Y := fun ω => (X ω, Y ω, ()))
      (fun t => (t.1, t.2, ())) (fun t => (t.1, t.2.1)) (fun _ => rfl) fun _ => rfl]

/-- Mutual information is nonnegative: the entropy is subadditive. -/
theorem mutualInfo_nonneg (hP : IsDistribution P) (X : Ω → α) (Y : Ω → β) :
    0 ≤ mutualInfo P X Y := by
  rw [← condMutualInfo_const hP]
  exact condMutualInfo_nonneg hP.1 X Y _

/-- Conditional mutual information as a difference of conditional entropies. -/
theorem condMutualInfo_eq_sub (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo P X Y Z = condEntropy P X Z - condEntropy P X fun ω => (Y ω, Z ω) := by
  unfold condMutualInfo condEntropy
  ring

/-- Mutual information as a difference of entropies. -/
theorem mutualInfo_eq_sub (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) :
    mutualInfo P X Y = entropy (law P X) - condEntropy P X Y := by
  unfold mutualInfo condEntropy
  ring

/-- Conditioning does not increase the entropy. -/
theorem condEntropy_le_entropy (hP : IsDistribution P) (X : Ω → α) (Z : Ω → γ) :
    condEntropy P X Z ≤ entropy (law P X) := by
  have h := mutualInfo_nonneg hP X Z
  rw [mutualInfo_eq_sub] at h
  linarith

/-- More conditioning does not increase the conditional entropy. -/
theorem condEntropy_pair_le (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEntropy P X (fun ω => (Y ω, Z ω)) ≤ condEntropy P X Z := by
  have h := condMutualInfo_nonneg hP X Y Z
  rw [condMutualInfo_eq_sub] at h
  linarith

/-- Conditional mutual information is symmetric. -/
theorem condMutualInfo_comm (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo P X Y Z = condMutualInfo P Y X Z := by
  unfold condMutualInfo
  rw [entropy_law_congr hP (X := fun ω => (X ω, Y ω, Z ω)) (Y := fun ω => (Y ω, X ω, Z ω))
    (fun t => (t.2.1, t.1, t.2.2)) (fun t => (t.2.1, t.1, t.2.2)) (fun _ => rfl) fun _ => rfl]
  ring

/-- Mutual information is symmetric. -/
theorem mutualInfo_comm (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfo P X Y = mutualInfo P Y X := by
  unfold mutualInfo
  rw [entropy_law_congr hP (X := fun ω => (X ω, Y ω)) (Y := fun ω => (Y ω, X ω)) Prod.swap
    Prod.swap (fun _ => rfl) fun _ => rfl]
  ring

/-- Conditional mutual information is at most the conditional entropy of the first variable. -/
theorem condMutualInfo_le_condEntropy (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo P X Y Z ≤ condEntropy P X Z := by
  rw [condMutualInfo_eq_sub]
  have := condEntropy_nonneg hP X fun ω => (Y ω, Z ω)
  linarith

/-- **Chain rule for the entropy.** `H[X, Y | Z] = H[Y | Z] + H[X | Y, Z]`. -/
theorem condEntropy_pair (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEntropy P (fun ω => (X ω, Y ω)) Z =
      condEntropy P Y Z + condEntropy P X fun ω => (Y ω, Z ω) := by
  unfold condEntropy
  rw [entropy_law_congr hP (X := fun ω => (X ω, Y ω, Z ω)) (Y := fun ω => ((X ω, Y ω), Z ω))
    (fun t => ((t.1, t.2.1), t.2.2)) (fun t => (t.1.1, t.1.2, t.2)) (fun _ => rfl) fun _ => rfl]
  ring

/-- **Chain rule for mutual information.**
`I[X₁, X₂; Y | Z] = I[X₁; Y | Z] + I[X₂; Y | X₁, Z]`. -/
theorem condMutualInfo_pair (hP : ∀ ω, 0 ≤ P ω) (X₁ : Ω → α) (X₂ : Ω → δ) (Y : Ω → β)
    (Z : Ω → γ) :
    condMutualInfo P (fun ω => (X₁ ω, X₂ ω)) Y Z =
      condMutualInfo P X₁ Y Z + condMutualInfo P X₂ Y fun ω => (X₁ ω, Z ω) := by
  unfold condMutualInfo
  rw [entropy_law_congr hP (X := fun ω => (X₂ ω, X₁ ω, Z ω))
      (Y := fun ω => ((X₁ ω, X₂ ω), Z ω)) (fun t => ((t.2.1, t.1), t.2.2))
      (fun t => (t.1.2, t.1.1, t.2)) (fun _ => rfl) fun _ => rfl,
    entropy_law_congr hP (X := fun ω => (X₂ ω, Y ω, X₁ ω, Z ω))
      (Y := fun ω => ((X₁ ω, X₂ ω), Y ω, Z ω)) (fun t => ((t.2.2.1, t.1), t.2.1, t.2.2.2))
      (fun t => (t.1.2, t.2.1, t.1.1, t.2.2)) (fun _ => rfl) fun _ => rfl,
    entropy_law_congr hP (X := fun ω => (Y ω, X₁ ω, Z ω)) (Y := fun ω => (X₁ ω, Y ω, Z ω))
      (fun t => (t.2.1, t.1, t.2.2)) (fun t => (t.2.1, t.1, t.2.2)) (fun _ => rfl)
      fun _ => rfl]
  ring

/-- Conditional mutual information depends on the first variable only up to relabelling. -/
theorem condMutualInfo_congr_left (hP : ∀ ω, 0 ≤ P ω) {X : Ω → α} {X' : Ω → δ} (f : α → δ)
    (g : δ → α) (h₁ : ∀ ω, X' ω = f (X ω)) (h₂ : ∀ ω, X ω = g (X' ω)) (Y : Ω → β)
    (Z : Ω → γ) : condMutualInfo P X' Y Z = condMutualInfo P X Y Z := by
  unfold condMutualInfo
  rw [entropy_law_congr hP (X := fun ω => (X ω, Z ω)) (Y := fun ω => (X' ω, Z ω))
      (fun t => (f t.1, t.2)) (fun t => (g t.1, t.2)) (fun ω => by rw [h₁])
      fun ω => by rw [← h₂],
    entropy_law_congr hP (X := fun ω => (X ω, Y ω, Z ω)) (Y := fun ω => (X' ω, Y ω, Z ω))
      (fun t => (f t.1, t.2)) (fun t => (g t.1, t.2)) (fun ω => by rw [h₁])
      fun ω => by rw [← h₂]]

/-- **Data processing.** A function of the first variable carries less information. -/
theorem condMutualInfo_comp_le (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (f : α → δ) (Y : Ω → β)
    (Z : Ω → γ) : condMutualInfo P (f ∘ X) Y Z ≤ condMutualInfo P X Y Z := by
  have h := condMutualInfo_pair hP (f ∘ X) X Y Z
  have h2 := condMutualInfo_nonneg hP X Y fun ω => ((f ∘ X) ω, Z ω)
  have h3 := condMutualInfo_congr_left hP (X := X) (X' := fun ω => ((f ∘ X) ω, X ω))
    (fun a => (f a, a)) Prod.snd (fun _ => rfl) (fun _ => rfl) Y Z
  linarith

/-- A function of a random variable has less conditional entropy. -/
theorem condEntropy_comp_le (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (f : α → δ) (Z : Ω → γ) :
    condEntropy P (f ∘ X) Z ≤ condEntropy P X Z := by
  have h : entropy (law P fun ω => ((f ∘ X) ω, Z ω)) ≤ entropy (law P fun ω => (X ω, Z ω)) :=
    entropy_law_comp_le hP (fun ω => (X ω, Z ω)) fun t => (f t.1, t.2)
  unfold condEntropy
  linarith

/-- The identity behind the direct sum inequality. -/
theorem condMutualInfo_pair_add (hP : ∀ ω, 0 ≤ P ω) (X₁ : Ω → α) (X₂ : Ω → δ) (Y : Ω → β)
    (Z : Ω → γ) :
    condMutualInfo P (fun ω => (X₁ ω, X₂ ω)) Y Z + condMutualInfo P X₁ X₂ Z =
      condMutualInfo P X₁ Y Z + condMutualInfo P X₂ Y Z +
        condMutualInfo P X₁ X₂ fun ω => (Y ω, Z ω) := by
  unfold condMutualInfo
  rw [entropy_law_congr hP (X := fun ω => (X₁ ω, X₂ ω, Z ω))
      (Y := fun ω => ((X₁ ω, X₂ ω), Z ω)) (fun t => ((t.1, t.2.1), t.2.2))
      (fun t => (t.1.1, t.1.2, t.2)) (fun _ => rfl) fun _ => rfl,
    entropy_law_congr hP (X := fun ω => (X₁ ω, X₂ ω, Y ω, Z ω))
      (Y := fun ω => ((X₁ ω, X₂ ω), Y ω, Z ω)) (fun t => ((t.1, t.2.1), t.2.2))
      (fun t => (t.1.1, t.1.2, t.2)) (fun _ => rfl) fun _ => rfl]
  ring

/-- **Direct sum, for two variables.** If `X₁` and `X₂` are conditionally independent given
`Z`, then together they carry at least the sum of their information about `Y`. -/
theorem condMutualInfo_pair_ge (hP : ∀ ω, 0 ≤ P ω) (X₁ : Ω → α) (X₂ : Ω → δ) (Y : Ω → β)
    (Z : Ω → γ) (h : condMutualInfo P X₁ X₂ Z = 0) :
    condMutualInfo P X₁ Y Z + condMutualInfo P X₂ Y Z ≤
      condMutualInfo P (fun ω => (X₁ ω, X₂ ω)) Y Z := by
  have h1 := condMutualInfo_pair_add hP X₁ X₂ Y Z
  have h2 := condMutualInfo_nonneg hP X₁ X₂ fun ω => (Y ω, Z ω)
  linarith

/-- Conditional mutual information depends on the second variable only up to relabelling. -/
theorem condMutualInfo_congr_right (hP : ∀ ω, 0 ≤ P ω) {Y : Ω → β} {Y' : Ω → δ} (f : β → δ)
    (g : δ → β) (h₁ : ∀ ω, Y' ω = f (Y ω)) (h₂ : ∀ ω, Y ω = g (Y' ω)) (X : Ω → α)
    (Z : Ω → γ) : condMutualInfo P X Y' Z = condMutualInfo P X Y Z := by
  rw [condMutualInfo_comm hP X Y' Z, condMutualInfo_comm hP X Y Z]
  exact condMutualInfo_congr_left hP f g h₁ h₂ X Z

/-- **Chain rule for mutual information, second variable.**
`I[X; Y₁, Y₂ | Z] = I[X; Y₁ | Z] + I[X; Y₂ | Y₁, Z]`. -/
theorem condMutualInfo_pair_right (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y₁ : Ω → β) (Y₂ : Ω → δ)
    (Z : Ω → γ) :
    condMutualInfo P X (fun ω => (Y₁ ω, Y₂ ω)) Z =
      condMutualInfo P X Y₁ Z + condMutualInfo P X Y₂ fun ω => (Y₁ ω, Z ω) := by
  rw [condMutualInfo_comm hP X _ Z, condMutualInfo_pair hP Y₁ Y₂ X Z,
    condMutualInfo_comm hP Y₁ X Z, condMutualInfo_comm hP Y₂ X]

/-- **Monotonicity.** If `X` and `C` are conditionally independent given `Y` and `Z`, then
conditioning on `C` in addition does not increase the information of `X` about `Y`. -/
theorem condMutualInfo_cond_le (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β) (C : Ω → δ)
    (Z : Ω → γ) (h : condMutualInfo P X C (fun ω => (Y ω, Z ω)) = 0) :
    condMutualInfo P X Y (fun ω => (C ω, Z ω)) ≤ condMutualInfo P X Y Z := by
  have h1 := condMutualInfo_pair_right hP X Y C Z
  have h2 := condMutualInfo_pair_right hP X C Y Z
  have h3 := condMutualInfo_congr_right hP (Y := fun ω => (Y ω, C ω))
    (Y' := fun ω => (C ω, Y ω)) Prod.swap Prod.swap (fun _ => rfl) (fun _ => rfl) X Z
  have h4 := condMutualInfo_nonneg hP X C Z
  linarith

/-- A function of the second variable carries less information. -/
theorem condMutualInfo_comp_right_le (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β) (f : β → δ)
    (Z : Ω → γ) : condMutualInfo P X (f ∘ Y) Z ≤ condMutualInfo P X Y Z := by
  rw [condMutualInfo_comm hP X _ Z, condMutualInfo_comm hP X Y Z]
  exact condMutualInfo_comp_le hP Y f X Z

omit [Fintype α] in
/-- Laws are invariant under a bijection of the probability space. -/
theorem law_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (P : Ω → ℝ) (X : Ω → α) :
    law (P ∘ e) (X ∘ e) = law P X := by
  funext a
  simp only [law]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : X (e ω) = a
  · rw [Set.indicator_of_mem (by simpa using h), Set.indicator_of_mem (by simpa using h)]
    rfl
  · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_notMem (by simpa using h)]

/-- Conditional mutual information is invariant under a bijection of the probability space. -/
theorem condMutualInfo_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (P : Ω → ℝ) (X : Ω → α)
    (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo (P ∘ e) (X ∘ e) (Y ∘ e) (Z ∘ e) = condMutualInfo P X Y Z := by
  unfold condMutualInfo
  rw [← law_equiv e P fun ω => (X ω, Z ω), ← law_equiv e P fun ω => (Y ω, Z ω),
    ← law_equiv e P fun ω => (X ω, Y ω, Z ω), ← law_equiv e P Z]
  rfl

/-- The entropy of a product of two distributions is the sum of their entropies. -/
theorem entropy_prod {p : α → ℝ} {q : β → ℝ} (hp : ∑ a, p a = 1) (hq : ∑ b, q b = 1) :
    entropy (fun x : α × β => p x.1 * q x.2) = entropy p + entropy q := by
  have e : ∀ a b, negMulLog (p a * q b) = q b * negMulLog (p a) + p a * negMulLog (q b) :=
    fun a b => negMulLog_mul _ _
  have h1 : ∀ a, ∑ b, q b * negMulLog (p a) = negMulLog (p a) := fun a => by
    rw [← Finset.sum_mul, hq, one_mul]
  have h2 : ∀ a, ∑ b, p a * negMulLog (q b) = p a * ∑ b, negMulLog (q b) := fun a => by
    rw [Finset.mul_sum]
  simp only [entropy, Fintype.sum_prod_type, e, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_congr rfl fun a _ => h2 a,
    ← Finset.sum_mul, hp, one_mul]

omit [Fintype α] in
/-- The law of an injective random variable at one of its values is the mass of the point. -/
theorem law_of_injective (P : Ω → ℝ) {X : Ω → α} (hX : Function.Injective X) (ω : Ω) :
    law P X (X ω) = P ω := by
  classical
  simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
  rw [Finset.sum_eq_single ω]
  · simp
  · intro ω' _ h
    have h' : X ω' ≠ X ω := fun h' => h (hX h')
    simp [h']
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype α] in
/-- The law under a rescaled function. -/
theorem law_div (P : Ω → ℝ) (c : ℝ) (X : Ω → α) (a : α) :
    law (fun ω => P ω / c) X a = law P X a / c := by
  classical
  simp only [law, Set.indicator_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp

/-- Summing the law of a triple over the middle component. -/
theorem sum_law_triple_mid (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (a : α) (c : γ) :
    ∑ b, law P (fun ω => (X ω, Y ω, Z ω)) (a, b, c) = law P (fun ω => (X ω, Z ω)) (a, c) := by
  classical
  have h : (fun ω => (X ω, Z ω)) =
      (fun t : α × β × γ => (t.1, t.2.2)) ∘ fun ω => (X ω, Y ω, Z ω) := rfl
  rw [h, law_comp]
  generalize law P (fun ω => (X ω, Y ω, Z ω)) = q
  simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp
  · intro a' _ ha
    simp [ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Mutual information depends only on the joint law. -/
theorem mutualInfo_eq_law (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) :
    mutualInfo P X Y = mutualInfo (law P fun ω => (X ω, Y ω)) Prod.fst Prod.snd := by
  have h1 : law P X = law (law P fun ω => (X ω, Y ω)) Prod.fst := by
    rw [← law_comp]
    rfl
  have h2 : law P Y = law (law P fun ω => (X ω, Y ω)) Prod.snd := by
    rw [← law_comp]
    rfl
  have h3 : law P (fun ω => (X ω, Y ω)) =
      law (law P fun ω => (X ω, Y ω)) fun t => (t.1, t.2) := by
    rw [show (fun t : α × β => (t.1, t.2)) = id from rfl, law_id]
  unfold mutualInfo
  rw [← h1, ← h2, ← h3]

end Lemmata.ExtendedFormulations
