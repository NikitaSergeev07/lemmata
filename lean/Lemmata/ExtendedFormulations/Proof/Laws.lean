module

public import Lemmata.ExtendedFormulations.Proof.Conditioning

@[expose] public section

/-!
# Laws: relabelling, slices, joint laws and normalized weights

Tools for computing with laws on finite probability spaces. An injective relabelling of the
values of a random variable relabels its law, and on a product space the law of a pair whose
second component is the first coordinate is the law under a slice. Conditional mutual information
depends only on the joint law of the three random variables, so it can be computed after pushing
the distribution forward along any map, and it does not depend on the names of the values of the
condition. Nonnegative weights of positive total mass define a distribution, whose entropy is
expressed through the weights.
-/

namespace Lemmata.ExtendedFormulations

open Real

section Laws

variable {Ω α β : Type*} [Fintype Ω]

/-- Relabelling the values of a random variable by an injective map relabels its law. -/
theorem law_comp_injective [Fintype α] (P : Ω → ℝ) (X : Ω → α) {f : α → β}
    (hf : Function.Injective f) (a : α) : law P (fun ω => f (X ω)) (f a) = law P X a := by
  have h := law_comp P X f
  have h2 := law_of_injective (law P X) hf a
  rw [← h2, ← h]
  rfl

/-- The law of a pair whose second component is the first coordinate of a product space is the
law under the slice of the distribution. -/
theorem law_slice {Z Ω' C : Type*} [Fintype Z] [Fintype Ω'] (P : Z × Ω' → ℝ) (Y : Ω' → C) (c : C)
    (z : Z) : law P (fun ω => (Y ω.2, ω.1)) (c, z) = law (fun ω' => P (z, ω')) Y c := by
  classical
  simp only [law, Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z]
  · exact Finset.sum_congr rfl fun ω' _ => by simp
  · intro z' _ hz'
    exact Finset.sum_eq_zero fun ω' _ => by simp [hz']
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Nonnegative weights of positive total mass define a distribution. -/
theorem isDistribution_normalize (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hW : 0 < ∑ x, w x) :
    IsDistribution fun x => w x / ∑ y, w y :=
  ⟨fun x => div_nonneg (hw x) hW.le, by rw [← Finset.sum_div, div_self hW.ne']⟩

/-- `-x/W log (x/W)` in terms of `-x log x`. -/
theorem negMulLog_div {x W : ℝ} (hx : 0 ≤ x) (hW : 0 < W) :
    negMulLog (x / W) = negMulLog x / W + x / W * log W := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simp
  · rw [negMulLog, negMulLog, log_div h.ne' hW.ne']
    ring

/-- The entropy of a normalized nonnegative function. -/
theorem entropy_div (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) {W : ℝ} (hW : 0 < W)
    (hsum : ∑ i, w i = W) :
    entropy (fun i => w i / W) = (∑ i, negMulLog (w i)) / W + log W := by
  rw [entropy, Finset.sum_congr rfl fun i _ => negMulLog_div (hw i) hW, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div, hsum, div_self hW.ne', one_mul]

/-- The entropy of a distribution that vanishes outside a finite set `S` is at most
`log |S|`. -/
theorem entropy_le_log_support (q : Ω → ℝ) (hq : IsDistribution q) (S : Finset Ω)
    (hS : ∀ x, x ∉ S → q x = 0) : entropy q ≤ log S.card := by
  have e1 : entropy q = ∑ x : S, negMulLog (q x) := by
    rw [entropy, Finset.sum_coe_sort S fun x => negMulLog (q x)]
    exact (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by
      rw [hS x hx, negMulLog_zero]).symm
  have hd : IsDistribution fun x : S => q x := by
    refine ⟨fun x => hq.1 x, ?_⟩
    rw [Finset.sum_coe_sort S q, Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hS x hx]
    exact hq.2
  have h := entropy_le_log_card hd
  rw [Fintype.card_coe] at h
  rw [e1]
  exact h

end Laws

section JointLaw

variable {Ω Ω' α β γ δ : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α] [Fintype β] [Fintype γ]
  [Fintype δ]

/-- The law of the first and the third of three random variables, from their joint law. -/
theorem law_pair_left (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    law P (fun ω => (X ω, Z ω)) =
      law (law P fun ω => (X ω, Y ω, Z ω)) fun t => (t.1, t.2.2) :=
  law_comp P (fun ω => (X ω, Y ω, Z ω)) fun t => (t.1, t.2.2)

/-- The law of the second and the third of three random variables, from their joint law. -/
theorem law_pair_right (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    law P (fun ω => (Y ω, Z ω)) =
      law (law P fun ω => (X ω, Y ω, Z ω)) fun t => (t.2.1, t.2.2) :=
  law_comp P (fun ω => (X ω, Y ω, Z ω)) fun t => (t.2.1, t.2.2)

/-- The law of the third of three random variables, from their joint law. -/
theorem law_cond (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    law P Z = law (law P fun ω => (X ω, Y ω, Z ω)) fun t => t.2.2 :=
  law_comp P (fun ω => (X ω, Y ω, Z ω)) fun t => t.2.2

/-- **Conditional mutual information depends only on the joint law.** -/
theorem condMutualInfo_eq_of_law (P : Ω → ℝ) (P' : Ω' → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (X' : Ω' → α) (Y' : Ω' → β) (Z' : Ω' → γ)
    (h : law P (fun ω => (X ω, Y ω, Z ω)) = law P' fun ω => (X' ω, Y' ω, Z' ω)) :
    condMutualInfo P X Y Z = condMutualInfo P' X' Y' Z' := by
  unfold condMutualInfo
  rw [law_pair_left P X Y Z, law_pair_right P X Y Z, law_cond P X Y Z, law_pair_left P' X' Y' Z',
    law_pair_right P' X' Y' Z', law_cond P' X' Y' Z', h]

/-- The conditional mutual information under the law of a map is the conditional mutual
information of the composed random variables. -/
theorem condMutualInfo_law_comp (P : Ω → ℝ) (Φ : Ω → Ω') (A : Ω' → α) (B : Ω' → β)
    (C : Ω' → γ) :
    condMutualInfo (law P Φ) A B C = condMutualInfo P (A ∘ Φ) (B ∘ Φ) (C ∘ Φ) := by
  unfold condMutualInfo
  rw [← law_comp, ← law_comp, ← law_comp, ← law_comp]
  rfl

/-- Conditional mutual information does not depend on the names of the values of the
condition. -/
theorem condMutualInfo_congr_cond {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {Z : Ω → γ} {Z' : Ω → δ}
    (f : γ → δ) (g : δ → γ) (h₁ : ∀ ω, Z' ω = f (Z ω)) (h₂ : ∀ ω, Z ω = g (Z' ω)) (X : Ω → α)
    (Y : Ω → β) : condMutualInfo P X Y Z' = condMutualInfo P X Y Z := by
  unfold condMutualInfo
  rw [entropy_law_congr hP (X := fun ω => (X ω, Z ω)) (Y := fun ω => (X ω, Z' ω))
      (fun t => (t.1, f t.2)) (fun t => (t.1, g t.2)) (fun ω => by rw [h₁])
      fun ω => by rw [← h₂],
    entropy_law_congr hP (X := fun ω => (Y ω, Z ω)) (Y := fun ω => (Y ω, Z' ω))
      (fun t => (t.1, f t.2)) (fun t => (t.1, g t.2)) (fun ω => by rw [h₁])
      fun ω => by rw [← h₂],
    entropy_law_congr hP (X := fun ω => (X ω, Y ω, Z ω)) (Y := fun ω => (X ω, Y ω, Z' ω))
      (fun t => (t.1, t.2.1, f t.2.2)) (fun t => (t.1, t.2.1, g t.2.2)) (fun ω => by rw [h₁])
      fun ω => by rw [← h₂],
    entropy_law_congr hP (X := Z) (Y := Z') f g h₁ h₂]

end JointLaw

end Lemmata.ExtendedFormulations
