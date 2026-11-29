module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic

@[expose] public section

namespace Lemmata.NesterovExactRate

/-!
Controller-side architecture probe, not the NAG main theorem.
The compact set and convexity of its finite moment images are explicit inputs
of this reusable lemma. Their NAG probability-measure instances still need
project proofs; this lemma is not an external classical-input field.
-/
noncomputable section
open Set
open scoped BigOperators

namespace NAGRelative.DeltaProbe

/-- Infeasibility of arbitrarily many continuous affine-moment constraints
on a compact parameter set produces a finite nonnegative strict separator.
Only the generic compact-cover and cone-separation theorems are imported
from Mathlib; the finite reduction and coordinate signs are proved here. -/
theorem finite_strict_separator
    {X I : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (hKne : K.Nonempty)
    (cost : I → X → ℝ) (hc : ∀ i, Continuous (cost i))
    (hconv : ∀ t : Finset I,
      Convex ℝ ((fun x : X => fun i : t => cost i x) '' K))
    (hinfeasible : ¬ ∃ x ∈ K, ∀ i, 0 ≤ cost i x) :
    ∃ t : Finset I, ∃ weight : t → ℝ, ∃ epsilon : ℝ,
      (∀ i, 0 ≤ weight i) ∧ 0 < epsilon ∧
      ∀ x ∈ K, (∑ i : t, weight i * cost i x) ≤ -epsilon := by
  classical
  have hcover : K ⊆ ⋃ i, {x | cost i x < 0} := by
    intro x hx
    have hnot : ¬ ∀ i, 0 ≤ cost i x := by
      intro hall
      exact hinfeasible ⟨x, hx, hall⟩
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun i => {x | cost i x < 0})
    (fun i => isOpen_lt (hc i) continuous_const) hcover
  let moment : X → (t → ℝ) := fun x i => cost i x
  have hm : Continuous moment := continuous_pi fun i => hc i
  have hdisjoint : Disjoint (moment '' K) (ProperCone.positive ℝ (t → ℝ)) := by
    apply Set.disjoint_left.mpr
    intro u hu hupos
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hit, hneg⟩ := mem_iUnion.mp hi
    have hpos : 0 ≤ moment x := (ProperCone.mem_positive).mp hupos
    have hcoord := hpos ⟨i, hit⟩
    exact (not_lt_of_ge hcoord) hneg
  obtain ⟨f, hfpos, hfneg⟩ :=
    (ProperCone.positive ℝ (t → ℝ)).hyperplane_separation
      (hconv t) (hK.image hm) hdisjoint
  let weight : t → ℝ := fun i => f (Pi.single i 1)
  have hw : ∀ i, 0 ≤ weight i := by
    intro i
    apply hfpos
    change ∀ j : t, 0 ≤ (Pi.single i (1 : ℝ) : t → ℝ) j
    intro j
    by_cases hij : i = j <;> simp [hij]
  have hsum : ∀ x, (∑ i : t, weight i * cost i x) = f (moment x) := by
    intro x
    rw [← Finset.univ_sum_single (moment x), map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hs : Pi.single i (moment x i) = (moment x i) • Pi.single i (1 : ℝ) := by
      ext j
      by_cases hij : i = j <;> simp [hij]
    rw [hs, map_smul]
    simp [weight, moment, mul_comm]
  have hnegative : ∀ x ∈ K, f (moment x) < 0 := by
    intro x hx
    exact hfneg _ (mem_image_of_mem moment hx)
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hKne (f.continuous.comp hm).continuousOn
  refine ⟨t, weight, -(f (moment x)), hw, neg_pos.mpr (hnegative x hx), ?_⟩
  intro y hy
  rw [hsum, neg_neg]
  exact hmax hy

/-- A nonnegative finite strict separator excludes feasibility. -/
theorem strict_separator_excludes_feasibility
    {X I : Type*} (K : Set X) (cost : I → X → ℝ)
    (t : Finset I) (weight : t → ℝ) (epsilon : ℝ)
    (hw : ∀ i, 0 ≤ weight i) (he : 0 < epsilon)
    (hsep : ∀ x ∈ K, (∑ i : t, weight i * cost i x) ≤ -epsilon) :
    ¬ ∃ x ∈ K, ∀ i, 0 ≤ cost i x := by
  rintro ⟨x, hx, hcost⟩
  have hnonneg : 0 ≤ ∑ i : t, weight i * cost i x := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hcost i)
  have hnegative := hsep x hx
  linarith

end NAGRelative.DeltaProbe

end

end Lemmata.NesterovExactRate
