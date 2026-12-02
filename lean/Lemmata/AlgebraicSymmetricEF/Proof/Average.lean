module

public import Lemmata.AlgebraicSymmetricEF.Defs

@[expose] public section

/-!
# Averages of finitely many points

The average of a finite family of points lies in every convex set that contains the points, it
commutes with affine maps, and if it lies in an extreme subset of a convex set that contains the
points, then all the points lie in the extreme subset.
-/

namespace Lemmata.AlgebraicSymmetricEF

variable {E E' ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [Fintype ι]

/-- The **average** of a finite family of points. -/
noncomputable def avg (x : ι → E) : E := (Fintype.card ι : ℝ)⁻¹ • ∑ i, x i

namespace Proof

theorem avg_eq_sum (x : ι → E) : avg x = ∑ i, (Fintype.card ι : ℝ)⁻¹ • x i := by
  rw [avg, Finset.smul_sum]

theorem sum_weights [Nonempty ι] : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The average of points of a convex set lies in the set. -/
theorem avg_mem [Nonempty ι] {S : Set E} (hS : Convex ℝ S) {x : ι → E} (hx : ∀ i, x i ∈ S) :
    avg x ∈ S := by
  rw [avg_eq_sum]
  exact hS.sum_mem (fun _ _ => by positivity) sum_weights fun i _ => hx i

/-- Affine maps commute with averages. -/
theorem map_avg [Nonempty ι] (f : E →ᵃ[ℝ] E') (x : ι → E) :
    f (avg x) = avg fun i => f (x i) := by
  have hw : ∑ _i ∈ (Finset.univ : Finset ι), (Fintype.card ι : ℝ)⁻¹ = 1 := sum_weights
  rw [avg_eq_sum, avg_eq_sum,
    ← Finset.affineCombination_eq_linear_combination Finset.univ x _ hw,
    Finset.map_affineCombination Finset.univ x _ hw f,
    Finset.affineCombination_eq_linear_combination Finset.univ _ _ hw]
  rfl

/-- The average of real numbers. -/
theorem avg_real (x : ι → ℝ) : avg x = (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i := by
  rw [avg, smul_eq_mul]

/-- If the average of points of a convex set lies in an extreme subset, then all the points lie
in the extreme subset. -/
theorem mem_of_avg_mem_extreme [DecidableEq ι] {P B : Set E} (hP : Convex ℝ P)
    (hB : IsExtreme ℝ P B) {x : ι → E} (hx : ∀ i, x i ∈ P) (h : avg x ∈ B) (i : ι) :
    x i ∈ B := by
  have : Nonempty ι := ⟨i⟩
  set m : ℝ := (Fintype.card ι : ℝ) with hm
  have hm1 : (1 : ℝ) ≤ m := by
    rw [hm]
    exact_mod_cast Fintype.card_pos
  have hsplit : ∑ i', x i' = x i + ∑ i' ∈ Finset.univ.erase i, x i' := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  by_cases hone : m = 1
  · -- a single point
    have hcard : Fintype.card ι = 1 := by
      rw [hm] at hone
      exact_mod_cast hone
    have hempty : Finset.univ.erase i = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        hcard]
    have h1 : avg x = x i := by
      rw [avg, hsplit, hempty, Finset.sum_empty, add_zero, ← hm, hone, inv_one, one_smul]
    rwa [h1] at h
  · have hm2 : 1 < m := lt_of_le_of_ne hm1 (Ne.symm hone)
    -- the average of the other points
    set y : E := ∑ i' ∈ Finset.univ.erase i, (m - 1)⁻¹ • x i' with hy
    have hyP : y ∈ P := by
      refine hP.sum_mem (fun _ _ => by
        have : 0 < m - 1 := by linarith
        positivity) ?_ fun i' _ => hx i'
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one, ← hm]
      exact mul_inv_cancel₀ (by linarith)
    have hseg : avg x ∈ openSegment ℝ (x i) y := by
      refine ⟨m⁻¹, (m - 1) / m, by positivity, by
        have : 0 < m - 1 := by linarith
        positivity, by field_simp; ring, ?_⟩
      rw [avg, hsplit, ← hm, smul_add, hy, Finset.smul_sum, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [smul_smul]
      congr 1
      have : m - 1 ≠ 0 := by linarith
      field_simp
    exact hB.left_mem_of_mem_openSegment (hx i) hyP h hseg

end Proof

end Lemmata.AlgebraicSymmetricEF
