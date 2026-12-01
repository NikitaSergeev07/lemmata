module

public import Lemmata.ExtendedFormulations.Proof.Farkas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# Linear programming duality

A linear program over the reals that is feasible and bounded attains its minimum, and the minimum
has a dual certificate: the objective differs from its minimum by a nonnegative combination of
the constraints.
-/

namespace Lemmata.ExtendedFormulations.Proof

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Linear programming duality.** If the affine function `w` is bounded below on the nonempty
polyhedron `{x | ∀ i, 0 ≤ s i x}`, then some feasible `x⋆` and multipliers `t ≥ 0` satisfy
`w x = w x⋆ + ∑ i, t i * s i x` for all `x`. In particular `x⋆` minimizes `w` over the polyhedron,
the multipliers are an optimal dual solution, and `t i * s i x⋆ = 0` for all `i`. -/
theorem lp_duality {ι : Type*} [Fintype ι] (s : ι → E →ᵃ[ℝ] ℝ) (w : E →ᵃ[ℝ] ℝ)
    (hne : ∃ x, ∀ i, 0 ≤ s i x) (hbdd : ∃ β, ∀ x, (∀ i, 0 ≤ s i x) → β ≤ w x) :
    ∃ xStar, (∀ i, 0 ≤ s i xStar) ∧ ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧
      ∀ x, w x = w xStar + ∑ i, t i * s i x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨β, hβ⟩ := hbdd
  -- the optimal value
  set V : Set ℝ := {v | ∃ x, (∀ i, 0 ≤ s i x) ∧ w x = v} with hV
  have hVne : V.Nonempty := ⟨w x₀, x₀, hx₀, rfl⟩
  have hVbdd : BddBelow V := ⟨β, by rintro v ⟨x, hx, rfl⟩; exact hβ x hx⟩
  set b := sInf V with hb
  have hbw : ∀ x, (∀ i, 0 ≤ s i x) → b ≤ w x := fun x hx => csInf_le hVbdd ⟨x, hx, rfl⟩
  -- a dual solution with value `b`
  obtain ⟨t, t₀, ht, ht₀, hrep⟩ := affine_farkas s (w - AffineMap.const ℝ E b) ⟨x₀, hx₀⟩
    (fun x hx => by simpa using hbw x hx)
  have hrep' : ∀ x, w x = b + (∑ i, t i * s i x + t₀) := fun x => by
    have := hrep x
    simp only [AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply] at this
    linarith
  have ht₀' : t₀ = 0 := by
    refine le_antisymm ?_ ht₀
    have : b + t₀ ≤ b := le_csInf hVne (by
      rintro v ⟨x, hx, rfl⟩
      rw [hrep' x]
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_nonneg (ht i) (hx i)
      linarith)
    linarith
  -- the optimal face is nonempty
  have hface : ∃ x, ∀ o : ι ⊕ ι, 0 ≤ (Sum.elim s (fun i => -(t i • s i)) o) x := by
    by_contra hcon
    obtain ⟨c, hc, hcert⟩ := (farkas_infeasible _).mp hcon
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, AffineMap.coe_neg,
      AffineMap.coe_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hcert
    set C := ∑ i, c (Sum.inr i) with hC
    have hCnn : ∀ i, c (Sum.inr i) ≤ C := fun i =>
      Finset.single_le_sum (fun j _ => hc (Sum.inr j)) (Finset.mem_univ i)
    have hgap : ∀ x, (∀ i, 0 ≤ s i x) → 1 ≤ C * (w x - b) := by
      intro x hx
      have h1 := hcert x
      have h2 : 0 ≤ ∑ i, c (Sum.inl i) * s i x :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hc _) (hx i)
      have h3 : ∑ i, c (Sum.inr i) * (t i * s i x) ≤ C * ∑ i, t i * s i x := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hCnn i) (mul_nonneg (ht i) (hx i))
      have h4 : ∑ i, c (Sum.inr i) * -(t i * s i x) = -∑ i, c (Sum.inr i) * (t i * s i x) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h4] at h1
      have h5 : w x - b = ∑ i, t i * s i x := by rw [hrep' x, ht₀']; ring
      rw [h5]
      linarith
    have hCpos : 0 < C := by
      have h1 := hgap x₀ hx₀
      have h2 : 0 ≤ w x₀ - b := sub_nonneg.mpr (hbw x₀ hx₀)
      by_contra hC0
      have : C * (w x₀ - b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hC0) h2
      linarith
    have hlow : b + 1 / C ≤ b := le_csInf hVne (by
      rintro v ⟨x, hx, rfl⟩
      have h1 := hgap x hx
      have h2 : 1 / C ≤ w x - b := by
        rw [div_le_iff₀ hCpos]
        linarith [mul_comm C (w x - b)]
      linarith)
    have : 0 < 1 / C := one_div_pos.mpr hCpos
    linarith
  obtain ⟨xs, hxs⟩ := hface
  have hfeas : ∀ i, 0 ≤ s i xs := fun i => by simpa using hxs (Sum.inl i)
  have hzero : ∀ i, t i * s i xs = 0 := fun i => by
    have h1 := hxs (Sum.inr i)
    simp only [Sum.elim_inr, AffineMap.coe_neg, AffineMap.coe_smul, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, Left.nonneg_neg_iff] at h1
    exact le_antisymm h1 (mul_nonneg (ht i) (hfeas i))
  refine ⟨xs, hfeas, t, ht, fun x => ?_⟩
  have h1 := hrep' xs
  rw [Finset.sum_eq_zero fun i _ => hzero i, ht₀'] at h1
  rw [hrep' x, ht₀', h1]
  ring

end Lemmata.ExtendedFormulations.Proof
