module

public import Lemmata.NesterovExactRate.NAGRelativeShiftedGradient

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Actual-objective cyclic supply, including equilibrium-padded integer
windows. Closed-walk vector algebra keeps every occurrence and orientation. -/
noncomputable section
open scoped BigOperators InnerProductSpace
namespace NAGRelative
open FocusedUpper

/-- Vector closed-walk energy, for any permutation and with no injectivity
condition on the sampled vectors. -/
theorem permuted_inner_energy {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (next : I ≃ I) (w : I → E) :
    (∑ j, inner ℝ (w j) (w j-w (next j))) =
      (1/2 : ℝ)*∑ j, ‖w (next j)-w j‖^2 := by
  have hp := next.sum_comp (fun j ↦ ‖w j‖^2)
  have he (j : I) : ‖w (next j)-w j‖^2 =
      ‖w j‖^2+‖w (next j)‖^2-2*inner ℝ (w j) (w (next j)) := by
    rw [norm_sub_rev]
    nlinarith only [norm_sub_sq_real (w j) (w (next j))]
  have hsum : (∑ j, ‖w (next j)-w j‖^2) =
      2*(∑ j, ‖w j‖^2)-2*(∑ j, inner ℝ (w j) (w (next j))) := by
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp]
    ring
  simp only [inner_sub_right, real_inner_self_eq_norm_sq, Finset.sum_sub_distrib]
  rw [hsum]
  ring

/-- Algebraic homotopy identity for every real tau; its sign is used only on [0,1]. -/
theorem cycle_supply_homotopy (s : ℝ) {d : ℕ} (γ : Cycle)
    (y w : Fin (γ.1+1) → Space d) (tau : ℝ) :
    cycleSupply s γ y (fun j ↦ tau • w j) = tau*cycleSupply s γ y w +
      tau*(1-tau)*c s/2 * ∑ j : Fin (γ.1+1), ‖w (j+1)-w j‖^2 := by
  have he := permuted_inner_energy (Equiv.addRight (1 : Fin (γ.1+1))) w
  change (∑ j, inner ℝ (w j) (w j-w (j+1))) =
    (1/2 : ℝ)*∑ j, ‖w (j+1)-w j‖^2 at he
  have hp (j : Fin (γ.1+1)) :
      inner ℝ (y j-c s • (tau • w j)) (tau • w j-tau • w (j+1)) =
        tau*inner ℝ (y j-c s • w j) (w j-w (j+1)) +
        tau*(1-tau)*c s*inner ℝ (w j) (w j-w (j+1)) := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    ring
  unfold cycleSupply
  simp_rw [hp]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, he]
  ring

def shiftedDualPotential {κ : ℝ} (a : Instance κ) (x : Space a.d) : ℝ :=
  inner ℝ x (shiftedGradient a x)-shiftedPotential a x-
    (κ-1)⁻¹/2*‖shiftedGradient a x‖^2

/-- Necessary interpolation gives a single telescoping potential for every pair. -/
theorem shifted_dual_edge {κ : ℝ} (a : Instance κ) (hκ : 1 < κ) (x y : Space a.d) :
    shiftedDualPotential a x-shiftedDualPotential a y ≤
      inner ℝ (x-(κ-1)⁻¹ • shiftedGradient a x) (shiftedGradient a x-shiftedGradient a y) := by
  have h := shifted_gradient_refined_support a hκ x y
  dsimp only [shiftedDualPotential]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, starRingEnd_apply,
    star_trivial, real_inner_self_eq_norm_sq, norm_sub_sq_real] at h ⊢
  simp only [real_inner_comm] at h ⊢
  simp only [div_eq_mul_inv, mul_inv_rev] at h
  linear_combination h

theorem actual_cycle_supply_nonneg (s : ℝ) (hs : 1 < s) (a : Instance (s^2))
    (γ : Cycle) (y : Fin (γ.1+1) → Space a.d) :
    0 ≤ cycleSupply s γ y (fun j ↦ shiftedGradient a (y j)) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦
    shifted_dual_edge a (by nlinarith : 1 < s^2) (y j) (y (j+1)))
  have hp : (∑ j : Fin (γ.1+1), shiftedDualPotential a (y (j+1))) =
      ∑ j : Fin (γ.1+1), shiftedDualPotential a (y j) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (γ.1+1)))
      (fun j ↦ shiftedDualPotential a (y j))
  rw [Finset.sum_sub_distrib, hp, sub_self] at h
  exact h

/-- Euclidean realization of the actual zero extension, not the Pi sup norm. -/
def zeroVector {d : ℕ} (u : Seq d) (t : ℤ) : Space d := WithLp.toLp 2 (realZero u t)

theorem zero_vector_nonneg {d : ℕ} (u : Seq d) (t : ℤ) (ht : 0 ≤ t) :
    zeroVector u t = WithLp.toLp 2 (u t.toNat) := by
  have h : realZero u t = u t.toNat := by funext i; simp [realZero, ht]
  unfold zeroVector
  rw [h]

theorem zero_vector_neg {d : ℕ} (u : Seq d) (t : ℤ) (ht : ¬0 ≤ t) :
    zeroVector u t = 0 := by
  have h : realZero u t = 0 := by funext i; simp [realZero, ht]
  unfold zeroVector
  rw [h]
  rfl

def cycleWindow {d : ℕ} (q : ℝ) (γ : Cycle) (u : Seq d) (t : ℤ) :
    Fin (γ.1+1) → Space d :=
  fun j ↦ Real.sqrt q ^ γ.2 j • zeroVector u (t+γ.2 j)

theorem local_supply_eq_cycle (s q : ℝ) {d : ℕ} (γ : Cycle) (u w : Seq d) (t : ℤ) :
    localSupply s q γ u w t = cycleSupply s γ (cycleWindow q γ u t) (cycleWindow q γ w t) := by
  simp only [localSupply, cycleSupply, cycleWindow, zeroVector, PiLp.inner_apply,
    PiLp.sub_apply, PiLp.smul_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cycle_window_one {d : ℕ} (γ : Cycle) (u : Seq d) (t : ℤ) (j : Fin (γ.1+1)) :
    cycleWindow 1 γ u t j = zeroVector u (t+γ.2 j) := by simp [cycleWindow]

theorem zero_vector_gradient_one {κ : ℝ} (a : Instance κ) (u : Seq a.d) (t : ℤ) :
    zeroVector (centeredScaledGradient a 1 u) t = shiftedGradient a (zeroVector u t) := by
  by_cases ht : 0 ≤ t
  · rw [zero_vector_nonneg _ t ht, zero_vector_nonneg _ t ht]
    ext i
    simp [centeredScaledGradient, shiftedGradient]
  · rw [zero_vector_neg _ t ht, zero_vector_neg _ t ht, shifted_gradient_zero]

/-- Exact saved D07 supply producer for the actual function, not an assumed
monotonicity condition on an abstract feedback operator. -/
theorem actual_function_cyclic_supply : FocusedUpper.actual_function_cyclic_supply := by
  intro s hs a
  refine ⟨actual_cycle_supply_nonneg s hs a, ?_⟩
  intro γ u t
  rw [local_supply_eq_cycle]
  have hw : cycleWindow 1 γ (centeredScaledGradient a 1 u) t =
      fun j ↦ shiftedGradient a (cycleWindow 1 γ u t j) := by
    funext j
    simp only [cycle_window_one, zero_vector_gradient_one]
  rw [hw]
  exact actual_cycle_supply_nonneg s hs a γ _

end NAGRelative

end

end Lemmata.NesterovExactRate
