module

public import Lemmata.NesterovExactRate.NAGRelativeCyclicSupply

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Homotopy and exponential scaling for every integer-offset window. Negative
indices remain equilibrium samples of the same centered objective. No L2,
finite-window cutoff, or IQC theorem is used in these pointwise statements. -/
noncomputable section
open scoped BigOperators InnerProductSpace
namespace NAGRelative
open FocusedUpper

theorem zero_vector_scale {d : ℕ} (w : Seq d) (t : ℤ) (tau : ℝ) :
    zeroVector (fun n i ↦ tau*w n i) t = tau • zeroVector w t := by
  ext i
  change (if 0 ≤ t then tau*w t.toNat i else 0) =
    tau*(if 0 ≤ t then w t.toNat i else 0)
  split <;> simp_all

theorem cycle_window_scale {d : ℕ} (q : ℝ) (γ : Cycle) (w : Seq d) (t : ℤ) (tau : ℝ) :
    cycleWindow q γ (fun n i ↦ tau*w n i) t = fun j ↦ tau • cycleWindow q γ w t j := by
  funext j
  dsimp only [cycleWindow]
  rw [zero_vector_scale, smul_comm]

theorem zero_vector_centered_gradient {κ : ℝ} (a : Instance κ) (q : ℝ)
    (u : Seq a.d) (t : ℤ) :
    zeroVector (centeredScaledGradient a q u) t =
      Real.sqrt q ^ (-t) • shiftedGradient a (Real.sqrt q ^ t • zeroVector u t) := by
  by_cases ht : 0 ≤ t
  · rw [zero_vector_nonneg _ t ht, zero_vector_nonneg _ t ht]
    have hp : Real.sqrt q ^ t = Real.sqrt q ^ t.toNat := by
      conv_lhs => rw [← Int.toNat_of_nonneg ht, zpow_natCast]
    rw [zpow_neg, hp]
    ext i
    rfl
  · rw [zero_vector_neg _ t ht, zero_vector_neg _ t ht, smul_zero,
      shifted_gradient_zero, smul_zero]

/-- The SAME common factor at an arbitrary signed window offset. -/
theorem cycle_window_centered_gradient {κ : ℝ} (a : Instance κ) (q : ℝ) (hq : 0 < q)
    (γ : Cycle) (u : Seq a.d) (t : ℤ) :
    cycleWindow q γ (centeredScaledGradient a q u) t = fun j ↦
      Real.sqrt q ^ (-t) • shiftedGradient a (Real.sqrt q ^ t • cycleWindow q γ u t j) := by
  have hr : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  funext j
  dsimp only [cycleWindow]
  rw [zero_vector_centered_gradient, smul_smul]
  have he : Real.sqrt q ^ γ.2 j * Real.sqrt q ^ (-(t+(γ.2 j : ℤ))) =
      Real.sqrt q ^ (-t) := by
    rw [← zpow_natCast, ← zpow_add₀ hr]
    congr 1
    ring
  rw [he, zpow_add₀ hr, zpow_natCast, smul_smul]

theorem cycle_supply_uniform_scale (s : ℝ) {d : ℕ} (γ : Cycle)
    (y w : Fin (γ.1+1) → Space d) (b : ℝ) :
    cycleSupply s γ (fun j ↦ b • y j) (fun j ↦ b • w j) = b^2*cycleSupply s γ y w := by
  unfold cycleSupply
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  ring

theorem local_supply_homotopy_one (s : ℝ) {d : ℕ} (γ : Cycle) (u w : Seq d)
    (t : ℤ) (tau : ℝ) :
    localSupply s 1 γ u (fun n i ↦ tau*w n i) t = tau*localSupply s 1 γ u w t +
      tau*(1-tau)*c s/2*differenceEnergy γ w t := by
  rw [local_supply_eq_cycle, cycle_window_scale, cycle_supply_homotopy,
    ← local_supply_eq_cycle]
  have he : (∑ j : Fin (γ.1+1),
      ‖cycleWindow 1 γ w t (j+1)-cycleWindow 1 γ w t j‖^2) = differenceEnergy γ w t := by
    simp only [cycle_window_one, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply,
      zeroVector, differenceEnergy]
  rw [he]

theorem cycle_supply_homotopy_nonneg (s : ℝ) (hs : 1 < s) {d : ℕ} (γ : Cycle)
    (y w : Fin (γ.1+1) → Space d) (tau : ℝ) (hτ : tau ∈ Set.Icc (0 : ℝ) 1)
    (h : 0 ≤ cycleSupply s γ y w) :
    0 ≤ cycleSupply s γ y (fun j ↦ tau • w j) := by
  rw [cycle_supply_homotopy]
  have hc : 0 ≤ c s := inv_nonneg.mpr (by nlinarith)
  have hp : 0 ≤ tau*(1-tau)*c s/2 := by have := hτ.1; have := hτ.2; positivity
  exact add_nonneg (mul_nonneg hτ.1 h)
    (mul_nonneg hp (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- All windows, including crossings of the origin, for every q>0 and tau in [0,1]. -/
theorem actual_scaled_local_supply_nonneg (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (a : Instance (s^2)) (u : Seq a.d) (γ : Cycle) (t : ℤ)
    (tau : ℝ) (hτ : tau ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ localSupply s q γ u
      (SignalAnalysis.scaled tau (centeredScaledGradient a q) u) t := by
  have hr : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  let y (j : Fin (γ.1+1)) := Real.sqrt q ^ t • cycleWindow q γ u t j
  have hy : cycleWindow q γ u t = fun j ↦ Real.sqrt q ^ (-t) • y j := by
    funext j
    dsimp only [y]
    rw [smul_smul, ← zpow_add₀ hr, neg_add_cancel, zpow_zero, one_smul]
  have hw := cycle_window_centered_gradient a q hq γ u t
  change cycleWindow q γ (centeredScaledGradient a q u) t =
    fun j ↦ Real.sqrt q ^ (-t) • shiftedGradient a (y j) at hw
  have hwt : cycleWindow q γ
      (SignalAnalysis.scaled tau (centeredScaledGradient a q) u) t =
      fun j ↦ Real.sqrt q ^ (-t) • (tau • shiftedGradient a (y j)) := by
    change cycleWindow q γ (fun n i ↦ tau*centeredScaledGradient a q u n i) t = _
    rw [cycle_window_scale, hw]
    funext j
    exact smul_comm _ _ _
  rw [local_supply_eq_cycle, hy, hwt, cycle_supply_uniform_scale]
  exact mul_nonneg (sq_nonneg _) (cycle_supply_homotopy_nonneg s hs γ y _ tau hτ
    (actual_cycle_supply_nonneg s hs a γ y))

/-- Exact saved D07 homotopy contract; no additional operator assumption. -/
theorem vector_cycle_homotopy : FocusedUpper.vector_cycle_homotopy := by
  intro s hs
  refine ⟨fun _ γ y w tau ↦ cycle_supply_homotopy s γ y w tau,
    fun _ γ u w t tau ↦ local_supply_homotopy_one s γ u w t tau, ?_⟩
  intro q hq a u γ t tau hτ
  exact actual_scaled_local_supply_nonneg s q hs hq a u γ t tau hτ

end NAGRelative

end

end Lemmata.NesterovExactRate
