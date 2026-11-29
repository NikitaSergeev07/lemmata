module

public import Lemmata.NesterovExactRate.NAGRelativeAnalyticBase
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Normalization at zero, including the two incident edges of a simple cycle.
The lower bound is uniform in the cycle length and its largest vertex. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedLower

def cycleSquaredVariation (r : ℝ) (γ : Cycle) : ℝ :=
  ∑ k : Fin (γ.1+1), (r^(γ.2 (k+1))-r^(γ.2 k))^2

def realIterateCoefficient (s r : ℝ) : ℝ :=
  -((s^2-1)*(s*r-(s-1))^2)/(s^2*r^2)

theorem iterateCoefficient_ofReal (s r : ℝ) :
    nagIterateCoefficient (s : ℂ) (r : ℂ) = (realIterateCoefficient s r : ℂ) := by
  simp [nagIterateCoefficient, realIterateCoefficient]

theorem realIterateCoefficient_neg (s r : ℝ) (hs : 1 < s) (hr : 1-1/s < r) :
    realIterateCoefficient s r < 0 := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := (sub_pos.mpr ((div_lt_one hs0).mpr hs)).trans hr
  have ha : (s-1)/s < r := by
    convert hr using 1
    field_simp
  have hb := (div_lt_iff₀ hs0).mp ha
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (by nlinarith)
    (sq_pos_of_pos (by nlinarith)))) (mul_pos (sq_pos_of_pos hs0) (sq_pos_of_pos hr0))

/-- The unnormalized zero-angle cycle is exactly a sum of squared jumps. -/
theorem cycleA_zero (q : ℝ) (γ : Cycle) :
    cycleA q γ 0 = ((-(1/2 : ℝ)*cycleSquaredVariation (Real.sqrt q) γ : ℝ) : ℂ) := by
  have h := closedWalkEnergyIdentity (Equiv.addRight (1 : Fin (γ.1+1)))
    (fun k ↦ Real.sqrt q ^ γ.2 k)
  simpa [cycleA, cycleSquaredVariation] using congrArg Complex.ofReal h

theorem normalizer_variation (s q : ℝ) (γ : Cycle) :
    normalizer s q γ = -realIterateCoefficient s (Real.sqrt q) *
      cycleSquaredVariation (Real.sqrt q) γ / 2 := by
  simp [normalizer, complexCycle, cycleA_zero, iterateCoefficient_ofReal]
  ring

/-- Distinct incoming and outgoing edges at zero give TWO contributions. -/
theorem simple_cycle_variation_lower (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (γ : Cycle) (hγ : SimpleAtZero γ) :
    2*(1-r)^2 ≤ cycleSquaredVariation r γ := by
  classical
  obtain ⟨hlen, hinj, k, hk⟩ := hγ
  have hone : (1 : Fin (γ.1+1)) ≠ 0 := by
    intro he
    have hv := congrArg Fin.val he
    norm_num [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < γ.1+1)] at hv
  have hnext : k+1 ≠ k := by
    intro he
    exact hone (add_left_cancel (show k+1 = k+0 by simpa using he))
  have hprev : k-1 ≠ k := by
    intro he
    have hv := congrArg (fun x : Fin (γ.1+1) ↦ x+1) he
    exact hnext (by simpa only [sub_add_cancel] using hv.symm)
  have hn : γ.2 (k+1) ≠ 0 := fun he ↦ hnext (hinj (he.trans hk.symm))
  have hp : γ.2 (k-1) ≠ 0 := fun he ↦ hprev (hinj (he.trans hk.symm))
  have hb (m : ℕ) (hm : m ≠ 0) : (1-r)^2 ≤ (1-r^m)^2 := by
    have ht := pow_le_of_le_one hr0 hr1.le hm
    exact (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have he1 : (1-r)^2 ≤ (r^(γ.2 (k+1))-r^(γ.2 k))^2 := by
    rw [hk, pow_zero]
    nlinarith only [hb _ hn]
  have he2 : (1-r)^2 ≤ (r^(γ.2 ((k-1)+1))-r^(γ.2 (k-1)))^2 := by
    simpa only [sub_add_cancel, hk, pow_zero] using hb _ hp
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({k, k-1} : Finset (Fin (γ.1+1))))
    (fun i _ _ ↦ sq_nonneg (r^(γ.2 (i+1))-r^(γ.2 i)))
  rw [Finset.sum_pair hprev.symm] at hsum
  unfold cycleSquaredVariation
  linarith

/-- The sharp anchor lower bound required by the frozen CycleBounds relation. -/
theorem normalizer_anchor_lower (s q : ℝ) (hs : 1 < s) (hq0 : qZero s < q)
    (hq1 : q < 1) (γ : Cycle) (hγ : SimpleAtZero γ) :
    0 < normalizer s q γ ∧
    ‖nagIterateCoefficient (s : ℂ) (Real.sqrt q : ℂ)‖ * (1-Real.sqrt q)^2 ≤
      normalizer s q γ := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < 1-1/s := sub_pos.mpr ((div_lt_one hs0).mpr hs)
  have hq : 0 < q := (sq_pos_of_pos hr0).trans hq0
  have hrl : 1-1/s < Real.sqrt q := by
    simpa only [qZero, Real.sqrt_sq hr0.le] using Real.sqrt_lt_sqrt (sq_nonneg (1-1/s)) hq0
  have hr1 : Real.sqrt q < 1 := by simpa using Real.sqrt_lt_sqrt hq.le hq1
  have hd := realIterateCoefficient_neg s (Real.sqrt q) hs hrl
  have hv := simple_cycle_variation_lower (Real.sqrt q) (Real.sqrt_nonneg q) hr1 γ hγ
  have hnorm : ‖nagIterateCoefficient (s : ℂ) (Real.sqrt q : ℂ)‖ =
      -realIterateCoefficient s (Real.sqrt q) := by
    simp [iterateCoefficient_ofReal, abs_of_neg hd]
  have hl : -realIterateCoefficient s (Real.sqrt q) * (1-Real.sqrt q)^2 ≤ normalizer s q γ := by
    rw [normalizer_variation]
    nlinarith [mul_le_mul_of_nonneg_left hv (neg_nonneg.mpr hd.le)]
  exact ⟨(mul_pos (neg_pos.mpr hd) (sq_pos_of_pos (by linarith))).trans_le hl, by rwa [hnorm]⟩

/-- Positivity on the compact q interval makes the anchor bound uniformly positive. -/
theorem normalizer_uniform_lower (s lo hi : ℝ) (hs : 1 < s) (hlo : qZero s < lo)
    (hlh : lo < hi) (hhi : hi < 1) :
    ∃ d0 : ℝ, 0 < d0 ∧ ∀ q ∈ Set.Icc lo hi, ∀ γ : Cycle, SimpleAtZero γ →
      d0 ≤ normalizer s q γ := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < 1-1/s := sub_pos.mpr ((div_lt_one hs0).mpr hs)
  have hlo0 : 0 < lo := (sq_pos_of_pos hr0).trans hlo
  let f (q : Set.Icc lo hi) : ℝ :=
    -realIterateCoefficient s (Real.sqrt q.val) * (1-Real.sqrt q.val)^2
  have hc : Continuous f := by
    unfold f realIterateCoefficient
    apply Continuous.mul
    · apply Continuous.neg
      apply Continuous.div
      · fun_prop
      · fun_prop
      · intro q
        exact mul_ne_zero (pow_ne_zero _ hs0.ne')
          (pow_ne_zero _ (Real.sqrt_pos.mpr (hlo0.trans_le q.property.1)).ne')
    · fun_prop
  have hf (q : Set.Icc lo hi) : 0 < f q := by
    have hrl : 1-1/s < Real.sqrt q.val := by
      have hh := Real.sqrt_lt_sqrt (sq_nonneg (1-1/s)) (hlo.trans_le q.property.1)
      simpa only [qZero, Real.sqrt_sq hr0.le] using hh
    have hrh : Real.sqrt q.val < 1 := by
      simpa using Real.sqrt_lt_sqrt (hlo0.trans_le q.property.1).le (q.property.2.trans_lt hhi)
    exact mul_pos (neg_pos.mpr (realIterateCoefficient_neg s _ hs hrl))
      (sq_pos_of_pos (by linarith))
  obtain ⟨qmin, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (⟨⟨lo, le_rfl, hlh.le⟩, Set.mem_univ _⟩ : (Set.univ : Set (Set.Icc lo hi)).Nonempty)
    hc.continuousOn
  refine ⟨f qmin, hf qmin, ?_⟩
  intro q hq γ hγ
  have h := (isMinOn_iff.mp hmin) ⟨q, hq⟩ (Set.mem_univ _)
  have hb := (normalizer_anchor_lower s q hs (hlo.trans_le hq.1) (hq.2.trans_lt hhi) γ hγ).2
  have hd := realIterateCoefficient_neg s (Real.sqrt q) hs (by
    have hh := Real.sqrt_lt_sqrt (sq_nonneg (1-1/s)) (hlo.trans_le hq.1)
    simpa only [qZero, Real.sqrt_sq hr0.le] using hh)
  have hb' : f ⟨q, hq⟩ ≤ normalizer s q γ := by
    simpa [f, iterateCoefficient_ofReal, abs_of_neg hd] using hb
  exact h.trans hb'

end NAGRelative

end

end Lemmata.NesterovExactRate
