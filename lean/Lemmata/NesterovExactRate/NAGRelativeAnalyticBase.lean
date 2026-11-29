module

public import Lemmata.NesterovExactRate.NAGRelativeCompact
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Elementary analytic geometry for the frozen normalized-cycle family.
No normal-family compactness or finite-support conclusion is assumed. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace NAGRelative
open FocusedLower

@[simp] theorem phaseZ_zero (q : ℝ) : phaseZ q 0 = (Real.sqrt q : ℂ) := by
  simp [phaseZ]

theorem phaseZ_ne_zero (q : ℝ) (hq : 0 < q) (ζ : ℂ) : phaseZ q ζ ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne') (Complex.exp_ne_zero _)

theorem norm_phaseZ (q : ℝ) (ζ : ℂ) :
    ‖phaseZ q ζ‖ = Real.sqrt q * Real.exp (-ζ.im) := by
  simp [phaseZ, Complex.norm_exp, Real.norm_of_nonneg (Real.sqrt_nonneg q)]

theorem phaseZ_neg_real (q θ : ℝ) : phaseZ q (-(θ : ℂ)) = star (phaseZ q (θ : ℂ)) := by
  simp [phaseZ, ← Complex.exp_conj, mul_neg, neg_mul]

theorem iterateCoefficient_conj (s : ℝ) (w : ℂ) :
    nagIterateCoefficient (s : ℂ) (star w) = star (nagIterateCoefficient (s : ℂ) w) := by
  simp [nagIterateCoefficient]

/-- Strict separation from qZero and one gives one strip for the whole q interval. -/
theorem stripGeometry_exists (s lo hi : ℝ) (hs : 1 < s)
    (hlo : qZero s < lo) (hlh : lo < hi) (hhi : hi < 1) :
    ∃ δ : ℝ, StripGeometry s lo hi δ := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < 1-1/s := sub_pos.mpr ((div_lt_one hs0).mpr hs)
  have hl0 : 0 < lo := (sq_pos_of_pos hr0).trans hlo
  have hrl : 1-1/s < Real.sqrt lo := by
    simpa only [qZero, Real.sqrt_sq hr0.le] using
      Real.sqrt_lt_sqrt (sq_nonneg (1-1/s)) hlo
  have hrh : Real.sqrt hi < 1 := by
    simpa using Real.sqrt_lt_sqrt (hl0.trans hlh).le hhi
  have h1 : ∀ᶠ t : ℝ in nhds 0, 1-1/s < Real.sqrt lo * Real.exp (-t) :=
    (show Continuous (fun t : ℝ ↦ Real.sqrt lo * Real.exp (-t)) by fun_prop).continuousAt
      |>.eventually (lt_mem_nhds (by simpa using hrl))
  have h2 : ∀ᶠ t : ℝ in nhds 0, Real.sqrt hi * Real.exp t < 1 :=
    (show Continuous (fun t : ℝ ↦ Real.sqrt hi * Real.exp t) by fun_prop).continuousAt
      |>.eventually (gt_mem_nhds (by simpa using hrh))
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  have hd : dist (ε/2) (0 : ℝ) < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  exact ⟨ε/2, by positivity, (he hd).1, (he hd).2⟩

/-- The horizontal strip is open and connected and contains the real axis. -/
theorem strip_geometry_topology (δ : ℝ) (hδ : 0 < δ) :
    IsOpen (strip δ) ∧ IsConnected (strip δ) ∧ ∀ θ : ℝ, (θ : ℂ) ∈ strip δ := by
  have hc : Convex ℝ (strip δ) := by
    simpa only [strip, Set.preimage, Set.mem_Ioo, ← abs_lt] using!
      (convex_Ioo (-δ) δ).linear_preimage Complex.imLm
  refine ⟨isOpen_lt Complex.continuous_im.abs continuous_const, hc.isConnected ?_, ?_⟩
  · exact ⟨0, by simpa [strip] using hδ⟩
  · intro θ
    simpa [strip] using hδ

/-- The exponential arguments never vanish, so the unnormalized extensions are entire. -/
theorem complexCycle_differentiable (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (γ : Cycle) :
    Differentiable ℂ (complexCycle s q γ) := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hz : Differentiable ℂ (phaseZ q) := by unfold phaseZ; fun_prop
  have hd : Differentiable ℂ (fun ζ ↦ nagIterateCoefficient (s : ℂ) (phaseZ q ζ)) := by
    unfold nagIterateCoefficient
    apply Differentiable.div
    · fun_prop
    · fun_prop
    · intro ζ
      exact mul_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ (phaseZ_ne_zero q hq ζ))
  have ha : Differentiable ℂ (cycleA q γ) := by
    unfold cycleA
    fun_prop
  exact (((hd.comp differentiable_neg).mul ha).add
    (hd.mul (ha.comp differentiable_neg))).neg.div_const 2

theorem normalizedCycle_differentiable (s q : ℝ) (hs : 1 < s) (hq : 0 < q) (γ : Cycle) :
    Differentiable ℂ (normalizedCycle s q γ) :=
  (complexCycle_differentiable s q hs hq γ).div_const _

/-- Agreement is on every real angle; the complex extension is not a contour integral. -/
theorem complexCycle_real_restriction (s q : ℝ) (γ : Cycle) (θ : Angle) :
    complexCycle s q γ (θ.val : ℂ) = (cycleCost s q γ.1 γ.2 θ : ℂ) := by
  have hz : phaseZ q (θ.val : ℂ) = z q θ := rfl
  have hm : phaseZ q (-(θ.val : ℂ)) = star (z q θ) := phaseZ_neg_real q θ.val
  unfold complexCycle cycleA cycleCost
  simp only [neg_neg, hz, hm, iterateCoefficient_conj, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_div,
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Complex.ext <;>
    simp [edge, ← map_pow, Complex.mul_re, Complex.mul_im] <;> ring

end NAGRelative

end

end Lemmata.NesterovExactRate
