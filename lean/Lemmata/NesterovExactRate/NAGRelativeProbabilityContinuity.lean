module

public import Lemmata.NesterovExactRate.NAGRelativeLagLimits

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Joint continuity in a continuous integrand and a weakly varying probability
measure. The mass-one bound is proved explicitly rather than assumed. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace NAGRelative

/-- Uniform mass one makes integration jointly continuous in both arguments. -/
theorem continuous_probability_integral :
    Continuous (fun p : C(Angle, ℝ) × ProbabilityMeasure Angle ↦
      ∫ θ, p.1 θ ∂(p.2 : Measure Angle)) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hw : Continuous (fun x : C(Angle, ℝ) × ProbabilityMeasure Angle ↦
      ∫ θ, p.1 θ ∂(x.2 : Measure Angle)) :=
    (ProbabilityMeasure.continuous_integral_continuousMap p.1).comp continuous_snd
  have hd : Tendsto (fun x : C(Angle, ℝ) × ProbabilityMeasure Angle ↦
      (∫ θ, x.1 θ ∂(x.2 : Measure Angle)) - (∫ θ, p.1 θ ∂(x.2 : Measure Angle)))
      (nhds p) (nhds 0) := by
    apply squeeze_zero_norm (a := fun x ↦ ‖x.1-p.1‖)
    · intro x
      rw [← integral_sub (x.1.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
        (p.1.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      have h := norm_integral_le_of_norm_le_const (μ := (x.2 : Measure Angle))
        (Filter.Eventually.of_forall fun θ ↦ (x.1-p.1).norm_coe_le_norm θ)
      simpa using h
    · simpa using! ((continuous_fst.sub (continuous_const (y := p.1))).norm.tendsto p)
  have hh := hd.add hw.continuousAt
  simpa [ContinuousAt, Pi.sub_apply, Pi.add_apply] using! hh

/-- A continuous parameterized function can be integrated against the SAME
varying probability without requiring an atomization or total-variation convergence. -/
theorem continuous_parameter_probability_integral {B : Type*} [TopologicalSpace B]
    (f : B × Angle → ℝ) (hf : Continuous f) :
    Continuous (fun p : B × ProbabilityMeasure Angle ↦ ∫ θ, f (p.1, θ) ∂(p.2 : Measure Angle)) := by
  let F : C(B × Angle, ℝ) := ⟨f, hf⟩
  exact continuous_probability_integral.comp ((F.curry.continuous.comp continuous_fst).prodMk continuous_snd)

/-- All finite cycle moments are jointly continuous away from q=0. -/
theorem continuous_cycleMoment_interval (s lo hi : ℝ) (hs : 1 < s) (hlo : 0 < lo)
    (γ : Cycle) : Continuous (fun p : Set.Icc lo hi × ProbabilityMeasure Angle ↦
      cycleMoment s p.1.val γ p.2) := by
  have hz : Continuous (fun p : Set.Icc lo hi × Angle ↦ z p.1.val p.2) := by
    unfold z
    fun_prop
  have hd : Continuous (fun p : Set.Icc lo hi × Angle ↦
      nagIterateCoefficient (s : ℂ) (z p.1.val p.2)) := by
    unfold nagIterateCoefficient
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro p
      exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by linarith)))
        (pow_ne_zero _ (z_ne_zero (hlo.trans_le p.1.property.1) p.2))
  have he (i j : ℕ) : Continuous (fun p : Set.Icc lo hi × Angle ↦ edge s p.1.val i j p.2) := by
    unfold edge
    fun_prop
  apply continuous_parameter_probability_integral
    (fun p : Set.Icc lo hi × Angle ↦ cycleCost s p.1.val γ.1 γ.2 p.2)
  unfold cycleCost
  exact continuous_finsetSum _ (fun k _ ↦ he _ _)

end NAGRelative

end

end Lemmata.NesterovExactRate
