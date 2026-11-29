module

public import Lemmata.NesterovExactRate.Statement
public import Lemmata.NesterovExactRate.NAGRelativeSourceFourier
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Actual centered application operator and an exact quantitative project contract.
The full gain contract is not asserted proved; sharp shifted smoothness remains its producer.
The zero-input and causality facts below are genuine proofs for every bundled instance.
-/
noncomputable section
namespace NAGRelative

/-- The minimizer of the same objective has zero actual gradient. -/
theorem minimizer_gradient_zero {κ : ℝ} (a : Instance κ) :
    gradient a.objective a.minimizer = 0 := by
  rw [gradient, (a.isMin.isLocalMin (Filter.univ_mem)).fderiv_eq_zero, map_zero]

/-- Coordinates are converted to Euclidean vectors before applying the gradient.
Translation by the actual minimizer is essential for finite-prefix boundedness. -/
def centeredScaledGradient {κ : ℝ} (a : Instance κ) (q : ℝ) :
    SignalAnalysis.Operator a.d := fun u n i ↦
  let x : Space a.d := (Real.sqrt q) ^ n • WithLp.toLp 2 (u n)
  (((Real.sqrt q) ^ n)⁻¹ • (gradient a.objective (a.minimizer + x) - x)) i

theorem centeredScaledGradient_causal {κ : ℝ} (a : Instance κ) (q : ℝ) :
    SignalAnalysis.Causal (centeredScaledGradient a q) := by
  intro u v n h
  unfold centeredScaledGradient
  rw [h n le_rfl]

theorem centeredScaledGradient_zero {κ : ℝ} (a : Instance κ) (q : ℝ) :
    centeredScaledGradient a q (fun _ _ ↦ 0) = fun _ _ ↦ 0 := by
  funext n i
  have hz : WithLp.toLp 2 (fun _ : Fin a.d ↦ (0 : ℝ)) = (0 : Space a.d) := rfl
  simp only [centeredScaledGradient, hz, smul_zero, add_zero,
    minimizer_gradient_zero, sub_zero]
  rfl

namespace GradientContracts
/-- One exact factor bound precedes all signals and horizons, uniformly over dimensions.
The homotopy membership conclusion explicitly discharges the IQC output antecedent.
Only q > 0 is needed; no normalization restriction is placed on the instance. -/
def scaled_gradient_bounded_causal : Prop :=
  ∀ κ : ℝ, 1 < κ → ∀ q : ℝ, 0 < q → ∀ a : Instance κ,
    SignalAnalysis.Causal (centeredScaledGradient a q) ∧
    SignalAnalysis.Bounded (centeredScaledGradient a q) ∧
    (∀ u N, SignalAnalysis.energy (centeredScaledGradient a q u) N ≤
      (κ - 1) ^ 2 * SignalAnalysis.energy u N) ∧
    ∀ tau ∈ Set.Icc (0 : ℝ) 1, ∀ u, SignalAnalysis.InL2 u →
      SignalAnalysis.InL2
        (SignalAnalysis.scaled tau (centeredScaledGradient a q) u)
end GradientContracts

end NAGRelative

end

end Lemmata.NesterovExactRate
