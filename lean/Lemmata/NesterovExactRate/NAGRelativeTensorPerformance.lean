module

public import Lemmata.NesterovExactRate.NAGRelativeScalarPerformance

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The actual multiplier is a scalar block tensored with the coordinate identity.
Summing the scalar performance inequality introduces no dimension-dependent constant. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis

theorem multiplier_coordinate_sum (s q : ℝ) (S : SeparatorData) {d : ℕ}
    (ζ : ℂ) (v w : CVector d) :
    quadraticForm (multiplier s q S d) ζ v w =
      ∑ i, quadraticForm (multiplier s q S 1) ζ (fun _ ↦ v i) (fun _ ↦ w i) := by
  simp only [multiplier_quadratic, Fin.sum_univ_one]

/-- The same scalar constants work in every finite dimension, including dimension zero. -/
theorem tensor_identity_dimension_free_bound :
    FocusedUpper.tensor_identity_dimension_free_bound := by
  intro s hs q hq hgap hq1 S hS G hG
  have hf := scalar_performance_fdi s hs q hq hgap hq1 S hS G hG
  refine ⟨hf.1, hf.2.1, ?_⟩
  intro d ζ hζ v w
  refine ⟨multiplier_coordinate_sum s q S ζ v w, ?_⟩
  intro e
  rw [multiplier_coordinate_sum s q S ζ]
  have hi := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin d) _ ↦
    (hf.2.2 ζ hζ).2.2.2.2 (w i) (e i)
  simpa only [Finset.sum_add_distrib, Finset.mul_sum, mul_add] using hi

end NAGRelative

end

end Lemmata.NesterovExactRate
