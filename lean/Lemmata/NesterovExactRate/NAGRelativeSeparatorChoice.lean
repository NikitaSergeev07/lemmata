module

public import Lemmata.NesterovExactRate.NAGRelativeCompact
public import Lemmata.NesterovExactRate.NAGRelativeFocusedUpperData

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The finite separator used for the upper estimate is produced from the
independently defined variational optimum, before any objective or dimension. -/
noncomputable section
open MeasureTheory
namespace NAGRelative
open FocusedUpper

theorem separator_data_of_infeasible (s q : ℝ) (hs : 1 < s) (hq : 0 < q)
    (hq1 : q < 1) (hbad : ¬ Feasible s q) : ∃ S : SeparatorData, Separates s q S := by
  have hc : ¬ ∃ ν : ProbabilityMeasure Angle, ∀ γ : Cycle, 0 ≤ cycleMoment s q γ ν := by
    rintro ⟨ν, hν⟩
    have hφ := (all_cycles_iff_all_lags s q hs hq hq1 ν).mp (fun n v ↦ hν ⟨n, v⟩)
    exact hbad ⟨hq, hq1, ν, hφ⟩
  obtain ⟨t, w, ε, hw, hε, hsep⟩ := cycle_infeasible_has_finite_separator s q hs hq hq1 hc
  exact ⟨⟨t, w, ε⟩, hw, hε, hsep⟩

/-- No optimal spectral measure or instance is used to select this separator. -/
theorem separator_data_above_optimum (s q : ℝ) (hs : 1 < s) (hqs : qStar s < q)
    (hq1 : q < 1) : 0 < q ∧ qZero s < q ∧ ∃ S : SeparatorData, Separates s q S := by
  have ha := variational_optimum_attained s hs
  have hq := ha.1.1.trans hqs
  refine ⟨hq, ha.2.2.1.trans_lt hqs, separator_data_of_infeasible s q hs hq hq1 ?_⟩
  intro hfeas
  exact (not_lt_of_ge (ha.2.1 q hfeas)) hqs

end NAGRelative

end

end Lemmata.NesterovExactRate
