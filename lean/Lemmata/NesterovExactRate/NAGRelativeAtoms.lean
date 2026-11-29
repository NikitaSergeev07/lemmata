module

public import Lemmata.NesterovExactRate.NAGRelativeFiniteSupport

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Positive atomic data for the SAME finitely concentrated probability measure.
Duplicate entries in the input enumeration are merged, and zero-mass points are
removed. These are exact measure identities, not numerical quadrature. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace NAGRelative
open FocusedLower

/-- Finite concentration produces strictly positive weights summing to one.
The given enumeration need not be injective and may contain zero-mass points. -/
theorem finite_concentration_atomicData (ν : ProbabilityMeasure Angle) (N : ℕ)
    (θ : Fin N → Angle) (hν : ∀ᵐ x ∂(ν : Measure Angle), x ∈ Set.range θ) :
    ∃ A : Atoms, AtomicData ν A := by
  classical
  let S : Finset Angle := Finset.univ.image θ
  have hS : ∀ᵐ x ∂(ν : Measure Angle), x ∈ S := by
    simpa only [S, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using hν
  have he := Measure.ae_mem_finset_iff.mp hS
  let P : Finset Angle := S.filter (fun x ↦ (ν : Measure Angle) {x} ≠ 0)
  have heP : (ν : Measure Angle) = ∑ x ∈ P, (ν : Measure Angle) {x} • Measure.dirac x := by
    calc
      _ = ∑ x ∈ S, (ν : Measure Angle) {x} • Measure.dirac x := he
      _ = _ := by
        dsimp only [P]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        split_ifs with h
        · rfl
        · simp only [not_not] at h
          simp only [h, zero_smul]
  let e := Fintype.equivFin P
  let a (j : Fin (Fintype.card P)) : Angle := (e.symm j).val
  let w (j : Fin (Fintype.card P)) : ℝ := ((ν : Measure Angle) {a j}).toReal
  have hw (j : Fin (Fintype.card P)) : 0 < w j :=
    ENNReal.toReal_pos (Finset.mem_filter.mp (e.symm j).property).2 (measure_ne_top _ _)
  have hsum : (ν : Measure Angle) = ∑ j, (ν : Measure Angle) {a j} • Measure.dirac (a j) := by
    calc
      _ = ∑ x ∈ P, (ν : Measure Angle) {x} • Measure.dirac x := heP
      _ = ∑ x : P, (ν : Measure Angle) {x.val} • Measure.dirac x.val :=
        (Finset.sum_coe_sort P _).symm
      _ = _ := Fintype.sum_equiv e _ _ (fun _ ↦ by simp only [a, Equiv.symm_apply_apply])
  have hmass : (∑ j, (ν : Measure Angle) {a j}) = 1 := by
    have ht := congrArg (fun μ : Measure Angle ↦ μ Set.univ) hsum
    simpa only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
      measure_univ] using ht.symm
  refine ⟨⟨Fintype.card P, a, w⟩, hw, ?_, ?_⟩
  · change (∑ j, ((ν : Measure Angle) {a j}).toReal) = 1
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), hmass, ENNReal.toReal_one]
  · change (ν : Measure Angle) = ∑ j, ENNReal.ofReal (w j) • Measure.dirac (a j)
    simpa only [w, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hsum

/-- A probability atomization cannot have an empty index type. -/
theorem atomicData_index_nonempty (ν : ProbabilityMeasure Angle) (A : Atoms)
    (hA : AtomicData ν A) : Nonempty (Fin A.count) := by
  obtain ⟨j, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ j, A.weight j) ≠ 0 by rw [hA.2.1]; norm_num)
  exact ⟨j⟩

/-- Every real-valued function is integrable for this finite atomization. -/
theorem atomicData_integrable (ν : ProbabilityMeasure Angle) (A : Atoms)
    (hA : AtomicData ν A) (f : Angle → ℝ) : Integrable f (ν : Measure Angle) := by
  rw [hA.2.2]
  exact integrable_finsetSum_measure.mpr (fun j _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Exact integration, including repeated angles in an arbitrary valid atomization. -/
theorem atomicData_integral (ν : ProbabilityMeasure Angle) (A : Atoms)
    (hA : AtomicData ν A) (f : Angle → ℝ) :
    (∫ θ, f θ ∂(ν : Measure Angle)) = ∑ j, A.weight j * f (A.angle j) := by
  rw [hA.2.2, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (le_of_lt (hA.1 _))]
  · exact fun j _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- The strict-gap optimal measure is retained when constructing positive atoms. -/
theorem optimal_allLags_atomicData (s : ℝ) (hs : 1 < s) (hgap : qZero s < qStar s)
    (ν : ProbabilityMeasure Angle) (φ : ℝ) (hν : allLags s (qStar s) ν φ) :
    ∃ A : Atoms, AtomicData ν A := by
  obtain ⟨N, θ, hθ⟩ := (optimal_allLags_finite_concentration s hs hgap ν φ hν).2
  exact finite_concentration_atomicData ν N θ hθ

end NAGRelative

end

end Lemmata.NesterovExactRate
