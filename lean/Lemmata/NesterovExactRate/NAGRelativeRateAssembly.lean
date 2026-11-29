module

public import Lemmata.NesterovExactRate.NAGRelativeLowerAttainment

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Rate assembly from explicit strict-factor uniform estimates. These modular
lemmas do not assert an upper estimate or invoke the external IQC hypothesis. -/
noncomputable section
open Filter
open scoped ENNReal Topology
namespace NAGRelative

/-- Real estimates below one suffice for every larger extended-real factor.
The top-factor branch is only eventual, so no time-zero root convention changes. -/
theorem strict_real_envelopes {I : Type*} (e : I → ℕ → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (ha1 : a < 1)
    (hupper : ∀ q : ℝ, a < q → q < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i : I, ∀ n : ℕ, e i n ≤ C*q^n) :
    ∀ r : ℝ≥0∞, ENNReal.ofReal a < r → ∃ C : ℝ≥0∞,
      C ≠ ∞ ∧ ∀ᶠ n : ℕ in atTop, ∀ i : I, ENNReal.ofReal (e i n) ≤ C*r^n := by
  intro r hr
  by_cases htop : r = ∞
  · subst r
    refine ⟨1, by simp, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    intro i
    simp [show n ≠ 0 by omega]
  have har : a < r.toReal := (ENNReal.ofReal_lt_iff_lt_toReal ha htop).mp hr
  obtain ⟨q, haq, hq⟩ := exists_between (lt_min har ha1)
  have hq0 := ha.trans_lt haq
  have hqr : ENNReal.ofReal q ≤ r :=
    (ENNReal.ofReal_le_iff_le_toReal htop).mpr ((lt_min_iff.mp hq).1.le)
  obtain ⟨C, hC, hbound⟩ := hupper q haq (lt_min_iff.mp hq).2
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, Filter.Eventually.of_forall ?_⟩
  intro n i
  calc
    ENNReal.ofReal (e i n) ≤ ENNReal.ofReal (C*q^n) :=
      ENNReal.ofReal_le_ofReal (hbound i n)
    _ = ENNReal.ofReal C*(ENNReal.ofReal q)^n := by
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_pow hq0.le]
    _ ≤ ENNReal.ofReal C*r^n := mul_le_mul_right (pow_le_pow_left' hqr n) _

/-- Both original quantifier orders follow from persistent attainment and the
explicit uniform upper estimates. The upper premise must be discharged by its producer. -/
theorem rates_equal_of_uniform_estimates (κ : ℝ) (hκ : 1 < κ)
    (hupper : ∀ q : ℝ, qStar (Real.sqrt κ) < q → q < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Instance κ, ∀ n : ℕ, errorReal a n ≤ C*q^n) :
    rhoFix κ = ENNReal.ofReal (qStar (Real.sqrt κ)) ∧
      rhoHor κ = ENNReal.ofReal (qStar (Real.sqrt κ)) := by
  have hs : 1 < Real.sqrt κ := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hκ
  have hopt := variational_optimum_attained (Real.sqrt κ) hs
  obtain ⟨a, ha⟩ := variational_optimum_persistent_attained κ hκ.le
  have hbound := strict_real_envelopes (errorReal (κ := κ)) (qStar (Real.sqrt κ))
    hopt.1.1.le hopt.1.2.1 hupper
  have hr := exact_rates_of_limsup_and_all_strict_geometric (error (κ := κ))
    (ENNReal.ofReal (qStar (Real.sqrt κ))) a ha hbound
  exact ⟨hr.1, (rhoHor_eq_existing κ).trans hr.2⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
