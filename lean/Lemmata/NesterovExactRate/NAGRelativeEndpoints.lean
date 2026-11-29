module

public import Lemmata.NesterovExactRate.NAGRelativeSemantics
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! Actual quadratic instances and the complete unit-condition endpoint.
No IQC input is needed for these results. -/
noncomputable section
open Filter Set
open scoped ENNReal InnerProductSpace
namespace NAGRelative

/-- The actual gradient of the quadratic used in the fallback instance. -/
theorem quadratic_gradient (d : ℕ) :
    gradient (fun x : Space d ↦ ‖x‖ ^ 2 / 2) = fun x ↦ x := by
  funext x
  have h := (quadraticHasGradientAt (1 : ℝ) x).gradient
  simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, one_smul] using h

/-- A genuine one-dimensional admissible objective for every condition number. -/
def quadraticInstance (κ : ℝ) (hκ : 1 ≤ κ) : Instance κ where
  d := 1
  dimension_pos := le_rfl
  objective := fun x ↦ ‖x‖ ^ 2 / 2
  differentiable := by
    intro x
    have h := (quadraticHasGradientAt (1 : ℝ) (x : Space 1)).differentiableAt
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using h
  stronglyConvex := by
    have h := convexQuadraticShiftStronglyConvex (fun _ : Space 1 ↦ (0 : ℝ)) 1
      (convexOn_const 0 convex_univ)
    simpa only [zero_add, one_div, div_eq_mul_inv, mul_comm, one_mul] using h
  lipschitz := by
    rw [quadratic_gradient]
    apply LipschitzWith.id.weaken
    exact_mod_cast (show (1 : ℝ) ≤ (κ.toNNReal : ℝ) by
      rw [Real.coe_toNNReal _ (by linarith)]
      exact hκ)
  minimizer := 0
  isMin := by
    intro x hx
    change ‖(0 : Space 1)‖ ^ 2 / 2 ≤ ‖x‖ ^ 2 / 2
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
    positivity
  initial := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  nonoptimal := by
    intro h
    have hh := congrArg (fun x : Space 1 ↦ x 0) h
    norm_num at hh

/-- All differentiable strongly convex functions, not only prebundled minimizers,
can be represented without narrowing the class. -/
theorem instance_covers_objective {κ : ℝ} {d : ℕ} (hdim : 1 ≤ d)
    (f : Space d → ℝ) (hd : Differentiable ℝ f) (hc : StrongConvexOn univ 1 f)
    (hl : LipschitzWith κ.toNNReal (gradient f)) :
    ∃ xstar : Space d, IsMinOn f univ xstar ∧
      ∀ x0 : Space d, x0 ≠ xstar → ∃ a : Instance κ,
        a.d = d ∧ HEq a.objective f ∧ HEq a.minimizer xstar ∧ HEq a.initial x0 := by
  obtain ⟨xstar, hxstar, _⟩ := admissible_has_unique_minimizer f hd hc
  refine ⟨xstar, hxstar, ?_⟩
  intro x0 hx0
  exact ⟨⟨d, hdim, f, hd, hc, hl, xstar, hxstar, x0, hx0⟩, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

theorem kappa_one_gradient_step (a : Instance 1) (x : Space a.d) :
    x - gradient a.objective x = a.minimizer := by
  apply nagKappaOneStep x a.minimizer (gradient a.objective x)
    (gradient a.objective a.minimizer) (minimizer_gradient_zero a)
  · simpa using a.lipschitz.norm_sub_le x a.minimizer
  · exact stronglyConvex_gradient_monotone a.objective a.stronglyConvex a.differentiable x a.minimizer

theorem kappa_one_iterate (a : Instance 1) (n : ℕ) (hn : 1 ≤ n) :
    iterate a n = a.minimizer := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [iterate_succ]
  simpa using kappa_one_gradient_step a (query a m)

theorem kappa_one_error (a : Instance 1) (n : ℕ) (hn : 1 ≤ n) : error a n = 0 := by
  simp [error, errorReal, kappa_one_iterate a n hn]

theorem kappa_one_persistent (a : Instance 1) : persistentRate a = 0 := by
  unfold persistentRate
  have he : (fun n ↦ asymptoticRoot (error a n) n) =ᶠ[atTop] fun _ ↦ (0 : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [kappa_one_error a n hn]
    simp [asymptoticRoot, show 0 < n by omega]
  rw [limsup_congr he, limsup_const]

/-- All pieces of the unit-condition branch: both rates, persistent attainment,
the independent optimum, the bracket, and every positive-time iterate. -/
theorem kappa_one_complete :
    rhoFix 1 = 0 ∧ rhoHor 1 = 0 ∧
    (∃ a : Instance 1, persistentRate a = 0) ∧
    qStar 1 = 0 ∧ qZero 1 = 0 ∧
    (∀ a : Instance 1, ∀ n : ℕ, 1 ≤ n → iterate a n = a.minimizer) := by
  have hf : rhoFix 1 = 0 := by
    change (⨆ a : Instance 1, persistentRate a) = 0
    simp [kappa_one_persistent]
  have hh : rhoHor 1 = 0 := by
    unfold rhoHor
    have he : (fun n ↦ asymptoticRoot (⨆ a : Instance 1, error a n) n) =ᶠ[atTop]
        fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      simp [kappa_one_error _ n hn, asymptoticRoot, show 0 < n by omega]
    rw [limsup_congr he, limsup_const]
  exact ⟨hf, hh, ⟨quadraticInstance 1 le_rfl, kappa_one_persistent _⟩,
    qStar_one, by norm_num [qZero], kappa_one_iterate⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
