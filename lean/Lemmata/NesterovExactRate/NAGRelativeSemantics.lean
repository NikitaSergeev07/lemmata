module

public import Lemmata.NesterovExactRate.NAGExact
public import Lemmata.NesterovExactRate.NAGRelativeCenteredGradient
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! First-order consequences of the objective-class hypotheses and basic
bridges for the two asymptotic rates. -/
noncomputable section
open Filter Set
open scoped ENNReal InnerProductSpace
namespace NAGRelative

section FirstOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order support for the actual derivative of a globally convex function. -/
theorem convex_gradient_support (f : E → ℝ) (hc : ConvexOn ℝ univ f)
    (x g : E) (hg : HasGradientAt f g x) (y : E) :
    f x + inner ℝ g (y - x) ≤ f y := by
  let p : ℝ → E := fun t ↦ x + t • (y - x)
  have hp : HasDerivAt p (y - x) 0 := by
    simpa only [p, Pi.add_apply, id_eq, zero_add, one_smul] using
      (hasDerivAt_const (0 : ℝ) x).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (y - x))
  have hd : HasDerivAt (fun t ↦ f (p t)) (inner ℝ g (y - x)) 0 := by
    have hx : p 0 = x := by simp [p]
    have hg' : HasFDerivAt f (innerSL ℝ g) (p 0) := hx.symm ▸ hg.hasFDerivAt
    exact hg'.comp_hasDerivAt 0 hp
  have hc' : ConvexOn ℝ univ (fun t ↦ f (p t)) := by
    refine ⟨convex_univ, ?_⟩
    intro u hu v hv a b ha hb hab
    have he : p (a • u + b • v) = a • p u + b • p v := by
      dsimp [p]
      calc
        x + (a * u + b * v) • (y - x) =
            (a + b) • x + (a * u + b * v) • (y - x) := by rw [hab, one_smul]
        _ = _ := by module
    change f (p (a • u + b • v)) ≤ a • f (p u) + b • f (p v)
    rw [he]
    exact hc.2 (mem_univ _) (mem_univ _) ha hb hab
  have h := hc'.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) (by norm_num) hd
  have h' : inner ℝ g (y - x) ≤ f y - f x := by simpa [slope, p] using h
  linarith

/-- Sharp strong support, derived using the existing quadratic-growth proof. -/
theorem stronglyConvex_gradient_support (f : E → ℝ)
    (hc : StrongConvexOn univ 1 f) (hd : Differentiable ℝ f) (x y : E) :
    f x + inner ℝ (gradient f x) (y - x) + ‖y - x‖ ^ 2 / 2 ≤ f y := by
  have hconv : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hc.mono (by norm_num))
  have hmin : IsMinOn (fun w ↦ f w - inner ℝ w (gradient f x)) univ x := by
    intro w hw
    have h := convex_gradient_support f hconv x (gradient f x) (hd x).hasGradientAt w
    rw [inner_sub_right] at h
    change f x - inner ℝ x (gradient f x) ≤ f w - inner ℝ w (gradient f x)
    linarith only [h, real_inner_comm (gradient f x) w, real_inner_comm (gradient f x) x]
  simpa only [div_eq_mul_inv, mul_comm, one_mul] using
    StrongConvexOn.strongSupport_of_isMinOn_subInner f 1 (gradient f x) x hc hmin y

/-- Strong monotonicity is a consequence of the objective class, not an instance field. -/
theorem stronglyConvex_gradient_monotone (f : E → ℝ)
    (hc : StrongConvexOn univ 1 f) (hd : Differentiable ℝ f) (x y : E) :
    ‖x - y‖ ^ 2 ≤ inner ℝ (gradient f x - gradient f y) (x - y) := by
  have hxy := stronglyConvex_gradient_support f hc hd x y
  have hyx := stronglyConvex_gradient_support f hc hd y x
  rw [norm_sub_rev y x, ← neg_sub x y, inner_neg_right] at hxy
  rw [inner_sub_left]
  linarith

/-- Every function in the stated full class has a unique minimizer in finite dimension. -/
theorem admissible_has_unique_minimizer {d : ℕ} (f : Space d → ℝ)
    (hd : Differentiable ℝ f) (hc : StrongConvexOn univ 1 f) :
    ∃! x, IsMinOn f univ x := by
  have hlower : ∀ w, f 0 + inner ℝ (gradient f 0) (w - 0) + (1 / 2) * ‖w‖ ^ 2 ≤ f w := by
    intro w
    simpa [div_eq_mul_inv, mul_comm] using stronglyConvex_gradient_support f hc hd 0 w
  have he := eventually_sub_inner_ge_of_quadraticMinorant f (1 / 2) (f 0)
    (gradient f 0) 0 (by norm_num) hlower 0
  have he' : ∀ᶠ w in cocompact (Space d) ⊓ principal univ, f 0 ≤ f w := by
    simpa using he
  obtain ⟨x, _, hx⟩ := hd.continuous.continuousOn.exists_isMinOn' isClosed_univ
    (mem_univ (0 : Space d)) he'
  exact ⟨x, hx, fun y hy ↦ (hc.strictConvexOn (by norm_num)).eq_of_isMinOn hy hx
    (mem_univ y) (mem_univ x)⟩
end FirstOrder

/-- The recurrence's actual query, including the prescribed cold start. -/
def query {κ : ℝ} (a : Instance κ) (n : ℕ) : Space a.d :=
  iterate a n + beta κ • (iterate a n - (state a n).1)

@[simp] theorem state_zero {κ : ℝ} (a : Instance κ) : state a 0 = (a.initial, a.initial) := rfl
@[simp] theorem iterate_zero {κ : ℝ} (a : Instance κ) : iterate a 0 = a.initial := rfl
@[simp] theorem query_zero {κ : ℝ} (a : Instance κ) : query a 0 = a.initial := by
  simp [query]

theorem state_succ {κ : ℝ} (a : Instance κ) (n : ℕ) :
    state a (n + 1) = (iterate a n, query a n - (1 / κ) • gradient a.objective (query a n)) := rfl

theorem iterate_succ {κ : ℝ} (a : Instance κ) (n : ℕ) :
    iterate a (n + 1) = query a n - (1 / κ) • gradient a.objective (query a n) := rfl

theorem initialDenominator_pos {κ : ℝ} (a : Instance κ) :
    0 < ‖a.initial - a.minimizer‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr a.nonoptimal))

theorem errorReal_nonneg {κ : ℝ} (a : Instance κ) (n : ℕ) : 0 ≤ errorReal a n := by
  unfold errorReal
  positivity

@[simp] theorem errorReal_zero {κ : ℝ} (a : Instance κ) : errorReal a 0 = 1 :=
  div_self (ne_of_gt (initialDenominator_pos a))

@[simp] theorem error_zero {κ : ℝ} (a : Instance κ) : error a 0 = 1 := by
  simp [error]

@[simp] theorem qStar_one : qStar 1 = 0 := by simp [qStar]

theorem root_iSup {I : Type*} (a : I → ℝ≥0∞) (n : ℕ) (hn : 0 < n) :
    asymptoticRoot (⨆ i, a i) n = ⨆ i, asymptoticRoot (a i) n :=
  (ENNReal.orderIsoRpow (1 / n : ℝ) (by positivity)).map_iSup a

theorem horizon_semantics {I : Type*} (e : I → ℕ → ℝ≥0∞) :
    (limsup (fun n ↦ asymptoticRoot (⨆ i, e i n) n) atTop) = horizonDependentRate e := by
  apply Filter.limsup_congr
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact root_iSup (fun i ↦ e i n) n hn

theorem rhoHor_eq_existing (κ : ℝ) : rhoHor κ = horizonDependentRate (error (κ := κ)) :=
  horizon_semantics _

/-- The time-zero root/supremum exception is real, and is not used in the eventual bridge. -/
theorem empty_index_time_zero :
    asymptoticRoot (⨆ _ : Empty, (0 : ℝ≥0∞)) 0 = 1 ∧
      (⨆ _ : Empty, asymptoticRoot (0 : ℝ≥0∞) 0) = 0 := by
  simp [asymptoticRoot]

end NAGRelative

end

end Lemmata.NesterovExactRate
