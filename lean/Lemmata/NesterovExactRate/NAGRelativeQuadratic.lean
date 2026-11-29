module

public import Lemmata.NesterovExactRate.NAGRelativeEndpoints

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The standard-start quadratic fallback is an actual instance, not a premise
about a hypothetical trajectory. The repeated root includes its polynomial prefactor. -/
noncomputable section
open Filter Set
open scoped ENNReal Topology
namespace NAGRelative

def quadraticCoefficient (s : ℝ) (n : ℕ) : ℝ := (1 + n / s) * (1 - 1 / s) ^ n

@[simp] theorem quadraticCoefficient_zero (s : ℝ) : quadraticCoefficient s 0 = 1 := by
  simp [quadraticCoefficient]

theorem quadraticCoefficient_one (s : ℝ) (hs : s ≠ 0) :
    quadraticCoefficient s 1 = 1 - 1 / s ^ 2 := by
  simp only [quadraticCoefficient, Nat.cast_one, pow_one]
  field_simp
  ring

theorem quadraticCoefficient_recurrence (s : ℝ) (hs : 0 ≤ s) (hs0 : s ≠ 0)
    (hs1 : s + 1 ≠ 0) (n : ℕ) :
    quadraticCoefficient s (n + 2) = (1 - 1 / s ^ 2) *
      ((1 + beta (s ^ 2)) * quadraticCoefficient s (n + 1) -
        beta (s ^ 2) * quadraticCoefficient s n) := by
  simp only [quadraticCoefficient, beta, Real.sqrt_sq hs, pow_add, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat, pow_one]
  field_simp
  ring

/-- Exact cold-start formula, including the first step. -/
theorem quadratic_iterate_formula (s : ℝ) (hs : 1 < s) (n : ℕ) :
    let a := quadraticInstance (s ^ 2) (by nlinarith)
    iterate a n = quadraticCoefficient s n • a.initial := by
  let a := quadraticInstance (s ^ 2) (by nlinarith : 1 ≤ s ^ 2)
  have hgrad : gradient a.objective = fun x ↦ x := quadratic_gradient 1
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s + 1 ≠ 0 := by linarith
  have hp : ∀ m, state a (m + 1) =
      (quadraticCoefficient s m • a.initial, quadraticCoefficient s (m + 1) • a.initial) := by
    intro m
    induction m with
    | zero =>
      rw [state, state]
      simp only [sub_self, smul_zero, add_zero, hgrad,
        quadraticCoefficient_zero, quadraticCoefficient_one s hs0, one_smul]
      congr 1
      module
    | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 by omega, state, ih]
      simp only [hgrad]
      apply Prod.ext
      · rfl
      · dsimp only
        rw [quadraticCoefficient_recurrence s (by linarith) hs0 hs1 m]
        module
  cases n with
  | zero => simp
  | succ n => exact congrArg Prod.snd (hp n)

/-- The polynomial prefactor is kept in the exact normalized squared error. -/
theorem quadratic_error_formula (s : ℝ) (hs : 1 < s) (n : ℕ) :
    let a := quadraticInstance (s ^ 2) (by nlinarith)
    errorReal a n = quadraticCoefficient s n ^ 2 := by
  let a := quadraticInstance (s ^ 2) (by nlinarith : 1 ≤ s ^ 2)
  change ‖iterate a n - 0‖ ^ 2 / ‖a.initial - 0‖ ^ 2 = _
  rw [quadratic_iterate_formula s hs n]
  simp only [sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hn : ‖a.initial‖ ^ 2 ≠ 0 := by
    have hm : a.minimizer = 0 := rfl
    have hi := initialDenominator_pos a
    rw [hm, sub_zero] at hi
    exact ne_of_gt hi
  exact mul_div_cancel_right₀ _ hn

/-- The squared polynomial prefactor has nth-root limit one; n=0 is excluded only eventually. -/
theorem quadratic_prefactor_root_tendsto (s : ℝ) (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ (1 + (n : ℝ) / s) ^ (2 / (n : ℝ))) atTop (nhds 1) := by
  have hu : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ) / s) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hs)
  have h := (tendsto_rpow_div_mul_add 2 s (-s) (ne_of_gt hs).symm).comp hu
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  dsimp only [Function.comp_def]
  congr 1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [ne_of_gt hs, hn0]
  ring

/-- The exact real root formula used to pass to the persistent rate. -/
theorem quadratic_error_root (s : ℝ) (hs : 1 < s) (n : ℕ) (hn : 0 < n) :
    (quadraticCoefficient s n ^ 2) ^ (1 / (n : ℝ)) =
      (1 + (n : ℝ) / s) ^ (2 / (n : ℝ)) * qZero s := by
  have hu : 0 ≤ 1 + (n : ℝ) / s := by positivity
  rw [quadraticCoefficient, mul_pow, pow_right_comm,
    Real.mul_rpow (sq_nonneg _) (pow_nonneg (sq_nonneg _) n)]
  rw [← Real.rpow_natCast_mul hu 2, one_div,
    Real.pow_rpow_inv_natCast (sq_nonneg (1 - 1 / s)) (Nat.ne_of_gt hn)]
  congr 1

/-- A proved fallback witness for every s>1, independent of any equality assumption on qStar. -/
theorem quadratic_persistent_rate (s : ℝ) (hs : 1 < s) :
    persistentRate (quadraticInstance (s ^ 2) (by nlinarith)) = ENNReal.ofReal (qZero s) := by
  let a := quadraticInstance (s ^ 2) (by nlinarith : 1 ≤ s ^ 2)
  have ht : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ) / s) ^ (2 / (n : ℝ)) * qZero s)
      atTop (nhds (qZero s)) := by
    simpa using (quadratic_prefactor_root_tendsto s (by linarith)).mul_const (qZero s)
  have he : (fun n ↦ asymptoticRoot (error a n) n) =ᶠ[atTop]
      fun n ↦ ENNReal.ofReal ((1 + (n : ℝ) / s) ^ (2 / (n : ℝ)) * qZero s) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    unfold asymptoticRoot error
    rw [quadratic_error_formula s hs n,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity), quadratic_error_root s hs n hn]
  exact ((ENNReal.continuous_ofReal.tendsto _).comp ht |>.congr' he.symm).limsup_eq

/-- Exact one-dimensional, standard-initialization, curvature-one fallback in the target's κ variables. -/
theorem curvature_one_standard_start_rate (κ : ℝ) (hκ : 1 < κ) :
    ∃ a : Instance κ, a.d = 1 ∧ a.objective = (fun x ↦ ‖x‖ ^ 2 / 2) ∧
      persistentRate a = ENNReal.ofReal (qZero (Real.sqrt κ)) := by
  have hsqrt : 1 < Real.sqrt κ := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hκ
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 1 < s ∧ κ = s ^ 2 :=
    ⟨Real.sqrt κ, hsqrt, (Real.sq_sqrt (by linarith : 0 ≤ κ)).symm⟩
  refine ⟨quadraticInstance (s ^ 2) hκ.le, rfl, rfl, ?_⟩
  simpa only [Real.sqrt_sq (by linarith : 0 ≤ s)] using quadratic_persistent_rate s hs

end NAGRelative

end

end Lemmata.NesterovExactRate
