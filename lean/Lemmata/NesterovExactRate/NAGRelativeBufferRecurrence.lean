module

public import Lemmata.NesterovExactRate.NAGRelativeBufferParameters

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The actual scalar recurrence: a strict query gap and a quadratic-energy
proof of decay at the characteristic-root modulus. No complex root selection
or convergence premise is used. -/
noncomputable section
namespace NAGRelative
open FocusedLower

theorem bufferU_succ (s : ℝ) (n : ℕ) :
    bufferU s (n+1) = bufferA s * bufferY s n := rfl

theorem bufferY_succ (s : ℝ) (n : ℕ) :
    bufferY s (n+1) = (1+momentum s)*bufferU s (n+1) - momentum s*bufferU s n := rfl

theorem buffer_initial_values (s : ℝ) :
    bufferState s 0 = (1, 1) ∧ bufferU s 0 = 1 ∧ bufferY s 0 = 1 ∧
      bufferU s 1 = bufferA s ∧
      bufferY s 1 = (1+momentum s)*bufferA s-momentum s := by
  simp [bufferState, bufferU, bufferY]

/-- Absolute query control when both scalar state entries lie in the small box. -/
theorem buffer_query_box (s : ℝ) (hs : 1 < s) (u v : ℝ)
    (hu : |u| ≤ bufferA s) (hv : |v| ≤ bufferA s) :
    |(1+momentum s)*v-momentum s*u| ≤ bufferA s*(1+2*momentum s) := by
  have hβ := (momentum_pos_lt_one s hs).1
  calc
    _ ≤ |(1+momentum s)*v| + |momentum s*u| := by
      simpa using abs_sub_le ((1+momentum s)*v) 0 (momentum s*u)
    _ = (1+momentum s)*|v| + momentum s*|u| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hβ.le, abs_of_nonneg (by linarith)]
    _ ≤ (1+momentum s)*bufferA s + momentum s*bufferA s := by gcongr
    _ = _ := by ring

theorem buffer_query_uniform_bounds (s : ℝ) (hs : 1 < s) :
    ∀ n : ℕ, 1 ≤ n → |bufferU s n| ≤ bufferA s ∧ |bufferY s n| ≤ bufferMax s := by
  have ha := bufferA_bounds s hs
  have hm := buffer_max_bounds s hs
  have hinit := buffer_initial_values s
  have hbox : bufferA s*(1+2*momentum s) ≤ bufferMax s := le_max_right _ _
  have hpair (n : ℕ) : |bufferU s (n+1)| ≤ bufferA s ∧
      |bufferU s (n+2)| ≤ bufferA s := by
    induction n with
    | zero =>
      constructor
      · rw [hinit.2.2.2.1, abs_of_pos ha.1]
      · rw [bufferU_succ, abs_mul, abs_of_pos ha.1, hinit.2.2.2.2]
        calc
          _ ≤ bufferA s*bufferMax s :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) ha.1.le
          _ ≤ bufferA s := by nlinarith [mul_nonneg ha.1.le (sub_nonneg.mpr hm.2.le)]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [bufferU_succ, abs_mul, abs_of_pos ha.1, bufferY_succ]
      have hb := buffer_query_box s hs (bufferU s (n+1)) (bufferU s (n+2)) ih.1 ih.2
      have hh := mul_le_mul_of_nonneg_left (hb.trans hbox) ha.1.le
      nlinarith [mul_nonneg ha.1.le (sub_nonneg.mpr hm.2.le)]
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨(hpair m).1, ?_⟩
  cases m with
  | zero => rw [hinit.2.2.2.2]; exact le_max_left _ _
  | succ k =>
    rw [bufferY_succ]
    exact (buffer_query_box s hs _ _ (hpair k).1 (hpair k).2).trans hbox

/-- Quadratic energy for a real second-order recurrence. -/
def secondOrderEnergy (b c u v : ℝ) : ℝ := c*u^2-b*u*v+v^2

theorem secondOrderEnergy_step (b c u v : ℝ) :
    secondOrderEnergy b c v (b*v-c*u) = c*secondOrderEnergy b c u v := by
  unfold secondOrderEnergy
  ring

/-- Two completed squares give both coordinate bounds; the discriminant's
strict sign will be proved for the actual buffer before division. -/
theorem secondOrderEnergy_coercive (b c u v : ℝ) :
    (4*c-b^2)*u^2 ≤ 4*secondOrderEnergy b c u v ∧
      (4*c-b^2)*v^2 ≤ 4*c*secondOrderEnergy b c u v := by
  unfold secondOrderEnergy
  constructor
  · nlinarith only [sq_nonneg (2*v-b*u)]
  · nlinarith only [sq_nonneg (2*c*u-b*v)]

def bufferEnergy (s : ℝ) (n : ℕ) : ℝ :=
  secondOrderEnergy (bufferA s*(1+momentum s)) (bufferA s*momentum s)
    (bufferState s n).1 (bufferState s n).2

theorem buffer_energy_exact (s : ℝ) (n : ℕ) :
    bufferEnergy s n = (bufferA s*momentum s)^n*(1-bufferA s) := by
  induction n with
  | zero => simp [bufferEnergy, secondOrderEnergy, bufferState]; ring
  | succ n ih =>
    have hr : bufferA s*((1+momentum s)*(bufferState s n).2 -
        momentum s*(bufferState s n).1) =
        (bufferA s*(1+momentum s))*(bufferState s n).2 -
          (bufferA s*momentum s)*(bufferState s n).1 := by ring
    change secondOrderEnergy _ _ _ _ = _
    simp only [bufferState, hr]
    rw [secondOrderEnergy_step]
    change (bufferA s*momentum s)*bufferEnergy s n = _
    rw [ih, pow_succ]
    ring

/-- One constant before every time, at exactly sqrt(a beta), not a larger
convenient comparison factor. Both initial state coordinates are controlled. -/
theorem buffer_geometric_decay (s : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |bufferU s n| + |bufferY s n| ≤ C*Real.sqrt (bufferA s*momentum s)^n := by
  let a := bufferA s
  let β := momentum s
  let c := a*β
  let d := 4*c-(a*(1+β))^2
  have ha : 0 < a := (bufferA_bounds s hs).1
  have hβ : 0 < β := (momentum_pos_lt_one s hs).1
  have hc : 0 < c := mul_pos ha hβ
  have hd : 0 < d := buffer_discriminant_pos s hs
  have ha1 : 0 ≤ 1-a := by
    have ht := (bufferA_bounds s hs).2.1
    have hp : 0 < 1/s^2 := by positivity
    dsimp [a]
    linarith
  let T := 4*(1+c)*(1-a)/d
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨(2+2*β)*Real.sqrt T, by positivity, ?_⟩
  intro n
  have hpow : 0 ≤ c^n := pow_nonneg hc.le n
  have hE : 0 ≤ bufferEnergy s n := by rw [buffer_energy_exact]; exact mul_nonneg hpow ha1
  have hco := secondOrderEnergy_coercive (a*(1+β)) c
    (bufferState s n).1 (bufferState s n).2
  change d*(bufferState s n).1^2 ≤ 4*bufferEnergy s n ∧
    d*(bufferState s n).2^2 ≤ 4*c*bufferEnergy s n at hco
  have hbound (x : ℝ) (hx : d*x^2 ≤ 4*(1+c)*bufferEnergy s n) :
      |x| ≤ Real.sqrt T*Real.sqrt c^n := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Real.sqrt T*Real.sqrt c^n)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt hT, sqrt_pow_sq c hc.le]
    dsimp [T]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hd).mpr
    rw [buffer_energy_exact] at hx
    change d*x^2 ≤ 4*(1+c)*(c^n*(1-a)) at hx
    nlinarith only [hx]
  have hu := hbound (bufferState s n).1 (by
    nlinarith [hco.1, mul_nonneg hc.le hE])
  have hv := hbound (bufferState s n).2 (by nlinarith [hco.2])
  have hy : |bufferY s n| ≤ (1+β)*|(bufferState s n).2| + β*|(bufferState s n).1| := by
    dsimp [bufferY]
    calc
      _ ≤ |(1+β)*(bufferState s n).2| + |β*(bufferState s n).1| := by
        simpa using abs_sub_le ((1+β)*(bufferState s n).2) 0 (β*(bufferState s n).1)
      _ = _ := by rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos (by linarith)]
  change |(bufferState s n).2| + |bufferY s n| ≤ _
  calc
    _ ≤ |(bufferState s n).2| +
        ((1+β)*|(bufferState s n).2| + β*|(bufferState s n).1|) := by linarith
    _ ≤ Real.sqrt T*Real.sqrt c^n +
        ((1+β)*(Real.sqrt T*Real.sqrt c^n) + β*(Real.sqrt T*Real.sqrt c^n)) := by gcongr
    _ = _ := by ring

end NAGRelative

end

end Lemmata.NesterovExactRate
