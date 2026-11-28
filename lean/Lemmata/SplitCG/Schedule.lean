module

public import Lemmata.SplitCG.Smooth
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# The parameter schedule of Theorem 3.3

The function `ξ(s) = 2 ln(√s + 2) + 4/(√s + 2)` has derivative `(√s + 2)^{-2}`. By the mean value
theorem, `(√(n+1) + 2)^{-2} ≤ ξ(n+1) - ξ(n)`, so the sums `∑_{k<t} (√k + 2)^{-2}` are at most
`1/4 + ξ(t) - ξ(0) ≤ ξ(t) - 1`, and the penalty parameters `λ_{t+1} = λ_t + λ_0 (√t + 2)^{-2}`
satisfy `λ_t ≤ λ_0 ξ(t)`. They tend to infinity, since the summands dominate `1/(9(k+1))`.
-/

namespace Lemmata.SplitCG

open Filter Topology

/-- `ξ(s) = 2 ln(√s + 2) + 4/(√s + 2)`. -/
noncomputable def xi (s : ℝ) : ℝ :=
  2 * Real.log (Real.sqrt s + 2) + 4 / (Real.sqrt s + 2)

theorem sqrt_add_two_pos (s : ℝ) : 0 < Real.sqrt s + 2 := by positivity

theorem continuous_xi : Continuous xi := by
  have h : Continuous (fun s => Real.sqrt s + 2) := Real.continuous_sqrt.add continuous_const
  have hne : ∀ s, Real.sqrt s + 2 ≠ 0 := fun s => (sqrt_add_two_pos s).ne'
  exact (continuous_const.mul (h.log hne)).add (continuous_const.div h hne)

theorem hasDerivAt_xi {c : ℝ} (hc : 0 < c) : HasDerivAt xi (1 / (Real.sqrt c + 2) ^ 2) c := by
  have hsq : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hpos := sqrt_add_two_pos c
  have h2 : HasDerivAt (fun s => Real.sqrt s + 2) (1 / (2 * Real.sqrt c)) c :=
    (Real.hasDerivAt_sqrt hc.ne').add_const 2
  have := ((h2.log hpos.ne').const_mul 2).add ((hasDerivAt_const c (4 : ℝ)).div h2 hpos.ne')
  refine this.congr_deriv ?_
  field_simp
  ring

theorem xi_monotoneOn : MonotoneOn xi (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_xi.continuousOn ?_ ?_
  · intro c hc
    rw [interior_Ici] at hc
    exact (hasDerivAt_xi hc).differentiableAt.differentiableWithinAt
  · intro c hc
    rw [interior_Ici] at hc
    rw [(hasDerivAt_xi hc).deriv]
    positivity

theorem xi_mono_nat {m n : ℕ} (h : m ≤ n) : xi m ≤ xi n :=
  xi_monotoneOn (Set.mem_Ici.2 m.cast_nonneg) (Set.mem_Ici.2 n.cast_nonneg) (by exact_mod_cast h)

theorem xi_step (n : ℕ) : 1 / (Real.sqrt ((n : ℝ) + 1) + 2) ^ 2 ≤ xi ((n : ℝ) + 1) - xi n := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope xi (fun c => 1 / (Real.sqrt c + 2) ^ 2)
    (by linarith : (n : ℝ) < n + 1) continuous_xi.continuousOn
    (fun c hc => hasDerivAt_xi (by linarith [hc.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]))
  have h1 : xi ((n : ℝ) + 1) - xi n = 1 / (Real.sqrt c + 2) ^ 2 := by
    rw [hslope]; ring
  rw [h1]
  apply one_div_le_one_div_of_le (by positivity)
  have := Real.sqrt_le_sqrt hc.2.le
  have := Real.sqrt_nonneg c
  nlinarith

theorem xi_zero : xi 0 = 2 * Real.log 2 + 2 := by
  unfold xi; rw [Real.sqrt_zero, zero_add]; norm_num

theorem sum_shift_le (n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / (Real.sqrt ((k : ℝ) + 1) + 2) ^ 2 ≤ xi n - xi 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := xi_step n
    push_cast
    linarith

/-- The sums of the increments of the penalty parameters. -/
theorem sched_sum_le (t : ℕ) :
    ∑ k ∈ Finset.range t, 1 / (Real.sqrt k + 2) ^ 2 ≤ xi t - 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases t with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, xi_zero]; linarith
  · rw [Finset.sum_range_succ']
    have h1 := sum_shift_le m
    have h2 := xi_mono_nat (Nat.le_succ m)
    have h3 := xi_zero
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_add, Nat.cast_succ] at h2 ⊢
    have h4 : (1 : ℝ) / 2 ^ 2 = 1 / 4 := by norm_num
    linarith

/-- The exact schedule in closed form. -/
theorem sched_eq {lam : ℕ → ℝ} {lam0 : ℝ} (h0 : lam 0 = lam0)
    (hstep : ∀ t : ℕ, lam (t + 1) = lam t + lam0 / (Real.sqrt t + 2) ^ 2) (t : ℕ) :
    lam t = lam0 + lam0 * ∑ k ∈ Finset.range t, 1 / (Real.sqrt k + 2) ^ 2 := by
  induction t with
  | zero => simp [h0]
  | succ t ih => rw [hstep, ih, Finset.sum_range_succ]; ring

theorem sched_le_xi {lam : ℕ → ℝ} {lam0 : ℝ} (hl : 0 < lam0) (h0 : lam 0 = lam0)
    (hstep : ∀ t : ℕ, lam (t + 1) = lam t + lam0 / (Real.sqrt t + 2) ^ 2) (t : ℕ) :
    lam t ≤ lam0 * xi t := by
  rw [sched_eq h0 hstep]
  have := mul_le_mul_of_nonneg_left (sched_sum_le t) hl.le
  linarith

theorem sched_mono {lam : ℕ → ℝ} {lam0 : ℝ} (hl : 0 < lam0)
    (hstep : ∀ t : ℕ, lam (t + 1) = lam t + lam0 / (Real.sqrt t + 2) ^ 2) : Monotone lam := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [hstep]
  have : 0 ≤ lam0 / (Real.sqrt t + 2) ^ 2 := by positivity
  linarith

theorem sched_nonneg {lam : ℕ → ℝ} {lam0 : ℝ} (hl : 0 < lam0) (h0 : lam 0 = lam0)
    (hstep : ∀ t : ℕ, lam (t + 1) = lam t + lam0 / (Real.sqrt t + 2) ^ 2) (t : ℕ) :
    0 ≤ lam t := by
  have := sched_mono hl hstep (Nat.zero_le t)
  rw [h0] at this; linarith

theorem sched_tendsto {lam : ℕ → ℝ} {lam0 : ℝ} (hl : 0 < lam0) (h0 : lam 0 = lam0)
    (hstep : ∀ t : ℕ, lam (t + 1) = lam t + lam0 / (Real.sqrt t + 2) ^ 2) :
    Tendsto lam atTop atTop := by
  have hharm := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hlow : ∀ t, lam0 / 9 * ∑ k ∈ Finset.range t, (1 / ((k : ℝ) + 1)) ≤ lam t := by
    intro t
    rw [sched_eq h0 hstep, Finset.mul_sum, Finset.mul_sum]
    have : ∑ k ∈ Finset.range t, lam0 / 9 * (1 / ((k : ℝ) + 1)) ≤
        ∑ k ∈ Finset.range t, lam0 * (1 / (Real.sqrt k + 2) ^ 2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      have hs := Real.sq_sqrt hk
      have hs0 := Real.sqrt_nonneg (k : ℝ)
      have hle : (Real.sqrt k + 2) ^ 2 ≤ 9 * ((k : ℝ) + 1) := by
        nlinarith [sq_nonneg (Real.sqrt k - 1)]
      rw [mul_one_div, mul_one_div, div_div]
      exact div_le_div_of_nonneg_left hl.le (by positivity) (by linarith)
    linarith
  exact tendsto_atTop_mono hlow (hharm.const_mul_atTop (by positivity))

/-- The rate of Theorem 3.3 tends to zero. -/
theorem rate_tendsto (R L lam0 : ℝ) :
    Tendsto (fun t : ℕ => 2 * R * ((lam0 * (2 * Real.log (Real.sqrt t + 2) + 1 / 4) + L) /
      (Real.sqrt t + 2) + 4 * lam0 / (Real.sqrt t + 2) ^ 2)) atTop (𝓝 0) := by
  have hu : Tendsto (fun t : ℕ => Real.sqrt t + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have h1 : Tendsto (fun t : ℕ => Real.log (Real.sqrt t + 2) / (Real.sqrt t + 2)) atTop (𝓝 0) :=
    hlog.comp hu
  have h2 : Tendsto (fun t : ℕ => 1 / (Real.sqrt t + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hu
  have h3 : Tendsto (fun t : ℕ => 1 / (Real.sqrt t + 2) ^ 2) atTop (𝓝 0) := by
    have := h2.mul h2
    rw [mul_zero] at this
    exact this.congr fun t => by rw [one_div_mul_one_div, ← sq]
  have := ((h1.const_mul (2 * lam0)).add (h2.const_mul (lam0 / 4 + L))).add
    (h3.const_mul (4 * lam0))
  simp only [mul_zero, add_zero] at this
  have := this.const_mul (2 * R)
  rw [mul_zero] at this
  refine this.congr fun t => ?_
  have := sqrt_add_two_pos (t : ℝ)
  field_simp
  ring

end Lemmata.SplitCG
