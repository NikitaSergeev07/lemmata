module

public import Lemmata.SplitCG.Convex
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# The nonconvex case (Theorem 3.6)

A Frank–Wolfe step on `F_{λ_k}` gives `γ_k G_k ≤ H_k - H_{k+1} + (λ_{k+1} - λ_k) R/2 +
γ_k² (L + λ_k) R/2`, and the mean value theorem bounds `H_k ≤ c_k = β ∑ ω_i R_i + λ_k R`. Instead
of summing by parts, the potential
`∑_{k<t} G_k + H_t/γ_{t-1} ≤ c_t/γ_{t-1} + ∑_{k<t} γ_k (L + λ_k) R/2`
is propagated by induction. With `γ_k = 1/√(k+1)`, `∑_{k<t} γ_k ≤ 2√t` and
`λ_t ≤ λ_0 (1 + ln t)` this is the rate; positivity of the gaps then gives a subsequence along
which they vanish, and the penalty forces its limit points onto the diagonal.
-/

namespace Lemmata.SplitCG

open scoped InnerProductSpace
open Filter Topology

universe u v

/-! ### The schedules -/

theorem harm_mono {lam : ℕ → ℝ} {lam0 : ℝ} (hl : 0 < lam0) (h0 : lam 0 = lam0)
    (hh : ∀ t : ℕ, 1 ≤ t → lam t = lam0 * ∑ k ∈ Finset.range t, 1 / ((k : ℝ) + 1)) :
    Monotone lam := by
  refine monotone_nat_of_le_succ fun t => ?_
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [hh 1 le_rfl, h0]; simp
  · rw [hh t ht, hh (t + 1) (by omega), Finset.sum_range_succ, mul_add]
    have : 0 ≤ lam0 * (1 / ((t : ℝ) + 1)) := by positivity
    linarith

theorem harm_pos {lam : ℕ → ℝ} {lam0 : ℝ} (hl : 0 < lam0) (h0 : lam 0 = lam0)
    (hh : ∀ t : ℕ, 1 ≤ t → lam t = lam0 * ∑ k ∈ Finset.range t, 1 / ((k : ℝ) + 1)) (t : ℕ) :
    0 < lam t := by
  have := harm_mono hl h0 hh (Nat.zero_le t); rw [h0] at this; linarith

theorem harm_le_log {lam : ℕ → ℝ} {lam0 : ℝ} (hl : 0 < lam0)
    (hh : ∀ t : ℕ, 1 ≤ t → lam t = lam0 * ∑ k ∈ Finset.range t, 1 / ((k : ℝ) + 1)) {t : ℕ}
    (ht : 1 ≤ t) : lam t ≤ lam0 * (1 + Real.log t) := by
  rw [hh t ht]
  have h1 : ∑ k ∈ Finset.range t, 1 / ((k : ℝ) + 1) = (harmonic t : ℝ) := by
    simp [harmonic, one_div]
  rw [h1]
  exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log t) hl.le

theorem harm_tendsto {lam : ℕ → ℝ} {lam0 : ℝ} (hl : 0 < lam0)
    (hh : ∀ t : ℕ, 1 ≤ t → lam t = lam0 * ∑ k ∈ Finset.range t, 1 / ((k : ℝ) + 1)) :
    Tendsto lam atTop atTop := by
  refine (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hl).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [hh t ht]

theorem sum_inv_sqrt_le (t : ℕ) :
    ∑ k ∈ Finset.range t, 1 / Real.sqrt ((k : ℝ) + 1) ≤ 2 * Real.sqrt t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have ha := Real.sqrt_nonneg (t : ℝ)
    have hb : 0 < Real.sqrt ((t : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hab : Real.sqrt ((t : ℝ) + 1) ^ 2 = Real.sqrt t ^ 2 + 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hstep : 1 / Real.sqrt ((t : ℝ) + 1) ≤ 2 * Real.sqrt ((t : ℝ) + 1) - 2 * Real.sqrt t := by
      rw [div_le_iff₀ hb]
      nlinarith [sq_nonneg (Real.sqrt ((t : ℝ) + 1) - Real.sqrt t)]
    push_cast
    linarith

/-- The potential argument, abstractly. -/
theorem potential {g h c q : ℕ → ℝ}
    (hstep : ∀ k : ℕ, g k ≤ Real.sqrt ((k : ℝ) + 1) * (h k - h (k + 1)) +
      Real.sqrt ((k : ℝ) + 1) * (c (k + 1) - c k) + q k)
    (hhc : ∀ k, h k ≤ c k) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), g k + Real.sqrt ((n : ℝ) + 1) * h (n + 1) ≤
      Real.sqrt ((n : ℝ) + 1) * c (n + 1) + ∑ k ∈ Finset.range (n + 1), q k := by
  induction n with
  | zero =>
    have := hstep 0
    have := hhc 0
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, one_mul, Finset.sum_range_one] at *
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun k => q k)]
    have h1 := hstep (n + 1)
    have hmono : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) + 1 + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have h2 := mul_le_mul_of_nonneg_left (hhc (n + 1)) (sub_nonneg.2 hmono)
    push_cast at h1 ⊢
    nlinarith

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-! ### The bound on the gaps -/

omit [CompleteSpace H] in
theorem minkowski_convex {ω : ι → ℝ} {C : ι → Set H} (hC : ∀ i, Convex ℝ (C i)) :
    Convex ℝ (minkowski ω C) := by
  refine (convex_pi fun i _ => hC i).is_linear_image ⟨fun x y => ?_, fun c x => ?_⟩
  · simp only [avg, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  · simp only [avg, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

omit [CompleteSpace H] in
theorem avg_dist_le {ω : ι → ℝ} {C : ι → Set H} {R : ι → ℝ} (hω : IsWeights ω)
    (hR : ∀ i, ∀ a ∈ C i, ∀ b ∈ C i, ‖a - b‖ ≤ R i) {x y : ι → H} (hx : x ∈ Set.pi Set.univ C)
    (hy : y ∈ Set.pi Set.univ C) : ‖avg ω x - avg ω y‖ ≤ ∑ i, ω i * R i := by
  rw [← avg_sub']
  calc ‖avg ω (fun i => x i - y i)‖ ≤ ∑ i, ‖ω i • (x i - y i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ω i * R i := Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_of_nonneg (hω.1 i).le]
      exact mul_le_mul_of_nonneg_left (hR i _ (hx i (Set.mem_univ i)) _ (hy i (Set.mem_univ i)))
        (hω.1 i).le

/-- The gaps of the penalized problems are at most `β ∑ ω_i R_i + λ R`. -/
theorem penalized_sub_le {ω : ι → ℝ} {C : ι → Set H} {R : ι → ℝ} {f : H → ℝ} {grad : H → H}
    {L β lam : ℝ} (hS : IsSplitSetting ω C R f grad L) (hβ : ∀ y ∈ minkowski ω C, ‖grad y‖ ≤ β)
    (hlam : 0 ≤ lam) {x y : ι → H} (hx : x ∈ Set.pi Set.univ C) (hy : y ∈ Set.pi Set.univ C) :
    penalized ω f lam x - penalized ω f lam y ≤ β * ∑ i, ω i * R i + lam * ∑ i, ω i * R i ^ 2 := by
  obtain ⟨hω, hCC, hne, hR, -, hgrad, -⟩ := id hS
  have hmvt :=
    (minkowski_convex (ω := ω) fun i => (hCC i).1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := f) (f' := fun y => InnerProductSpace.toDual ℝ H (grad y))
    (fun z hz => (hasGradientAt_iff_hasFDerivAt.1 (hgrad z hz)).hasFDerivWithinAt)
    (fun z hz => by rw [LinearIsometryEquiv.norm_map]; exact hβ z hz) (avg_mem hy) (avg_mem hx)
  have hf : f (avg ω x) - f (avg ω y) ≤ β * ∑ i, ω i * R i := by
    have h1 := le_trans (le_abs_self _) (le_of_eq (Real.norm_eq_abs _).symm) |>.trans hmvt
    have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ _ (avg_mem hx))
    exact h1.trans (mul_le_mul_of_nonneg_left (avg_dist_le hω hR hx hy) hβ0)
  -- the penalty part
  have hexp := diagDistSq_expand hω x y
  have hq0 := diagDistSq_nonneg hω (fun i => y i - x i)
  have hdx := (Proof.diameter_bounds ω C R x y hω hne hR hx hy)
  have hcs : -(2 * ∑ i, ω i * ⟪x i - avg ω x, y i - x i⟫_ℝ) ≤
      diagDistSq ω x + wnormSq ω (fun i => x i - y i) := by
    rw [diagDistSq_eq hω]
    unfold wnormSq
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := norm_sub_sq_real (x i - avg ω x) (x i - y i)
    have h2 : ⟪x i - avg ω x, y i - x i⟫_ℝ = -⟪x i - avg ω x, x i - y i⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    simp only []
    rw [h2]
    have h3 : 0 ≤ ω i * ‖x i - avg ω x - (x i - y i)‖ ^ 2 := mul_nonneg (hω.1 i).le (sq_nonneg _)
    rw [h1] at h3
    linarith
  have hq : diagDistSq ω x - diagDistSq ω y ≤ 2 * ∑ i, ω i * R i ^ 2 := by linarith [hdx.1, hdx.2]
  unfold penalized
  nlinarith [mul_le_mul_of_nonneg_left hq hlam]

/-- One Frank–Wolfe step on the penalized problem, without convexity. -/
theorem nonconvex_step {ω : ι → ℝ} {C : ι → Set H} {R : ι → ℝ} {f : H → ℝ} {grad : H → H}
    {L : ℝ} {lam gam : ℕ → ℝ} {x v xs : ℕ → ι → H} (hS : IsSplitSetting ω C R f grad L)
    (hlam0 : ∀ t, 0 ≤ lam t) (hmono : Monotone lam) (hgam : ∀ t, gam t ∈ Set.Icc (0 : ℝ) 1)
    (hrun : IsSCGRun ω C grad lam gam x v)
    (hxs : ∀ t, xs t ∈ Set.pi Set.univ C ∧
      ∀ y ∈ Set.pi Set.univ C, penalized ω f (lam t) (xs t) ≤ penalized ω f (lam t) y)
    (t : ℕ) :
    gam t * scgGap ω grad (lam t) (x t) (v t) ≤
      (penalized ω f (lam t) (x t) - penalized ω f (lam t) (xs t)) -
        (penalized ω f (lam (t + 1)) (x (t + 1)) - penalized ω f (lam (t + 1)) (xs (t + 1))) +
        (lam (t + 1) - lam t) / 2 * ∑ i, ω i * R i ^ 2 +
        gam t ^ 2 * (L + lam t) / 2 * ∑ i, ω i * R i ^ 2 := by
  obtain ⟨hω, hCC, hne, hR, hL, -, -⟩ := id hS
  have hmem := run_mem (fun i => (hCC i).1) hgam hrun
  have hv : v t ∈ Set.pi Set.univ C := fun i _ => (hrun.2 t i).1
  have hinc : ∀ i, x (t + 1) i - x t i = gam t • (v t i - x t i) := fun i => by
    rw [(hrun.2 t i).2.2]; abel
  have hsm := (penalized_smooth_aux hS (hlam0 t) (hmem t) (hmem (t + 1))).1
  have hlin : ∑ i, ω i * ⟪penGrad ω grad (lam t) (x t) i, x (t + 1) i - x t i⟫_ℝ =
      -(gam t * scgGap ω grad (lam t) (x t) (v t)) := by
    unfold scgGap
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hinc, real_inner_smul_right, ← neg_sub (x t i), inner_neg_right]; ring
  have hquad : wnormSq ω (fun i => x (t + 1) i - x t i) =
      gam t ^ 2 * wnormSq ω (fun i => v t i - x t i) := by
    unfold wnormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only []
    rw [hinc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hlin, hquad] at hsm
  have hdiam := (Proof.diameter_bounds ω C R (v t) (x t) hω hne hR hv (hmem t)).2
  have hdist :=
    (Proof.diameter_bounds ω C R (x (t + 1)) (x (t + 1)) hω hne hR (hmem (t + 1)) (hmem (t + 1))).1
  have hmin : penalized ω f (lam t) (xs t) ≤ penalized ω f (lam (t + 1)) (xs (t + 1)) := by
    have h1 := (hxs t).2 _ (hxs (t + 1)).1
    have h2 := (Proof.penalty_monotone ω f (lam t) (lam (t + 1) - lam t) (xs (t + 1)) hω).2
      (sub_nonneg.2 (hmono (Nat.le_succ t)))
    rw [add_sub_cancel] at h2
    linarith
  have hpen : penalized ω f (lam (t + 1)) (x (t + 1)) = penalized ω f (lam t) (x (t + 1)) +
      (lam (t + 1) - lam t) / 2 * diagDistSq ω (x (t + 1)) := by
    unfold penalized; ring
  have hB : (L + lam t) / 2 * (gam t ^ 2 * wnormSq ω (fun i => v t i - x t i)) ≤
      (L + lam t) / 2 * (gam t ^ 2 * ∑ i, ω i * R i ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiam (sq_nonneg _))
      (by linarith [hlam0 t])
  have hC : (lam (t + 1) - lam t) / 2 * diagDistSq ω (x (t + 1)) ≤
      (lam (t + 1) - lam t) / 2 * ∑ i, ω i * R i ^ 2 :=
    mul_le_mul_of_nonneg_left hdist (by linarith [hmono (Nat.le_succ t)])
  nlinarith

theorem gam_mem' (t : ℕ) : 1 / Real.sqrt ((t : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : 1 ≤ Real.sqrt ((t : ℝ) + 1) :=
    Real.one_le_sqrt.2 (by linarith [(t.cast_nonneg : (0 : ℝ) ≤ t)])
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact h1⟩

/-- Minimizers of the penalized problems exist. -/
theorem exists_minimizers {ω : ι → ℝ} {C : ι → Set H} {R : ι → ℝ} {f : H → ℝ} {grad : H → H}
    {L : ℝ} (hS : IsSplitSetting ω C R f grad L) (lam : ℕ → ℝ) :
    ∃ xs : ℕ → ι → H, ∀ t, xs t ∈ Set.pi Set.univ C ∧
      ∀ y ∈ Set.pi Set.univ C, penalized ω f (lam t) (xs t) ≤ penalized ω f (lam t) y := by
  obtain ⟨hω, hCC, hne, -, -, hgrad, -⟩ := id hS
  have hcpt : IsCompact (Set.pi Set.univ C) := isCompact_univ_pi fun i => (hCC i).2
  obtain ⟨p, hp⟩ := hne
  have hpne : (Set.pi Set.univ C).Nonempty := ⟨fun _ => p, fun i _ => Set.mem_iInter.1 hp i⟩
  have hfc : ContinuousOn f (minkowski ω C) :=
    fun y hy => (hgrad y hy).differentiableAt.continuousAt.continuousWithinAt
  have hcont : ∀ l : ℝ, ContinuousOn (penalized ω f l) (Set.pi Set.univ C) := by
    intro l
    have h1 : ContinuousOn (fun x => f (avg ω x)) (Set.pi Set.univ C) :=
      hfc.comp (continuous_avg ω).continuousOn (fun x hx => avg_mem hx)
    exact h1.add (continuous_const.mul (continuous_diagDistSq hω)).continuousOn
  choose xs hxs using fun t => hcpt.exists_isMinOn hpne (hcont (lam t))
  exact ⟨xs, fun t => ⟨(hxs t).1, fun y hy => isMinOn_iff.1 (hxs t).2 y hy⟩⟩

/-- Theorem 3.6, the rate. -/
theorem nonconvex_rate_aux {ω : ι → ℝ} {C : ι → Set H} {R : ι → ℝ} {f : H → ℝ} {grad : H → H}
    {L lam0 β : ℝ} {lam : ℕ → ℝ} {x v : ℕ → ι → H} (hS : IsSplitSetting ω C R f grad L)
    (hl : 0 < lam0) (hβ : ∀ y ∈ minkowski ω C, ‖grad y‖ ≤ β) (h0 : lam 0 = lam0)
    (hh : ∀ t : ℕ, 1 ≤ t → lam t = lam0 * ∑ k ∈ Finset.range t, 1 / ((k : ℝ) + 1))
    (hrun : IsSCGRun ω C grad lam (fun t => 1 / Real.sqrt ((t : ℝ) + 1)) x v) :
    (∀ t, 0 ≤ scgGap ω grad (lam t) (x t) (v t)) ∧
      ∀ t : ℕ, 1 ≤ t → (∑ k ∈ Finset.range t, scgGap ω grad (lam k) (x k) (v k)) / t ≤
        (β * ∑ i, ω i * R i + (L + 2 * lam0) * ∑ i, ω i * R i ^ 2) / Real.sqrt t +
          Real.log t / Real.sqrt t * (2 * lam0 * ∑ i, ω i * R i ^ 2) := by
  obtain ⟨hω, hCC, -, -, hL, -, -⟩ := id hS
  have hR' : 0 ≤ ∑ i, ω i * R i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hω.1 i).le (sq_nonneg _)
  have hmono := harm_mono hl h0 hh
  have hlam0 : ∀ t, 0 ≤ lam t := fun t => (harm_pos hl h0 hh t).le
  have hmem := run_mem (fun i => (hCC i).1) gam_mem' hrun
  obtain ⟨xs, hxs⟩ := exists_minimizers hS lam
  have hg0 : ∀ t, 0 ≤ scgGap ω grad (lam t) (x t) (v t) := by
    intro t
    unfold scgGap
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hω.1 i).le ?_
    rw [inner_sub_right]
    linarith [(hrun.2 t i).2.1 _ (hmem t i (Set.mem_univ i))]
  refine ⟨hg0, fun t ht => ?_⟩
  -- the one-step inequality, multiplied by `√(k+1)`
  have hstep : ∀ k : ℕ, scgGap ω grad (lam k) (x k) (v k) ≤
      Real.sqrt ((k : ℝ) + 1) * ((penalized ω f (lam k) (x k) - penalized ω f (lam k) (xs k)) -
        (penalized ω f (lam (k + 1)) (x (k + 1)) - penalized ω f (lam (k + 1)) (xs (k + 1)))) +
      Real.sqrt ((k : ℝ) + 1) * ((β * ∑ i, ω i * R i + lam (k + 1) * ∑ i, ω i * R i ^ 2) -
        (β * ∑ i, ω i * R i + lam k * ∑ i, ω i * R i ^ 2)) +
      (L + lam k) * (∑ i, ω i * R i ^ 2) / (2 * Real.sqrt ((k : ℝ) + 1)) := by
    intro k
    have hs : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h1 := nonconvex_step hS hlam0 hmono gam_mem' hrun hxs k
    have hΔ : 0 ≤ (lam (k + 1) - lam k) * ∑ i, ω i * R i ^ 2 :=
      mul_nonneg (sub_nonneg.2 (hmono (Nat.le_succ k))) hR'
    have h2 := mul_le_mul_of_nonneg_left h1 hs.le
    have hs' := hs.ne'
    calc scgGap ω grad (lam k) (x k) (v k) = Real.sqrt ((k : ℝ) + 1) *
          (1 / Real.sqrt ((k : ℝ) + 1) * scgGap ω grad (lam k) (x k) (v k)) := by field_simp
      _ ≤ _ := h2
      _ = Real.sqrt ((k : ℝ) + 1) * ((penalized ω f (lam k) (x k) -
            penalized ω f (lam k) (xs k)) - (penalized ω f (lam (k + 1)) (x (k + 1)) -
            penalized ω f (lam (k + 1)) (xs (k + 1)))) +
          Real.sqrt ((k : ℝ) + 1) * ((lam (k + 1) - lam k) / 2 * ∑ i, ω i * R i ^ 2) +
          (L + lam k) * (∑ i, ω i * R i ^ 2) / (2 * Real.sqrt ((k : ℝ) + 1)) := by
        field_simp
      _ ≤ _ := by nlinarith [mul_nonneg hs.le hΔ]
  have hhc : ∀ k, penalized ω f (lam k) (x k) - penalized ω f (lam k) (xs k) ≤
      β * ∑ i, ω i * R i + lam k * ∑ i, ω i * R i ^ 2 :=
    fun k => penalized_sub_le hS hβ (hlam0 k) (hmem k) (hxs k).1
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have hpot := potential
    (g := fun k => scgGap ω grad (lam k) (x k) (v k))
    (h := fun k => penalized ω f (lam k) (x k) - penalized ω f (lam k) (xs k))
    (c := fun k => β * ∑ i, ω i * R i + lam k * ∑ i, ω i * R i ^ 2)
    (q := fun k => (L + lam k) * (∑ i, ω i * R i ^ 2) / (2 * Real.sqrt ((k : ℝ) + 1)))
    hstep hhc n
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hHn : 0 ≤ penalized ω f (lam (n + 1)) (x (n + 1)) -
      penalized ω f (lam (n + 1)) (xs (n + 1)) := sub_nonneg.2 ((hxs _).2 _ (hmem _))
  -- the sum of the `q`s
  have hq : ∑ k ∈ Finset.range (n + 1), (L + lam k) * (∑ i, ω i * R i ^ 2) /
      (2 * Real.sqrt ((k : ℝ) + 1)) ≤
      Real.sqrt ((n : ℝ) + 1) * ((L + lam (n + 1)) * ∑ i, ω i * R i ^ 2) := by
    calc ∑ k ∈ Finset.range (n + 1), (L + lam k) * (∑ i, ω i * R i ^ 2) /
          (2 * Real.sqrt ((k : ℝ) + 1))
        ≤ ∑ k ∈ Finset.range (n + 1), (L + lam (n + 1)) * (∑ i, ω i * R i ^ 2) / 2 *
          (1 / Real.sqrt ((k : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : k ≤ n + 1 := by rw [Finset.mem_range] at hk; omega
          have hsk : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
          rw [div_mul_div_comm, mul_one, mul_comm (2 : ℝ)]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith [hmono hk']) hR'
      _ = (L + lam (n + 1)) * (∑ i, ω i * R i ^ 2) / 2 *
          ∑ k ∈ Finset.range (n + 1), 1 / Real.sqrt ((k : ℝ) + 1) := by
          rw [Finset.mul_sum (Finset.range (n + 1))]
      _ ≤ (L + lam (n + 1)) * (∑ i, ω i * R i ^ 2) / 2 * (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (sum_inv_sqrt_le (n + 1))
          have := hlam0 (n + 1)
          positivity
      _ = Real.sqrt ((n : ℝ) + 1) * ((L + lam (n + 1)) * ∑ i, ω i * R i ^ 2) := by
          push_cast; ring
  have hlog := harm_le_log hl hh (Nat.le_add_left 1 n)
  have hlog0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have hRA : 0 ≤ β * ∑ i, ω i * R i + lam (n + 1) * ∑ i, ω i * R i ^ 2 := by
    linarith [hhc (n + 1)]
  have hsum : ∑ k ∈ Finset.range (n + 1), scgGap ω grad (lam k) (x k) (v k) ≤
      Real.sqrt ((n : ℝ) + 1) * (β * ∑ i, ω i * R i + L * ∑ i, ω i * R i ^ 2 +
        2 * lam0 * (∑ i, ω i * R i ^ 2) * (1 + Real.log ((n + 1 : ℕ) : ℝ))) := by
    have h3 := mul_le_mul_of_nonneg_left hHn hs.le
    have h4 : lam (n + 1) * ∑ i, ω i * R i ^ 2 ≤
        lam0 * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * ∑ i, ω i * R i ^ 2 :=
      mul_le_mul_of_nonneg_right hlog hR'
    have h5 := mul_le_mul_of_nonneg_left h4 hs.le
    nlinarith
  have hss : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  rw [div_le_iff₀ (by positivity)]
  push_cast at hsum ⊢
  have htarget : ((β * ∑ i, ω i * R i + (L + 2 * lam0) * ∑ i, ω i * R i ^ 2) /
      Real.sqrt ((n : ℝ) + 1) + Real.log ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) *
        (2 * lam0 * ∑ i, ω i * R i ^ 2)) * ((n : ℝ) + 1) =
      Real.sqrt ((n : ℝ) + 1) * (β * ∑ i, ω i * R i + L * ∑ i, ω i * R i ^ 2 +
        2 * lam0 * (∑ i, ω i * R i ^ 2) * (1 + Real.log ((n : ℝ) + 1))) := by
    have key : ∀ (s m A B : ℝ), 0 < s → s ^ 2 = m → (A / s + B / s) * m = s * (A + B) := by
      intro s m A B hs hm
      rw [← hm]
      field_simp
    calc _ = ((β * ∑ i, ω i * R i + (L + 2 * lam0) * ∑ i, ω i * R i ^ 2) /
            Real.sqrt ((n : ℝ) + 1) + (Real.log ((n : ℝ) + 1) * (2 * lam0 * ∑ i, ω i * R i ^ 2)) /
            Real.sqrt ((n : ℝ) + 1)) * ((n : ℝ) + 1) := by ring
      _ = Real.sqrt ((n : ℝ) + 1) * ((β * ∑ i, ω i * R i + (L + 2 * lam0) * ∑ i, ω i * R i ^ 2) +
            Real.log ((n : ℝ) + 1) * (2 * lam0 * ∑ i, ω i * R i ^ 2)) := key _ _ _ _ hs hss
      _ = _ := by ring
  rw [htarget]
  exact hsum

omit [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem rate_bound_tendsto (K₁ K₂ : ℝ) :
    Tendsto (fun t : ℕ => K₁ / Real.sqrt t + Real.log t / Real.sqrt t * K₂) atTop (𝓝 0) := by
  have hs : Tendsto (fun t : ℕ => Real.sqrt t) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun t : ℕ => K₁ / Real.sqrt t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have hlog : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun t : ℕ => Real.log t / Real.sqrt t) atTop (𝓝 0) := by
    refine (hlog.comp tendsto_natCast_atTop_atTop).congr fun t => ?_
    simp [Function.comp, Real.sqrt_eq_rpow]
  have := h1.add (h2.mul_const K₂)
  simpa using this

/-- Theorem 3.6, stationarity. -/
theorem nonconvex_stationarity_aux {ω : ι → ℝ} {C : ι → Set H} {R : ι → ℝ} {f : H → ℝ}
    {grad : H → H} {L lam0 β : ℝ} {lam : ℕ → ℝ} {x v : ℕ → ι → H}
    (hS : IsSplitSetting ω C R f grad L) (hl : 0 < lam0) (hβ : ∀ y ∈ minkowski ω C, ‖grad y‖ ≤ β)
    (hgc : ContinuousOn grad (minkowski ω C)) (h0 : lam 0 = lam0)
    (hh : ∀ t : ℕ, 1 ≤ t → lam t = lam0 * ∑ k ∈ Finset.range t, 1 / ((k : ℝ) + 1))
    (hrun : IsSCGRun ω C grad lam (fun t => 1 / Real.sqrt ((t : ℝ) + 1)) x v) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => scgGap ω grad (lam (φ k)) (x (φ k)) (v (φ k))) atTop (𝓝 0)) ∧
    ∀ (φ : ℕ → ℕ) (xbar : ι → H), StrictMono φ →
      Tendsto (fun k => scgGap ω grad (lam (φ k)) (x (φ k)) (v (φ k))) atTop (𝓝 0) →
      Tendsto (x ∘ φ) atTop (𝓝 xbar) →
        avg ω xbar ∈ ⋂ i, C i ∧ ∀ w ∈ ⋂ i, C i, ⟪grad (avg ω xbar), avg ω xbar - w⟫_ℝ ≤ 0 := by
  obtain ⟨hω, hCC, hne, hR, -, -, -⟩ := id hS
  obtain ⟨hg0, hrate⟩ := nonconvex_rate_aux hS hl hβ h0 hh hrun
  have hmem := run_mem (fun i => (hCC i).1) gam_mem' hrun
  have hlamtend := harm_tendsto hl hh
  have hlam0 : ∀ t, 0 ≤ lam t := fun t => (harm_pos hl h0 hh t).le
  set g := fun k => scgGap ω grad (lam k) (x k) (v k) with hg
  -- the gaps are small infinitely often
  have hfreq : ∀ ε > 0, ∃ᶠ k in atTop, g k < ε := by
    intro ε hε
    rw [Filter.frequently_atTop]
    by_contra hcon
    push Not at hcon
    obtain ⟨N, hN⟩ := hcon
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((rate_bound_tendsto
      (β * ∑ i, ω i * R i + (L + 2 * lam0) * ∑ i, ω i * R i ^ 2)
      (2 * lam0 * ∑ i, ω i * R i ^ 2)).eventually (gt_mem_nhds (half_pos hε)))
    set m := N + T + 1
    have ht1 : 1 ≤ N + m := by omega
    have hbound := (hrate (N + m) ht1).trans_lt (hT (N + m) (by omega))
    have hsum : (m : ℝ) * ε ≤ ∑ k ∈ Finset.range (N + m), g k := by
      rw [Finset.sum_range_add]
      have h1 : 0 ≤ ∑ k ∈ Finset.range N, g k := Finset.sum_nonneg fun k _ => hg0 k
      have h2 : ∑ _j ∈ Finset.range m, ε ≤ ∑ j ∈ Finset.range m, g (N + j) :=
        Finset.sum_le_sum fun j _ => hN (N + j) (by omega)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
      linarith
    have hpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + m)
    have : ε / 2 ≤ (∑ k ∈ Finset.range (N + m), g k) / ((N + m : ℕ) : ℝ) := by
      rw [le_div_iff₀ hpos]
      have hm : ((N + m : ℕ) : ℝ) ≤ 2 * m := by push_cast; exact_mod_cast (by omega : N + m ≤ 2 * m)
      nlinarith
    exact absurd hbound (not_lt.2 this)
  refine ⟨?_, fun φ xbar hφ hgφ hxφ => ?_⟩
  · obtain ⟨φ, hφ, hlt⟩ := extraction_forall_of_frequently
      (P := fun n k => g k < 1 / ((n : ℝ) + 1)) fun n => hfreq _ (by positivity)
    exact ⟨φ, hφ, squeeze_zero (fun n => hg0 (φ n)) (fun n => (hlt n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat⟩
  · have hcpt : IsCompact (Set.pi Set.univ C) := isCompact_univ_pi fun i => (hCC i).2
    have hxbar : xbar ∈ Set.pi Set.univ C :=
      hcpt.isClosed.mem_of_tendsto hxφ (Eventually.of_forall fun k => hmem (φ k))
    obtain ⟨p, hp⟩ := hne
    -- Lemma 3.5 along the iterates
    have hgap : ∀ k, ∀ w ∈ ⋂ i, C i,
        ⟪grad (avg ω (x k)), avg ω (x k) - w⟫_ℝ + lam k * diagDistSq ω (x k) ≤ g k := by
      intro k w hw
      have := gap_bound_aux hω hR (hlam0 k) (hmem k)
        (fun i => ⟨(hrun.2 k i).1, (hrun.2 k i).2.1⟩) w hw
      rw [← this.1]
      exact this.2.1
    -- the penalty forces the limit onto the diagonal
    have hpd : ∀ k, lam k * diagDistSq ω (x k) ≤ g k + β * ∑ i, ω i * R i := by
      intro k
      have h1 := hgap k p hp
      have h2 := avg_dist_le (y := fun _ => p) hω hR (hmem k) (fun i _ => Set.mem_iInter.1 hp i)
      rw [avg_const hω] at h2
      have h3 := abs_real_inner_le_norm (grad (avg ω (x k))) (avg ω (x k) - p)
      have h4 := hβ _ (avg_mem (hmem k))
      have h5 := neg_abs_le ⟪grad (avg ω (x k)), avg ω (x k) - p⟫_ℝ
      have h6 : ‖grad (avg ω (x k))‖ * ‖avg ω (x k) - p‖ ≤ β * ∑ i, ω i * R i :=
        mul_le_mul h4 h2 (norm_nonneg _) ((norm_nonneg _).trans h4)
      linarith
    have hlpos : ∀ k, 0 < lam k := harm_pos hl h0 hh
    have hd : Tendsto (fun k => diagDistSq ω (x (φ k))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun k => (g (φ k) + β * ∑ i, ω i * R i) / lam (φ k)) atTop (𝓝 0) :=
        (hgφ.add_const _).div_atTop (hlamtend.comp hφ.tendsto_atTop)
      refine squeeze_zero (fun k => diagDistSq_nonneg hω _) (fun k => ?_) hlim
      rw [le_div_iff₀ (hlpos _)]
      have := hpd (φ k)
      linarith
    have hd0 : diagDistSq ω xbar = 0 :=
      tendsto_nhds_unique (((continuous_diagDistSq hω).tendsto xbar).comp hxφ) hd
    have hdiag := diag_of_diagDistSq hω hd0
    have hmemC : avg ω xbar ∈ ⋂ i, C i := Set.mem_iInter.2 fun i => by
      rw [avg_of_diag hω hdiag i]; exact hxbar i (Set.mem_univ i)
    refine ⟨hmemC, fun w hw => ?_⟩
    have hA : Tendsto (fun k => avg ω (x (φ k))) atTop (𝓝 (avg ω xbar)) :=
      ((continuous_avg ω).tendsto xbar).comp hxφ
    have hG : Tendsto (fun k => grad (avg ω (x (φ k)))) atTop (𝓝 (grad (avg ω xbar))) :=
      (hgc (avg ω xbar) (avg_mem hxbar)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hA, Eventually.of_forall fun k => avg_mem (hmem (φ k))⟩)
    have hI : Tendsto (fun k => ⟪grad (avg ω (x (φ k))), avg ω (x (φ k)) - w⟫_ℝ) atTop
        (𝓝 ⟪grad (avg ω xbar), avg ω xbar - w⟫_ℝ) := hG.inner (hA.sub_const w)
    refine le_of_tendsto_of_tendsto hI hgφ (Eventually.of_forall fun k => ?_)
    have h1 := hgap (φ k) w hw
    have h2 := mul_nonneg (hlam0 (φ k)) (diagDistSq_nonneg hω (x (φ k)))
    linarith

namespace Proof

theorem nonconvex_rate : NonconvexRate.{u, v} := by
  intro ι _ H _ _ _ ω C R f grad L lam0 β lam x v hS hl hβ h0 hh hrun
  exact nonconvex_rate_aux hS hl hβ h0 hh hrun

theorem nonconvex_stationarity : NonconvexStationarity.{u, v} := by
  intro ι _ H _ _ _ ω C R f grad L lam0 β lam x v hS hl hβ hgc h0 hh hrun
  exact nonconvex_stationarity_aux hS hl hβ hgc h0 hh hrun

end Proof

end Lemmata.SplitCG
