module

public import Lemmata.SplitCG.Schedule

@[expose] public section

/-!
# The convex case (Lemma 3.2 and Theorem 3.3)

One Frank–Wolfe step on `F_{λ_t}` gives the usual recursion for the gaps, plus the increase of the
penalty parameter times the bound `R` on `dist²_D`. With `γ_t = 2/(√t + 2)` and `λ_t ≤ λ_0 ξ(t)`,
the bound `2R(λ_0 ξ(t) + L + λ_0/4)/(√t + 2)` propagates by induction from `t = 1` on (where
`γ_0 = 1` erases the starting gap). At `t = 0` the claimed bound fails in general.
-/

namespace Lemmata.SplitCG

open scoped InnerProductSpace
open Filter Topology

universe u v

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- Lemma 3.2. -/
theorem convex_recursion_aux {ω : ι → ℝ} {C : ι → Set H} {R : ι → ℝ} {f : H → ℝ}
    {grad : H → H} {L : ℝ} {lam gam : ℕ → ℝ} {x v xs : ℕ → ι → H}
    (hS : IsSplitSetting ω C R f grad L) (hconv : ConvexOn ℝ (minkowski ω C) f)
    (hlam0 : ∀ t, 0 ≤ lam t) (hmono : Monotone lam) (hgam : ∀ t, gam t ∈ Set.Icc (0 : ℝ) 1)
    (hrun : IsSCGRun ω C grad lam gam x v)
    (hxs : ∀ t, xs t ∈ Set.pi Set.univ C ∧
      ∀ y ∈ Set.pi Set.univ C, penalized ω f (lam t) (xs t) ≤ penalized ω f (lam t) y)
    (t : ℕ) :
    penalized ω f (lam (t + 1)) (x (t + 1)) - penalized ω f (lam (t + 1)) (xs (t + 1)) ≤
      (1 - gam t) * (penalized ω f (lam t) (x t) - penalized ω f (lam t) (xs t)) +
        (lam (t + 1) - lam t) / 2 * ∑ i, ω i * R i ^ 2 +
        gam t ^ 2 * (lam t + L) / 2 * ∑ i, ω i * R i ^ 2 := by
  obtain ⟨hω, hCC, hne, hR, hL, -, -⟩ := id hS
  have hmem := run_mem (fun i => (hCC i).1) hgam hrun
  have hv : v t ∈ Set.pi Set.univ C := fun i _ => (hrun.2 t i).1
  have hinc : ∀ i, x (t + 1) i - x t i = gam t • (v t i - x t i) := fun i => by
    rw [(hrun.2 t i).2.2]; abel
  have hsm := (penalized_smooth_aux hS (hlam0 t) (hmem t) (hmem (t + 1))).1
  have hlin : ∑ i, ω i * ⟪penGrad ω grad (lam t) (x t) i, x (t + 1) i - x t i⟫_ℝ =
      gam t * ∑ i, ω i * ⟪penGrad ω grad (lam t) (x t) i, v t i - x t i⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hinc, real_inner_smul_right]; ring
  have hquad : wnormSq ω (fun i => x (t + 1) i - x t i) =
      gam t ^ 2 * wnormSq ω (fun i => v t i - x t i) := by
    unfold wnormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only []
    rw [hinc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hlin, hquad] at hsm
  have hlmo : ∑ i, ω i * ⟪penGrad ω grad (lam t) (x t) i, v t i - x t i⟫_ℝ ≤
      ∑ i, ω i * ⟪penGrad ω grad (lam t) (x t) i, xs t i - x t i⟫_ℝ := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hω.1 i).le
    rw [inner_sub_right, inner_sub_right]
    linarith [(hrun.2 t i).2.1 _ ((hxs t).1 i (Set.mem_univ i))]
  have hcvx := (penalized_smooth_aux hS (hlam0 t) (hmem t) (hxs t).1).2 hconv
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
  have hg0 := (hgam t).1
  have hA := mul_le_mul_of_nonneg_left (hlmo.trans (by linarith : ∑ i, ω i *
    ⟪penGrad ω grad (lam t) (x t) i, xs t i - x t i⟫_ℝ ≤
      penalized ω f (lam t) (xs t) - penalized ω f (lam t) (x t))) hg0
  have hB : (L + lam t) / 2 * (gam t ^ 2 * wnormSq ω (fun i => v t i - x t i)) ≤
      (L + lam t) / 2 * (gam t ^ 2 * ∑ i, ω i * R i ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiam (sq_nonneg _))
      (by linarith [hlam0 t])
  have hC : (lam (t + 1) - lam t) / 2 * diagDistSq ω (x (t + 1)) ≤
      (lam (t + 1) - lam t) / 2 * ∑ i, ω i * R i ^ 2 :=
    mul_le_mul_of_nonneg_left hdist (by linarith [hmono (Nat.le_succ t)])
  nlinarith

/-- The bound of Theorem 3.3 in the form used by the induction. -/
noncomputable def rateB (R L lam0 : ℝ) (t : ℕ) : ℝ :=
  2 * R * (lam0 * xi t + L + lam0 / 4) / (Real.sqrt t + 2)

theorem rateB_eq (R L lam0 : ℝ) (t : ℕ) : rateB R L lam0 t =
    2 * R * ((lam0 * (2 * Real.log (Real.sqrt t + 2) + 1 / 4) + L) / (Real.sqrt t + 2) +
      4 * lam0 / (Real.sqrt t + 2) ^ 2) := by
  unfold rateB xi
  have := sqrt_add_two_pos (t : ℝ)
  field_simp
  ring

/-- The induction of Theorem 3.3, from `t = 1` on. -/
theorem rate_induction {R L lam0 : ℝ} {lam : ℕ → ℝ} {h : ℕ → ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hl : 0 < lam0) (h0 : lam 0 = lam0)
    (hstep : ∀ t : ℕ, lam (t + 1) = lam t + lam0 / (Real.sqrt t + 2) ^ 2)
    (hrec : ∀ t : ℕ, h (t + 1) ≤ (1 - 2 / (Real.sqrt t + 2)) * h t +
      (lam (t + 1) - lam t) / 2 * R + (2 / (Real.sqrt t + 2)) ^ 2 * (lam t + L) / 2 * R) :
    ∀ n : ℕ, h (n + 1) ≤ rateB R L lam0 (n + 1) := by
  have hxi1 : (4 : ℝ) / 3 ≤ xi 1 := by
    unfold xi
    rw [Real.sqrt_one]
    have : 0 ≤ Real.log (1 + 2) := Real.log_nonneg (by norm_num)
    norm_num at this ⊢
    linarith
  intro n
  induction n with
  | zero =>
    have h1 := hrec 0
    rw [hstep 0, h0] at h1
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_add] at h1
    unfold rateB
    simp only [Nat.cast_one, zero_add, Real.sqrt_one]
    have hB : lam0 / 2 ^ 2 / 2 * R + (2 / 2) ^ 2 * (lam0 + L) / 2 * R ≤
        2 * R * (lam0 * xi 1 + L + lam0 / 4) / (1 + 2) := by
      have := mul_le_mul_of_nonneg_left hxi1 hl.le
      have hRl := mul_nonneg hR hl.le
      have hRL := mul_nonneg hR hL
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left this hR]
    have : (1 - 2 / (0 + 2 : ℝ)) = 0 := by norm_num
    simp only [zero_add] at this
    rw [this, zero_mul, zero_add, add_sub_cancel_left] at h1
    linarith
  | succ n ih =>
    set t := n + 1 with ht
    have ha := Real.sqrt_nonneg (t : ℝ)
    have hD : 0 < Real.sqrt t + 2 := sqrt_add_two_pos _
    have hlamt : lam t ≤ lam0 * xi t := sched_le_xi hl h0 hstep t
    have hxi_mono : xi t ≤ xi (t + 1) := by exact_mod_cast xi_mono_nat (Nat.le_succ t)
    have hX : 0 ≤ lam0 * xi t + L + lam0 / 4 := by
      have : 0 ≤ lam (t) := sched_nonneg hl h0 hstep t
      nlinarith
    have hrect := hrec t
    rw [hstep t] at hrect
    have hb : Real.sqrt ((t : ℝ) + 1) ≤ Real.sqrt t + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ t by positivity)]
    have hb0 := Real.sqrt_nonneg ((t : ℝ) + 1)
    -- one step of the recursion
    have hstep1 : (1 - 2 / (Real.sqrt t + 2)) * h t ≤
        Real.sqrt t / (Real.sqrt t + 2) * rateB R L lam0 t := by
      have : (1 - 2 / (Real.sqrt t + 2)) = Real.sqrt t / (Real.sqrt t + 2) := by
        field_simp; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
    have hstep2 : (2 / (Real.sqrt t + 2)) ^ 2 * (lam t + L) / 2 * R ≤
        (2 / (Real.sqrt t + 2)) ^ 2 * (lam0 * xi t + L) / 2 * R := by
      have : 0 ≤ (2 / (Real.sqrt t + 2)) ^ 2 := sq_nonneg _
      have := mul_le_mul_of_nonneg_left (by linarith : lam t + L ≤ lam0 * xi t + L) this
      have := mul_le_mul_of_nonneg_right this hR
      linarith
    have hident : Real.sqrt t / (Real.sqrt t + 2) * rateB R L lam0 t +
        (lam t + lam0 / (Real.sqrt t + 2) ^ 2 - lam t) / 2 * R +
        (2 / (Real.sqrt t + 2)) ^ 2 * (lam0 * xi t + L) / 2 * R =
        2 * R * (Real.sqrt t + 1) * (lam0 * xi t + L + lam0 / 4) / (Real.sqrt t + 2) ^ 2 := by
      unfold rateB
      field_simp
      ring
    have hmono' : 2 * R * (Real.sqrt t + 1) * (lam0 * xi t + L + lam0 / 4) / (Real.sqrt t + 2) ^ 2
        ≤ 2 * R * (Real.sqrt t + 1) * (lam0 * xi (t + 1) + L + lam0 / 4) /
          (Real.sqrt t + 2) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have hlast : 2 * R * (Real.sqrt t + 1) * (lam0 * xi (t + 1) + L + lam0 / 4) /
          (Real.sqrt t + 2) ^ 2 ≤ rateB R L lam0 (t + 1) := by
      unfold rateB
      push_cast
      have hY : 0 ≤ lam0 * xi ((t : ℝ) + 1) + L + lam0 / 4 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hkey : (Real.sqrt t + 1) * (Real.sqrt ((t : ℝ) + 1) + 2) ≤ (Real.sqrt t + 2) ^ 2 := by
        nlinarith
      have := mul_le_mul_of_nonneg_left hkey
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hR) hY)
      nlinarith
    calc h (t + 1) ≤ _ := hrect
      _ ≤ _ := by linarith
      _ ≤ rateB R L lam0 (t + 1) := hlast

theorem gam_mem (t : ℕ) : 2 / (Real.sqrt t + 2) ∈ Set.Icc (0 : ℝ) 1 := by
  have := Real.sqrt_nonneg (t : ℝ)
  constructor
  · positivity
  · rw [div_le_one (by positivity)]; linarith

/-- Theorem 3.3 (corrected). -/
theorem convex_rate_aux {ω : ι → ℝ} {C : ι → Set H} {R : ι → ℝ} {f : H → ℝ} {grad : H → H}
    {L lam0 : ℝ} {lam : ℕ → ℝ} {x v xs : ℕ → ι → H} {xhat : H}
    (hS : IsSplitSetting ω C R f grad L) (hconv : ConvexOn ℝ (minkowski ω C) f) (hl : 0 < lam0)
    (h0 : lam 0 = lam0) (hstep : ∀ t : ℕ, lam (t + 1) = lam t + lam0 / (Real.sqrt t + 2) ^ 2)
    (hrun : IsSCGRun ω C grad lam (fun t => 2 / (Real.sqrt t + 2)) x v)
    (hxs : ∀ t, xs t ∈ Set.pi Set.univ C ∧
      ∀ y ∈ Set.pi Set.univ C, penalized ω f (lam t) (xs t) ≤ penalized ω f (lam t) y)
    (hxhat : xhat ∈ ⋂ i, C i) (hopt : ∀ y ∈ ⋂ i, C i, f xhat ≤ f y) :
    (∀ t : ℕ, 1 ≤ t →
        0 ≤ penalized ω f (lam t) (x t) - penalized ω f (lam t) (xs t) ∧
        penalized ω f (lam t) (x t) - penalized ω f (lam t) (xs t) ≤
          2 * (∑ i, ω i * R i ^ 2) * ((lam0 * (2 * Real.log (Real.sqrt t + 2) + 1 / 4) + L) /
            (Real.sqrt t + 2) + 4 * lam0 / (Real.sqrt t + 2) ^ 2)) ∧
      Tendsto (fun t => penalized ω f (lam t) (x t)) atTop (𝓝 (f xhat)) ∧
      Tendsto (fun t => diagDistSq ω (x t)) atTop (𝓝 0) ∧
      ∀ (xbar : ι → H) (φ : ℕ → ℕ), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 xbar) →
        avg ω xbar ∈ ⋂ i, C i ∧ f (avg ω xbar) = f xhat := by
  obtain ⟨hω, hCC, -, -, hL, hgrad, -⟩ := id hS
  have hR' : 0 ≤ ∑ i, ω i * R i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hω.1 i).le (sq_nonneg _)
  have hlam0 := sched_nonneg hl h0 hstep
  have hmono := sched_mono hl hstep
  have hlamtend := sched_tendsto hl h0 hstep
  have hmem := run_mem (fun i => (hCC i).1) gam_mem hrun
  have hrec := convex_recursion_aux hS hconv hlam0 hmono gam_mem hrun hxs
  have hnn : ∀ t, 0 ≤ penalized ω f (lam t) (x t) - penalized ω f (lam t) (xs t) :=
    fun t => sub_nonneg.2 ((hxs t).2 _ (hmem t))
  have hrate : ∀ t : ℕ, 1 ≤ t →
      penalized ω f (lam t) (x t) - penalized ω f (lam t) (xs t) ≤
        2 * (∑ i, ω i * R i ^ 2) * ((lam0 * (2 * Real.log (Real.sqrt t + 2) + 1 / 4) + L) /
          (Real.sqrt t + 2) + 4 * lam0 / (Real.sqrt t + 2) ^ 2) := by
    intro t ht
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
    rw [← rateB_eq]
    exact rate_induction (h := fun t => penalized ω f (lam t) (x t) - penalized ω f (lam t) (xs t))
      hR' hL hl h0 hstep hrec n
  have hcpt : IsCompact (Set.pi Set.univ C) := isCompact_univ_pi fun i => (hCC i).2
  have hfc : ContinuousOn f (minkowski ω C) :=
    fun y hy => (hgrad y hy).differentiableAt.continuousAt.continuousWithinAt
  have hval := Proof.value_convergence_on hω (fun i => (hCC i).2) hfc hlam0 hlamtend hxs hxhat hopt
  have hH : Tendsto (fun t => penalized ω f (lam t) (x t) - penalized ω f (lam t) (xs t)) atTop
      (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall hnn) ?_ (rate_tendsto (∑ i, ω i * R i ^ 2) L lam0)
    filter_upwards [eventually_ge_atTop 1] with t ht using hrate t ht
  have hF : Tendsto (fun t => penalized ω f (lam t) (x t)) atTop (𝓝 (f xhat)) := by
    have := hH.add hval
    rw [zero_add] at this
    exact this.congr fun t => by ring
  -- feasibility in the limit
  obtain ⟨m, hm⟩ := (hcpt.image (continuous_avg ω)).bddBelow_image hfc
  have hfm : ∀ t, m ≤ f (avg ω (x t)) := fun t => hm ⟨_, ⟨x t, hmem t, rfl⟩, rfl⟩
  have hlpos : ∀ t, 0 < lam t := fun t => by
    have := hmono (Nat.zero_le t); rw [h0] at this; linarith
  have hdist : Tendsto (fun t => diagDistSq ω (x t)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t => 2 * (penalized ω f (lam t) (x t) - m) / lam t) atTop (𝓝 0) :=
      ((hF.sub tendsto_const_nhds).const_mul 2).div_atTop hlamtend
    refine squeeze_zero (fun t => diagDistSq_nonneg hω _) (fun t => ?_) hlim
    rw [le_div_iff₀ (hlpos t)]
    have := hfm t
    unfold penalized
    nlinarith
  refine ⟨fun t ht => ⟨hnn t, hrate t ht⟩, hF, hdist, fun xbar φ hφ hconvφ => ?_⟩
  have hxbar : xbar ∈ Set.pi Set.univ C :=
    hcpt.isClosed.mem_of_tendsto hconvφ (Eventually.of_forall fun k => hmem (φ k))
  have hd0 : diagDistSq ω xbar = 0 :=
    tendsto_nhds_unique (((continuous_diagDistSq hω).tendsto xbar).comp hconvφ)
      (hdist.comp hφ.tendsto_atTop)
  have hdiag := diag_of_diagDistSq hω hd0
  have hmemC : avg ω xbar ∈ ⋂ i, C i := Set.mem_iInter.2 fun i => by
    rw [avg_of_diag hω hdiag i]; exact hxbar i (Set.mem_univ i)
  refine ⟨hmemC, le_antisymm ?_ (hopt _ hmemC)⟩
  have hf' : Tendsto (fun k => f (avg ω (x (φ k)))) atTop (𝓝 (f (avg ω xbar))) :=
    (hfc (avg ω xbar) ⟨xbar, hxbar, rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨((continuous_avg ω).tendsto xbar).comp hconvφ,
        Eventually.of_forall fun k => ⟨_, hmem (φ k), rfl⟩⟩)
  exact le_of_tendsto_of_tendsto hf' (hF.comp hφ.tendsto_atTop)
    (Eventually.of_forall fun k => le_penalized hω f (hlam0 _) _)

namespace Proof

theorem convex_recursion : ConvexRecursion.{u, v} := by
  intro ι _ H _ _ _ ω C R f grad L lam gam x v xs hS hconv hlam0 hmono hgam hrun hxs t
  exact convex_recursion_aux hS hconv hlam0 hmono hgam hrun hxs t

theorem convex_rate : ConvexRate.{u, v} := by
  intro ι _ H _ _ _ ω C R f grad L lam0 lam x v xs xhat hS hconv hl h0 hstep hrun hxs hxhat hopt
  exact convex_rate_aux hS hconv hl h0 hstep hrun hxs hxhat hopt

theorem convex_rate_fails_at_zero : ConvexRateFailsAtZero := by
  have hM : minkowski (fun _ : Fin 1 => (1 : ℝ)) (fun _ => Set.Icc (0 : ℝ) 1) = Set.Icc 0 1 := by
    ext s
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [avg] using hy 0 (Set.mem_univ 0)
    · intro hs
      exact ⟨fun _ => s, fun _ _ => hs, by simp [avg]⟩
  have hw : IsWeights (fun _ : Fin 1 => (1 : ℝ)) := ⟨fun _ => one_pos, by simp⟩
  have hpen : ∀ y : Fin 1 → ℝ, penalized (fun _ => 1) (fun s => 10 * s) 1 y = 10 * y 0 := by
    intro y
    unfold penalized
    rw [diagDistSq_of_diag hw (fun i j => by rw [Subsingleton.elim i j])]
    simp [avg]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 10 * s) 10 s := fun s => by
    simpa using (hasDerivAt_id s).const_mul (10 : ℝ)
  refine ⟨fun _ => Set.Icc 0 1, fun _ => 1, fun s => 10 * s, fun _ => 10, 1, 1, fun _ => 1,
    fun _ => 0, ⟨hw, fun _ => ⟨convex_Icc 0 1, isCompact_Icc⟩,
      ⟨0, Set.mem_iInter.2 fun _ => ⟨le_rfl, zero_le_one⟩⟩, fun _ a ha b hb => ?_, zero_le_one,
      fun y _ => ?_, fun a _ b _ => ?_⟩, ?_, one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩,
      fun _ _ => ⟨le_rfl, zero_le_one⟩, fun y hy => ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · simpa using (hderiv y).hasGradientAt
  · rw [(hderiv a).hasFDerivAt.fderiv]
    simp
    nlinarith [sq_nonneg ‖b - a‖]
  · rw [hM]
    refine ⟨convex_Icc 0 1, fun a _ b _ p q _ _ _ => le_of_eq ?_⟩
    simp only [smul_eq_mul]; ring
  · rw [hpen, hpen]
    have := (hy 0 (Set.mem_univ 0)).1
    linarith
  · rw [hpen, hpen]
    have hlog : Real.log 2 < 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    simp only [Fin.sum_univ_one, one_pow, Real.sqrt_zero, zero_add]
    norm_num
    linarith

end Proof

end Lemmata.SplitCG
