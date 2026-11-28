module

public import Lemmata.SplitCG.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# The penalized problems as `λ` varies

Lemma 1.3, Lemma 2.10, Proposition 2.11, Corollary 2.12, Example 2.13 and Propositions 2.14 and
2.15. The convergence of the optimal values only needs `λ_t → ∞`: along a subsequence on which the
values stay below a level, compactness gives a limit point, the penalties force it onto the
diagonal, and continuity of `f` contradicts the level.
-/

namespace Lemmata.SplitCG

open scoped InnerProductSpace
open Filter Topology

universe u v

/-- Lemma 1.3. -/
theorem reg_path {α : Type*} {C : Set α} {f h : α → ℝ} {lam Δ : ℝ} {x z : α} (hlam : 0 ≤ lam)
    (hΔ : 0 < Δ) (hx : x ∈ C) (hxm : ∀ y ∈ C, f x + lam * h x ≤ f y + lam * h y) (hz : z ∈ C)
    (hzm : ∀ y ∈ C, f z + (lam + Δ) * h z ≤ f y + (lam + Δ) * h y) : f x ≤ f z ∧ h z ≤ h x := by
  have h1 := hxm z hz
  have h2 := hzm x hx
  have hh : h z ≤ h x := by nlinarith
  exact ⟨by nlinarith, hh⟩

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem penalized_const {ω : ι → ℝ} (hω : IsWeights ω) (f : H → ℝ) (lam : ℝ) (y : H) :
    penalized ω f lam (fun _ => y) = f y := by
  unfold penalized
  rw [avg_const hω, diagDistSq_of_diag hω (fun _ _ => rfl)]; ring

theorem le_penalized {ω : ι → ℝ} (hω : IsWeights ω) (f : H → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : ι → H) : f (avg ω x) ≤ penalized ω f lam x := by
  unfold penalized
  have := diagDistSq_nonneg hω x
  have : 0 ≤ lam / 2 * diagDistSq ω x := by positivity
  linarith

/-- The minimizers of `F_λ` over the product, written as minimizers of `f ∘ A + λ (dist²_D/2)`. -/
theorem min_form {ω : ι → ℝ} {f : H → ℝ} {lam : ℝ} {C : ι → Set H} {x : ι → H}
    (hm : ∀ y ∈ Set.pi Set.univ C, penalized ω f lam x ≤ penalized ω f lam y) :
    ∀ y ∈ Set.pi Set.univ C, f (avg ω x) + lam * (diagDistSq ω x / 2) ≤
      f (avg ω y) + lam * (diagDistSq ω y / 2) := by
  intro y hy
  have := hm y hy
  unfold penalized at this
  linarith

namespace Proof

theorem regularization_path : RegularizationPath.{u} := by
  intro α C f h lam Δ x z hlam hΔ hx hxm hz hzm
  exact reg_path hlam hΔ hx hxm hz hzm

theorem penalty_monotone : PenaltyMonotone.{u, v} := by
  intro ι _ H _ _ ω f lam Δ x hω
  refine ⟨by unfold penalized; ring, fun hΔ => ?_⟩
  unfold penalized
  have := diagDistSq_nonneg hω x
  nlinarith

theorem value_sandwich : ValueSandwich.{u, v} := by
  intro ι _ H _ _ ω C f lam hω hlam
  refine ⟨fun y hy => ⟨fun i _ => Set.mem_iInter.1 hy i, penalized_const hω f lam y⟩,
    fun x hx => ⟨⟨x, hx, rfl⟩, le_penalized hω f hlam x⟩⟩

theorem minimizer_monotone : MinimizerMonotone.{u, v} := by
  intro ι _ H _ _ ω C f lam xs z hω hpos hmono hxs hz hzm t
  have hm : ∀ s, ∀ y ∈ Set.pi Set.univ C, f (avg ω (xs s)) + lam s * (diagDistSq ω (xs s) / 2) ≤
      f (avg ω y) + lam s * (diagDistSq ω y / 2) := fun s => min_form (hxs s).2
  have hstep := reg_path (C := Set.pi Set.univ C) (f := fun y => f (avg ω y))
    (h := fun y => diagDistSq ω y / 2) (hpos t).le (sub_pos.2 (hmono (Nat.lt_succ_self t)))
    (hxs t).1 (hm t) (hxs (t + 1)).1 (by simpa using hm (t + 1))
  have hz0 := reg_path (C := Set.pi Set.univ C) (f := fun y => f (avg ω y))
    (h := fun y => diagDistSq ω y / 2) le_rfl (hpos t) hz
    (fun y hy => by simpa using hzm y hy) (hxs t).1 (by simpa using hm t)
  refine ⟨fun y hy => ?_, hstep.1, hzm _ (hxs t).1, by linarith [hstep.2], by linarith [hz0.2]⟩
  calc f (avg ω (xs t)) ≤ penalized ω f (lam t) (xs t) := le_penalized hω f (hpos t).le _
    _ ≤ penalized ω f (lam t) (fun _ => y) := (hxs t).2 _ fun i _ => Set.mem_iInter.1 hy i
    _ = f y := penalized_const hω f _ y

theorem halfWeights_isWeights : IsWeights halfWeights :=
  ⟨fun _ => by norm_num [halfWeights], by simp [halfWeights]⟩

theorem penalized_half (lam : ℝ) (y : Fin 2 → ℝ) :
    penalized halfWeights (fun s => s ^ 2 / 2) lam y =
      (y 0 + y 1) ^ 2 / 8 + lam * (y 0 - y 1) ^ 2 / 8 := by
  unfold penalized
  rw [diagDistSq_eq halfWeights_isWeights]
  simp only [wnormSq, avg, halfWeights, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  ring

theorem penalty_example : PenaltyExample := by
  intro z hz
  have havg : ∀ lam : ℝ, 0 ≤ lam → avg halfWeights (exampleMin z lam) = lam * z / (1 + lam) := by
    intro lam hlam
    simp only [avg, halfWeights, exampleMin, Fin.sum_univ_two, smul_eq_mul]
    simp
    field_simp
    ring
  refine ⟨fun lam hlam => ?_, ?_⟩
  · have h1 : (0 : ℝ) < 1 + lam := by linarith
    obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = (lam - 1) * z / (1 + lam) := ⟨_, rfl⟩
    have hs : (1 + lam) * s = (lam - 1) * z := by rw [hs_def]; field_simp
    refine ⟨fun i _ => ?_, fun y hy hne => ?_, havg lam hlam, ?_⟩
    · fin_cases i
      · simp [exampleMin, exampleSets]
      · simp only [exampleMin, exampleSets, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          Set.mem_Icc]
        rw [← hs_def]
        constructor
        · nlinarith
        · nlinarith
    · have hy0 : y 0 = z := by simpa [exampleSets] using hy 0 (Set.mem_univ 0)
      have hy1 : y 1 ≠ s := by
        intro h
        apply hne
        funext i
        fin_cases i
        · simp [exampleMin, hy0]
        · simp [exampleMin, h, hs_def]
      rw [penalized_half, penalized_half]
      simp only [exampleMin, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hs_def, hy0]
      have hpos : 0 < (y 1 - s) ^ 2 := by
        have : y 1 - s ≠ 0 := sub_ne_zero.2 hy1
        positivity
      have key : (z + y 1) ^ 2 / 8 + lam * (z - y 1) ^ 2 / 8 -
          ((z + s) ^ 2 / 8 + lam * (z - s) ^ 2 / 8) = (1 + lam) * (y 1 - s) ^ 2 / 8 := by
        linear_combination ((y 1 - s) / 4) * hs
      nlinarith
    · rw [havg lam hlam]
      intro h
      field_simp at h
      linarith
  · have hlim : Tendsto (fun lam : ℝ => z - z / (1 + lam)) atTop (𝓝 (z - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1
        tendsto_id))
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with lam hlam
    rw [havg lam hlam]
    have h1 : (0 : ℝ) < 1 + lam := by linarith
    field_simp
    ring

theorem penalty_limit : PenaltyLimit.{u, v} := by
  intro ι _ H _ _ ω f lam hω hlam
  refine ⟨fun x hx t => ?_, fun x hx => ?_, fun x xs hx hxs => ?_⟩
  · unfold penalized; rw [diagDistSq_of_diag hω hx]; ring
  · have hd := diagDistSq_pos hω hx
    have : Tendsto (fun t => lam t * (diagDistSq ω x / 2)) atTop atTop :=
      hlam.atTop_mul_const (by positivity)
    refine (tendsto_atTop_add_const_left _ (f (avg ω x)) this).congr fun t => ?_
    unfold penalized; ring
  · have hd := diagDistSq_pos hω hx
    have hc : Tendsto (fun t => diagDistSq ω (xs t) / 2) atTop (𝓝 (diagDistSq ω x / 2)) :=
      (((continuous_diagDistSq hω).tendsto x).comp hxs).div_const 2
    refine (hlam.atTop_mul_pos (by positivity) hc).congr fun t => ?_
    ring

/-- Proposition 2.15 for `f` continuous on the Minkowski combination. -/
theorem value_convergence_on {ω : ι → ℝ} {C : ι → Set H} {f : H → ℝ} {lam : ℕ → ℝ}
    {xs : ℕ → ι → H} {xhat : H} (hω : IsWeights ω) (hC : ∀ i, IsCompact (C i))
    (hf : ContinuousOn f (minkowski ω C)) (hlam0 : ∀ t, 0 ≤ lam t) (hlam : Tendsto lam atTop atTop)
    (hxs : ∀ t, xs t ∈ Set.pi Set.univ C ∧
      ∀ y ∈ Set.pi Set.univ C, penalized ω f (lam t) (xs t) ≤ penalized ω f (lam t) y)
    (hxhat : xhat ∈ ⋂ i, C i) (hopt : ∀ y ∈ ⋂ i, C i, f xhat ≤ f y) :
    Tendsto (fun t => penalized ω f (lam t) (xs t)) atTop (𝓝 (f xhat)) := by
  have hcpt : IsCompact (Set.pi Set.univ C) := isCompact_univ_pi hC
  have hupper : ∀ t, penalized ω f (lam t) (xs t) ≤ f xhat := fun t => by
    have := (hxs t).2 (fun _ => xhat) fun i _ => Set.mem_iInter.1 hxhat i
    rwa [penalized_const hω] at this
  -- a lower bound for `f ∘ A` on the product
  obtain ⟨m, hm⟩ := (hcpt.image (continuous_avg ω)).bddBelow_image hf
  have hfm : ∀ y ∈ Set.pi Set.univ C, m ≤ f (avg ω y) := fun y hy => hm ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun t => (hupper t).trans_lt ha⟩
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨φ, hφ, hφa⟩ := extraction_of_frequently_atTop (hne.mono fun t ht => not_lt.1 ht)
  obtain ⟨xbar, hxbar, ψ, hψ, hconv⟩ := hcpt.tendsto_subseq fun n => (hxs (φ n)).1
  set χ := φ ∘ ψ with hχ
  have hχm : StrictMono χ := hφ.comp hψ
  have hlamχ : Tendsto (fun k => lam (χ k)) atTop atTop := hlam.comp hχm.tendsto_atTop
  -- the penalties force the limit onto the diagonal
  have hd : Tendsto (fun k => diagDistSq ω (xs (χ k))) atTop (𝓝 (diagDistSq ω xbar)) :=
    ((continuous_diagDistSq hω).tendsto xbar).comp hconv
  have hbound : ∀ᶠ k in atTop, diagDistSq ω (xs (χ k)) ≤ 2 * (f xhat - m) / lam (χ k) := by
    filter_upwards [hlamχ.eventually_gt_atTop 0] with k hk
    rw [le_div_iff₀ hk]
    have h1 := hupper (χ k)
    have h2 := hfm _ (hxs (χ k)).1
    unfold penalized at h1
    nlinarith
  have hzero : Tendsto (fun k => 2 * (f xhat - m) / lam (χ k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlamχ
  have hle : diagDistSq ω xbar ≤ 0 := le_of_tendsto_of_tendsto hd hzero hbound
  have hdiag : xbar ∈ diagonal ι H :=
    diag_of_diagDistSq hω (le_antisymm hle (diagDistSq_nonneg hω xbar))
  have hmem : avg ω xbar ∈ ⋂ i, C i := Set.mem_iInter.2 fun i => by
    rw [avg_of_diag hω hdiag i]; exact hxbar i (Set.mem_univ i)
  -- continuity of `f` contradicts the level `a`
  have hf' : Tendsto (fun k => f (avg ω (xs (χ k)))) atTop (𝓝 (f (avg ω xbar))) :=
    (hf (avg ω xbar) ⟨xbar, hxbar, rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨((continuous_avg ω).tendsto xbar).comp hconv,
        Eventually.of_forall fun k => ⟨_, (hxs (χ k)).1, rfl⟩⟩)
  have hlev : f (avg ω xbar) ≤ a := by
    refine le_of_tendsto' hf' fun k => ?_
    calc f (avg ω (xs (χ k))) ≤ penalized ω f (lam (χ k)) (xs (χ k)) :=
          le_penalized hω f (hlam0 _) _
      _ ≤ a := hφa (ψ k)
  linarith [hopt _ hmem]

theorem value_convergence : ValueConvergence.{u, v} := by
  intro ι _ H _ _ ω C f lam xs xhat hω hC hf hlam0 hlam hxs hxhat hopt
  exact value_convergence_on hω hC hf.continuousOn hlam0 hlam hxs hxhat hopt

end Proof

end Lemmata.SplitCG
