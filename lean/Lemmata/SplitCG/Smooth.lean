module

public import Lemmata.SplitCG.Values
public import Lemmata.FrankWolfe.Proof.Run

@[expose] public section

/-!
# The penalized function is smooth

`dist²_D` is an exact quadratic: `dist²_D(y) = dist²_D(x) + 2 ∑ ω_i ⟪x^i - Ax, y^i - x^i⟫ +
dist²_D(y - x)` with `0 ≤ dist²_D(y - x) ≤ ‖y - x‖²`, and `‖A(y - x)‖² ≤ ‖y - x‖²`. So `F_λ`
inherits the quadratic upper bound of `f` with constant `L + λ` and, for convex `f`, its
convexity. Also the iterates stay in the product, and Lemma 3.5.
-/

namespace Lemmata.SplitCG

open scoped InnerProductSpace

universe u v

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem avg_sub' (ω : ι → ℝ) (x y : ι → H) :
    avg ω (fun i => y i - x i) = avg ω y - avg ω x := by
  unfold avg; simp only [smul_sub, Finset.sum_sub_distrib]

theorem inner_avg (ω : ι → ℝ) (g : H) (h : ι → H) :
    ⟪g, avg ω h⟫_ℝ = ∑ i, ω i * ⟪g, h i⟫_ℝ := by
  unfold avg; rw [inner_sum]; simp only [inner_smul_right]

theorem norm_avg_sq_le {ω : ι → ℝ} (hω : IsWeights ω) (h : ι → H) :
    ‖avg ω h‖ ^ 2 ≤ wnormSq ω h := by
  have h1 := parallel_axis hω h 0
  simp only [sub_zero] at h1
  have h2 := wnormSq_nonneg (fun i => (hω.1 i).le) (fun i => h i - avg ω h)
  have h3 : wnormSq ω (fun i => h i) = wnormSq ω h := rfl
  linarith

theorem diagDistSq_le_wnormSq {ω : ι → ℝ} (hω : IsWeights ω) (h : ι → H) :
    diagDistSq ω h ≤ wnormSq ω h := by
  have h1 := parallel_axis hω h 0
  simp only [sub_zero] at h1
  have h3 : wnormSq ω (fun i => h i) = wnormSq ω h := rfl
  rw [diagDistSq_eq hω]
  nlinarith [sq_nonneg ‖avg ω h‖]

/-- `dist²_D` is an exact quadratic. -/
theorem diagDistSq_expand {ω : ι → ℝ} (hω : IsWeights ω) (x y : ι → H) :
    diagDistSq ω y = diagDistSq ω x + 2 * ∑ i, ω i * ⟪x i - avg ω x, y i - x i⟫_ℝ +
      diagDistSq ω (fun i => y i - x i) := by
  rw [diagDistSq_eq hω, diagDistSq_eq hω, diagDistSq_eq hω, avg_sub']
  unfold wnormSq
  have hcomp : ∀ i, ω i * ‖y i - avg ω y‖ ^ 2 = ω i * ‖x i - avg ω x‖ ^ 2 +
      2 * (ω i * ⟪x i - avg ω x, y i - x i⟫_ℝ) -
      2 * ⟪ω i • (x i - avg ω x), avg ω y - avg ω x⟫_ℝ +
      ω i * ‖y i - x i - (avg ω y - avg ω x)‖ ^ 2 := by
    intro i
    have : y i - avg ω y = (x i - avg ω x) + (y i - x i - (avg ω y - avg ω x)) := by abel
    rw [this, norm_add_sq_real (x i - avg ω x), real_inner_smul_left, inner_sub_right]; ring
  rw [Finset.sum_congr rfl fun i _ => hcomp i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← sum_inner, sum_smul_sub_avg hω, inner_zero_left]; ring

theorem avg_mem {ω : ι → ℝ} {C : ι → Set H} {x : ι → H} (hx : x ∈ Set.pi Set.univ C) :
    avg ω x ∈ minkowski ω C := ⟨x, hx, rfl⟩

/-- The penalized function is `(L + λ)`-smooth and, for convex `f`, convex. -/
theorem penalized_smooth_aux [CompleteSpace H] {ω : ι → ℝ} {C : ι → Set H} {R : ι → ℝ}
    {f : H → ℝ} {grad : H → H} {L lam : ℝ} {x y : ι → H} (hS : IsSplitSetting ω C R f grad L)
    (hlam : 0 ≤ lam) (hx : x ∈ Set.pi Set.univ C) (hy : y ∈ Set.pi Set.univ C) :
    penalized ω f lam y ≤ penalized ω f lam x +
        ∑ i, ω i * ⟪penGrad ω grad lam x i, y i - x i⟫_ℝ +
          (L + lam) / 2 * wnormSq ω (fun i => y i - x i) ∧
      (ConvexOn ℝ (minkowski ω C) f → penalized ω f lam x +
        ∑ i, ω i * ⟪penGrad ω grad lam x i, y i - x i⟫_ℝ ≤ penalized ω f lam y) := by
  obtain ⟨hω, -, -, -, hL, hgrad, hsm⟩ := hS
  have hAx := avg_mem (ω := ω) hx
  have hAy := avg_mem (ω := ω) hy
  have hfd : fderiv ℝ f (avg ω x) (avg ω y - avg ω x) = ⟪grad (avg ω x), avg ω y - avg ω x⟫_ℝ := by
    rw [(hasGradientAt_iff_hasFDerivAt.1 (hgrad _ hAx)).fderiv]
    exact InnerProductSpace.toDual_apply_apply
  have hlin : ∑ i, ω i * ⟪penGrad ω grad lam x i, y i - x i⟫_ℝ =
      ⟪grad (avg ω x), avg ω y - avg ω x⟫_ℝ +
        lam * ∑ i, ω i * ⟪x i - avg ω x, y i - x i⟫_ℝ := by
    rw [← avg_sub', inner_avg, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold penGrad
    rw [inner_add_left, real_inner_smul_left]; ring
  have hq := diagDistSq_expand hω x y
  have hq0 := diagDistSq_nonneg hω (fun i => y i - x i)
  have hq1 := diagDistSq_le_wnormSq hω (fun i => y i - x i)
  have hA := norm_avg_sq_le hω (fun i => y i - x i)
  rw [avg_sub'] at hA
  refine ⟨?_, fun hconv => ?_⟩
  · have hf := hsm _ hAx _ hAy
    rw [hfd] at hf
    unfold penalized
    rw [hlin, hq]
    nlinarith [mul_le_mul_of_nonneg_left hA hL, mul_le_mul_of_nonneg_left hq1 hlam]
  · have hf := Lemmata.FrankWolfe.convexOn_add_fderiv_le hconv hAx
      (hgrad _ hAx).differentiableAt hAy
    rw [hfd] at hf
    unfold penalized
    rw [hlin, hq]
    nlinarith [mul_nonneg hlam hq0]

theorem run_mem [CompleteSpace H] {ω : ι → ℝ} {C : ι → Set H} {grad : H → H}
    {lam gam : ℕ → ℝ} {x v : ℕ → ι → H} (hC : ∀ i, Convex ℝ (C i))
    (hgam : ∀ t, gam t ∈ Set.Icc (0 : ℝ) 1) (hrun : IsSCGRun ω C grad lam gam x v) :
    ∀ t, x t ∈ Set.pi Set.univ C := by
  intro t
  induction t with
  | zero => exact hrun.1
  | succ t ih =>
    intro i _
    rw [(hrun.2 t i).2.2]
    exact (hC i).add_smul_sub_mem (ih i (Set.mem_univ i)) (hrun.2 t i).1 (hgam t)

/-- Lemma 3.5. -/
theorem gap_bound_aux {ω : ι → ℝ} {C : ι → Set H} {R : ι → ℝ} {grad : H → H} {lam : ℝ}
    {x w : ι → H} (hω : IsWeights ω) (hR : ∀ i, ∀ a ∈ C i, ∀ b ∈ C i, ‖a - b‖ ≤ R i)
    (hlam : 0 ≤ lam) (hx : x ∈ Set.pi Set.univ C)
    (hw : ∀ i, w i ∈ C i ∧
      ∀ z ∈ C i, ⟪penGrad ω grad lam x i, w i⟫_ℝ ≤ ⟪penGrad ω grad lam x i, z⟫_ℝ)
    (v : H) (hv : v ∈ ⋂ i, C i) :
    scgGap ω grad lam x (fun _ => v) = ⟪grad (avg ω x), avg ω x - v⟫_ℝ + lam * diagDistSq ω x ∧
      scgGap ω grad lam x (fun _ => v) ≤ scgGap ω grad lam x w ∧
      -(‖grad (avg ω x)‖ * ∑ i, ω i * R i) ≤ scgGap ω grad lam x (fun _ => v) := by
  have hv' : ∀ i, v ∈ C i := Set.mem_iInter.1 hv
  have heq : scgGap ω grad lam x (fun _ => v) =
      ⟪grad (avg ω x), avg ω x - v⟫_ℝ + lam * diagDistSq ω x := by
    have h1 : avg ω x - v = avg ω (fun i => x i - v) := by
      rw [avg_sub' ω (fun _ => v) x, avg_const hω]
    have h2 : ∑ i, ω i * ⟪x i - avg ω x, x i - v⟫_ℝ = diagDistSq ω x := by
      rw [diagDistSq_eq hω]
      unfold wnormSq
      have hc : ∀ i, ω i * ⟪x i - avg ω x, x i - v⟫_ℝ =
          ω i * ‖x i - avg ω x‖ ^ 2 + ⟪ω i • (x i - avg ω x), avg ω x - v⟫_ℝ := by
        intro i
        have : x i - v = (x i - avg ω x) + (avg ω x - v) := by abel
        rw [this, inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_left]; ring
      rw [Finset.sum_congr rfl fun i _ => hc i, Finset.sum_add_distrib, ← sum_inner,
        sum_smul_sub_avg hω, inner_zero_left, add_zero]
    unfold scgGap penGrad
    rw [h1, inner_avg, ← h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_add_left, real_inner_smul_left]; ring
  refine ⟨heq, ?_, ?_⟩
  · unfold scgGap
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hω.1 i).le
    rw [inner_sub_right, inner_sub_right]
    linarith [(hw i).2 v (hv' i)]
  · rw [heq]
    have hn : ‖avg ω x - v‖ ≤ ∑ i, ω i * R i := by
      have h1 : avg ω x - v = avg ω (fun i => x i - v) := by
        rw [avg_sub' ω (fun _ => v) x, avg_const hω]
      rw [h1]
      calc ‖avg ω (fun i => x i - v)‖ ≤ ∑ i, ‖ω i • (x i - v)‖ := norm_sum_le _ _
        _ ≤ ∑ i, ω i * R i := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, Real.norm_of_nonneg (hω.1 i).le]
          exact mul_le_mul_of_nonneg_left (hR i _ (hx i (Set.mem_univ i)) _ (hv' i)) (hω.1 i).le
    have hcs := neg_abs_le ⟪grad (avg ω x), avg ω x - v⟫_ℝ
    have hab := abs_real_inner_le_norm (grad (avg ω x)) (avg ω x - v)
    have hd := diagDistSq_nonneg hω x
    have : ‖grad (avg ω x)‖ * ‖avg ω x - v‖ ≤ ‖grad (avg ω x)‖ * ∑ i, ω i * R i :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    nlinarith [mul_nonneg hlam hd]

namespace Proof

theorem penalized_smooth : PenalizedSmooth.{u, v} := by
  intro ι _ H _ _ _ ω C R f grad L lam x y hS hlam hx hy
  exact penalized_smooth_aux hS hlam hx hy

theorem gap_bound : GapBound.{u, v} := by
  intro ι _ H _ _ ω C R grad lam x w hω hR hlam hx hw v hv
  exact gap_bound_aux hω hR hlam hx hw v hv

end Proof

end Lemmata.SplitCG
