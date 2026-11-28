module

public import Lemmata.BlockFW.Window
public import Lemmata.FrankWolfeIntro.Cocoercive

@[expose] public section

/-!
# Convergence rates (Lemmas 2.1, 3.1, 3.2, Theorem 3.1, Corollary 2.2)

For nonconvex objectives with an `L`-Lipschitz gradient on `C`, the short step satisfies
`⟪g_t, x_t - x_{t+1}⟫ ≥ L‖x_t - x_{t+1}‖²`, so the descent inequality gives
`f(x_t) - f(x_{t+1}) ≥ ⟪g_t, x_t - x_{t+1}⟫/2`, and twice the decrease pays for `P_t`. For convex
objectives the condition of Fact 2.1 pays for `P_t` once, by the inequality
`⟪a, b⟫ ≤ ‖a‖²/(2M) + M‖b‖²/2` on the active blocks. Lemma 1.4 then bounds the decrease over a
window by a Huber term, and Lemma 1.3, or inverting the Huber perspective, gives the rates.
-/

namespace Lemmata.BlockFW

open scoped InnerProductSpace
open Set

universe u v

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)]

omit [Fintype ι] [DecidableEq ι] in
theorem prodSet_convex {C : ∀ i, Set (E i)} (hC : ∀ i, Convex ℝ (C i)) :
    Convex ℝ (prodSet C) := by
  intro x hx y hy a b ha hb hab i
  show (a • x + b • y) i ∈ C i
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  exact hC i (hx i) (hy i) ha hb hab

omit [Fintype ι] [DecidableEq ι] in
theorem inactive_zero {C : ∀ i, Set (E i)} {grad : PiLp 2 E → PiLp 2 E} {I : ℕ → Finset ι}
    {x v : ℕ → PiLp 2 E} {γ : ℕ → ι → ℝ} (hrun : IsBCFWRun C grad I x v γ) (t : ℕ) {i : ι}
    (hi : i ∉ I t) : (x t - x (t + 1)) i = 0 := by
  rw [PiLp.sub_apply, (hrun.2 t i).2 hi, sub_self]

omit [DecidableEq ι] in
/-- `⟪a, x_t - x_{t+1}⟫` and `‖x_t - x_{t+1}‖²` only see the active blocks. -/
theorem inner_active {C : ∀ i, Set (E i)} {grad : PiLp 2 E → PiLp 2 E} {I : ℕ → Finset ι}
    {x v : ℕ → PiLp 2 E} {γ : ℕ → ι → ℝ} (hrun : IsBCFWRun C grad I x v γ) (t : ℕ)
    (a : PiLp 2 E) : ⟪a, x t - x (t + 1)⟫_ℝ = ∑ i ∈ I t, ⟪a i, x t i - x (t + 1) i⟫_ℝ := by
  rw [PiLp.inner_apply]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [← PiLp.sub_apply, inactive_zero hrun t hi, inner_zero_right]

omit [DecidableEq ι] in
theorem norm_active {C : ∀ i, Set (E i)} {grad : PiLp 2 E → PiLp 2 E} {I : ℕ → Finset ι}
    {x v : ℕ → PiLp 2 E} {γ : ℕ → ι → ℝ} (hrun : IsBCFWRun C grad I x v γ) (t : ℕ) :
    ‖x t - x (t + 1)‖ ^ 2 = ∑ i ∈ I t, ‖x t i - x (t + 1) i‖ ^ 2 := by
  rw [norm_sq_sum]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [← PiLp.sub_apply, inactive_zero hrun t hi, norm_zero]
  ring

omit [∀ i, InnerProductSpace ℝ (E i)] in
theorem norm_split (y : PiLp 2 E) (A : Finset ι) :
    ‖y‖ ^ 2 = ∑ i ∈ A, ‖y i‖ ^ 2 + ∑ i ∈ Aᶜ, ‖y i‖ ^ 2 := by
  rw [norm_sq_sum, ← Finset.sum_add_sum_compl A]

variable [∀ i, CompleteSpace (E i)]

omit [DecidableEq ι] in
/-- The descent inequality on `C` from a gradient that is `L`-Lipschitz on `C`. -/
theorem descent_on {C : ∀ i, Set (E i)} (hC : ∀ i, Convex ℝ (C i)) {f : PiLp 2 E → ℝ}
    {grad : PiLp 2 E → PiLp 2 E} {L : ℝ} (hg : ∀ y ∈ prodSet C, HasGradientAt f (grad y) y)
    (hlip : ∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖grad y - grad z‖ ≤ L * ‖y - z‖)
    {x y : PiLp 2 E} (hx : x ∈ prodSet C) (hy : y ∈ prodSet C) :
    f y ≤ f x + ⟪grad x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  set d := y - x with hd
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, x + s • d ∈ prodSet C :=
    fun s hs => (prodSet_convex hC).add_smul_sub_mem hx hy hs
  set φ : ℝ → ℝ := fun s => f (x + s • d) - f x - s * ⟪grad x, d⟫_ℝ - L / 2 * s ^ 2 * ‖d‖ ^ 2
    with hφ
  have hφ' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ
      (⟪grad (x + s • d), d⟫_ℝ - ⟪grad x, d⟫_ℝ - L * s * ‖d‖ ^ 2) s := by
    intro s hs
    have hline : HasDerivAt (fun r : ℝ => x + r • d) d s := by
      simpa using ((hasDerivAt_id s).smul_const d).const_add x
    have hf := (hasGradientAt_iff_hasFDerivAt.mp (hg _ (hseg s hs))).comp_hasDerivAt s hline
    rw [InnerProductSpace.toDual_apply_apply] at hf
    have h2 : HasDerivAt (fun r : ℝ => r * ⟪grad x, d⟫_ℝ) ⟪grad x, d⟫_ℝ s := by
      simpa using (hasDerivAt_id s).mul_const ⟪grad x, d⟫_ℝ
    have h3 : HasDerivAt (fun r : ℝ => L / 2 * r ^ 2 * ‖d‖ ^ 2) (L * s * ‖d‖ ^ 2) s := by
      have := ((hasDerivAt_pow 2 s).const_mul (L / 2)).mul_const (‖d‖ ^ 2)
      convert this using 1; push_cast; ring
    exact ((hf.sub_const (f x)).sub h2).sub h3
  have hanti : AntitoneOn φ (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun s hs => (hφ' s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hφ' s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hsI := Ioo_subset_Icc_self hs
      rw [(hφ' s hsI).deriv]
      have hs0 : 0 ≤ s := hsI.1
      have h1 : ⟪grad (x + s • d), d⟫_ℝ - ⟪grad x, d⟫_ℝ ≤ ‖grad (x + s • d) - grad x‖ * ‖d‖ := by
        rw [← inner_sub_left]; exact real_inner_le_norm _ _
      have h2 := hlip _ (hseg s hsI) _ hx
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0] at h2
      have h3 : ‖grad (x + s • d) - grad x‖ * ‖d‖ ≤ L * (s * ‖d‖) * ‖d‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      nlinarith
  have := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [hφ, zero_smul, add_zero, sub_self, zero_mul, one_smul, one_mul, mul_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    one_pow] at this
  rw [hd, add_sub_cancel] at this
  linarith

omit [DecidableEq ι] [∀ i, CompleteSpace (E i)] in
/-- Short steps with `M = L`: `L‖x_t - x_{t+1}‖² ≤ ⟪g_t, x_t - x_{t+1}⟫`. -/
theorem short_inner_ge {C : ∀ i, Set (E i)} {grad : PiLp 2 E → PiLp 2 E} {I : ℕ → Finset ι}
    {L : ℝ} {x v : ℕ → PiLp 2 E} (hrun : IsShortRun C grad I (fun _ => L) x v) (hL : 0 < L)
    (t : ℕ) (hx : x t ∈ prodSet C) :
    L * ‖x t - x (t + 1)‖ ^ 2 ≤ ⟪grad (x t), x t - x (t + 1)⟫_ℝ := by
  rw [inner_active hrun t, norm_active hrun t, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨-, -, -, hx1⟩ := (hrun.2 t i).1 hi
  have hG0 := (block_gain (M := fun _ => L) hrun hL hx hi).1
  set g := grad (x t) i
  set d := x t i - v t i with hd
  set G := ⟪g, d⟫_ℝ with hG
  set γ := min 1 (G / (L * ‖d‖ ^ 2)) with hγ
  have hstep : x t i - x (t + 1) i = γ • d := by
    rw [hx1, hd]; simp only [hγ, hG, hd]; module
  rw [hstep, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hγ0 : 0 ≤ γ := le_min zero_le_one (div_nonneg hG0 (by positivity))
  rcases (norm_nonneg d).lt_or_eq with hd0 | hd0
  · have hγle : γ * (L * ‖d‖ ^ 2) ≤ G := by
      have : γ ≤ G / (L * ‖d‖ ^ 2) := min_le_right _ _
      rwa [le_div_iff₀ (by positivity)] at this
    nlinarith
  · have hd' : d = 0 := norm_eq_zero.mp hd0.symm
    rw [← hd0]
    simp [hd']

omit [Fintype ι] [DecidableEq ι] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] in
theorem prodSet_bounded {C : ∀ i, Set (E i)} (hcC : ∀ i, IsCompact (C i)) :
    ∀ i, Bornology.IsBounded (C i) := fun i => (hcC i).isBounded

omit [DecidableEq ι] in
/-- Lemma 3.1. -/
theorem short_step_descent_aux {C : ∀ i, Set (E i)} {f : PiLp 2 E → ℝ}
    {grad : PiLp 2 E → PiLp 2 E} {L : ℝ} {I : ℕ → Finset ι} {x v : ℕ → PiLp 2 E}
    (hC : ∀ i, Convex ℝ (C i)) (hL : 0 < L) (hg : ∀ y ∈ prodSet C, HasGradientAt f (grad y) y)
    (hlip : ∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖grad y - grad z‖ ≤ L * ‖y - z‖)
    (hrun : IsShortRun C grad I (fun _ => L) x v) (t : ℕ) :
    L / 2 * ‖x t - x (t + 1)‖ ^ 2 ≤ ⟪grad (x t), x t - x (t + 1)⟫_ℝ / 2 ∧
      ⟪grad (x t), x t - x (t + 1)⟫_ℝ / 2 ≤ f (x t) - f (x (t + 1)) := by
  have hmem := run_mem hC hrun
  have h1 := short_inner_ge hrun hL t (hmem t)
  have h2 := descent_on hC hg hlip (hmem t) (hmem (t + 1))
  have e1 : ⟪grad (x t), x (t + 1) - x t⟫_ℝ = -⟪grad (x t), x t - x (t + 1)⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have e2 : ‖x (t + 1) - x t‖ = ‖x t - x (t + 1)‖ := norm_sub_rev _ _
  rw [e1, e2] at h2
  constructor <;> linarith

/-- Twice the decrease pays for `P_t` (nonconvex case). -/
theorem two_decrease {C : ∀ i, Set (E i)} {f : PiLp 2 E → ℝ} {grad : PiLp 2 E → PiLp 2 E}
    {L : ℝ} {I : ℕ → Finset ι} {x v : ℕ → PiLp 2 E} (hC : ∀ i, Convex ℝ (C i)) (hL : 0 < L)
    (hg : ∀ y ∈ prodSet C, HasGradientAt f (grad y) y)
    (hlip : ∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖grad y - grad z‖ ≤ L * ‖y - z‖)
    (hrun : IsShortRun C grad I (fun _ => L) x v) (t : ℕ) :
    progress grad I (fun _ => L) x t ≤ 2 * (f (x t) - f (x (t + 1))) := by
  have hmem := run_mem hC hrun
  obtain ⟨h1, h2⟩ := short_step_descent_aux hC hL hg hlip hrun t
  have hdes := descent_on hC hg hlip (hmem t) (hmem (t + 1))
  have e1 : ⟪grad (x t), x (t + 1) - x t⟫_ℝ = -⟪grad (x t), x t - x (t + 1)⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [e1, norm_sub_rev] at hdes
  -- the gradient change on the inactive blocks
  have hgrad : (∑ i ∈ (I t)ᶜ, ‖grad (x t) i - grad (x (t + 1)) i‖ ^ 2) / (2 * L) ≤
      L / 2 * ‖x t - x (t + 1)‖ ^ 2 := by
    have hlp := hlip _ (hmem t) _ (hmem (t + 1))
    have hsq : ‖grad (x t) - grad (x (t + 1))‖ ^ 2 ≤ L ^ 2 * ‖x t - x (t + 1)‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hlp 2
    have hblk : ∑ i ∈ (I t)ᶜ, ‖grad (x t) i - grad (x (t + 1)) i‖ ^ 2 ≤
        ‖grad (x t) - grad (x (t + 1))‖ ^ 2 := by
      rw [norm_split _ (I t)ᶜ]
      have : 0 ≤ ∑ i ∈ (I t)ᶜᶜ, ‖(grad (x t) - grad (x (t + 1))) i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      simp only [PiLp.sub_apply] at this ⊢
      linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold progress
  simp only
  linarith

/-- Lemma 3.2. -/
theorem batch_progress_aux {C : ∀ i, Set (E i)} {f : PiLp 2 E → ℝ}
    {grad : PiLp 2 E → PiLp 2 E} {L D : ℝ} {K : ℕ} {I : ℕ → Finset ι} {x v : ℕ → PiLp 2 E}
    (hC : ∀ i, Convex ℝ (C i)) (hcC : ∀ i, IsCompact (C i)) (hne : ∀ i, (C i).Nonempty)
    (hL : 0 < L) (hD : ∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖y - z‖ ≤ D)
    (hg : ∀ y ∈ prodSet C, HasGradientAt f (grad y) y)
    (hlip : ∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖grad y - grad z‖ ≤ L * ‖y - z‖)
    (hK : IsKActivated I K) (hrun : IsShortRun C grad I (fun _ => L) x v) (t : ℕ) :
    huber (partialGap C (grad (x t)) (x t) Finset.univ + extraGap C grad I K x t)
      (K * L * D ^ 2) / 2 ≤ f (x t) - f (x (t + K)) := by
  have hw := window_bound (M := fun _ => L) hrun hC hcC hne hD (fun _ => hL) hK t
  have hsumM : ∑ k ∈ Finset.range K, (fun _ : ℕ => L) (t + k + 1) * D ^ 2 = K * L * D ^ 2 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hsumM] at hw
  have htele : ∑ k ∈ Finset.range K, (f (x (t + k)) - f (x (t + k + 1))) =
      f (x t) - f (x (t + K)) := by
    have := Finset.sum_range_sub' (fun k => f (x (t + k))) K
    simp only [add_zero, ← add_assoc] at this
    exact this
  have hP : ∑ k ∈ Finset.range K, progress grad I (fun _ => L) x (t + k) ≤
      2 * ∑ k ∈ Finset.range K, (f (x (t + k)) - f (x (t + k + 1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => two_decrease hC hL hg hlip hrun (t + k)
  rw [htele] at hP
  linarith

/-- Inverting the Huber perspective: `ρ(S, b) ≤ y ≤ b/2` gives `S ≤ √(2by)`. -/
theorem huber_inv {S b y : ℝ} (hb : 0 < b) (hS : 0 ≤ S) (hy : y ≤ b / 2)
    (h : huber S b ≤ y) : S ≤ Real.sqrt (2 * b * y) := by
  rw [huber_def, abs_of_nonneg hS] at h
  split_ifs at h with hc
  · -- `S = b` and `y = b/2`
    have hSb : S = b := by linarith
    have hyb : y = b / 2 := by linarith
    rw [hSb, hyb, show 2 * b * (b / 2) = b ^ 2 by ring, Real.sqrt_sq hb.le]
  · apply Real.le_sqrt_of_sq_le
    rw [div_le_iff₀ (by positivity)] at h
    linarith

/-- Theorem 3.1. -/
theorem nonconvex_rate_aux {C : ∀ i, Set (E i)} {f : PiLp 2 E → ℝ}
    {grad : PiLp 2 E → PiLp 2 E} {L D flow : ℝ} {K : ℕ} {I : ℕ → Finset ι}
    {x v : ℕ → PiLp 2 E} (hC : ∀ i, Convex ℝ (C i)) (hcC : ∀ i, IsCompact (C i))
    (hne : ∀ i, (C i).Nonempty) (hL : 0 < L) (hD0 : 0 < D) (hK1 : 1 ≤ K)
    (hD : ∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖y - z‖ ≤ D)
    (hg : ∀ y ∈ prodSet C, HasGradientAt f (grad y) y)
    (hlip : ∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖grad y - grad z‖ ≤ L * ‖y - z‖)
    (hlow : ∀ y ∈ prodSet C, flow ≤ f y) (hK : IsKActivated I K)
    (hrun : IsShortRun C grad I (fun _ => L) x v) (n : ℕ) (hn : 1 ≤ n) :
    (∑ p ∈ Finset.range n, (partialGap C (grad (x (p * K))) (x (p * K)) Finset.univ +
        extraGap C grad I K x (p * K))) / n ≤ 2 * (f (x 0) - flow) / n + K * L * D ^ 2 / 2 ∧
    (4 * (f (x 0) - flow) ≤ n * K * L * D ^ 2 →
      (∑ p ∈ Finset.range n, (partialGap C (grad (x (p * K))) (x (p * K)) Finset.univ +
        extraGap C grad I K x (p * K))) / n ≤
          2 * D * Real.sqrt ((f (x 0) - flow) * K * L / n)) := by
  have hmem := run_mem hC hrun
  have hCb := prodSet_bounded hcC
  set S := ∑ p ∈ Finset.range n, (partialGap C (grad (x (p * K))) (x (p * K)) Finset.univ +
    extraGap C grad I K x (p * K)) with hS
  set H := f (x 0) - flow with hH
  set b := (n : ℝ) * K * L * D ^ 2 with hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hb0 : 0 < b := by positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ =>
    add_nonneg (partialGap_nonneg hCb _ _ (hmem _) _)
      (Finset.sum_nonneg fun k _ => partialGap_nonneg hCb _ _ (hmem _) _)
  -- `ρ(S, b) ≤ 2H`
  have hstep := fun p => batch_progress_aux hC hcC hne hL hD hg hlip hK hrun (p * K)
  have htele : ∑ p ∈ Finset.range n, (f (x (p * K)) - f (x (p * K + K))) =
      f (x 0) - f (x (n * K)) := by
    have := Finset.sum_range_sub' (fun p => f (x (p * K))) n
    simp only [add_mul, one_mul, zero_mul] at this
    exact this
  have hbound : huber S b ≤ 2 * H := by
    have h1 : huber S b ≤ ∑ p ∈ Finset.range n,
        huber (partialGap C (grad (x (p * K))) (x (p * K)) Finset.univ +
          extraGap C grad I K x (p * K)) (K * L * D ^ 2) := by
      have := huber_subadd0 (Finset.range n)
        (fun p => partialGap C (grad (x (p * K))) (x (p * K)) Finset.univ +
          extraGap C grad I K x (p * K)) (fun _ => (K : ℝ) * L * D ^ 2)
        (fun _ _ => by positivity)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      rw [hS, hb, show (n : ℝ) * K * L * D ^ 2 = n * (K * L * D ^ 2) by ring]
      exact this
    have h2 : ∑ p ∈ Finset.range n,
        huber (partialGap C (grad (x (p * K))) (x (p * K)) Finset.univ +
          extraGap C grad I K x (p * K)) (K * L * D ^ 2) ≤
        2 * ∑ p ∈ Finset.range n, (f (x (p * K)) - f (x (p * K + K))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => by linarith [hstep p]
    have h3 : f (x 0) - f (x (n * K)) ≤ H := by
      have := hlow _ (hmem (n * K)); rw [hH]; linarith
    rw [htele] at h2
    linarith
  constructor
  · have := huber_tangent hb0 S
    rw [div_le_iff₀ hn']
    have e : (2 * H / n + K * L * D ^ 2 / 2) * n = 2 * H + b / 2 := by
      rw [hb]; field_simp
    rw [e]
    linarith
  · intro h4
    have hy : 2 * H ≤ b / 2 := by rw [hb]; linarith
    have hSle := huber_inv hb0 hS0 hy hbound
    have hH0 : 0 ≤ H := by
      have := hlow _ (hmem 0); rw [hH]; linarith
    have e : Real.sqrt (2 * b * (2 * H)) / n = 2 * D * Real.sqrt (H * K * L / n) := by
      have hsq : 2 * b * (2 * H) = (2 * D * n) ^ 2 * (H * K * L / n) := by
        rw [hb]; field_simp
      rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      field_simp
    rw [← e]
    exact div_le_div_of_nonneg_right hSle hn'.le

/-- Lemma 2.1. -/
theorem convex_progress_aux {C : ∀ i, Set (E i)} {f : PiLp 2 E → ℝ}
    {grad : PiLp 2 E → PiLp 2 E} {D : ℝ} {K : ℕ} {I : ℕ → Finset ι} {M : ℕ → ℝ}
    {x v : ℕ → PiLp 2 E} {xstar : PiLp 2 E} (hC : ∀ i, Convex ℝ (C i))
    (hcC : ∀ i, IsCompact (C i)) (hne : ∀ i, (C i).Nonempty)
    (hD : ∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖y - z‖ ≤ D) (hconv : ConvexOn ℝ (prodSet C) f)
    (hg : ∀ y ∈ prodSet C, HasGradientAt f (grad y) y) (hxs : xstar ∈ prodSet C)
    (hopt : ∀ y ∈ prodSet C, f xstar ≤ f y) (hM : ∀ t, 0 < M t) (hK : IsKActivated I K)
    (hrun : IsShortRun C grad I M x v)
    (hexit : ∀ t, ‖grad (x t) - grad (x (t + 1))‖ ^ 2 / (2 * M (t + 1)) ≤
      f (x t) - f (x (t + 1)) - ⟪grad (x (t + 1)), x t - x (t + 1)⟫_ℝ) :
    (∀ t, f (x (t + 1)) ≤ f (x t)) ∧ ∀ t,
      huber (f (x t) - f xstar + extraGap C grad I K x t)
        (∑ k ∈ Finset.range K, M (t + k + 1) * D ^ 2) ≤ f (x t) - f (x (t + K)) := by
  have hmem := run_mem hC hrun
  have hCb := prodSet_bounded hcC
  -- one step pays for `P_t`
  have hpay : ∀ t, progress grad I M x t ≤ f (x t) - f (x (t + 1)) := by
    intro t
    set m := M (t + 1)
    have hm := hM (t + 1)
    have hex := hexit t
    rw [norm_split (grad (x t) - grad (x (t + 1))) (I t)] at hex
    simp only [PiLp.sub_apply] at hex
    have hamgm : ⟪grad (x t), x t - x (t + 1)⟫_ℝ - ⟪grad (x (t + 1)), x t - x (t + 1)⟫_ℝ ≤
        (∑ i ∈ I t, ‖grad (x t) i - grad (x (t + 1)) i‖ ^ 2) / (2 * m) +
          m / 2 * ‖x t - x (t + 1)‖ ^ 2 := by
      rw [← inner_sub_left, inner_active hrun t, norm_active hrun t, Finset.mul_sum,
        Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [PiLp.sub_apply]
      have h1 := real_inner_le_norm (grad (x t) i - grad (x (t + 1)) i) (x t i - x (t + 1) i)
      have h2 : ‖grad (x t) i - grad (x (t + 1)) i‖ * ‖x t i - x (t + 1) i‖ ≤
          ‖grad (x t) i - grad (x (t + 1)) i‖ ^ 2 / (2 * m) +
            m / 2 * ‖x t i - x (t + 1) i‖ ^ 2 := by
        rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (‖grad (x t) i - grad (x (t + 1)) i‖ - m * ‖x t i - x (t + 1) i‖)]
      linarith
    unfold progress
    rw [add_div] at hex
    linarith
  have hdec : ∀ t, f (x (t + 1)) ≤ f (x t) := by
    intro t
    have hb := step_bound hrun hCb hD (hM (t + 1)) (hmem t) ∅ (Finset.disjoint_empty_left _)
      (fun i => (hne i).some) (fun i hi => absurd hi (Finset.notMem_empty i))
    have := huber_nonneg' (mul_nonneg (hM (t + 1)).le (sq_nonneg D))
      |partialGap C (grad (x t)) (x t) (I t) + ∑ i ∈ (∅ : Finset ι),
        ⟪grad (x t) i - grad (x (t + 1)) i, x t i - (hne i).some⟫_ℝ|
    linarith [hpay t]
  refine ⟨hdec, fun t => ?_⟩
  have hw := window_bound hrun hC hcC hne hD hM hK t
  have htele : ∑ k ∈ Finset.range K, (f (x (t + k)) - f (x (t + k + 1))) =
      f (x t) - f (x (t + K)) := by
    have := Finset.sum_range_sub' (fun k => f (x (t + k))) K
    simp only [add_zero, ← add_assoc] at this
    exact this
  have hP : ∑ k ∈ Finset.range K, progress grad I M x (t + k) ≤ f (x t) - f (x (t + K)) := by
    rw [← htele]; exact Finset.sum_le_sum fun k _ => hpay (t + k)
  -- the primal gap is at most the Frank–Wolfe gap
  have hgap := (partial_gap_bound_aux hCb hconv (hmem t) (hg _ (hmem t)) Finset.univ).2 xstar hxs
    (fun i hi => absurd (Finset.mem_univ i) hi)
  have hA0 : 0 ≤ extraGap C grad I K x t :=
    Finset.sum_nonneg fun k _ => partialGap_nonneg hCb _ _ (hmem _) _
  have hf0 : 0 ≤ f (x t) - f xstar := by have := hopt _ (hmem t); linarith
  have hmono : huber (f (x t) - f xstar + extraGap C grad I K x t)
      (∑ k ∈ Finset.range K, M (t + k + 1) * D ^ 2) ≤
      huber (partialGap C (grad (x t)) (x t) Finset.univ + extraGap C grad I K x t)
        (∑ k ∈ Finset.range K, M (t + k + 1) * D ^ 2) := by
    apply huber_mono' (Finset.sum_nonneg fun k _ => mul_nonneg (hM _).le (sq_nonneg _))
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  linarith

omit [DecidableEq ι] in
/-- Fact 2.1 for a convex function with an `L`-Lipschitz gradient. -/
theorem exit_of_smooth {f : PiLp 2 E → ℝ} {grad : PiLp 2 E → PiLp 2 E} {L : ℝ} (hL : 0 < L)
    (hconv : ConvexOn ℝ Set.univ f) (hg : ∀ y, HasGradientAt f (grad y) y)
    (hlip : ∀ y z, ‖grad y - grad z‖ ≤ L * ‖y - z‖) (y z : PiLp 2 E) :
    ‖grad y - grad z‖ ^ 2 / (2 * L) ≤ f y - f z - ⟪grad z, y - z⟫_ℝ := by
  have hfd : ∀ w, fderiv ℝ f w = InnerProductSpace.toDual ℝ (PiLp 2 E) (grad w) :=
    fun w => (hasGradientAt_iff_hasFDerivAt.mp (hg w)).fderiv
  have hsm : Lemmata.FrankWolfe.IsSmooth f ⟨L, hL.le⟩ := by
    refine ⟨fun w => (hg w).differentiableAt, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, hfd, hfd, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hlip a b
  have h := Lemmata.FrankWolfeIntro.Proof.cocoercive hconv hsm hL z y
  rw [hfd, hfd, ← map_sub, LinearIsometryEquiv.norm_map, InnerProductSpace.toDual_apply_apply]
    at h
  change ‖grad y - grad z‖ ^ 2 ≤ 2 * L * (f y - f z - ⟪grad z, y - z⟫_ℝ) at h
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Corollary 2.2. -/
theorem short_step_convex_rate_aux {C : ∀ i, Set (E i)} {f : PiLp 2 E → ℝ}
    {grad : PiLp 2 E → PiLp 2 E} {L D : ℝ} {K : ℕ} {I : ℕ → Finset ι} {x v : ℕ → PiLp 2 E}
    {xstar : PiLp 2 E} (hC : ∀ i, Convex ℝ (C i)) (hcC : ∀ i, IsCompact (C i))
    (hne : ∀ i, (C i).Nonempty) (hL : 0 < L) (hD0 : 0 < D) (hK1 : 1 ≤ K)
    (hD : ∀ y ∈ prodSet C, ∀ z ∈ prodSet C, ‖y - z‖ ≤ D) (hconv : ConvexOn ℝ Set.univ f)
    (hg : ∀ y, HasGradientAt f (grad y) y) (hlip : ∀ y z, ‖grad y - grad z‖ ≤ L * ‖y - z‖)
    (hxs : xstar ∈ prodSet C) (hopt : ∀ y ∈ prodSet C, f xstar ≤ f y) (hK : IsKActivated I K)
    (hrun : IsShortRun C grad I (fun _ => L) x v) :
    f (x K) - f xstar ≤ K * L * D ^ 2 / 2 - extraGap C grad I K x 0 ∧
      ∀ n : ℕ, 2 ≤ n → f (x (n * K)) - f xstar ≤ 2 * (K * L * D ^ 2) /
        ((n : ℝ) - 1 + 2 * (K * L * D ^ 2) / (f (x K) - f xstar) +
          ∑ p ∈ Finset.Ico 1 n, (2 * extraGap C grad I K x (p * K) / (f (x K) - f xstar) +
            (extraGap C grad I K x (p * K) / (f (x K) - f xstar)) ^ 2)) := by
  have hmem := run_mem hC hrun
  have hCb := prodSet_bounded hcC
  have hconvC : ConvexOn ℝ (prodSet C) f := hconv.subset (Set.subset_univ _) (prodSet_convex hC)
  obtain ⟨-, hwin⟩ := convex_progress_aux (M := fun _ => L) hC hcC hne hD hconvC
    (fun y _ => hg y) hxs hopt (fun _ => hL) hK hrun
    (fun t => exit_of_smooth hL hconv hg hlip _ _)
  set b := (K : ℝ) * L * D ^ 2 with hb
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hb0 : 0 < b := by positivity
  have hsumM : ∀ t, ∑ k ∈ Finset.range K, (fun _ : ℕ => L) (t + k + 1) * D ^ 2 = b := by
    intro t; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rw [hb]; ring
  set h : ℕ → ℝ := fun p => f (x (p * K)) - f xstar with hh
  set a : ℕ → ℝ := fun p => extraGap C grad I K x (p * K) with ha
  have hrec : ∀ p, huber (h p + a p) b ≤ h p - h (p + 1) := by
    intro p
    have := hwin (p * K)
    rw [hsumM (p * K)] at this
    simp only [hh, ha, add_mul, one_mul]
    linarith
  have hh0 : ∀ p, 0 ≤ h p := fun p => by
    simp only [hh]; linarith [hopt _ (hmem (p * K))]
  have ha0 : ∀ p, 0 ≤ a p := fun p =>
    Finset.sum_nonneg fun k _ => partialGap_nonneg hCb _ _ (hmem _) _
  obtain ⟨-, h1, hn⟩ := huber_recursion_aux hb0 hh0 ha0 hrec
  have hh1 : h 1 = f (x K) - f xstar := by simp only [hh, one_mul]
  refine ⟨?_, fun n hn2 => ?_⟩
  · have : a 0 = extraGap C grad I K x 0 := by simp only [ha, zero_mul]
    rw [← hh1, ← this]
    exact h1
  · have := hn n hn2
    rw [hh1] at this
    exact this

namespace Proof

theorem short_step_descent : ShortStepDescent.{u, v} := by
  intro ι _ E _ _ _ C f grad L I x v hC hL hg hlip hrun t
  exact short_step_descent_aux hC hL hg hlip hrun t

theorem batch_progress : BatchProgress.{u, v} := by
  intro ι _ _ E _ _ _ C f grad L D K I x v hC hcC hne hL hD hg hlip hK hrun t
  exact batch_progress_aux hC hcC hne hL hD hg hlip hK hrun t

theorem nonconvex_rate : NonconvexRate.{u, v} := by
  intro ι _ _ E _ _ _ C f grad L D flow K I x v hC hcC hne hL hD0 hK1 hD hg hlip hlow hK hrun n hn
  exact nonconvex_rate_aux hC hcC hne hL hD0 hK1 hD hg hlip hlow hK hrun n hn

theorem convex_progress : ConvexProgress.{u, v} := by
  intro ι _ _ E _ _ _ C f grad D K I M x v xstar hC hcC hne hD hconv hg hxs hopt hM hK hrun hexit
  exact convex_progress_aux hC hcC hne hD hconv hg hxs hopt hM hK hrun hexit

theorem short_step_convex_rate : ShortStepConvexRate.{u, v} := by
  intro ι _ _ E _ _ _ C f grad L D K I x v xstar hC hcC hne hL hD0 hK1 hD hconv hg hlip hxs hopt
    hK hrun
  exact short_step_convex_rate_aux hC hcC hne hL hD0 hK1 hD hconv hg hlip hxs hopt hK hrun

end Proof

end Lemmata.BlockFW
