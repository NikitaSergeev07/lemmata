module

public import Lemmata.FWCurvatureLB.UC
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# The model problem, short steps and confinement (Proposition 3)

The objective `f(x) = ‖x - e₁‖²` has derivative `2⟨x - e₁, ·⟩`, so it is `2`-smooth, and the
identity `‖a X + b Y‖² = a‖X‖² + b‖Y‖² - a b ‖X - Y‖²` for `a + b = 1` makes it `2`-strongly
convex. On a segment it is the quadratic `f(x) + s f'(x)(v - x) + s² ‖v - x‖²`, whose minimizer
over `[0, 1]` is the short step. Away from `e₁` the atom is the unique vertex of Lemma 6, which has
the support of the gradient; at `e₁` exact line search does not move.
-/

namespace Lemmata.FWCurvatureLB

open Lemmata.FrankWolfe

variable {n : ℕ}

theorem hasFDerivAt_projObj (x : EuclideanSpace ℝ (Fin (n + 2))) :
    HasFDerivAt (projObj n) ((2 : ℝ) • innerSL ℝ (x - e1 n)) x := by
  have h := ((hasFDerivAt_id x).sub_const (e1 n)).norm_sq
  have e : (2 • (innerSL ℝ (id x - e1 n)).comp (ContinuousLinearMap.id ℝ _) :
      EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ) = (2 : ℝ) • innerSL ℝ (x - e1 n) := by
    ext y
    simp
  rw [e] at h
  exact h

theorem fderiv_projObj (x : EuclideanSpace ℝ (Fin (n + 2))) :
    fderiv ℝ (projObj n) x = (2 : ℝ) • innerSL ℝ (x - e1 n) :=
  (hasFDerivAt_projObj x).fderiv

theorem fderiv_projObj_apply (x y : EuclideanSpace ℝ (Fin (n + 2))) :
    fderiv ℝ (projObj n) x y = 2 * inner ℝ (x - e1 n) y := by
  rw [fderiv_projObj]
  simp [inner_sub_left]

/-- `f` on a segment. -/
theorem projObj_segment (x v : EuclideanSpace ℝ (Fin (n + 2))) (s : ℝ) :
    projObj n (x + s • (v - x)) =
      projObj n x + s * fderiv ℝ (projObj n) x (v - x) + s ^ 2 * ‖v - x‖ ^ 2 := by
  rw [fderiv_projObj_apply]
  unfold projObj
  rw [show x + s • (v - x) - e1 n = (x - e1 n) + s • (v - x) by abel, norm_add_sq_real,
    norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem e1_apply (i : Fin (n + 2)) : e1 n i = if i = 0 then 1 else 0 := by
  simp [e1, PiLp.single_apply]

theorem e2_apply (i : Fin (n + 2)) : e2 n i = if i = 1 then 1 else 0 := by
  simp [e2, PiLp.single_apply]

theorem e1_mem_lpBall {p : ℝ} (hp : 0 < p) : e1 n ∈ lpBall p (n + 2) := by
  show ∑ i, |e1 n i| ^ p ≤ 1
  rw [Finset.sum_eq_single (0 : Fin (n + 2))]
  · simp [e1_apply]
  · intro i _ hi
    simp [e1_apply, hi, Real.zero_rpow hp.ne']
  · simp

theorem e1_mem_span12 : e1 n ∈ span12 n := by
  intro i hi
  rw [e1_apply]
  have : i ≠ 0 := by
    intro h
    rw [h] at hi
    simp at hi
  simp [this]

namespace Proof

theorem model_problem : ModelProblem := by
  intro n p hp
  refine ⟨⟨fun x => (hasFDerivAt_projObj x).differentiableAt, ?_⟩, ?_, ?_⟩
  · -- the derivative is `2`-Lipschitz
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [fderiv_projObj, fderiv_projObj, dist_eq_norm, ← smul_sub, ← map_sub,
      show x - e1 n - (y - e1 n) = x - y by abel, norm_smul, innerSL_apply_norm, dist_eq_norm]
    norm_num
  · -- strong convexity
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have e : a • x + b • y - e1 n = a • (x - e1 n) + b • (y - e1 n) := by
      rw [smul_sub, smul_sub]
      have : e1 n = (a + b) • e1 n := by rw [hab, one_smul]
      conv_lhs => rw [this]
      rw [add_smul]
      abel
    have exy : x - y = (x - e1 n) - (y - e1 n) := by abel
    set X := x - e1 n
    set Y := y - e1 n
    show ‖a • x + b • y - e1 n‖ ^ 2 ≤ a • ‖X‖ ^ 2 + b • ‖Y‖ ^ 2 - a * b * (2 / 2 * ‖x - y‖ ^ 2)
    have h1 : ‖a • X + b • Y‖ ^ 2 = a ^ 2 * ‖X‖ ^ 2 + 2 * (a * b) * inner ℝ X Y +
        b ^ 2 * ‖Y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    rw [e, exy, h1, norm_sub_sq_real X Y, smul_eq_mul, smul_eq_mul, show b = 1 - a by linarith]
    apply le_of_eq
    ring
  · -- the minimizer
    have hp0 : 0 < p := by linarith
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hmin⟩
      have h := hmin (e1 n) (e1_mem_lpBall hp0)
      have h0 : projObj n (e1 n) = 0 := by simp [projObj]
      rw [h0] at h
      have : ‖x - e1 n‖ ^ 2 = 0 := le_antisymm h (sq_nonneg _)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    · rintro rfl
      exact ⟨e1_mem_lpBall hp0, fun y _ => by simp [projObj]⟩

theorem short_step_exact : ShortStepExact := by
  intro n x v hxv hG
  set G := fderiv ℝ (projObj n) x (x - v) with hGdef
  set N := ‖x - v‖ ^ 2 with hNdef
  have hN : 0 < N := by
    have : 0 < ‖x - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxv)
    positivity
  have hvx : fderiv ℝ (projObj n) x (v - x) = -G := by
    rw [hGdef, ← map_neg, neg_sub]
  have hnorm : ‖v - x‖ ^ 2 = N := by rw [hNdef, norm_sub_rev]
  have hφ : ∀ s, projObj n (x + s • (v - x)) = projObj n x - s * G + s ^ 2 * N := by
    intro s
    rw [projObj_segment, hvx, hnorm]
    ring
  set γ := min 1 (G / (2 * N)) with hγ
  have hγ0 : 0 ≤ γ := le_min zero_le_one (by positivity)
  -- `φ(s) - φ(γ) = N (s - γ)² + (s - γ)(2γN - G)`, and the second term is nonnegative on `[0, 1]`
  have hdiff : ∀ s, projObj n (x + s • (v - x)) - projObj n (x + γ • (v - x)) =
      N * (s - γ) ^ 2 + (s - γ) * (2 * γ * N - G) := by
    intro s
    rw [hφ, hφ]
    ring
  have hcross : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (s - γ) * (2 * γ * N - G) := by
    intro s hs
    rcases le_total (G / (2 * N)) 1 with h | h
    · have : γ = G / (2 * N) := min_eq_right h
      rw [this, show 2 * (G / (2 * N)) * N - G = 0 by field_simp; ring, mul_zero]
    · have : γ = 1 := min_eq_left h
      rw [this]
      have h2 : 2 * N ≤ G := by
        rw [le_div_iff₀ (by positivity)] at h
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hs.2]) (by linarith)
  refine ⟨fun s hs => ?_, fun s hs hle => ?_⟩
  · have := hdiff s
    have := hcross s hs
    nlinarith [sq_nonneg (s - γ)]
  · have h1 := hdiff s
    have h2 := hcross s hs
    have h3 : N * (s - γ) ^ 2 ≤ 0 := by nlinarith
    have h4 : (s - γ) ^ 2 = 0 := le_antisymm (by
      by_contra hc
      push Not at hc
      have := mul_pos hN hc
      linarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h4
    linarith

theorem confinement : Confinement := by
  intro n p hp x v γ hrun hx0 t
  obtain ⟨⟨-, hstep⟩, hels⟩ := hrun
  induction t with
  | zero => exact hx0
  | succ t ih =>
    obtain ⟨hvC, hlmo, -, hupd⟩ := hstep t
    by_cases he : x t = e1 n
    · -- at `e₁`, exact line search does not move
      have h := hels t 0 ⟨le_rfl, zero_le_one⟩
      rw [zero_smul, add_zero, he] at h
      have h0 : projObj n (e1 n) = 0 := by simp [projObj]
      rw [h0] at h
      have hz : ‖e1 n + γ t • (v t - e1 n) - e1 n‖ ^ 2 = 0 := le_antisymm h (sq_nonneg _)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz
      have hzero : e1 n + γ t • (v t - e1 n) = e1 n := sub_eq_zero.mp (norm_eq_zero.mp this)
      rw [hupd, he, hzero]
      exact e1_mem_span12
    · -- away from `e₁`, the atom is the vertex of Lemma 6
      set g : EuclideanSpace ℝ (Fin (n + 2)) := (2 : ℝ) • (x t - e1 n) with hg
      have hg0 : g ≠ 0 := by
        rw [hg]
        exact smul_ne_zero (by norm_num) (sub_ne_zero.mpr he)
      have hfd : ∀ y, fderiv ℝ (projObj n) (x t) y = inner ℝ g y := by
        intro y
        rw [fderiv_projObj_apply, hg, real_inner_smul_left]
      obtain ⟨hmem, -, -, huniq⟩ := lmo_closed_form (n + 2) p hp g hg0
      have hv : v t = lmoVertex p g := by
        apply huniq (v t) hvC
        have := hlmo (lmoVertex p g) hmem
        rwa [hfd, hfd] at this
      intro i hi
      have hgi : g i = 0 := by
        rw [hg, PiLp.smul_apply, PiLp.sub_apply, ih i hi, e1_apply]
        have : i ≠ 0 := by
          intro h
          rw [h] at hi
          simp at hi
        simp [this]
      have hvi : v t i = 0 := by
        rw [hv]
        simp [lmoVertex, PiLp.toLp_apply, hgi]
      rw [hupd, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, ih i hi, hvi]
      simp

end Proof

end Lemmata.FWCurvatureLB
