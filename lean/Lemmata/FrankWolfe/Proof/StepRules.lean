module

public import Lemmata.FrankWolfe.Proof.Run
public import Lemmata.FrankWolfe.Proof.Rate

@[expose] public section

/-!
# Runs with a step-size rule

Short-step runs (`IsShortStepRun`) and runs with exact line search (`IsELSRun`) are Frank–Wolfe
runs, and both the short step and exact line search produce short-step runs: line search does at
least as well as every step size on the segment, and the short step minimizes the smoothness bound
over `[0, 1]`.
-/

namespace Lemmata.FrankWolfe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A short-step run is a Frank–Wolfe run. -/
theorem IsShortStepRun.isFWRun {C : Set E} {f : E → ℝ} {L : NNReal} {x v : ℕ → E} {γ : ℕ → ℝ}
    (h : IsShortStepRun C f L x v γ) : IsFWRun C (fderiv ℝ f) x v γ :=
  ⟨h.1, fun t => ⟨(h.2 t).1, (h.2 t).2.1, (h.2 t).2.2.1, (h.2 t).2.2.2.1⟩⟩

/-- The iterates of a short-step run on a convex set stay in it. -/
theorem IsShortStepRun.mem {C : Set E} {f : E → ℝ} {L : NNReal} {x v : ℕ → E} {γ : ℕ → ℝ}
    (h : IsShortStepRun C f L x v γ) (hC : Convex ℝ C) (t : ℕ) : x t ∈ C :=
  h.isFWRun.mem hC t

/-- The iterates of a run with exact line search on a convex set stay in it. -/
theorem IsELSRun.mem {C : Set E} {f : E → ℝ} {x v : ℕ → E} {γ : ℕ → ℝ}
    (h : IsELSRun C f x v γ) (hC : Convex ℝ C) (t : ℕ) : x t ∈ C :=
  h.1.mem hC t

namespace Proof

universe u

theorem els_run_is_short_step_run : ELSRunIsShortStepRun.{u} := by
  intro E _ _ C f L x v γ hC hsm hrun
  obtain ⟨hfw, hls⟩ := hrun
  refine ⟨hfw.1, fun t => ?_⟩
  obtain ⟨hv, hmin, hγ, hx⟩ := hfw.2 t
  refine ⟨hv, hmin, hγ, hx, fun s hs => ?_⟩
  have hxC := hfw.mem hC t
  have hyC : x t + s • (v t - x t) ∈ C := hC.add_smul_sub_mem hxC hv hs
  have h1 := hls t s hs
  have h2 := hsm (x t) hxC _ hyC
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at h2
  have hlin : fderiv ℝ f (x t) (x t - v t) = -fderiv ℝ f (x t) (v t - x t) := by
    rw [← map_neg, neg_sub]
  rw [hx, hlin]
  linarith

theorem short_step_is_short_step_run : ShortStepIsShortStepRun.{u} := by
  intro E _ _ C f L x v γ hC hsm hL hrun hγ
  refine ⟨hrun.1, fun t => ?_⟩
  obtain ⟨hv, hmin, hγI, hx⟩ := hrun.2 t
  refine ⟨hv, hmin, hγI, hx, fun s hs => ?_⟩
  have hprog := run_progress C f (L : ℝ) x v γ hC hsm hrun t
  rcases eq_or_lt_of_le (norm_nonneg (v t - x t)) with hd0 | hd0
  · have hvx : v t = x t := by rw [← sub_eq_zero, ← norm_eq_zero]; exact hd0.symm
    rw [hx, hvx]
    simp
  · have hL' : (0 : ℝ) < L := hL
    have hLd : 0 < (L : ℝ) * ‖v t - x t‖ ^ 2 := by positivity
    have key := shortStep_model_le (g := fderiv ℝ f (x t) (x t - v t)) hLd hs.2
    rw [← hγ t] at key
    linarith

end Proof

end Lemmata.FrankWolfe
