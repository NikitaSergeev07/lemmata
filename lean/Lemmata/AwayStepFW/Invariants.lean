module

public import Lemmata.AwayStepFW.Defs
public import Lemmata.FrankWolfe.Polytope.ActiveSet

@[expose] public section

/-!
# Invariants of away-step Frank–Wolfe

Along a run, the state `(x_t, S_t, λ_t)` is a weighted active set in the sense of the core
(`IsWeightedState`): the active set lies in `V`, the weights are nonnegative, vanish outside the
active set, sum to `1`, and represent the iterate. Both branches of an away-step Frank–Wolfe step
are steps on weights that the core provides.
-/

namespace Lemmata.AwayStepFW

open Lemmata.FrankWolfe

namespace Proof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An away-step Frank–Wolfe step keeps the weighted active set. -/
theorem afw_step_inv {V : Finset E} {L : ℝ} (hL : 0 ≤ L) {g : StrongDual ℝ E} {x : E}
    {S : Finset E} {lam : E → ℝ} (h : IsWeightedState V x S lam) {v a : E} (hvV : v ∈ V)
    (hv : ∀ w ∈ V, g v ≤ g w) (ha : a ∈ S) (haS : ∀ w ∈ S, g w ≤ g a) {x' : E} {S' : Finset E}
    {lam' : E → ℝ} (hstep : IsAFWStep L g x S lam v a x' S' lam') :
    IsWeightedState V x' S' lam' := by
  classical
  unfold IsAFWStep at hstep
  split_ifs at hstep with hfw
  · dsimp only at hstep
    obtain ⟨hx', hlam', hS'⟩ := hstep
    have hg0 : 0 ≤ g (x - v) := by rw [map_sub]; linarith [h.le_apply g hv]
    rw [hx', hlam', hS']
    exact h.fw_step hvV ⟨le_min (div_nonneg hg0 (by positivity)) zero_le_one, min_le_right _ _⟩
  · dsimp only at hstep
    obtain ⟨hx', hlam', hS'⟩ := hstep
    have hlt := h.lam_lt_one g hv ha hfw
    have hga : 0 ≤ g (a - x) := by rw [map_sub]; linarith [h.apply_le g haS]
    have hmax0 : 0 ≤ lam a / (1 - lam a) := div_nonneg (h.nonneg a) (by linarith)
    rw [hx', hlam', hS']
    exact h.away_step ha hlt ⟨le_min (div_nonneg hga (by positivity)) hmax0, min_le_right _ _⟩

theorem run_inv {V : Finset E} {f : E → ℝ} {L : ℝ} (hL : 0 ≤ L) {x : ℕ → E} {S : ℕ → Finset E}
    {lam : ℕ → E → ℝ} (h : IsAFWRun V f L x S lam) :
    ∀ t, IsWeightedState V (x t) (S t) (lam t) := by
  obtain ⟨hx0, hS0, hlam0, hsteps⟩ := h
  intro t
  induction t with
  | zero => rw [hS0, hlam0]; exact isWeightedState_singleton hx0
  | succ t ih =>
    obtain ⟨v, hvV, hv, a, ha, haS, hstep⟩ := hsteps t
    exact afw_step_inv hL ih hvV hv ha haS hstep

end Proof

end Lemmata.AwayStepFW
