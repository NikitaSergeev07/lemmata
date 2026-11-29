module

public import Lemmata.NesterovExactRate.NAGRelativeKernelResponse

@[expose] public section

namespace Lemmata.NesterovExactRate

/-! The frozen forward recursion is the unique causal inverse on all forcing
signals. Only past feedback values enter each linear step; no L2 premise is used. -/
noncomputable section
open scoped BigOperators
namespace NAGRelative
open FocusedUpper SignalAnalysis

theorem centered_gradient_current {κ : ℝ} (a : Instance κ) (q : ℝ)
    (u v : Seq a.d) (n : ℕ) (h : u n = v n) :
    centeredScaledGradient a q u n = centeredScaledGradient a q v n := by
  unfold centeredScaledGradient
  rw [h]

theorem solver_prefix_preserves_past (s q : ℝ) (a : Instance (s^2)) (tau : ℝ)
    (e : Seq a.d × Seq a.d) (N n : ℕ) (hn : n < N) :
    (solverPrefix s q a tau e (N+1)).1 n = (solverPrefix s q a tau e N).1 n ∧
    (solverPrefix s q a tau e (N+1)).2 n = (solverPrefix s q a tau e N).2 n := by
  simp only [solverPrefix, Function.update_of_ne hn.ne, and_self]

theorem solver_prefix_current (s q : ℝ) (a : Instance (s^2)) (tau : ℝ)
    (e : Seq a.d × Seq a.d) (n : ℕ) :
    (solverPrefix s q a tau e (n+1)).1 n =
      (fun i ↦ e.1 n i+∑ k ∈ Finset.range n,
        impulse s q (n-k)*(solverPrefix s q a tau e n).2 k i) ∧
    (solverPrefix s q a tau e (n+1)).2 n =
      (fun i ↦ e.2 n i+tau*centeredScaledGradient a q
        (solverPrefix s q a tau e (n+1)).1 n i) := by
  simp only [solverPrefix, Function.update_self, and_self]

theorem solver_prefix_agrees_final (s q : ℝ) (a : Instance (s^2)) (tau : ℝ)
    (e : Seq a.d × Seq a.d) (N : ℕ) : ∀ n < N,
    (solverPrefix s q a tau e N).1 n = (forcedSolve s q a tau e).1 n ∧
    (solverPrefix s q a tau e N).2 n = (forcedSolve s q a tau e).2 n := by
  induction N with
  | zero => intro n hn; omega
  | succ N ih =>
    intro n hn
    by_cases he : n = N
    · subst n
      exact ⟨rfl, rfl⟩
    · have hn' : n < N := by omega
      have hp := solver_prefix_preserves_past s q a tau e N n hn'
      exact ⟨hp.1.trans (ih n hn').1, hp.2.trans (ih n hn').2⟩

theorem solver_prefix_forcing_congr (s q : ℝ) (a : Instance (s^2)) (tau : ℝ)
    (e f : Seq a.d × Seq a.d) (N : ℕ)
    (h : ∀ n < N, e.1 n = f.1 n ∧ e.2 n = f.2 n) :
    solverPrefix s q a tau e N = solverPrefix s q a tau f N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hp := ih (fun n hn ↦ h n (by omega))
    have hn := h N (Nat.lt_succ_self N)
    simp only [solverPrefix]
    rw [hp, hn.1, hn.2]

theorem forced_solve_causal (s q : ℝ) (a : Instance (s^2)) (tau : ℝ) :
    PairCausal (forcedSolve s q a tau) := by
  intro e f n h
  have hp := solver_prefix_forcing_congr s q a tau e f (n+1)
    (fun k hk ↦ h k (by omega))
  dsimp only [forcedSolve]
  rw [hp]
  exact ⟨rfl, rfl⟩

theorem forced_solve_feedback (s q : ℝ) (G : StableRationalKernel)
    (hG : KernelMatches s q G) (a : Instance (s^2)) (tau : ℝ)
    (e : Seq a.d × Seq a.d) :
    Feedback G (scaled tau (centeredScaledGradient a q)) e (forcedSolve s q a tau e) := by
  constructor
  · intro n i
    calc
      (forcedSolve s q a tau e).1 n i = e.1 n i+∑ k ∈ Finset.range n,
          impulse s q (n-k)*(solverPrefix s q a tau e n).2 k i :=
        congrArg (fun v : Vector a.d ↦ v i) (solver_prefix_current s q a tau e n).1
      _ = e.1 n i+∑ k ∈ Finset.range n, impulse s q (n-k)*(forcedSolve s q a tau e).2 k i := by
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        rw [(solver_prefix_agrees_final s q a tau e n k (Finset.mem_range.mp hk)).2]
      _ = response G (forcedSolve s q a tau e).2 n i+e.1 n i := by
        rw [matching_response_past s q G hG]
        ring
  · intro n i
    have h := congrArg (fun v : Vector a.d ↦ v i) (solver_prefix_current s q a tau e n).2
    have hg := centered_gradient_current a q (solverPrefix s q a tau e (n+1)).1
      (forcedSolve s q a tau e).1 n rfl
    rw [hg] at h
    change (solverPrefix s q a tau e (n+1)).2 n i = _
    change _ = tau*centeredScaledGradient a q (forcedSolve s q a tau e).1 n i+e.2 n i
    linarith only [h]

theorem forced_solve_unique (s q : ℝ) (G : StableRationalKernel)
    (hG : KernelMatches s q G) (a : Instance (s^2)) (tau : ℝ)
    (e internal : Seq a.d × Seq a.d)
    (hi : Feedback G (scaled tau (centeredScaledGradient a q)) e internal) :
    internal = forcedSolve s q a tau e := by
  have hf := forced_solve_feedback s q G hG a tau e
  have h : ∀ n, internal.1 n = (forcedSolve s q a tau e).1 n ∧
      internal.2 n = (forcedSolve s q a tau e).2 n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hv : internal.1 n = (forcedSolve s q a tau e).1 n := by
        funext i
        rw [hi.1 n i, hf.1 n i, matching_response_past s q G hG,
          matching_response_past s q G hG]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        rw [(ih k (Finset.mem_range.mp hk)).2]
      refine ⟨hv, ?_⟩
      have hg := centered_gradient_current a q internal.1 (forcedSolve s q a tau e).1 n hv
      funext i
      rw [hi.2 n i, hf.2 n i]
      unfold scaled
      rw [hg]
  exact Prod.ext (funext fun n ↦ (h n).1) (funext fun n ↦ (h n).2)

/-- Exact saved all-forcing well-posedness, with the prescribed causal inverse. -/
theorem forced_homotopy_well_posed : FocusedUpper.forced_homotopy_well_posed := by
  intro s _hs q _hq _hgap _hq1 G hG a tau _hτ
  have hc := forced_solve_causal s q a tau
  have hf : ∀ e : Seq a.d × Seq a.d,
      Feedback G (scaled tau (centeredScaledGradient a q)) e (forcedSolve s q a tau e) ∧
      ∀ internal, Feedback G (scaled tau (centeredScaledGradient a q)) e internal →
        internal = forcedSolve s q a tau e := fun e ↦
    ⟨forced_solve_feedback s q G hG a tau e, fun internal hi ↦
      forced_solve_unique s q G hG a tau e internal hi⟩
  exact ⟨hc, hf, forcedSolve s q a tau, hc, hf⟩

end NAGRelative

end

end Lemmata.NesterovExactRate
