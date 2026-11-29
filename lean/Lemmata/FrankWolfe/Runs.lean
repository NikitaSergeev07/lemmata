module

public import Lemmata.FrankWolfe.Defs

@[expose] public section

/-!
# Frank–Wolfe runs with a step-size rule

Two kinds of runs (`IsFWRun`) that the entries on short steps and on exact line search share. A
*short-step run* makes at least the progress that the smoothness bound guarantees for every step
size in `[0, 1]`; runs with the short step, with exact line search, and with any other rule that
does at least as well are of this kind. A run *with exact line search* minimizes the objective on
the segment from the iterate to the atom.
-/

namespace Lemmata.FrankWolfe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Frank–Wolfe run on `C` with exact linear minimization in which every step does at least as
well as each `s ∈ [0, 1]` in the smoothness bound, as short steps and line search do. -/
def IsShortStepRun (C : Set E) (f : E → ℝ) (L : NNReal) (x v : ℕ → E) (γ : ℕ → ℝ) : Prop :=
  x 0 ∈ C ∧ ∀ t : ℕ, v t ∈ C ∧ (∀ y ∈ C, fderiv ℝ f (x t) (v t) ≤ fderiv ℝ f (x t) y) ∧
    γ t ∈ Set.Icc (0 : ℝ) 1 ∧ x (t + 1) = x t + γ t • (v t - x t) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, f (x (t + 1)) ≤
      f (x t) - s * fderiv ℝ f (x t) (x t - v t) + s ^ 2 * L / 2 * ‖v t - x t‖ ^ 2

/-- A Frank–Wolfe run with exact line search, with any tie-breaking: a run for the derivative of
`f` in which every step size minimizes `f` on the segment from the iterate to the atom. -/
def IsELSRun (C : Set E) (f : E → ℝ) (x v : ℕ → E) (γ : ℕ → ℝ) : Prop :=
  IsFWRun C (fderiv ℝ f) x v γ ∧
    ∀ t, ∀ s ∈ Set.Icc (0 : ℝ) 1, f (x t + γ t • (v t - x t)) ≤ f (x t + s • (v t - x t))

end Lemmata.FrankWolfe
