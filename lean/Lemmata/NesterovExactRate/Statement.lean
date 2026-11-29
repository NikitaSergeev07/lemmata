module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

namespace Lemmata.NesterovExactRate

/-!
The exact Nesterov rate: the objective class, standard-start recurrence,
two rate orders and independent disk problem. No proof module is imported.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

-- DOCS_BEGIN_STATEMENT
/-- The nonnegative `n`th-root normalization used in the two asymptotic rate
definitions.  Its value at `n=0` is immaterial to the `atTop` limsup. -/
def asymptoticRoot (a : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  a ^ (1 / n : ℝ)

/-- First fix one objective/initialization index forever, then take the worst
asymptotic squared-distance factor. -/
def fixedObjectiveRate {I : Type*} (error : I → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ i, limsup (fun n => asymptoticRoot (error i n) n) atTop

/-- Coefficient for unit scaled-iterate amplitude in the closed rate problem. -/
def nagIterateCoefficient (s z : ℂ) : ℂ :=
  -((s ^ 2 - 1) * (s * z - (s - 1)) ^ 2) / (s ^ 2 * z ^ 2)

namespace NAGRelative

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Angle := Set.Icc (0 : ℝ) Real.pi

/-- These are exactly instance data, not external theorem assumptions. -/
structure Instance (κ : ℝ) where
  d : ℕ
  dimension_pos : 1 ≤ d
  objective : Space d → ℝ
  differentiable : Differentiable ℝ objective
  stronglyConvex : StrongConvexOn Set.univ 1 objective
  lipschitz : LipschitzWith κ.toNNReal (gradient objective)
  minimizer : Space d
  isMin : IsMinOn objective Set.univ minimizer
  initial : Space d
  nonoptimal : initial ≠ minimizer

def beta (κ : ℝ) : ℝ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)

/-- State at n is (x_(n-1), x_n); zero contains the prescribed cold start. -/
def state {κ : ℝ} (a : Instance κ) : ℕ → Space a.d × Space a.d
  | 0 => (a.initial, a.initial)
  | n + 1 =>
    let p := state a n
    let y := p.2 + beta κ • (p.2 - p.1)
    (p.2, y - (1 / κ) • gradient a.objective y)

def iterate {κ : ℝ} (a : Instance κ) (n : ℕ) : Space a.d := (state a n).2

def errorReal {κ : ℝ} (a : Instance κ) (n : ℕ) : ℝ :=
  ‖iterate a n - a.minimizer‖ ^ 2 / ‖a.initial - a.minimizer‖ ^ 2

def error {κ : ℝ} (a : Instance κ) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (errorReal a n)

def persistentRate {κ : ℝ} (a : Instance κ) : ℝ≥0∞ :=
  limsup (fun n ↦ asymptoticRoot (error a n) n) atTop

def rhoFix (κ : ℝ) : ℝ≥0∞ := fixedObjectiveRate (error (κ := κ))

/-- Root outside the horizon supremum, as required by the manuscript. -/
def rhoHor (κ : ℝ) : ℝ≥0∞ :=
  limsup (fun n ↦ asymptoticRoot (⨆ a : Instance κ, error a n) n) atTop

def z (q : ℝ) (θ : Angle) : ℂ :=
  (Real.sqrt q : ℂ) * Complex.exp (Complex.I * (θ.val : ℂ))

def edge (s q : ℝ) (i j : ℕ) (θ : Angle) : ℝ :=
  (star (nagIterateCoefficient (s : ℂ) (z q θ)) * (z q θ) ^ i *
    (star (z q θ) ^ i - star (z q θ) ^ j)).re

def averageEdge (s q : ℝ) (ν : ProbabilityMeasure Angle) (i j : ℕ) : ℝ :=
  ∫ θ, edge s q i j θ ∂(ν : Measure Angle)

def allLags (s q : ℝ) (ν : ProbabilityMeasure Angle) (φ : ℝ) : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    -averageEdge s q ν t 0 / (1 - q ^ t) ≤ φ ∧
    φ ≤ averageEdge s q ν 0 t / (1 - q ^ t)

def Feasible (s q : ℝ) : Prop :=
  0 < q ∧ q < 1 ∧ ∃ ν : ProbabilityMeasure Angle, ∃ φ : ℝ, allLags s q ν φ

def qStar (s : ℝ) : ℝ := if s = 1 then 0 else sSup {q : ℝ | Feasible s q}

def qZero (s : ℝ) : ℝ := (1 - 1 / s) ^ 2

/-- All nonempty closed walks; the successor index uses modular addition. -/
abbrev Cycle := Σ n : ℕ, Fin (n + 1) → ℕ

end NAGRelative

open NAGRelative

namespace NAGPaper

def alpha (s : ℝ) : ℝ := 1 - 1/s

abbrev Disk (s : ℝ) := {w : ℂ // ‖w‖^2 ≤ alpha s}

def radiusSq {s : ℝ} (w : Disk s) : ℝ := ‖(w : ℂ)‖^2

/-- The real polynomial edge term of the paper (B.2). -/
def diskEdgeCost (s : ℝ) (i j : ℕ) (w : ℂ) : ℝ :=
  -(((star w - (alpha s : ℂ))^2) * w^(i+2) * ((star w)^i - (star w)^j)).re

/-- `Cycle` enumerates all nonempty closed walks, allowing repeated vertices. -/
def diskCycleCost (s : ℝ) (γ : Cycle) (w : ℂ) : ℝ :=
  ∑ k : Fin (γ.1+1), diskEdgeCost s (γ.2 k) (γ.2 (k+1)) w

def diskMoment (s : ℝ) (γ : Cycle) (μ : ProbabilityMeasure (Disk s)) : ℝ :=
  ∫ w, diskCycleCost s γ (w : ℂ) ∂(μ : Measure (Disk s))

def diskObjective (s : ℝ) (μ : ProbabilityMeasure (Disk s)) : ℝ :=
  ∫ w, radiusSq w ∂(μ : Measure (Disk s))

def DiskFeasible (s : ℝ) (μ : ProbabilityMeasure (Disk s)) : Prop :=
  ∀ γ : Cycle, 0 ≤ diskMoment s γ μ

/-- Topological support on the circle of squared radius `q`. -/
def OnCircle (s q : ℝ) (μ : ProbabilityMeasure (Disk s)) : Prop :=
  (μ : Measure (Disk s)).support ⊆ {w | radiusSq w = q}

end NAGPaper

open NAGPaper

/-- The supremum of the mean squared radius subject to all disk cycle inequalities. -/
def diskOptimum (s : ℝ) : ℝ := sSup
  {q | ∃ μ : ProbabilityMeasure (Disk s), DiskFeasible s μ ∧ diskObjective s μ = q}

/-- The two quantifier orders, persistent attainment and classical bracket.
This includes the unit condition number. -/
def ExactAsymptoticRate : Prop := ∀ κ : ℝ, 1 ≤ κ →
    rhoFix κ = ENNReal.ofReal (diskOptimum (Real.sqrt κ)) ∧
    rhoHor κ = ENNReal.ofReal (diskOptimum (Real.sqrt κ)) ∧
    (∃ a : Instance κ, persistentRate a = ENNReal.ofReal (diskOptimum (Real.sqrt κ))) ∧
    (1 - 1 / Real.sqrt κ)^2 ≤ diskOptimum (Real.sqrt κ) ∧
    diskOptimum (Real.sqrt κ) ≤ 1 - 1 / Real.sqrt κ

/-- A disk optimizer exists; every optimizer uses one circle;
fixed-radius feasibility is exactly angular feasibility. -/
def CommonCircleReduction : Prop := ∀ s : ℝ, 1 < s →
    (∃ μ : ProbabilityMeasure (Disk s), DiskFeasible s μ ∧ diskObjective s μ = diskOptimum s) ∧
    (∀ μ : ProbabilityMeasure (Disk s), DiskFeasible s μ → diskObjective s μ ≤ diskOptimum s) ∧
    (∀ μ : ProbabilityMeasure (Disk s), DiskFeasible s μ → diskObjective s μ = diskOptimum s →
      OnCircle s (diskOptimum s) μ) ∧
    (∀ q : ℝ, 0 < q → q < 1 →
      (Feasible s q ↔ ∃ μ : ProbabilityMeasure (Disk s), DiskFeasible s μ ∧ OnCircle s q μ)) ∧
    diskOptimum s = qStar s ∧ Feasible s (diskOptimum s) ∧
    (∀ q : ℝ, Feasible s q → q ≤ diskOptimum s) ∧
    qZero s ≤ diskOptimum s ∧ diskOptimum s ≤ alpha s
-- DOCS_END_STATEMENT

end

end Lemmata.NesterovExactRate
