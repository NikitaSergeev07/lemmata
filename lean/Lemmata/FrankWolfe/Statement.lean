module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Lemmata.FrankWolfe.Polytope.Defs
public import Lemmata.FrankWolfe.HilbertDefs
public import Lemmata.FrankWolfe.Runs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

@[expose] public section

/-!
# The basic results, as statements without proofs

One proposition per result of the core, about the objects of `Defs.lean` (in a real normed
space, with derivatives `fderiv ℝ f`) and of `HilbertDefs.lean` (in a Hilbert space, with
gradients). `Main.lean` proves them; nothing here depends on a proof.
-/

namespace Lemmata.FrankWolfe

universe u

open scoped Pointwise

/-- **The gap inequalities.** For a convex differentiable `f`, a minimizer `x⋆` over a compact
set `C` and `x ∈ C`, the primal gap is at most the dual gap, which is at most the Frank–Wolfe gap:
`f x - f x⋆ ≤ f'(x)(x - x⋆) ≤ max_{v ∈ C} f'(x)(x - v)`. -/
def GapInequalities : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (f : E → ℝ),
    IsCompact C → ConvexOn ℝ Set.univ f → Differentiable ℝ f →
    ∀ xStar ∈ minimizers C f, ∀ x ∈ C,
      f x - f xStar ≤ fderiv ℝ f x (x - xStar) ∧ fderiv ℝ f x (x - xStar) ≤ fwGap C (fderiv ℝ f) x

/-- **The descent lemma.** An `L`-smooth function lies below its quadratic upper model:
`f y ≤ f x + f'(x)(y - x) + L/2 ‖y - x‖²`. -/
def DescentLemma : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (L : NNReal),
    IsSmooth f L → ∀ x y : E, f y ≤ f x + fderiv ℝ f x (y - x) + L / 2 * ‖y - x‖ ^ 2

/-- **Primal progress from smoothness.** A step of length `γ` from `x` toward `v` decreases an
`L`-smooth `f` by at least `γ f'(x)(x - v) - γ² L/2 ‖v - x‖²`. -/
def ProgressLemma : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (L : NNReal),
    IsSmooth f L → ∀ (x v : E) (γ : ℝ),
      f (x + γ • (v - x)) ≤ f x - γ * fderiv ℝ f x (x - v) + γ ^ 2 * L / 2 * ‖v - x‖ ^ 2

/-- **`O(1/t)` convergence.** Under the standing assumptions, with the open-loop rule
`γ_t = 2/(t+2)`, short steps or exact line search, `f(x_t) - f(x⋆) ≤ 2 L D² / (t + 2)` for every
`t ≥ 1`, where `D` is the diameter of `C`. -/
def StandardRate : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (lmo : StrongDual ℝ E → E) (f : E → ℝ) (L : NNReal),
    StandingAssumptions C lmo f L →
    ∀ σ : E → ℝ, IsExactLineSearch lmo f (fderiv ℝ f) σ →
    ∀ xStar ∈ minimizers C f, ∀ x₀ ∈ C, ∀ t : ℕ, 1 ≤ t →
      f (fwIterates lmo (fderiv ℝ f) (openLoopStep 2) x₀ t) - f xStar ≤
        2 * L * Metric.diam C ^ 2 / (t + 2) ∧
      f (fwIterates lmo (fderiv ℝ f) (shortStep lmo (fderiv ℝ f) L) x₀ t) - f xStar ≤
        2 * L * Metric.diam C ^ 2 / (t + 2) ∧
      f (fwIterates lmo (fderiv ℝ f) (fun _ => σ) x₀ t) - f xStar ≤
        2 * L * Metric.diam C ^ 2 / (t + 2)

/-- **`O(1/t)` convergence in a Hilbert space**, in the language of gradients: the statement of
`StandardRate` for the objects of `HilbertDefs.lean`. -/
def StandardRateHilbert : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C : Set E) (lmo : E → E) (f : E → ℝ) (L : NNReal), Hilbert.StandingAssumptions C lmo f L →
    ∀ σ : E → ℝ, Hilbert.IsExactLineSearch lmo f σ →
    ∀ xStar ∈ minimizers C f, ∀ x₀ ∈ C, ∀ t : ℕ, 1 ≤ t →
      f (Hilbert.fwIterates lmo f Hilbert.openLoopStep x₀ t) - f xStar ≤
        2 * L * Metric.diam C ^ 2 / (t + 2) ∧
      f (Hilbert.fwIterates lmo f (Hilbert.shortStep lmo f L) x₀ t) - f xStar ≤
        2 * L * Metric.diam C ^ 2 / (t + 2) ∧
      f (Hilbert.fwIterates lmo f (fun _ => σ) x₀ t) - f xStar ≤
        2 * L * Metric.diam C ^ 2 / (t + 2)

/-- **Farkas lemma.** In a finite-dimensional real normed space, a point outside the cone generated
by a finite set `G` is separated from it by a functional that is nonpositive on `G` and positive at
the point. -/
def FarkasLemma : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : Finset E)
    (x : E), x ∉ coneHull G → ∃ ψ : StrongDual ℝ E, (∀ g ∈ G, ψ g ≤ 0) ∧ 0 < ψ x

/-- **The minimal face of a point of a polytope.** For `y ∈ conv V` in a finite-dimensional real
normed space, the minimal face of `y` is an exposed face, its convex hull contains `y`, and every
vertex `v` of it can be pushed away from: `(1 + γ) y - γ v ∈ conv V` for some `γ > 0`. -/
def MinimalFace : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (V : Finset E)
    (y : E), y ∈ convexHull ℝ (↑V : Set E) →
      (∃ Ψ : StrongDual ℝ E, (∀ u ∈ V, Ψ u ≤ Ψ y) ∧ minFace V y = exposedFace V Ψ) ∧
      y ∈ convexHull ℝ (↑(minFace V y) : Set E) ∧
      ∀ v ∈ minFace V y, ∃ γ : ℝ, 0 < γ ∧ (1 + γ) • y - γ • v ∈ convexHull ℝ (↑V : Set E)

/-- **Runs stay feasible.** The iterates of a Frank–Wolfe run on a convex set stay in it. -/
def FWRunMem : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (f' : E → StrongDual ℝ E)
    (x v : ℕ → E) (γ : ℕ → ℝ), Convex ℝ C → IsFWRun C f' x v γ → ∀ t, x t ∈ C

/-- **The iterates form a run.** For a linear minimization oracle and step sizes in `[0, 1]`, the
iterates `fwIterates` started in `C` form a Frank–Wolfe run, with atoms `lmo (f'(x_t))` and step
sizes `step t x_t`. -/
def FWIteratesIsRun : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (lmo : StrongDual ℝ E → E)
    (f' : E → StrongDual ℝ E) (step : ℕ → E → ℝ) (x₀ : E),
    IsLMO C lmo → (∀ t y, step t y ∈ Set.Icc (0 : ℝ) 1) → x₀ ∈ C →
      IsFWRun C f' (fwIterates lmo f' step x₀) (fun t => lmo (f' (fwIterates lmo f' step x₀ t)))
        (fun t => step t (fwIterates lmo f' step x₀ t))

/-- **Smoothness over a set.** An `L`-smooth function is `L`-smooth over every set. -/
def SmoothOnOfSmooth : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (f : E → ℝ) (L : NNReal),
    IsSmooth f L → IsSmoothOn C f L

/-- **Primal progress of a run.** In a Frank–Wolfe run on a convex `C` for an `f` that is
`L`-smooth over `C`, `f(x_{t+1}) ≤ f(x_t) - γ_t f'(x_t)(x_t - v_t) + γ_t² L/2 ‖v_t - x_t‖²`. -/
def RunProgress : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (f : E → ℝ) (L : ℝ)
    (x v : ℕ → E) (γ : ℕ → ℝ), Convex ℝ C → IsSmoothOn C f L → IsFWRun C (fderiv ℝ f) x v γ →
    ∀ t, f (x (t + 1)) ≤
      f (x t) - γ t * fderiv ℝ f (x t) (x t - v t) + γ t ^ 2 * L / 2 * ‖v t - x t‖ ^ 2

/-- **Scaling from a Hölderian error bound.** Let `C` be compact, and let `f` be convex over `C`,
differentiable at the points of `C` and `(μ, θ)`-sharp over `C`. Every `x ∈ C` with positive
primal gap `h = f(x) - f(x⋆)` has a nearest minimizer `y ≠ x` with
`h^{1-θ} ‖x - y‖ ≤ μ f'(x)(x - y)`; in particular `h^{1-θ} ≤ μ ‖f'(x)‖`. -/
def HEBScaling : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (f : E → ℝ) (μ θ : ℝ),
    IsCompact C → ConvexOn ℝ C f → (∀ x ∈ C, DifferentiableAt ℝ f x) →
    IsHolderErrorBound C f μ θ → ∀ xStar ∈ minimizers C f, ∀ x ∈ C, f xStar < f x →
      ∃ y ∈ minimizers C f, x ≠ y ∧ ‖x - y‖ = Metric.infDist x (minimizers C f) ∧
        (f x - f xStar) ^ (1 - θ) * ‖x - y‖ ≤ μ * fderiv ℝ f x (x - y) ∧
        (f x - f xStar) ^ (1 - θ) ≤ μ * ‖fderiv ℝ f x‖

/-- **First-order strong convexity.** If `f` is `μ`-strongly convex on `C` (in the sense of
Mathlib's `StrongConvexOn`) and differentiable at `x ∈ C`, then
`f(x) + f'(x)(y - x) + μ/2 ‖y - x‖² ≤ f(y)` for all `y ∈ C`. For `μ = 0` this is first-order
convexity on `C`. -/
def StrongConvexFirstOrder : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (f : E → ℝ) (μ : ℝ),
    StrongConvexOn C μ f → ∀ x ∈ C, DifferentiableAt ℝ f x → ∀ y ∈ C,
      f x + fderiv ℝ f x (y - x) + μ / 2 * ‖y - x‖ ^ 2 ≤ f y

/-- **Quadratic growth and an error bound from strong convexity.** If `f` is `μ`-strongly convex
on `C` with `μ > 0`, then `μ/2 ‖x - x⋆‖² ≤ f(x) - f(x⋆)` for every minimizer `x⋆` and every
`x ∈ C`, and `f` satisfies a `(√(2/μ), 1/2)`-Hölderian error bound on `C`. -/
def StrongConvexHEB : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (f : E → ℝ) (μ : ℝ),
    StrongConvexOn C μ f → 0 < μ →
      (∀ xStar ∈ minimizers C f, ∀ x ∈ C, μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar) ∧
      IsHolderErrorBound C f (Real.sqrt (2 / μ)) (1 / 2)

/-- **Runs with exact line search are short-step runs.** If `C` is convex and `f` is `L`-smooth
over `C`, then every Frank–Wolfe run with exact line search does at least as well, in every step,
as each `s ∈ [0, 1]` in the smoothness bound. -/
def ELSRunIsShortStepRun : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (f : E → ℝ) (L : NNReal)
    (x v : ℕ → E) (γ : ℕ → ℝ), Convex ℝ C → IsSmoothOn C f L → IsELSRun C f x v γ →
      IsShortStepRun C f L x v γ

/-- **Runs with the short step are short-step runs.** If `C` is convex, `f` is `L`-smooth over `C`
with `L > 0`, and a Frank–Wolfe run uses the step sizes
`γ_t = min {f'(x_t)(x_t - v_t) / (L ‖v_t - x_t‖²), 1}`, then every step does at least as well as
each `s ∈ [0, 1]` in the smoothness bound: the short step minimizes that bound over `[0, 1]`. -/
def ShortStepIsShortStepRun : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (f : E → ℝ) (L : NNReal)
    (x v : ℕ → E) (γ : ℕ → ℝ), Convex ℝ C → IsSmoothOn C f L → 0 < L →
    IsFWRun C (fderiv ℝ f) x v γ →
    (∀ t, γ t = min (fderiv ℝ f (x t) (x t - v t) / ((L : ℝ) * ‖v t - x t‖ ^ 2)) 1) →
      IsShortStepRun C f L x v γ

/-- **Weighted active sets.** If `(x, S, λ)` is a weighted active set over `V`, then `x` lies in
`conv S ⊆ conv V`, and every linear functional `g` satisfies `g v ≤ g x ≤ g a` for a Frank–Wolfe
vertex `v` (a minimizer of `g` over `V`) and an away vertex `a` (a maximizer of `g` over `S`). In
particular the strong Wolfe gap `g(a - v)` is nonnegative. -/
def WeightedStateBounds : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : Finset E) (x : E) (S : Finset E)
    (lam : E → ℝ), IsWeightedState V x S lam →
      x ∈ convexHull ℝ (↑S : Set E) ∧ x ∈ convexHull ℝ (↑V : Set E) ∧
      ∀ (g : StrongDual ℝ E) (v a : E), (∀ w ∈ V, g v ≤ g w) → (∀ w ∈ S, g w ≤ g a) →
        g v ≤ g x ∧ g x ≤ g a

open Classical in
/-- **The Frank–Wolfe step on weights.** From a weighted active set `(x, S, λ)`, the step
`x - γ (x - w)` toward a vertex `w ∈ V` with `γ ∈ [0, 1]` has the weights `(1 - γ) λ + γ δ_w` and
the active set `S ∪ {w}`, or `{w}` if `γ = 1`. -/
def WeightedStateFWStep : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : Finset E) (x : E) (S : Finset E)
    (lam : E → ℝ) (w : E) (γ : ℝ), IsWeightedState V x S lam → w ∈ V →
    γ ∈ Set.Icc (0 : ℝ) 1 →
      IsWeightedState V (x - γ • (x - w)) (if γ = 1 then {w} else insert w S)
        (fun u => (1 - γ) * lam u + (if u = w then γ else 0))

open Classical in
/-- **The away step on weights.** From a weighted active set `(x, S, λ)` and an active vertex `a`
with `λ_a < 1`, the step `x - γ (a - x)` away from `a` with `γ ∈ [0, λ_a / (1 - λ_a)]` has the
weights `(1 + γ) λ - γ δ_a` and the active set `S`, or `S \ {a}` at the maximal step size (a
drop step). -/
def WeightedStateAwayStep : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : Finset E) (x : E) (S : Finset E)
    (lam : E → ℝ) (a : E) (γ : ℝ), IsWeightedState V x S lam → a ∈ S → lam a < 1 →
    γ ∈ Set.Icc (0 : ℝ) (lam a / (1 - lam a)) →
      IsWeightedState V (x - γ • (a - x)) (if γ = lam a / (1 - lam a) then S.erase a else S)
        (fun u => (1 + γ) * lam u - if u = a then γ else 0)

open Classical in
/-- **The pairwise step on weights.** From a weighted active set `(x, S, λ)` and active vertices
`a, s`, moving the weight `γ ∈ [0, λ_a]` from `a` to `s` gives the point `x - γ (a - s)` with the
weights `λ - γ δ_a + γ δ_s` and the active set `S`, or `S \ {a}` if `γ = λ_a` and `a ≠ s` (a
drop step). -/
def WeightedStatePairwiseStep : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : Finset E) (x : E) (S : Finset E)
    (lam : E → ℝ) (a s : E) (γ : ℝ), IsWeightedState V x S lam → a ∈ S → s ∈ S →
    γ ∈ Set.Icc (0 : ℝ) (lam a) →
      IsWeightedState V (x - γ • (a - s)) (if γ = lam a ∧ a ≠ s then S.erase a else S)
        (fun u => lam u - (if u = a then γ else 0) + (if u = s then γ else 0))

/-- **Drop-step accounting.** Let `h` be a real sequence and `c` a sequence of natural numbers such
that every step either contracts `h` by the factor `q ≥ 0` while `c` grows by at most one, or does
not increase `h` while `c` drops by at least one. Then the first `t` steps split into `k`
contracting steps and `b` drop steps with `c_t + b ≤ c_0 + k`, and `h_t ≤ q^k h_0`. If moreover
`q ≤ 1`, `h_0 ≥ 0` and `c_t ≥ c_0` for all `t`, then `h_t ≤ q^⌈t/2⌉ h_0`. -/
def DropStepAccounting : Prop :=
  ∀ (h : ℕ → ℝ) (c : ℕ → ℕ) (q : ℝ), 0 ≤ q →
    (∀ t, (h (t + 1) ≤ q * h t ∧ c (t + 1) ≤ c t + 1) ∨
      (h (t + 1) ≤ h t ∧ c (t + 1) + 1 ≤ c t)) →
    (∀ t, ∃ k b : ℕ, k + b = t ∧ c t + b ≤ c 0 + k ∧ h t ≤ q ^ k * h 0) ∧
    (q ≤ 1 → 0 ≤ h 0 → (∀ t, c 0 ≤ c t) → ∀ t, h t ≤ q ^ ((t + 1) / 2) * h 0)

/-- **One step of a run.** Let `C` be compact and convex, and let `f` be convex over `C`,
differentiable at the points of `C` and `L`-smooth over `C`, with a minimizer `x⋆` over `C`. In
every Frank–Wolfe run, with the Frank–Wolfe gap `g_t = f'(x_t)(x_t - v_t)`,
`f(x_{t+1}) - f(x⋆) ≤ f(x_t) - f(x⋆) - γ_t g_t + γ_t² L/2 ‖v_t - x_t‖²`, the primal gap is at most
the Frank–Wolfe gap, `f(x_t) - f(x⋆) ≤ g_t`, and `‖v_t - x_t‖ ≤ diam C`. -/
def RunStep : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (f : E → ℝ) (L : ℝ)
    (x v : ℕ → E) (γ : ℕ → ℝ), IsCompact C → ConvexOn ℝ C f →
    (∀ y ∈ C, DifferentiableAt ℝ f y) → IsSmoothOn C f L → IsFWRun C (fderiv ℝ f) x v γ →
    ∀ xStar ∈ minimizers C f, ∀ t : ℕ,
      f (x (t + 1)) - f xStar ≤ (f (x t) - f xStar) - γ t * fderiv ℝ f (x t) (x t - v t) +
        γ t ^ 2 * L / 2 * ‖v t - x t‖ ^ 2 ∧
      f (x t) - f xStar ≤ fderiv ℝ f (x t) (x t - v t) ∧ ‖v t - x t‖ ≤ Metric.diam C

/-- **The open-loop recursion.** Let `h (t + 1) ≤ (1 - a/(t + ℓ)) h t + B/(t + ℓ)²` for all
`t ≥ S`, with `1 < a ≤ S + ℓ`, and let `h S ≤ M/(S + ℓ)` for some `M ≥ 0` with `B ≤ (a - 1) M`.
Then `h t ≤ M/(t + ℓ)` for all `t ≥ S`. The step sizes `η_t = ℓ/(t + ℓ)` with a recursion
`h_{t+1} ≤ (1 - η_t) h_t + η_t² K/2` are the case `a = ℓ`, `B = ℓ² K/2`; for `ℓ = 2` and
`M = 2K` this is the classical `2K/(t + 2)`. -/
def OpenLoopRecursion : Prop :=
  ∀ (h : ℕ → ℝ) (a ℓ B M : ℝ) (S : ℕ), 1 < a → a ≤ S + ℓ → 0 ≤ M → B ≤ (a - 1) * M →
    h S ≤ M / (S + ℓ) →
    (∀ t : ℕ, S ≤ t → h (t + 1) ≤ (1 - a / (t + ℓ)) * h t + B / (t + ℓ) ^ 2) →
    ∀ t : ℕ, S ≤ t → h t ≤ M / (t + ℓ)

/-- **Co-coercivity.** For a convex `L`-smooth `f` with `L > 0`, in any real normed space,
`‖f'(y) - f'(x)‖² ≤ 2L (f y - f x - f'(x)(y - x))`. -/
def Cocoercivity : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (L : NNReal),
    ConvexOn ℝ Set.univ f → IsSmooth f L → 0 < L → ∀ x y : E,
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ^ 2 ≤ 2 * L * (f y - f x - fderiv ℝ f x (y - x))

/-- **Scaling from a ball.** If `C` contains the ball of radius `r ≥ 0` around `c` and `v`
minimizes the functional `ψ` over `C`, then `r ‖ψ‖ ≤ ψ(c - v)`. If moreover `ψ(x - c) ≥ 0`, as
for `ψ = f'(x)` and a minimizer `c` of a convex `f`, then `r ‖ψ‖ ≤ ψ(x - v)`. -/
def BallScaling : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (ψ : StrongDual ℝ E)
    (c v : E) (r : ℝ), 0 ≤ r → Metric.closedBall c r ⊆ C → (∀ y ∈ C, ψ v ≤ ψ y) →
      r * ‖ψ‖ ≤ ψ (c - v) ∧ ∀ x : E, 0 ≤ ψ (x - c) → r * ‖ψ‖ ≤ ψ (x - v)

/-- **Scaling over a uniformly convex set.** If `C` is `(α, q)`-uniformly convex and `v ∈ C`
minimizes the functional `ψ` over `C`, then `α ‖ψ‖ ‖x - v‖^q ≤ ψ(x - v)` for every `x ∈ C`. -/
def UniformlyConvexSetScaling : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (α q : ℝ),
    IsUniformlyConvexSet C α q → ∀ (ψ : StrongDual ℝ E) (v : E), v ∈ C → (∀ y ∈ C, ψ v ≤ ψ y) →
    ∀ x ∈ C, α * ‖ψ‖ * ‖x - v‖ ^ q ≤ ψ (x - v)

/-- **Rules for uniformly convex sets.** The intersection of any family of `(α, q)`-uniformly
convex sets is `(α, q)`-uniformly convex, and for `c > 0` the set `c • C` is
`(α c^{1-q}, q)`-uniformly convex if `C` is `(α, q)`-uniformly convex. -/
def UniformlyConvexSetRules : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (α q : ℝ),
    (∀ 𝒞 : Set (Set E), (∀ C ∈ 𝒞, IsUniformlyConvexSet C α q) →
      IsUniformlyConvexSet (⋂₀ 𝒞) α q) ∧
    ∀ (C : Set E) (c : ℝ), IsUniformlyConvexSet C α q → 0 < c →
      IsUniformlyConvexSet (c • C) (α * c ^ (1 - q)) q

/-- **Balls of inner product spaces.** In a real inner product space, the closed ball of radius
`r > 0` is `(1/(2r), 2)`-uniformly convex. -/
def InnerProductBallUniformlyConvex : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E) (r : ℝ), 0 < r →
    IsUniformlyConvexSet (Metric.closedBall c r) (1 / (2 * r)) 2

/-- **Strongly convex sets.** For `α ≥ 0`, a convex set `C` is `(α, 2)`-uniformly convex if and
only if it contains the closed ball of radius `θ(1-θ) α ‖x - y‖²` around `θ x + (1-θ) y` for all
`x, y ∈ C` and `θ ∈ [0, 1]`: these are the `2α`-strongly convex sets of Garber and Hazan. -/
def UniformlyConvexBallInclusion : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (α : ℝ), Convex ℝ C →
    0 ≤ α → (IsUniformlyConvexSet C α 2 ↔ ∀ x ∈ C, ∀ y ∈ C, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      Metric.closedBall (θ • x + (1 - θ) • y) (θ * (1 - θ) * α * ‖x - y‖ ^ 2) ⊆ C)

/-- **Scaling at relatively interior minimizers under an error bound.** Let `C` be compact, and
let `f` be convex over `C`, differentiable at the points of `C` and `(μ, θ)`-sharp over `C` with
`μ > 0` and `θ < 1`. If every minimizer has a ball of radius `β > 0` of the affine hull of `C`
inside `C`, then at every `x ∈ C`, for a minimizer `p` of `f'(x)` over `C`,
`(β/μ) (f x - f x⋆)^{1-θ} ≤ f'(x)(x - p)`. -/
def InteriorErrorBoundScaling : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (f : E → ℝ) (μ θ β : ℝ),
    IsCompact C → ConvexOn ℝ C f → (∀ y ∈ C, DifferentiableAt ℝ f y) →
    IsHolderErrorBound C f μ θ → 0 < μ → θ < 1 → 0 < β →
    (∀ y ∈ minimizers C f, ∀ z ∈ affineSpan ℝ C, ‖z - y‖ ≤ β → z ∈ C) →
    ∀ xStar ∈ minimizers C f, ∀ x ∈ C, ∀ p : E, (∀ y ∈ C, fderiv ℝ f x p ≤ fderiv ℝ f x y) →
      β / μ * (f x - f xStar) ^ (1 - θ) ≤ fderiv ℝ f x (x - p)

/-- **Restarts and contractions.** Let `c ≥ 0`, and suppose that from every `t ≥ S` the next
value satisfies `a (t + 1) ≤ B t` or `a (t + 1) ≤ c t * a t`. Then for every `t ≥ S`, either
`a t ≤ a S * ∏_{i ∈ [S, t)} c i`, or there is `R` with `S < R ≤ t` and
`a t ≤ B (R - 1) * ∏_{i ∈ [R, t)} c i`. -/
def RestartProduct : Prop :=
  ∀ (a B c : ℕ → ℝ) (S : ℕ), (∀ i, 0 ≤ c i) →
    (∀ t, S ≤ t → a (t + 1) ≤ B t ∨ a (t + 1) ≤ c t * a t) →
    ∀ t, S ≤ t → a t ≤ a S * ∏ i ∈ Finset.Ico S t, c i ∨
      ∃ R, S < R ∧ R ≤ t ∧ a t ≤ B (R - 1) * ∏ i ∈ Finset.Ico R t, c i

/-- **Dual-bound accounting, sublinear rate.** Let `h ≥ 0` be the primal gap, `φ` a dual bound
with `h 0 ≤ 2 φ 0`, `c` a counter with `c t ≥ c 0` and `Q > 0` with `2 h 0 ≤ Q`. Suppose every
step is a negative answer (`h t ≤ φ t`, `h` and `c` do not change, `φ` is halved), a drop step
(`h` does not increase, `c` drops) or a good step (`h` decreases by `4 φ t² / Q`, `c` grows by at
most `a`). Then `h t ≤ ε` for all `t ≥ ⌈log₂ (φ₀/ε)⌉₊ + (a + 1) ⌈Q/ε⌉₊`. -/
def DualBoundSublinear : Prop :=
  ∀ (h φ : ℕ → ℝ) (c : ℕ → ℕ) (Q : ℝ) (a : ℕ), 0 < Q → (∀ t, 0 ≤ h t) → h 0 ≤ 2 * φ 0 →
    2 * h 0 ≤ Q → (∀ t, c 0 ≤ c t) →
    (∀ t,
      (h t ≤ φ t ∧ h (t + 1) = h t ∧ c (t + 1) ≤ c t ∧ φ (t + 1) = φ t / 2) ∨
      (h (t + 1) ≤ h t ∧ c (t + 1) + 1 ≤ c t ∧ φ (t + 1) = φ t) ∨
      (h (t + 1) ≤ h t - 4 * φ t ^ 2 / Q ∧ c (t + 1) ≤ c t + a ∧ φ (t + 1) = φ t)) →
    ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, ⌈Real.logb 2 (φ 0 / ε)⌉₊ + (a + 1) * ⌈Q / ε⌉₊ ≤ t → h t ≤ ε

/-- **Dual-bound accounting, linear rate.** In the setting of `DualBoundSublinear`, without the
condition `2 h 0 ≤ Q`, let every negative answer also certify `m h t ≤ 2 φ t²` for some `m > 0`.
Then `h t ≤ ε` for all
`t ≥ ⌈log₂ (φ₀/ε)⌉₊ + 1 + (a + 1) ⌈Q/(2 φ₀)⌉₊ + (a + 1) ⌈(2Q/m) ln (h₀/ε)⌉₊`. -/
def DualBoundLinear : Prop :=
  ∀ (h φ : ℕ → ℝ) (c : ℕ → ℕ) (Q m : ℝ) (a : ℕ), 0 < Q → 0 < m → (∀ t, 0 ≤ h t) →
    h 0 ≤ 2 * φ 0 → (∀ t, c 0 ≤ c t) →
    (∀ t,
      (h t ≤ φ t ∧ m * h t ≤ 2 * φ t ^ 2 ∧ h (t + 1) = h t ∧ c (t + 1) ≤ c t ∧
        φ (t + 1) = φ t / 2) ∨
      (h (t + 1) ≤ h t ∧ c (t + 1) + 1 ≤ c t ∧ φ (t + 1) = φ t) ∨
      (h (t + 1) ≤ h t - 4 * φ t ^ 2 / Q ∧ c (t + 1) ≤ c t + a ∧ φ (t + 1) = φ t)) →
    ∀ ε : ℝ, 0 < ε → ∀ t : ℕ,
      ⌈Real.logb 2 (φ 0 / ε)⌉₊ + 1 + (a + 1) * ⌈Q / (2 * φ 0)⌉₊ +
        (a + 1) * ⌈2 * Q / m * Real.log (h 0 / ε)⌉₊ ≤ t → h t ≤ ε

end Lemmata.FrankWolfe
