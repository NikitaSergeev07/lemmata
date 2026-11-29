module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Lemmata.FrankWolfe.Defs

@[expose] public section

/-!
# Splitting the conditional gradient algorithm: statements

The split conditional gradient algorithm minimizes a smooth `f` over an intersection
`⋂_i C_i` of compact convex sets of a real inner product space `H`, using only linear minimization
oracles for the individual sets. It works in the product `H^m` with weights `ω_i > 0`,
`∑ ω_i = 1`, the weighted inner product `∑ ω_i ⟪x^i, y^i⟫`, the block average
`A x = ∑ ω_i x^i` and the diagonal subspace `D`, and runs Frank–Wolfe steps on the penalized
function `F_λ(x) = f(Ax) + λ dist²_D(x)/2` over the product `×_i C_i`, increasing `λ` between
iterations. Points of `H^m` are functions `ι → H`; products of sets are `Set.pi Set.univ C`.
-/

namespace Lemmata.SplitCG

open scoped InnerProductSpace
open Filter Topology

universe u v

section Defs

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Convex weights: `ω_i > 0` and `∑_i ω_i = 1`. -/
def IsWeights (ω : ι → ℝ) : Prop :=
  (∀ i, 0 < ω i) ∧ ∑ i, ω i = 1

/-- The block average `A x = ∑_i ω_i x^i`. -/
def avg (ω : ι → ℝ) (x : ι → H) : H :=
  ∑ i, ω i • x i

/-- The squared norm `∑_i ω_i ‖x^i‖²` of the weighted product space. -/
noncomputable def wnormSq (ω : ι → ℝ) (x : ι → H) : ℝ :=
  ∑ i, ω i * ‖x i‖ ^ 2

/-- The diagonal subspace `D = {(z, …, z)}`. -/
def diagonal (ι : Type*) (H : Type*) : Set (ι → H) :=
  {x | ∀ i j, x i = x j}

/-- The squared distance `dist²_D(x)` from `x` to the diagonal subspace, in the weighted norm. -/
noncomputable def diagDistSq (ω : ι → ℝ) (x : ι → H) : ℝ :=
  ⨅ z : H, wnormSq ω (fun i => x i - z)

/-- The penalized function `F_λ(x) = f(Ax) + λ dist²_D(x)/2`. -/
noncomputable def penalized (ω : ι → ℝ) (f : H → ℝ) (lam : ℝ) (x : ι → H) : ℝ :=
  f (avg ω x) + lam / 2 * diagDistSq ω x

/-- The Minkowski combination `∑_i ω_i C_i`, the image of the product under the average. -/
def minkowski (ω : ι → ℝ) (C : ι → Set H) : Set H :=
  avg ω '' Set.pi Set.univ C

/-- The penalty `d(x) = ∑_i ω_i dist²(Ax, C_i)`. -/
noncomputable def setPenalty (ω : ι → ℝ) (C : ι → Set H) (x : ι → H) : ℝ :=
  ∑ i, ω i * Metric.infDist (avg ω x) (C i) ^ 2

end Defs

/-- **Proposition 2.1.** A constant point `(z, …, z)` lies in `D ∩ ×_i C_i` iff `z ∈ ⋂_i C_i`, and
the points of `D ∩ ×_i C_i` are exactly these constant points. -/
def DiagonalDecomposition : Prop :=
  ∀ {ι : Type u} {H : Type v} [NormedAddCommGroup H] (C : ι → Set H),
    (∀ z : H, (fun _ => z) ∈ diagonal ι H ∩ Set.pi Set.univ C ↔ z ∈ ⋂ i, C i) ∧
    ∀ x : ι → H, x ∈ diagonal ι H ∩ Set.pi Set.univ C ↔ ∃ z ∈ ⋂ i, C i, x = fun _ => z

/-- **Fact 2.2.** Componentwise linear minimizers minimize the weighted linear function
`∑_i ω_i ⟪g^i, v^i⟫` over the product: an oracle for the product is one call per set. -/
def ProductLMO : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ω : ι → ℝ) (C : ι → Set H) (g v : ι → H), (∀ i, 0 ≤ ω i) →
    (∀ i, v i ∈ C i ∧ ∀ z ∈ C i, ⟪g i, v i⟫_ℝ ≤ ⟪g i, z⟫_ℝ) →
      v ∈ Set.pi Set.univ C ∧
        ∀ w ∈ Set.pi Set.univ C, ∑ i, ω i * ⟪g i, v i⟫_ℝ ≤ ∑ i, ω i * ⟪g i, w i⟫_ℝ

/-- **The distance to the diagonal** (equation (1.5)). For every `z`,
`∑_i ω_i ‖x^i - z‖² = ‖Ax - z‖² + ∑_i ω_i ‖x^i - Ax‖²`; hence
`dist²_D(x) = ∑_i ω_i ‖x^i - Ax‖²`, attained at the projection `(Ax, …, Ax)`. -/
def DiagDistFormula : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ω : ι → ℝ) (x : ι → H), IsWeights ω →
      (∀ z : H, wnormSq ω (fun i => x i - z) =
        ‖avg ω x - z‖ ^ 2 + wnormSq ω (fun i => x i - avg ω x)) ∧
      diagDistSq ω x = wnormSq ω (fun i => x i - avg ω x)

/-- **Proposition 2.6.** For nonempty closed sets, `d(x) = 0` iff `Ax ∈ ⋂_i C_i`, iff the
projection `(Ax, …, Ax)` of `x` onto `D` lies in the product. -/
def PenaltyZero : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ω : ι → ℝ) (C : ι → Set H) (x : ι → H), IsWeights ω → (∀ i, IsClosed (C i)) →
    (∀ i, (C i).Nonempty) →
      (setPenalty ω C x = 0 ↔ avg ω x ∈ ⋂ i, C i) ∧
      (avg ω x ∈ ⋂ i, C i ↔ (fun _ => avg ω x) ∈ Set.pi Set.univ C)

/-- **Corollary 2.7.** Let `x` lie in the product and let `p^i ∈ C_i` be the projections of `Ax`
onto the sets `C_i` (characterized by `⟪Ax - p^i, c - p^i⟫ ≤ 0` for `c ∈ C_i`). Then
`d(x) = dist²_D(x) - ‖x - p‖² + 2⟪x - p, (Ax, …, Ax) - p⟫` with a nonpositive inner product, so
`0 ≤ d(x) ≤ dist²_D(x)`. -/
def PenaltyBounds : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ω : ι → ℝ) (C : ι → Set H) (x p : ι → H), IsWeights ω → x ∈ Set.pi Set.univ C →
    (∀ i, p i ∈ C i ∧ ∀ c ∈ C i, ⟪avg ω x - p i, c - p i⟫_ℝ ≤ 0) →
      setPenalty ω C x = diagDistSq ω x - wnormSq ω (fun i => x i - p i) +
        2 * ∑ i, ω i * ⟪x i - p i, avg ω x - p i⟫_ℝ ∧
      ∑ i, ω i * ⟪x i - p i, avg ω x - p i⟫_ℝ ≤ 0 ∧
      0 ≤ setPenalty ω C x ∧ setPenalty ω C x ≤ diagDistSq ω x

/-- **Remark 2.8.** If the intersection is nonempty, `d(x) ≤ g(x) = dist²(Ax, ⋂_i C_i)`. -/
def PenaltyOrder : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ω : ι → ℝ) (C : ι → Set H) (x : ι → H), IsWeights ω → (⋂ i, C i).Nonempty →
      setPenalty ω C x ≤ Metric.infDist (avg ω x) (⋂ i, C i) ^ 2

/-- **Lemma 1.3.** If `x` minimizes `f + λh` and `z` minimizes `f + (λ + Δ)h` over the same set,
with `λ ≥ 0` and `Δ > 0`, then `f(x) ≤ f(z)` and `h(z) ≤ h(x)`. -/
def RegularizationPath : Prop :=
  ∀ {α : Type u} (C : Set α) (f h : α → ℝ) (lam Δ : ℝ) (x z : α), 0 ≤ lam → 0 < Δ → x ∈ C →
    (∀ y ∈ C, f x + lam * h x ≤ f y + lam * h y) → z ∈ C →
    (∀ y ∈ C, f z + (lam + Δ) * h z ≤ f y + (lam + Δ) * h y) →
      f x ≤ f z ∧ h z ≤ h x

/-- **Lemma 2.10.** `F_λ = F_{λ+Δ} - Δ dist²_D/2`; in particular `F_λ ≤ F_{λ+Δ}` for `Δ ≥ 0`. -/
def PenaltyMonotone : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ω : ι → ℝ) (f : H → ℝ) (lam Δ : ℝ) (x : ι → H), IsWeights ω →
      penalized ω f lam x = penalized ω f (lam + Δ) x - Δ / 2 * diagDistSq ω x ∧
      (0 ≤ Δ → penalized ω f lam x ≤ penalized ω f (lam + Δ) x)

/-- **Proposition 2.11.** For `λ ≥ 0` the penalized problem is sandwiched between the splitting
problem and the Minkowski problem: every value of `f` on the intersection is a value of `F_λ` on
the product, and every value of `F_λ` on the product dominates a value of `f` on `∑_i ω_i C_i`. -/
def ValueSandwich : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ω : ι → ℝ) (C : ι → Set H) (f : H → ℝ) (lam : ℝ), IsWeights ω → 0 ≤ lam →
      (∀ y ∈ ⋂ i, C i, (fun _ => y) ∈ Set.pi Set.univ C ∧ penalized ω f lam (fun _ => y) = f y) ∧
      ∀ x ∈ Set.pi Set.univ C, avg ω x ∈ minkowski ω C ∧ f (avg ω x) ≤ penalized ω f lam x

/-- **Corollary 2.12.** Let `0 < λ_0 < λ_1 < …` and let `x⋆_t` minimize `F_{λ_t}` over the
product. Then `f(Ax⋆_t)` increases and stays below every value of `f` on the intersection, while
`dist²_D(x⋆_t)` decreases and stays below `dist²_D(z)` for every minimizer `z` of `f ∘ A`. -/
def MinimizerMonotone : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ω : ι → ℝ) (C : ι → Set H) (f : H → ℝ) (lam : ℕ → ℝ) (xs : ℕ → ι → H) (z : ι → H),
    IsWeights ω → (∀ t, 0 < lam t) → StrictMono lam →
    (∀ t, xs t ∈ Set.pi Set.univ C ∧
      ∀ y ∈ Set.pi Set.univ C, penalized ω f (lam t) (xs t) ≤ penalized ω f (lam t) y) →
    z ∈ Set.pi Set.univ C → (∀ y ∈ Set.pi Set.univ C, f (avg ω z) ≤ f (avg ω y)) →
      ∀ t, (∀ y ∈ ⋂ i, C i, f (avg ω (xs t)) ≤ f y) ∧ f (avg ω (xs t)) ≤ f (avg ω (xs (t + 1))) ∧
        f (avg ω z) ≤ f (avg ω (xs t)) ∧ diagDistSq ω (xs (t + 1)) ≤ diagDistSq ω (xs t) ∧
        diagDistSq ω (xs t) ≤ diagDistSq ω z

/-- The weights `(1/2, 1/2)` of Example 2.13. -/
noncomputable def halfWeights : Fin 2 → ℝ := fun _ => 1 / 2

/-- The sets `C_1 = {z}` and `C_2 = [-z-1, z+1]` of Example 2.13. -/
def exampleSets (z : ℝ) : Fin 2 → Set ℝ := ![{z}, Set.Icc (-z - 1) (z + 1)]

/-- The minimizer `(z, (λ-1)z/(1+λ))` of Example 2.13. -/
noncomputable def exampleMin (z lam : ℝ) : Fin 2 → ℝ := ![z, (lam - 1) * z / (1 + lam)]

/-- **Example 2.13.** For `f(x) = x²/2` on `ℝ`, `C_1 = {z}` and `C_2 = [-z-1, z+1]` with `z > 0`,
the unique minimizer of `F_λ` over `C_1 × C_2` is `(z, (λ-1)z/(1+λ))`, whose average
`λz/(1+λ)` differs from the solution `z` of the splitting problem for every `λ ≥ 0` and tends to
it as `λ → ∞`: the penalty parameters have to tend to infinity. -/
def PenaltyExample : Prop :=
  ∀ z : ℝ, 0 < z →
    (∀ lam : ℝ, 0 ≤ lam →
      exampleMin z lam ∈ Set.pi Set.univ (exampleSets z) ∧
      (∀ y ∈ Set.pi Set.univ (exampleSets z), y ≠ exampleMin z lam →
        penalized halfWeights (fun s => s ^ 2 / 2) lam (exampleMin z lam) <
          penalized halfWeights (fun s => s ^ 2 / 2) lam y) ∧
      avg halfWeights (exampleMin z lam) = lam * z / (1 + lam) ∧
      avg halfWeights (exampleMin z lam) ≠ z) ∧
    Tendsto (fun lam : ℝ => avg halfWeights (exampleMin z lam)) atTop (𝓝 z)

/-- **Proposition 2.14** (i) and (ii). Let `λ_t → ∞`. On `D` the penalized functions equal
`f ∘ A`; off `D` they tend to `+∞`; and along every sequence converging to a point off `D` the
penalties `λ_t dist²_D(x_t)/2` tend to `+∞` (the lower half of epigraphical convergence). -/
def PenaltyLimit : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ω : ι → ℝ) (f : H → ℝ) (lam : ℕ → ℝ), IsWeights ω → Tendsto lam atTop atTop →
      (∀ x ∈ diagonal ι H, ∀ t, penalized ω f (lam t) x = f (avg ω x)) ∧
      (∀ x ∉ diagonal ι H, Tendsto (fun t => penalized ω f (lam t) x) atTop atTop) ∧
      ∀ (x : ι → H) (xs : ℕ → ι → H), x ∉ diagonal ι H → Tendsto xs atTop (𝓝 x) →
        Tendsto (fun t => lam t / 2 * diagDistSq ω (xs t)) atTop atTop

/-- **Proposition 2.15.** For compact sets, a continuous `f` and penalties `λ_t → ∞`, the optimal
values of the penalized problems converge to the optimal value of the splitting problem. -/
def ValueConvergence : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ω : ι → ℝ) (C : ι → Set H) (f : H → ℝ) (lam : ℕ → ℝ) (xs : ℕ → ι → H) (xhat : H),
    IsWeights ω → (∀ i, IsCompact (C i)) → Continuous f → (∀ t, 0 ≤ lam t) →
    Tendsto lam atTop atTop →
    (∀ t, xs t ∈ Set.pi Set.univ C ∧
      ∀ y ∈ Set.pi Set.univ C, penalized ω f (lam t) (xs t) ≤ penalized ω f (lam t) y) →
    xhat ∈ ⋂ i, C i → (∀ y ∈ ⋂ i, C i, f xhat ≤ f y) →
      Tendsto (fun t => penalized ω f (lam t) (xs t)) atTop (𝓝 (f xhat))

/-- **Lemma 3.1.** If the intersection is nonempty and `C_i` has diameter at most `R_i`, then
`dist²_D(x) ≤ ∑_i ω_i R_i²` and `‖x - y‖² ≤ ∑_i ω_i R_i²` for all `x, y` in the product. -/
def DiameterBounds : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ω : ι → ℝ) (C : ι → Set H) (R : ι → ℝ) (x y : ι → H), IsWeights ω →
    (⋂ i, C i).Nonempty → (∀ i, ∀ a ∈ C i, ∀ b ∈ C i, ‖a - b‖ ≤ R i) →
    x ∈ Set.pi Set.univ C → y ∈ Set.pi Set.univ C →
      diagDistSq ω x ≤ ∑ i, ω i * R i ^ 2 ∧ wnormSq ω (fun i => x i - y i) ≤ ∑ i, ω i * R i ^ 2

section Algorithm

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The `i`-th block `∇f(Ax) + λ(x^i - Ax)` of the gradient of `F_λ` in the weighted product. -/
def penGrad (ω : ι → ℝ) (grad : H → H) (lam : ℝ) (x : ι → H) (i : ι) : H :=
  grad (avg ω x) + lam • (x i - avg ω x)

/-- Runs of the split conditional gradient algorithm (Algorithm 2.1) with penalty parameters
`λ_t` and step sizes `γ_t`: in every iteration, `v_t^i` minimizes `⟪∇F_{λ_t}(x_t)^i, ·⟫` over
`C_i` (one oracle call per set) and `x_{t+1}^i = x_t^i + γ_t (v_t^i - x_t^i)`. -/
def IsSCGRun (ω : ι → ℝ) (C : ι → Set H) (grad : H → H) (lam gam : ℕ → ℝ)
    (x v : ℕ → ι → H) : Prop :=
  x 0 ∈ Set.pi Set.univ C ∧ ∀ t i, v t i ∈ C i ∧
    (∀ z ∈ C i, ⟪penGrad ω grad (lam t) (x t) i, v t i⟫_ℝ ≤
      ⟪penGrad ω grad (lam t) (x t) i, z⟫_ℝ) ∧
    x (t + 1) i = x t i + gam t • (v t i - x t i)

/-- The Frank–Wolfe gap `⟪∇F_λ(x), x - v⟫` of the penalized problem at `x`, evaluated at `v`; at an
oracle answer it is the gap over the product. -/
noncomputable def scgGap (ω : ι → ℝ) (grad : H → H) (lam : ℝ) (x v : ι → H) : ℝ :=
  ∑ i, ω i * ⟪penGrad ω grad lam x i, x i - v i⟫_ℝ

/-- The standing assumptions of Section 3: weights; nonempty intersection of compact convex sets
`C_i` of diameter at most `R_i`; and `f` with gradient `grad` and `L`-smooth (the quadratic upper
bound) on the Minkowski combination `∑_i ω_i C_i`. -/
def IsSplitSetting [CompleteSpace H] (ω : ι → ℝ) (C : ι → Set H) (R : ι → ℝ) (f : H → ℝ)
    (grad : H → H) (L : ℝ) : Prop :=
  IsWeights ω ∧ (∀ i, Convex ℝ (C i) ∧ IsCompact (C i)) ∧ (⋂ i, C i).Nonempty ∧
    (∀ i, ∀ a ∈ C i, ∀ b ∈ C i, ‖a - b‖ ≤ R i) ∧ 0 ≤ L ∧
    (∀ y ∈ minkowski ω C, HasGradientAt f (grad y) y) ∧
    Lemmata.FrankWolfe.IsSmoothOn (minkowski ω C) f L

end Algorithm

/-- **Smoothness of the penalized function** (after (2.6)). On the product, `F_λ` satisfies the
quadratic upper bound with constant `L + λ` in the weighted norm, with gradient blocks
`∇f(Ax) + λ(x^i - Ax)`; if `f` is convex on `∑_i ω_i C_i`, then so is `F_λ` on the product. -/
def PenalizedSmooth : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (ω : ι → ℝ) (C : ι → Set H) (R : ι → ℝ) (f : H → ℝ) (grad : H → H) (L lam : ℝ)
    (x y : ι → H), IsSplitSetting ω C R f grad L → 0 ≤ lam → x ∈ Set.pi Set.univ C →
    y ∈ Set.pi Set.univ C →
      penalized ω f lam y ≤ penalized ω f lam x +
        ∑ i, ω i * ⟪penGrad ω grad lam x i, y i - x i⟫_ℝ +
          (L + lam) / 2 * wnormSq ω (fun i => y i - x i) ∧
      (ConvexOn ℝ (minkowski ω C) f → penalized ω f lam x +
        ∑ i, ω i * ⟪penGrad ω grad lam x i, y i - x i⟫_ℝ ≤ penalized ω f lam y)

/-- **Lemma 3.2.** For convex `f`, nondecreasing penalty parameters, step sizes in `[0, 1]` and
minimizers `x⋆_t` of `F_{λ_t}` over the product, the gaps `H_t = F_{λ_t}(x_t) - F_{λ_t}(x⋆_t)`
satisfy `H_{t+1} ≤ (1 - γ_t) H_t + (λ_{t+1} - λ_t) R/2 + γ_t² (λ_t + L) R/2` with
`R = ∑_i ω_i R_i²`. -/
def ConvexRecursion : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (ω : ι → ℝ) (C : ι → Set H) (R : ι → ℝ) (f : H → ℝ) (grad : H → H) (L : ℝ)
    (lam gam : ℕ → ℝ) (x v xs : ℕ → ι → H), IsSplitSetting ω C R f grad L →
    ConvexOn ℝ (minkowski ω C) f → (∀ t, 0 ≤ lam t) → Monotone lam →
    (∀ t, gam t ∈ Set.Icc (0 : ℝ) 1) → IsSCGRun ω C grad lam gam x v →
    (∀ t, xs t ∈ Set.pi Set.univ C ∧
      ∀ y ∈ Set.pi Set.univ C, penalized ω f (lam t) (xs t) ≤ penalized ω f (lam t) y) →
    ∀ t, penalized ω f (lam (t + 1)) (x (t + 1)) - penalized ω f (lam (t + 1)) (xs (t + 1)) ≤
      (1 - gam t) * (penalized ω f (lam t) (x t) - penalized ω f (lam t) (xs t)) +
        (lam (t + 1) - lam t) / 2 * ∑ i, ω i * R i ^ 2 +
        gam t ^ 2 * (lam t + L) / 2 * ∑ i, ω i * R i ^ 2

/-- **Theorem 3.3** (corrected). For convex `f`, step sizes `γ_t = 2/(√t + 2)` and penalty
parameters `λ_{t+1} = λ_t + λ_0 (√t + 2)^{-2}` with `λ_0 > 0`, for every `t ≥ 1`
`0 ≤ H_t ≤ 2R((λ_0(2 ln(√t + 2) + 1/4) + L)/(√t + 2) + 4λ_0/(√t + 2)²)`. Moreover
`F_{λ_t}(x_t)` converges to the optimal value of the splitting problem, `dist²_D(x_t) → 0`, and the
average of every limit of a subsequence of the iterates solves the splitting problem. -/
def ConvexRate : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (ω : ι → ℝ) (C : ι → Set H) (R : ι → ℝ) (f : H → ℝ) (grad : H → H) (L lam0 : ℝ)
    (lam : ℕ → ℝ) (x v xs : ℕ → ι → H) (xhat : H), IsSplitSetting ω C R f grad L →
    ConvexOn ℝ (minkowski ω C) f → 0 < lam0 → lam 0 = lam0 →
    (∀ t : ℕ, lam (t + 1) = lam t + lam0 / (Real.sqrt t + 2) ^ 2) →
    IsSCGRun ω C grad lam (fun t => 2 / (Real.sqrt t + 2)) x v →
    (∀ t, xs t ∈ Set.pi Set.univ C ∧
      ∀ y ∈ Set.pi Set.univ C, penalized ω f (lam t) (xs t) ≤ penalized ω f (lam t) y) →
    xhat ∈ ⋂ i, C i → (∀ y ∈ ⋂ i, C i, f xhat ≤ f y) →
      (∀ t : ℕ, 1 ≤ t →
        0 ≤ penalized ω f (lam t) (x t) - penalized ω f (lam t) (xs t) ∧
        penalized ω f (lam t) (x t) - penalized ω f (lam t) (xs t) ≤
          2 * (∑ i, ω i * R i ^ 2) * ((lam0 * (2 * Real.log (Real.sqrt t + 2) + 1 / 4) + L) /
            (Real.sqrt t + 2) + 4 * lam0 / (Real.sqrt t + 2) ^ 2)) ∧
      Tendsto (fun t => penalized ω f (lam t) (x t)) atTop (𝓝 (f xhat)) ∧
      Tendsto (fun t => diagDistSq ω (x t)) atTop (𝓝 0) ∧
      ∀ (xbar : ι → H) (φ : ℕ → ℕ), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 xbar) →
        avg ω xbar ∈ ⋂ i, C i ∧ f (avg ω xbar) = f xhat

/-- **Theorem 3.3 fails at `t = 0`.** With one set `C = [0, 1] ⊂ ℝ`, `f(s) = 10s`, `L = λ_0 = 1`
and the starting point `x_0 = 1`, the gap `H_0 = 10` exceeds the bound
`2((2 ln 2 + 1/4 + 1)/2 + 1) ≈ 4.64` claimed for `t = 0`. -/
def ConvexRateFailsAtZero : Prop :=
  ∃ (C : Fin 1 → Set ℝ) (R : Fin 1 → ℝ) (f : ℝ → ℝ) (grad : ℝ → ℝ) (L lam0 : ℝ)
    (x0 xs0 : Fin 1 → ℝ),
    IsSplitSetting (fun _ => 1) C R f grad L ∧ ConvexOn ℝ (minkowski (fun _ => 1) C) f ∧
    0 < lam0 ∧ x0 ∈ Set.pi Set.univ C ∧ xs0 ∈ Set.pi Set.univ C ∧
    (∀ y ∈ Set.pi Set.univ C,
      penalized (fun _ => 1) f lam0 xs0 ≤ penalized (fun _ => 1) f lam0 y) ∧
    2 * (∑ i, R i ^ 2) * ((lam0 * (2 * Real.log (Real.sqrt 0 + 2) + 1 / 4) + L) /
        (Real.sqrt 0 + 2) + 4 * lam0 / (Real.sqrt 0 + 2) ^ 2) <
      penalized (fun _ => 1) f lam0 x0 - penalized (fun _ => 1) f lam0 xs0

/-- **Lemma 3.5.** Let `x` lie in the product, `λ ≥ 0`, and let `w` be an oracle answer for
`∇F_λ(x)` (componentwise linear minimizers). For every `v ∈ ⋂_i C_i`, the gap at the diagonal point
`(v, …, v)` is `⟪∇f(Ax), Ax - v⟫ + λ dist²_D(x)`; it is at most the Frank–Wolfe gap at `w` and at
least `-‖∇f(Ax)‖ ∑_i ω_i R_i`. -/
def GapBound : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ω : ι → ℝ) (C : ι → Set H) (R : ι → ℝ) (grad : H → H) (lam : ℝ) (x w : ι → H),
    IsWeights ω → (∀ i, ∀ a ∈ C i, ∀ b ∈ C i, ‖a - b‖ ≤ R i) → 0 ≤ lam →
    x ∈ Set.pi Set.univ C →
    (∀ i, w i ∈ C i ∧ ∀ z ∈ C i, ⟪penGrad ω grad lam x i, w i⟫_ℝ ≤ ⟪penGrad ω grad lam x i, z⟫_ℝ) →
    ∀ v ∈ ⋂ i, C i,
      scgGap ω grad lam x (fun _ => v) = ⟪grad (avg ω x), avg ω x - v⟫_ℝ + lam * diagDistSq ω x ∧
      scgGap ω grad lam x (fun _ => v) ≤ scgGap ω grad lam x w ∧
      -(‖grad (avg ω x)‖ * ∑ i, ω i * R i) ≤ scgGap ω grad lam x (fun _ => v)

/-- **Theorem 3.6** (rate). For `L`-smooth `f` with `‖∇f‖ ≤ β` on `∑_i ω_i C_i`, step sizes
`γ_t = 1/√(t+1)` and penalty parameters `λ_t = λ_0 ∑_{k<t} 1/(k+1)` (`t ≥ 1`), the Frank–Wolfe gaps
of the penalized problems are nonnegative and their averages satisfy
`(1/t) ∑_{k<t} G_k ≤ (β ∑ ω_i R_i + (L + 2λ_0) ∑ ω_i R_i²)/√t + (ln t/√t) 2λ_0 ∑ ω_i R_i²`. -/
def NonconvexRate : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (ω : ι → ℝ) (C : ι → Set H) (R : ι → ℝ) (f : H → ℝ) (grad : H → H) (L lam0 β : ℝ)
    (lam : ℕ → ℝ) (x v : ℕ → ι → H), IsSplitSetting ω C R f grad L → 0 < lam0 →
    (∀ y ∈ minkowski ω C, ‖grad y‖ ≤ β) → lam 0 = lam0 →
    (∀ t : ℕ, 1 ≤ t → lam t = lam0 * ∑ k ∈ Finset.range t, 1 / ((k : ℝ) + 1)) →
    IsSCGRun ω C grad lam (fun t => 1 / Real.sqrt ((t : ℝ) + 1)) x v →
      (∀ t, 0 ≤ scgGap ω grad (lam t) (x t) (v t)) ∧
      ∀ t : ℕ, 1 ≤ t → (∑ k ∈ Finset.range t, scgGap ω grad (lam k) (x k) (v k)) / t ≤
        (β * ∑ i, ω i * R i + (L + 2 * lam0) * ∑ i, ω i * R i ^ 2) / Real.sqrt t +
          Real.log t / Real.sqrt t * (2 * lam0 * ∑ i, ω i * R i ^ 2)

/-- **Theorem 3.6** (stationarity). In the setting of the rate, if `∇f` is continuous on
`∑_i ω_i C_i`, some subsequence of the gaps tends to zero, and along every subsequence on which the
gaps tend to zero, every limit `x̄` of the iterates has a feasible average `Ax̄ ∈ ⋂_i C_i` that is
stationary for the splitting problem: `⟪∇f(Ax̄), Ax̄ - w⟫ ≤ 0` for all `w ∈ ⋂_i C_i`. -/
def NonconvexStationarity : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (ω : ι → ℝ) (C : ι → Set H) (R : ι → ℝ) (f : H → ℝ) (grad : H → H) (L lam0 β : ℝ)
    (lam : ℕ → ℝ) (x v : ℕ → ι → H), IsSplitSetting ω C R f grad L → 0 < lam0 →
    (∀ y ∈ minkowski ω C, ‖grad y‖ ≤ β) → ContinuousOn grad (minkowski ω C) → lam 0 = lam0 →
    (∀ t : ℕ, 1 ≤ t → lam t = lam0 * ∑ k ∈ Finset.range t, 1 / ((k : ℝ) + 1)) →
    IsSCGRun ω C grad lam (fun t => 1 / Real.sqrt ((t : ℝ) + 1)) x v →
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k => scgGap ω grad (lam (φ k)) (x (φ k)) (v (φ k))) atTop (𝓝 0)) ∧
      ∀ (φ : ℕ → ℕ) (xbar : ι → H), StrictMono φ →
        Tendsto (fun k => scgGap ω grad (lam (φ k)) (x (φ k)) (v (φ k))) atTop (𝓝 0) →
        Tendsto (x ∘ φ) atTop (𝓝 xbar) →
          avg ω xbar ∈ ⋂ i, C i ∧ ∀ w ∈ ⋂ i, C i, ⟪grad (avg ω xbar), avg ω xbar - w⟫_ℝ ≤ 0

end Lemmata.SplitCG
