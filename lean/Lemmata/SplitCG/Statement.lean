module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Order.Filter.AtTopBot.Basic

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

end Lemmata.SplitCG
