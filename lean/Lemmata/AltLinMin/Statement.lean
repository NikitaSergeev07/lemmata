module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# Alternating linear minimization: statements

Two convex sets `P` and `Q` in a real inner product space. Von Neumann's alternating projections
(Algorithm 1) project alternately onto `P` and `Q`; alternating linear minimizations (ALM,
Algorithm 3) replace each projection by one Frank–Wolfe step for `‖x - y‖²` in one block, which
needs only a linear minimization oracle. Runs are predicates: every choice of nearest points and
every answer of the oracles is allowed.
-/

namespace Lemmata.AltLinMin

open scoped InnerProductSpace

universe u

section Defs

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `p` is a nearest point of `P` to `z`, i.e., a projection of `z` onto `P`. -/
def IsProj (P : Set E) (z p : E) : Prop := p ∈ P ∧ ∀ q ∈ P, ‖z - p‖ ≤ ‖z - q‖

/-- A run of von Neumann's alternating projections (Algorithm 1) from `y 0`: `x (t+1)` is a
projection of `y t` onto `P`, and `y (t+1)` a projection of `x (t+1)` onto `Q`. The point `x 0`
is not used. -/
def IsPOCSRun (P Q : Set E) (x y : ℕ → E) : Prop :=
  ∀ t, IsProj P (y t) (x (t + 1)) ∧ IsProj Q (x (t + 1)) (y (t + 1))

/-- `z₁ ∈ P` and `z₂ ∈ Q` have minimal distance. -/
def IsMinPair (P Q : Set E) (z₁ z₂ : E) : Prop :=
  z₁ ∈ P ∧ z₂ ∈ Q ∧ ∀ x ∈ P, ∀ y ∈ Q, ‖z₁ - z₂‖ ≤ ‖x - y‖

/-- `v` minimizes the linear function `⟪c, ·⟫` over `P`: an answer of the linear minimization
oracle of `P`. -/
def IsLinMin (P : Set E) (c v : E) : Prop := v ∈ P ∧ ∀ x ∈ P, ⟪c, v⟫_ℝ ≤ ⟪c, x⟫_ℝ

/-- A run of alternating linear minimizations (Algorithm 3) with step sizes `γ`:
`u_t = argmin_{x ∈ P} ⟪x_t - y_t, x⟫`, `x_{t+1} = x_t + γ_t (u_t - x_t)`,
`v_t = argmin_{y ∈ Q} ⟪y_t - x_{t+1}, y⟫` and `y_{t+1} = y_t + γ_t (v_t - y_t)`. -/
def IsALMRun (P Q : Set E) (γ : ℕ → ℝ) (x y u v : ℕ → E) : Prop :=
  x 0 ∈ P ∧ y 0 ∈ Q ∧ ∀ t, IsLinMin P (x t - y t) (u t) ∧ x (t + 1) = x t + γ t • (u t - x t) ∧
    IsLinMin Q (y t - x (t + 1)) (v t) ∧ y (t + 1) = y t + γ t • (v t - y t)

end Defs

/-- The agnostic step-size rule `γ_t = 2/(t + 2)`. -/
noncomputable def agnostic (t : ℕ) : ℝ := 2 / ((t : ℝ) + 2)

/-- **The projection inequality** (2.1). Projections onto a convex set are firmly nonexpansive:
`‖Π(x) - Π(y)‖² + ‖x - Π(x) - y + Π(y)‖² ≤ ‖x - y‖²`. -/
def ProjectionInequality : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : Set E), Convex ℝ P →
    ∀ x y p q : E, IsProj P x p → IsProj P y q →
      ‖p - q‖ ^ 2 + ‖(x - p) - (y - q)‖ ^ 2 ≤ ‖x - y‖ ^ 2

/-- **The distance vector** (2.2). For a pair `(z₁, z₂)` of minimal distance between convex sets,
`⟪x - y, z₁ - z₂⟫ ≥ ‖z₁ - z₂‖²` for all `x ∈ P` and `y ∈ Q`; in particular, all pairs of minimal
distance have the same difference `z₁ - z₂`. -/
def DistanceVector : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P Q : Set E), Convex ℝ P →
    Convex ℝ Q → ∀ z₁ z₂ : E, IsMinPair P Q z₁ z₂ →
      (∀ x ∈ P, ∀ y ∈ Q, ‖z₁ - z₂‖ ^ 2 ≤ ⟪x - y, z₁ - z₂⟫_ℝ) ∧
      ∀ w₁ w₂ : E, IsMinPair P Q w₁ w₂ → w₁ - w₂ = z₁ - z₂

/-- **Proposition 2.1** (the rate of alternating projections). For convex sets, a pair
`(z₁, z₂)` of minimal distance and `d = z₂ - z₁`, every run of Algorithm 1 satisfies
`∑_{t < T} (‖y_t - x_{t+1} - d‖² + ‖x_{t+1} - y_{t+1} + d‖²) ≤ ‖y₀ - z₂‖²`. -/
def POCSRate : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P Q : Set E), Convex ℝ P →
    Convex ℝ Q → ∀ x y : ℕ → E, IsPOCSRun P Q x y → ∀ z₁ z₂ : E, IsMinPair P Q z₁ z₂ →
      ∀ T : ℕ, ∑ t ∈ Finset.range T, (‖y t - x (t + 1) - (z₂ - z₁)‖ ^ 2 +
        ‖x (t + 1) - y (t + 1) + (z₂ - z₁)‖ ^ 2) ≤ ‖y 0 - z₂‖ ^ 2

/-- **Proposition 2.1** (convergence). For compact convex sets, the iterates of every run of
Algorithm 1 converge to a pair of minimal distance. -/
def POCSConvergence : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P Q : Set E), IsCompact P →
    IsCompact Q → Convex ℝ P → Convex ℝ Q → ∀ x y : ℕ → E, IsPOCSRun P Q x y →
      ∃ xl yl : E, IsMinPair P Q xl yl ∧ Filter.Tendsto x Filter.atTop (nhds xl) ∧
        Filter.Tendsto y Filter.atTop (nhds yl)

/-- **Proposition 2.1** (intersecting sets, (2.4)). If `z ∈ P ∩ Q`, every run of Algorithm 1
satisfies `‖x_T - y_T‖² ≤ ‖y₀ - z‖²/T` for `T ≥ 1`. -/
def POCSIntersect : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P Q : Set E), Convex ℝ P →
    Convex ℝ Q → ∀ x y : ℕ → E, IsPOCSRun P Q x y → ∀ z ∈ P ∩ Q, ∀ T : ℕ, 1 ≤ T →
      ‖x T - y T‖ ^ 2 ≤ ‖y 0 - z‖ ^ 2 / T

/-- **One round of ALM.** For bounded convex sets and step sizes in `[0, 1]`, every run of
Algorithm 3 satisfies, for all `p ∈ P` and `q ∈ Q`,
`‖x_{t+1} - y_{t+1}‖² ≤ ‖x_t - y_t‖² - 2γ_t ⟪x_t - y_t, x_t - y_t - (p - q)⟫ + γ_t² (D_P + D_Q)²`. -/
def OneRound : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P Q : Set E), Convex ℝ P →
    Convex ℝ Q → Bornology.IsBounded P → Bornology.IsBounded Q →
    ∀ (γ : ℕ → ℝ) (x y u v : ℕ → E), IsALMRun P Q γ x y u v → (∀ t, γ t ∈ Set.Icc (0 : ℝ) 1) →
      ∀ t, ∀ p ∈ P, ∀ q ∈ Q, ‖x (t + 1) - y (t + 1)‖ ^ 2 ≤ ‖x t - y t‖ ^ 2 -
        2 * γ t * ⟪x t - y t, (x t - y t) - (p - q)⟫_ℝ +
          γ t ^ 2 * (Metric.diam P + Metric.diam Q) ^ 2

/-- **Proposition 4.1** (primal bound, agnostic steps). For bounded convex sets, every run of
Algorithm 3 with `γ_t = 2/(t+2)` satisfies `‖x_t - y_t‖² ≤ ‖p - q‖² + 4(D_P + D_Q)²/(t + 2)` for
all `p ∈ P`, `q ∈ Q` and `t ≥ 1`, and the midpoint `z_t = (x_t + y_t)/2` is within
`‖x_t - y_t‖/2` of both sets. -/
def ALMRate : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P Q : Set E), Convex ℝ P →
    Convex ℝ Q → Bornology.IsBounded P → Bornology.IsBounded Q →
    ∀ x y u v : ℕ → E, IsALMRun P Q agnostic x y u v → ∀ t : ℕ, 1 ≤ t →
      (∀ p ∈ P, ∀ q ∈ Q, ‖x t - y t‖ ^ 2 ≤
        ‖p - q‖ ^ 2 + 4 * (Metric.diam P + Metric.diam Q) ^ 2 / (t + 2)) ∧
      Metric.infDist ((1 / 2 : ℝ) • (x t + y t)) P ≤ ‖x t - y t‖ / 2 ∧
      Metric.infDist ((1 / 2 : ℝ) • (x t + y t)) Q ≤ ‖x t - y t‖ / 2

/-- **Proposition 4.1** (dual gap, agnostic steps). For bounded convex sets and every `T ≥ 1`,
some iterate `1 ≤ τ ≤ T` of Algorithm 3 with `γ_t = 2/(t+2)` satisfies
`‖x_τ - y_τ‖² - ⟪x_τ - y_τ, p - q⟫ ≤ 6.75 (D_P + D_Q)²/(T + 2)` for all `p ∈ P` and `q ∈ Q`. -/
def ALMGapRate : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P Q : Set E), Convex ℝ P →
    Convex ℝ Q → Bornology.IsBounded P → Bornology.IsBounded Q →
    ∀ x y u v : ℕ → E, IsALMRun P Q agnostic x y u v → ∀ T : ℕ, 1 ≤ T →
      ∃ τ, 1 ≤ τ ∧ τ ≤ T ∧ ∀ p ∈ P, ∀ q ∈ Q, ‖x τ - y τ‖ ^ 2 - ⟪x τ - y τ, p - q⟫_ℝ ≤
        27 / 4 * (Metric.diam P + Metric.diam Q) ^ 2 / (T + 2)

/-- **Corollary 4.3** (certifying `P ∩ Q = ∅`, agnostic steps). If
`‖x_t - y_t‖² > 4(D_P + D_Q)²/(t + 2)` for some `t ≥ 1`, then `P` and `Q` are disjoint. If all
points of `P` and `Q` are at distance at least `δ > 0`, this test succeeds at every `t ≥ 1` with
`(t + 2)δ² > 4(D_P + D_Q)²`. -/
def CertifyDisjoint : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P Q : Set E), Convex ℝ P →
    Convex ℝ Q → Bornology.IsBounded P → Bornology.IsBounded Q →
    ∀ x y u v : ℕ → E, IsALMRun P Q agnostic x y u v →
      (∀ t : ℕ, 1 ≤ t → 4 * (Metric.diam P + Metric.diam Q) ^ 2 / (t + 2) < ‖x t - y t‖ ^ 2 →
        Disjoint P Q) ∧
      ∀ δ : ℝ, 0 < δ → (∀ p ∈ P, ∀ q ∈ Q, δ ≤ ‖p - q‖) → ∀ t : ℕ, 1 ≤ t →
        4 * (Metric.diam P + Metric.diam Q) ^ 2 < (t + 2) * δ ^ 2 →
        4 * (Metric.diam P + Metric.diam Q) ^ 2 / (t + 2) < ‖x t - y t‖ ^ 2

/-- **Corollary 4.4** (certifying `P ∩ Q = ∅` without diameters, agnostic steps). If all points of
`P` and `Q` are at distance at least `δ > 0`, then for every `T ≥ 1` with
`(T + 2)δ² > 6.75 (D_P + D_Q)²` some iterate `1 ≤ τ ≤ T` gives the separating certificate
`⟪x_τ - y_τ, p - q⟫ ≥ m > 0` for all `p ∈ P`, `q ∈ Q`. For a pair `(z₁, z₂)` of minimal distance
`δ = ‖z₁ - z₂‖ > 0`, every iterate `t ≥ 1` with `(t + 2)δ⁴ > 4(D_P + D_Q)⁴` gives it. -/
def CertifySeparation : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P Q : Set E), Convex ℝ P →
    Convex ℝ Q → Bornology.IsBounded P → Bornology.IsBounded Q →
    ∀ x y u v : ℕ → E, IsALMRun P Q agnostic x y u v →
      (∀ δ : ℝ, 0 < δ → (∀ p ∈ P, ∀ q ∈ Q, δ ≤ ‖p - q‖) → ∀ T : ℕ, 1 ≤ T →
        27 * (Metric.diam P + Metric.diam Q) ^ 2 < 4 * (T + 2) * δ ^ 2 →
        ∃ τ, 1 ≤ τ ∧ τ ≤ T ∧ ∃ m > 0, ∀ p ∈ P, ∀ q ∈ Q, m ≤ ⟪x τ - y τ, p - q⟫_ℝ) ∧
      ∀ z₁ z₂ : E, IsMinPair P Q z₁ z₂ → z₁ ≠ z₂ → ∀ t : ℕ, 1 ≤ t →
        4 * (Metric.diam P + Metric.diam Q) ^ 4 < (t + 2) * ‖z₁ - z₂‖ ^ 4 →
        ∃ m > 0, ∀ p ∈ P, ∀ q ∈ Q, m ≤ ⟪x t - y t, p - q⟫_ℝ

/-- **Observation 4.6.** For finite sets `A` and `B` there is `ε > 0` such that for all `U ⊆ A` and
`V ⊆ B`, if `conv(U)` and `conv(V)` have points at distance less than `ε`, they intersect. -/
def VertexSeparation : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A B : Finset E),
    ∃ ε > 0, ∀ U ⊆ A, ∀ V ⊆ B, ∀ p ∈ convexHull ℝ (U : Set E), ∀ q ∈ convexHull ℝ (V : Set E),
      ‖p - q‖ < ε → (convexHull ℝ (U : Set E) ∩ convexHull ℝ (V : Set E)).Nonempty

/-- **Remark 4.7** (exact recovery for polytopes). For `P = conv(A)` and `Q = conv(B)` with finite
`A` and `B` there is `ε > 0` such that, for every run of Algorithm 3 with `γ_t = 2/(t+2)` whose
oracles answer points of `A` and `B`, once `‖x_t - y_t‖ < ε` for some `t ≥ 1`, the convex hulls of
the answers `u_0, …, u_{t-1}` and `v_0, …, v_{t-1}` intersect; a common point is found by a linear
feasibility program. -/
def ExactRecovery : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A B : Finset E),
    ∃ ε > 0, ∀ x y u v : ℕ → E,
      IsALMRun (convexHull ℝ (A : Set E)) (convexHull ℝ (B : Set E)) agnostic x y u v →
      (∀ t, u t ∈ A) → (∀ t, v t ∈ B) → ∀ t : ℕ, 1 ≤ t → ‖x t - y t‖ < ε →
        (convexHull ℝ (u '' Set.Iio t) ∩ convexHull ℝ (v '' Set.Iio t)).Nonempty

end Lemmata.AltLinMin
