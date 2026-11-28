module

public import Lemmata.FrankWolfe.Statement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Basic.Real.Sign

@[expose] public section

/-!
# Curvature-dependent lower bounds for Frank–Wolfe: statements

The model problem of Halbey, Roux and Pokutta projects `e₁` onto the unit `ℓ^p` ball: minimize
`f(x) = ‖x - e₁‖²` over `B_p` with Frank–Wolfe and exact line search. This file states the claims;
the proofs are in the other files of this directory.
-/

namespace Lemmata.FWCurvatureLB

open Lemmata.FrankWolfe

/-- The Hölder conjugate `q = p/(p - 1)` of `p`. -/
noncomputable def conj (p : ℝ) : ℝ := p / (p - 1)

/-- The unit ball `B_p` of the `ℓ^p` norm in `ℝ^d`, as a subset of Euclidean space. -/
def lpBall (p : ℝ) (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∑ i, |x i| ^ p ≤ 1}

/-- The vertex of Lemma 6 for the direction `g`: `v_i = -sign(g_i) |g_i|^{q-1} / ‖g‖_q^{q-1}`. -/
noncomputable def lmoVertex (p : ℝ) {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => -(Real.sign (g i) * |g i| ^ (conj p - 1)) /
    (∑ j, |g j| ^ conj p) ^ ((conj p - 1) / conj p))

section Model

variable (n : ℕ)

/-- The first unit vector `e₁` of `ℝ^{n+2}`. -/
noncomputable def e1 : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 0 1

/-- The second unit vector `e₂` of `ℝ^{n+2}`. -/
noncomputable def e2 : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 1 1

/-- The model objective `f(x) = ‖x - e₁‖²`: the projection of `e₁` onto the feasible set. -/
noncomputable def projObj (x : EuclideanSpace ℝ (Fin (n + 2))) : ℝ := ‖x - e1 n‖ ^ 2

/-- The plane spanned by `e₁` and `e₂`. -/
def span12 : Set (EuclideanSpace ℝ (Fin (n + 2))) := {x | ∀ i : Fin (n + 2), 2 ≤ (i : ℕ) → x i = 0}

end Model

/-- Exact line search: every step size minimizes `f` on the segment from the iterate to the
atom. -/
def IsExactLineSearch {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) (x v : ℕ → E)
    (γ : ℕ → ℝ) : Prop :=
  ∀ t, ∀ s ∈ Set.Icc (0 : ℝ) 1, f (x t + γ t • (v t - x t)) ≤ f (x t + s • (v t - x t))

/-- A Frank–Wolfe run with exact line search (Algorithm 1), with any tie-breaking. -/
def IsELSRun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (f : E → ℝ)
    (x v : ℕ → E) (γ : ℕ → ℝ) : Prop :=
  IsFWRun C (fderiv ℝ f) x v γ ∧ IsExactLineSearch f x v γ

section Dynamics

variable (p : ℝ)

/-- `M = (u^q + |w|^q)^{1/q}`, half the dual norm of the gradient at `(1 - u, w)`. -/
noncomputable def mQ (u w : ℝ) : ℝ := (u ^ conj p + |w| ^ conj p) ^ (1 / conj p)

/-- The first coordinate `v₁ = u^{q-1}/M^{q-1}` of the atom. -/
noncomputable def vOne (u w : ℝ) : ℝ := u ^ (conj p - 1) / mQ p u w ^ (conj p - 1)

/-- The second coordinate `v₂ = -sign(w) |w|^{q-1}/M^{q-1}` of the atom. -/
noncomputable def vTwo (u w : ℝ) : ℝ :=
  -(|w| ^ (conj p - 1) / mQ p u w ^ (conj p - 1)) * Real.sign w

/-- The first coordinate `d₁ = v₁ - 1 + u` of the direction `v - x`. -/
noncomputable def dOne (u w : ℝ) : ℝ := vOne p u w - 1 + u

/-- The second coordinate `d₂ = v₂ - w` of the direction `v - x`. -/
noncomputable def dTwo (u w : ℝ) : ℝ := vTwo p u w - w

/-- The exact line search step `γ = (M - u + u² + w²)/(d₁² + d₂²)`, when at most `1`. -/
noncomputable def gammaStar (u w : ℝ) : ℝ :=
  (mQ p u w - u + u ^ 2 + w ^ 2) / (dOne p u w ^ 2 + dTwo p u w ^ 2)

end Dynamics

/-- The constant `C_p = (p/(p+1))^{1/q}` of the slow curve. -/
noncomputable def cP (p : ℝ) : ℝ := (p / (p + 1)) ^ (1 / conj p)

/-- The constant `D_p = C_p (p-1)(3p+1)/(2p(p+1)²)` of the slow curve. -/
noncomputable def dP (p : ℝ) : ℝ := cP p * ((p - 1) * (3 * p + 1) / (2 * p * (p + 1) ^ 2))

/-- The slow initialization (5): `x₀ = (1 - u₀) e₁ + (C_p + D_p u₀) u₀^{1+α} e₂`, `α = (p-1)/p`. -/
noncomputable def slowStart (p : ℝ) (n : ℕ) (u : ℝ) : EuclideanSpace ℝ (Fin (n + 2)) :=
  (1 - u) • e1 n + ((cP p + dP p * u) * u ^ (1 + (p - 1) / p)) • e2 n

/-- The objective (9) of Section 3: `g(x) = μ^{-1/θ} ‖x - e₁‖^{1/θ}`. -/
noncomputable def hebObj (μ θ : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  μ ^ (-1 / θ) * ‖x - e1 n‖ ^ (1 / θ)

/-- **Lemma 6** (the linear minimization oracle of `B_p`). For `p > 1` and `g ≠ 0`, the vertex
`v_i = -sign(g_i) |g_i|^{q-1}/‖g‖_q^{q-1}` lies in `B_p`, attains `⟨g, v⟩ = -‖g‖_q`, and is the
unique minimizer of `⟨g, ·⟩` over `B_p`. -/
def LmoClosedForm : Prop :=
  ∀ (d : ℕ) (p : ℝ), 1 < p → ∀ g : EuclideanSpace ℝ (Fin d), g ≠ 0 →
    lmoVertex p g ∈ lpBall p d ∧
    inner ℝ g (lmoVertex p g) = -(∑ i, |g i| ^ conj p) ^ (1 / conj p) ∧
    (∀ w ∈ lpBall p d, inner ℝ g (lmoVertex p g) ≤ inner ℝ g w) ∧
    ∀ w ∈ lpBall p d, inner ℝ g w ≤ inner ℝ g (lmoVertex p g) → w = lmoVertex p g

/-- `B_p` is `p`-uniformly convex for `p ≥ 2`, with respect to the Euclidean norm. -/
def LpBallUniformlyConvex : Prop :=
  ∀ (d : ℕ) (p : ℝ), 2 ≤ p → ∃ α > 0, IsUniformlyConvexSet (lpBall p d) α p

/-- The model problem: `f(x) = ‖x - e₁‖²` is `2`-smooth and `2`-strongly convex, and `e₁` is its
unique minimizer over `B_p`. -/
def ModelProblem : Prop :=
  ∀ (n : ℕ) (p : ℝ), 1 ≤ p →
    IsSmooth (projObj n) 2 ∧ StrongConvexOn Set.univ 2 (projObj n) ∧
      minimizers (lpBall p (n + 2)) (projObj n) = {e1 n}

/-- **Proposition 3** (confinement). Frank–Wolfe with exact line search for the model problem,
started in the plane of `e₁` and `e₂`, stays in this plane. -/
def Confinement : Prop :=
  ∀ (n : ℕ) (p : ℝ), 1 < p → ∀ (x v : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ),
    IsELSRun (lpBall p (n + 2)) (projObj n) x v γ → x 0 ∈ span12 n → ∀ t, x t ∈ span12 n

/-- **Proposition 7** (one step in the plane). At `x = (1 - u) e₁ + w e₂` with `u > 0`, the atom
is `v₁ e₁ + v₂ e₂`, `u d₁ - w d₂ = M - u + u² + w²`, and `γ⋆ > 0`; if `γ⋆ ≤ 1`, every exact line
search step from `x` has step size `γ⋆` and moves to `(1 - u') e₁ + w' e₂` with `u' = u - γ⋆ d₁`
and `w' = w + γ⋆ d₂`. -/
def OneStep : Prop :=
  ∀ (n : ℕ) (p : ℝ), 1 < p → ∀ u w : ℝ, 0 < u →
    lmoVertex p (2 • ((1 - u) • e1 n + w • e2 n - e1 n)) = vOne p u w • e1 n + vTwo p u w • e2 n ∧
    u * dOne p u w - w * dTwo p u w = mQ p u w - u + u ^ 2 + w ^ 2 ∧ 0 < gammaStar p u w ∧
    ∀ (x v : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ) (t : ℕ),
      IsELSRun (lpBall p (n + 2)) (projObj n) x v γ → x t = (1 - u) • e1 n + w • e2 n →
      gammaStar p u w ≤ 1 →
      v t = vOne p u w • e1 n + vTwo p u w • e2 n ∧ γ t = gammaStar p u w ∧
      x (t + 1) = (1 - (u - gammaStar p u w * dOne p u w)) • e1 n +
        (w + gammaStar p u w * dTwo p u w) • e2 n

/-- **Corollary 8** (the ratio identity). For `u > 0` and `w ≠ 0`, with
`P = |w|(1 - v₁) + u|v₂| > 0`, the next point has `u' = |d₂| P/(d₁² + d₂²)` and
`|w'| = |d₁| P/(d₁² + d₂²)`; in particular `w' ≠ 0` if `d₁ ≠ 0`. -/
def RatioIdentity : Prop :=
  ∀ (p : ℝ), 1 < p → ∀ u w : ℝ, 0 < u → w ≠ 0 →
    0 < |w| * (1 - vOne p u w) + u * |vTwo p u w| ∧
    u - gammaStar p u w * dOne p u w = |dTwo p u w| * (|w| * (1 - vOne p u w) + u * |vTwo p u w|) /
      (dOne p u w ^ 2 + dTwo p u w ^ 2) ∧
    |w + gammaStar p u w * dTwo p u w| =
      |dOne p u w| * (|w| * (1 - vOne p u w) + u * |vTwo p u w|) /
        (dOne p u w ^ 2 + dTwo p u w ^ 2) ∧
    (dOne p u w ≠ 0 → w + gammaStar p u w * dTwo p u w ≠ 0)

/-- **Lemma 11** (the slow start is feasible). For `p > 1`, the slow initialization lies in the
interior of `B_p` for all small `u₀ > 0`. -/
def SlowStartFeasible : Prop :=
  ∀ (n : ℕ) (p : ℝ), 1 < p → ∃ uFeas > 0, ∀ u ∈ Set.Ioc (0 : ℝ) uFeas,
    ∑ i, |slowStart p n u i| ^ p < 1

/-- Short steps are exact line search steps for the model objective (`L = 2`): for `x ≠ v` with
`f'(x)(x - v) ≥ 0`, the short step `min{1, f'(x)(x - v)/(2‖x - v‖²)}` is the unique minimizer of
`f` on the segment from `x` to `v`. -/
def ShortStepExact : Prop :=
  ∀ (n : ℕ) (x v : EuclideanSpace ℝ (Fin (n + 2))), x ≠ v →
    0 ≤ fderiv ℝ (projObj n) x (x - v) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, projObj n (x + min 1 (fderiv ℝ (projObj n) x (x - v) /
      (2 * ‖x - v‖ ^ 2)) • (v - x)) ≤ projObj n (x + s • (v - x))) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, projObj n (x + s • (v - x)) ≤ projObj n (x + min 1
      (fderiv ℝ (projObj n) x (x - v) / (2 * ‖x - v‖ ^ 2)) • (v - x)) →
      s = min 1 (fderiv ℝ (projObj n) x (x - v) / (2 * ‖x - v‖ ^ 2))

/-- **Proposition 15** (the power transform). For `μ > 0` and `θ ∈ (0, 1/2]`, Frank–Wolfe with
exact line search runs identically for `f(x) = ‖x - e₁‖²` and for `g = μ^{-1/θ} f^{1/(2θ)}`, on
every feasible set. -/
def PowerExtension : Prop :=
  ∀ (n : ℕ) (μ θ : ℝ), 0 < μ → 0 < θ → θ ≤ 1 / 2 →
    ∀ (C : Set (EuclideanSpace ℝ (Fin (n + 2)))) (x v : ℕ → EuclideanSpace ℝ (Fin (n + 2)))
      (γ : ℕ → ℝ), IsELSRun C (projObj n) x v γ ↔ IsELSRun C (hebObj μ θ n) x v γ

/-- **Theorem 5, the objective.** For `μ > 0` and `θ ∈ (0, 1/2]`, `g(x) = μ^{-1/θ} ‖x - e₁‖^{1/θ}`
has the unique minimizer `e₁` over `B_p` and satisfies the `(μ, θ)`-Hölderian error bound
there. -/
def HEBObjective : Prop :=
  ∀ (n : ℕ) (p μ θ : ℝ), 1 ≤ p → 0 < μ → 0 < θ → θ ≤ 1 / 2 →
    minimizers (lpBall p (n + 2)) (hebObj μ θ n) = {e1 n} ∧
    IsHolderErrorBound (lpBall p (n + 2)) (hebObj μ θ n) μ θ

/-- The constant `((p+1)/p)² (p/(4(p-1)))^{p/(p-1)}` of Theorem 4. -/
noncomputable def lbConst (p : ℝ) : ℝ := ((p + 1) / p) ^ 2 * (p / (4 * (p - 1))) ^ (p / (p - 1))

/-- The constant `μ^{-1/θ} ((p+1)/p)^{1/θ} (p/(4(p-1)))^{p/(2θ(p-1))}` of Theorem 5. -/
noncomputable def hebConst (p μ θ : ℝ) : ℝ :=
  μ ^ (-1 / θ) * ((p + 1) / p) ^ (1 / θ) * (p / (4 * (p - 1))) ^ (p / (2 * θ * (p - 1)))

/-- **Proposition 13** (tracking the slow curve), for `p ≥ 3`. For every small `u₀ > 0`, every run
of Frank–Wolfe with exact line search for the model problem from the slow start stays in the plane
of `e₁` and `e₂` with `x_{t,1} < 1` and `x_{t,2} ≠ 0`, `u_t = 1 - x_{t,1} → 0`, and the scaled
variable `|x_{t,2}|/u_t^{1+α}` tends to `C_p`. -/
def SlowTracking : Prop :=
  ∀ (n : ℕ) (p : ℝ), 3 ≤ p → ∃ u₁ > 0, ∀ u₀ ∈ Set.Ioc (0 : ℝ) u₁,
    ∀ (x v : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ),
      IsELSRun (lpBall p (n + 2)) (projObj n) x v γ → x 0 = slowStart p n u₀ →
      (∀ t, x t ∈ span12 n ∧ x t 0 < 1 ∧ x t 1 ≠ 0) ∧
      Filter.Tendsto (fun t => 1 - x t 0) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => |x t 1| / (1 - x t 0) ^ (1 + (p - 1) / p)) Filter.atTop
        (nhds (cP p))

/-- **Proposition 14** (the contraction law), for `p ≥ 3`. Along such a run, the residual
`r_t = ‖x_t - e₁‖` satisfies `1 - r_{t+1}/r_t = 2 C_p² r_t^κ (1 + o(1))` with `κ = 2(p-1)/p`. -/
def ContractionLaw : Prop :=
  ∀ (n : ℕ) (p : ℝ), 3 ≤ p → ∃ u₁ > 0, ∀ u₀ ∈ Set.Ioc (0 : ℝ) u₁,
    ∀ (x v : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ),
      IsELSRun (lpBall p (n + 2)) (projObj n) x v γ → x 0 = slowStart p n u₀ →
      Filter.Tendsto (fun t => (1 - ‖x (t + 1) - e1 n‖ / ‖x t - e1 n‖) /
        ‖x t - e1 n‖ ^ (2 * ((p - 1) / p))) Filter.atTop (nhds (2 * cP p ^ 2))

/-- **Theorem 4** (the lower bound), for `p ≥ 3`. For every small `u₀ > 0`, the slow start lies in
`B_p`, and every run of Frank–Wolfe with exact line search for the model problem started there
satisfies `(f(x_T) - f(e₁)) T^{p/(p-1)} → ((p+1)/p)² (p/(4(p-1)))^{p/(p-1)}`; in particular
`f(x_T) - f(e₁) ≥ c T^{-p/(p-1)}` for some `c > 0` and all `T ≥ 1`. -/
def LowerBound : Prop :=
  ∀ (n : ℕ) (p : ℝ), 3 ≤ p → ∃ u₁ > 0, ∀ u₀ ∈ Set.Ioc (0 : ℝ) u₁,
    slowStart p n u₀ ∈ lpBall p (n + 2) ∧
    ∀ (x v : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ),
      IsELSRun (lpBall p (n + 2)) (projObj n) x v γ → x 0 = slowStart p n u₀ →
      Filter.Tendsto (fun T : ℕ => (projObj n (x T) - projObj n (e1 n)) * (T : ℝ) ^ (p / (p - 1)))
        Filter.atTop (nhds (lbConst p)) ∧
      ∃ c > 0, ∀ T : ℕ, 1 ≤ T →
        c * (T : ℝ) ^ (-(p / (p - 1))) ≤ projObj n (x T) - projObj n (e1 n)

/-- **Theorem 5** (the lower bound under a Hölderian error bound), for `p ≥ 3`. For `μ > 0` and
`θ ∈ (0, 1/2]`, every run of Frank–Wolfe with exact line search for `g` from the slow start
satisfies `(g(x_T) - g(e₁)) T^{p/(2θ(p-1))} → μ^{-1/θ} ((p+1)/p)^{1/θ} (p/(4(p-1)))^{p/(2θ(p-1))}`;
in particular `g(x_T) - g(e₁) ≥ c T^{-p/(2θ(p-1))}` for some `c > 0` and all `T ≥ 1`. -/
def HEBLowerBound : Prop :=
  ∀ (n : ℕ) (p μ θ : ℝ), 3 ≤ p → 0 < μ → 0 < θ → θ ≤ 1 / 2 →
    ∃ u₁ > 0, ∀ u₀ ∈ Set.Ioc (0 : ℝ) u₁, slowStart p n u₀ ∈ lpBall p (n + 2) ∧
      ∀ (x v : ℕ → EuclideanSpace ℝ (Fin (n + 2))) (γ : ℕ → ℝ),
        IsELSRun (lpBall p (n + 2)) (hebObj μ θ n) x v γ → x 0 = slowStart p n u₀ →
        Filter.Tendsto (fun T : ℕ => (hebObj μ θ n (x T) - hebObj μ θ n (e1 n)) *
          (T : ℝ) ^ (p / (2 * θ * (p - 1)))) Filter.atTop (nhds (hebConst p μ θ)) ∧
        ∃ c > 0, ∀ T : ℕ, 1 ≤ T →
          c * (T : ℝ) ^ (-(p / (2 * θ * (p - 1)))) ≤ hebObj μ θ n (x T) - hebObj μ θ n (e1 n)

end Lemmata.FWCurvatureLB
