module

public import Lemmata.FrankWolfe.Defs

@[expose] public section

/-!
# Dual prices for Frank–Wolfe algorithms: statements

A polyhedron `P = {z : Az ≤ b}` in a real normed space is given by finitely many continuous linear
functionals `a_i` (the rows of `A`) and right-hand sides `b_i`. Dual prices for a minimizer `v` of a
linear objective `g` over `P` are multipliers `λ ≥ 0` with `g = -λA` and `g v = -λb`; they are the
data that implementations of linear minimization oracles compute to certify optimality. The
statements show how they describe the change of the optimal value of a smooth convex problem
when `b` changes, for approximately optimal points.
-/

namespace Lemmata.FWDualPrices

open Lemmata.FrankWolfe

universe u

section Defs

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- The polyhedron `{z : a_i z ≤ b_i for all i}`, that is `{z : Az ≤ b}` with the rows `a_i`
of `A`. -/
def poly (a : Fin m → StrongDual ℝ E) (b : Fin m → ℝ) : Set E := {z | ∀ i, a i z ≤ b i}

/-- `v` is a Frank–Wolfe vertex for the linear objective `g` over `P`: a minimizer of `g` on `P`. -/
def IsFWVertex (P : Set E) (g : StrongDual ℝ E) (v : E) : Prop := v ∈ P ∧ ∀ z ∈ P, g v ≤ g z

/-- `λ` are dual prices for `v` and the linear objective `g` over `{z : Az ≤ b}`, as in (2.1):
`λ ≥ 0`, `g = -λA` and `g v = -λb`. -/
def IsDualPrice (a : Fin m → StrongDual ℝ E) (b : Fin m → ℝ) (g : StrongDual ℝ E) (v : E)
    (lam : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ g = -∑ i, lam i • a i ∧ g v = -∑ i, lam i * b i

end Defs

/-- **Dual prices certify optimality** (2.1). For `v ∈ P`, `λ ≥ 0` and `g = -λA`, the condition
`g v = -λb` is complementary slackness, `a_i v = b_i` whenever `λ_i > 0`, and dual prices make `v` a
minimizer of `g` over `P`. -/
def DualCertificate : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (a : Fin m → StrongDual ℝ E)
    (b : Fin m → ℝ) (g : StrongDual ℝ E) (v : E) (lam : Fin m → ℝ),
    v ∈ poly a b → (∀ i, 0 ≤ lam i) → g = -∑ i, lam i • a i →
      (IsDualPrice a b g v lam ↔ ∀ i, 0 < lam i → a i v = b i) ∧
      (IsDualPrice a b g v lam → IsFWVertex (poly a b) g v)

/-- **The Frank–Wolfe gap is the complementarity gap** (2.2). For dual prices `λ` of `v`,
`g(x - v) = λ(b - Ax)` for every `x`. -/
def GapComplementarity : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (a : Fin m → StrongDual ℝ E)
    (b : Fin m → ℝ) (g : StrongDual ℝ E) (v : E) (lam : Fin m → ℝ),
    IsDualPrice a b g v lam → ∀ x : E, g (x - v) = ∑ i, lam i * (b i - a i x)

/-- **Observation 2.1** (sensitivity in `b`). Let `f` be convex and `L`-smooth on a convex set `D`
containing `P = {z : Az ≤ b}` and `P' = {z : Az ≤ b'}`, let `x ∈ P`, and let `v` and `v'` be
Frank–Wolfe vertices at `x` over `P` and `P'` with `x' = x - v + v' ∈ P'`. Then
`f(x) - ∇f(x)(x - v)` is a lower bound on `f` over `P` (2.3), `f(x) - ∇f(x)(x - v) + ∇f(x)(v' - v)`
is one over `P'`, and `f(x') ≤ f(x) + ∇f(x)(v' - v) + L‖v' - v‖²/2` (2.4). For common dual prices
`λ` of `v` and `v'`, `∇f(x)(v' - v) = λ(b - b')` (2.5). -/
def DualPriceSensitivity : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (a : Fin m → StrongDual ℝ E)
    (b b' : Fin m → ℝ) (D : Set E) (f : E → ℝ) (L : ℝ) (x v v' : E),
    poly a b ⊆ D → poly a b' ⊆ D → ConvexOn ℝ D f → IsSmoothOn D f L →
    x ∈ poly a b → DifferentiableAt ℝ f x →
    IsFWVertex (poly a b) (fderiv ℝ f x) v → IsFWVertex (poly a b') (fderiv ℝ f x) v' →
    x - v + v' ∈ poly a b' →
      (∀ z ∈ poly a b, f x - fderiv ℝ f x (x - v) ≤ f z) ∧
      (∀ z ∈ poly a b', f x - fderiv ℝ f x (x - v) + fderiv ℝ f x (v' - v) ≤ f z) ∧
      f (x - v + v') ≤ f x + fderiv ℝ f x (v' - v) + L / 2 * ‖v' - v‖ ^ 2 ∧
      ∀ lam : Fin m → ℝ, IsDualPrice a b (fderiv ℝ f x) v lam →
        IsDualPrice a b' (fderiv ℝ f x) v' lam → fderiv ℝ f x (v' - v) = ∑ i, lam i * (b i - b' i)

/-- **Feasibility of the translated point.** If every constraint tight at `x ∈ P` is tight at `v`,
`v' ∈ P'`, and every constraint slack at `x` has slack at least `|b'_i - b_i| + ‖a_i‖‖v' - v‖`,
then `x' = x - v + v' ∈ P'`. -/
def TranslateFeasible : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (a : Fin m → StrongDual ℝ E)
    (b b' : Fin m → ℝ) (x v v' : E),
    x ∈ poly a b → v' ∈ poly a b' → (∀ i, a i x = b i → a i v = b i) →
    (∀ i, a i x < b i → |b' i - b i| + ‖a i‖ * ‖v' - v‖ ≤ b i - a i x) →
      x - v + v' ∈ poly a b'

end Lemmata.FWDualPrices
