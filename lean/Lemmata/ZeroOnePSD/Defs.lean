module

public import Lemmata.ExtendedFormulations.Main
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# 0/1 polytopes with high semidefinite extension complexity: definitions

Points with separating affine functions, the bound of the counting theorem, and the points of the
parabola.
-/

namespace Lemmata.ZeroOnePSD

open Matrix

variable {ι : Type*} {n : ℕ}

/-- The points `p i` of `ℝ^n` are **separated** by the affine functions `z ↦ b i + a i ⬝ᵥ z`,
with values at most `Δ`: the function of `i` is at most `-1` at the point `p i`, nonnegative at
all other points, and at most `Δ` at all points. -/
def IsSeparated (p a : ι → Fin n → ℝ) (b : ι → ℝ) (Δ : ℝ) : Prop :=
  (∀ i, b i + a i ⬝ᵥ p i ≤ -1) ∧ (∀ i j, i ≠ j → 0 ≤ b i + a i ⬝ᵥ p j) ∧
    ∀ i j, b i + a i ⬝ᵥ p j ≤ Δ

/-- The **bound of the counting theorem**: the number of systems with at most `n + 1 + r²` rows,
each consisting of one of `N` points and an `r × r` matrix with entries on a grid of
`8 (n + 1 + r²) r N Δ + 3` values. -/
def countingBound (n N r Δ : ℕ) : ℕ :=
  (N * (8 * (n + 1 + r ^ 2) * r * N * Δ + 3) ^ r ^ 2 + 1) ^ (n + 1 + r ^ 2)

/-- The point `(t, t²)` of the parabola. -/
def parabolaPoint (t : ℕ) : Fin 2 → ℝ :=
  ![(t : ℝ), (t : ℝ) ^ 2]

end Lemmata.ZeroOnePSD
