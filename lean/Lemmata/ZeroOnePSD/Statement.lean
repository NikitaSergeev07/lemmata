module

public import Lemmata.ZeroOnePSD.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# 0/1 polytopes with high semidefinite extension complexity: statements

The statements of the entry, as propositions.
-/

namespace Lemmata.ZeroOnePSD

open Matrix Lemmata.ExtendedFormulations

universe u v w

/-- **Trace normalization.** A PSD factorization of a matrix with finitely many rows can be
rescaled to a PSD factorization of the same size in which the sum of the left factors is at most
the identity, so that all their entries lie in `[-1, 1]`, and the trace of the right factor of a
column is the sum of the entries of the column. -/
def TraceNormalization : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype I] [Fintype κ] [DecidableEq κ]
    (M : Matrix I J ℝ) (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ),
    IsPSDFactorization M A B →
      ∃ (A' : I → Matrix κ κ ℝ) (B' : J → Matrix κ κ ℝ), IsPSDFactorization M A' B' ∧
        (1 - ∑ i, A' i).PosSemidef ∧ (∀ i k l, |A' i k l| ≤ 1) ∧
        ∀ j, (B' j).trace = ∑ i, M i j

/-- **Bounded multipliers.** A finite family of vectors in a real vector space of dimension `D`
has a subfamily of at most `D` vectors such that every vector of the family is a linear
combination of the subfamily with coefficients of absolute value at most `1`. -/
def BoundedMultipliers : Prop :=
  ∀ {ι : Type u} {V : Type v} [Finite ι] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (w : ι → V),
    ∃ (k : ℕ) (f : Fin k → ι), k ≤ Module.finrank ℝ V ∧
      ∀ i, ∃ ν : Fin k → ℝ, (∀ c, |ν c| ≤ 1) ∧ w i = ∑ c, ν c • w (f c)

/-- **Convex position.** A point of a separated family is not in the convex hull of other points
of the family. -/
def ConvexPosition : Prop :=
  ∀ {ι : Type u} {n : ℕ} (p a : ι → Fin n → ℝ) (b : ι → ℝ) (Δ : ℝ), IsSeparated p a b Δ →
    ∀ (i : ι) (X : Set ι), i ∉ X → p i ∉ convexHull ℝ (p '' X)

/-- **The counting theorem.** Let `N` points of `ℝ^n` be separated with values at most `Δ`, and
let `𝒳` be a family of sets of these points whose convex hulls have semidefinite extension
complexity less than `r`. Then `𝒳` has at most `countingBound n N r Δ` members. -/
def CountingTheorem : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {n : ℕ} (p a : ι → Fin n → ℝ) (b : ι → ℝ)
    (Δ r : ℕ) (𝒳 : Finset (Finset ι)), IsSeparated p a b Δ →
    (∀ X ∈ 𝒳, xcPSD (convexHull ℝ (p '' (X : Set ι))) < r) →
      𝒳.card ≤ countingBound n (Fintype.card ι) r Δ

/-- **The points of the cube are separated.** The points of `{0, 1}^n` are separated with values
at most `n`. -/
def CubeSeparated : Prop :=
  ∀ n : ℕ, ∃ (a : (Fin n → Bool) → Fin n → ℝ) (b : (Fin n → Bool) → ℝ),
    IsSeparated (fun (x : Fin n → Bool) (i : Fin n) => if x i then (1 : ℝ) else 0) a b n

/-- **The points of the parabola are separated.** The points `(t, t²)`, `t = 1, …, 2 d`, are
separated with values at most `4 d²`. -/
def ParabolaSeparated : Prop :=
  ∀ d : ℕ, ∃ (a : Fin (2 * d) → Fin 2 → ℝ) (b : Fin (2 * d) → ℝ),
    IsSeparated (fun i : Fin (2 * d) => parabolaPoint ((i : ℕ) + 1)) a b ((4 * d ^ 2 : ℕ) : ℝ)

/-- **0/1 polytopes with high semidefinite extension complexity.** For `n ≥ 1` there is a set
`X` of points of `{0, 1}^n` whose convex hull has semidefinite extension complexity at least `r`
for every natural number `r` with `64 n r⁴ < 2 ^ n`. -/
def ZeroOnePolytopes : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ X : Set (Fin n → ℝ), (∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) ∧
    ∀ r : ℕ, 64 * n * r ^ 4 < 2 ^ n → (r : ℕ∞) ≤ xcPSD (convexHull ℝ X)

/-- **0/1 polytopes with high extension complexity.** The same set of points of `{0, 1}^n` has
extension complexity at least `r` for every natural number `r` with `64 n r⁴ < 2 ^ n`. -/
def ZeroOnePolytopesLinear : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ X : Set (Fin n → ℝ), (∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) ∧
    ∀ r : ℕ, 64 * n * r ^ 4 < 2 ^ n → (r : ℕ∞) ≤ xc (convexHull ℝ X)

/-- **Polygons with integral vertices and high semidefinite extension complexity.** For every
`d` there are `d` numbers `t` between `1` and `2 d` such that no point `(t, t²)` is in the
convex hull of the others, and the convex hull of the `d` points has semidefinite extension
complexity at least `r` for every natural number `r` with `64 r⁴ (⌊log₂ d⌋ + 1) < d`. -/
def IntegralPolygons : Prop :=
  ∀ d : ℕ, ∃ T : Finset ℕ, T.card = d ∧ (∀ t ∈ T, 1 ≤ t ∧ t ≤ 2 * d) ∧
    (∀ t ∈ T, parabolaPoint t ∉ convexHull ℝ (parabolaPoint '' ((T.erase t : Finset ℕ) : Set ℕ))) ∧
    ∀ r : ℕ, 64 * r ^ 4 * (Nat.log 2 d + 1) < d →
      (r : ℕ∞) ≤ xcPSD (convexHull ℝ (parabolaPoint '' (T : Set ℕ)))

end Lemmata.ZeroOnePSD
