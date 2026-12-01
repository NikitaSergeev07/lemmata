module

public import Lemmata.ExtendedFormulations.Defs.Extension
public import Lemmata.ExtendedFormulations.Defs.Cover
public import Lemmata.ExtendedFormulations.Defs.PSD
public import Lemmata.ExtendedFormulations.Defs.Problem
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-!
# The results of the core, as statements without proofs

One proposition per result, about the objects of `Defs/`. `Main.lean` proves them; nothing here
depends on a proof.
-/

namespace Lemmata.ExtendedFormulations

open scoped Kronecker
open Matrix

universe u v w x y

/-! ### Linear inequalities -/

/-- **Farkas' lemma.** Let `a i` be finitely many linear functionals and `c` a linear functional
on a vector space over an ordered field. If `c x ≤ 0` whenever `a i x ≤ 0` for all `i`, then `c`
is a nonnegative combination of the `a i`. -/
def FarkasLemma : Prop :=
  ∀ {𝕜 : Type u} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] {ι : Type w} [Fintype ι] (a : ι → E →ₗ[𝕜] 𝕜)
    (c : E →ₗ[𝕜] 𝕜),
    (∀ x, (∀ i, a i x ≤ 0) → c x ≤ 0) → ∃ t : ι → 𝕜, (∀ i, 0 ≤ t i) ∧ c = ∑ i, t i • a i

/-- **Farkas' lemma, affine form.** An affine function `w` that is nonnegative on a nonempty
polyhedron `{x | ∀ i, 0 ≤ s i x}` is a nonnegative combination of the `s i` plus a nonnegative
constant. -/
def AffineFarkas : Prop :=
  ∀ {𝕜 : Type u} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] {ι : Type w} [Fintype ι] (s : ι → E →ᵃ[𝕜] 𝕜)
    (w : E →ᵃ[𝕜] 𝕜),
    (∃ x, ∀ i, 0 ≤ s i x) → (∀ x, (∀ i, 0 ≤ s i x) → 0 ≤ w x) →
      ∃ (t : ι → 𝕜) (t₀ : 𝕜), (∀ i, 0 ≤ t i) ∧ 0 ≤ t₀ ∧ ∀ x, w x = ∑ i, t i * s i x + t₀

/-- **Farkas' lemma, affine form with equations.** If the affine function `w` is nonnegative on
the nonempty polyhedron cut out of the affine subspace `L` by the inequalities `0 ≤ s i x`, then
on `L` it is a nonnegative combination of the `s i` plus a nonnegative constant. -/
def AffineFarkasOn : Prop :=
  ∀ {𝕜 : Type u} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] {ι : Type w} [Fintype ι] (L : AffineSubspace 𝕜 E)
    (s : ι → E →ᵃ[𝕜] 𝕜) (w : E →ᵃ[𝕜] 𝕜),
    (∃ x ∈ L, ∀ i, 0 ≤ s i x) → (∀ x ∈ L, (∀ i, 0 ≤ s i x) → 0 ≤ w x) →
      ∃ (t : ι → 𝕜) (t₀ : 𝕜), (∀ i, 0 ≤ t i) ∧ 0 ≤ t₀ ∧
        ∀ x ∈ L, w x = ∑ i, t i * s i x + t₀

/-- **Infeasible systems.** A finite system of affine inequalities `0 ≤ s i x` has no solution if
and only if a nonnegative combination of the `s i` is the constant `-1`. -/
def FarkasInfeasible : Prop :=
  ∀ {𝕜 : Type u} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] {ι : Type w} [Fintype ι] (s : ι → E →ᵃ[𝕜] 𝕜),
    (¬∃ x, ∀ i, 0 ≤ s i x) ↔ ∃ t : ι → 𝕜, (∀ i, 0 ≤ t i) ∧ ∀ x, ∑ i, t i * s i x = -1

/-- **Linear programming duality.** If the affine function `w` is bounded below on the nonempty
polyhedron `{x | ∀ i, 0 ≤ s i x}` of a real vector space, then there are a point `x⋆` of the
polyhedron and multipliers `t ≥ 0` with `w x = w x⋆ + ∑ i, t i * s i x` for all `x`. So `x⋆`
minimizes `w` over the polyhedron, and the multipliers certify it. -/
def LPDuality : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {ι : Type v} [Fintype ι] (s : ι → E →ᵃ[ℝ] ℝ)
    (w : E →ᵃ[ℝ] ℝ),
    (∃ x, ∀ i, 0 ≤ s i x) → (∃ β, ∀ x, (∀ i, 0 ≤ s i x) → β ≤ w x) →
      ∃ xStar, (∀ i, 0 ≤ s i xStar) ∧ ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧
        ∀ x, w x = w xStar + ∑ i, t i * s i x

/-! ### Nonnegative rank and LP rank -/

/-- **The nonnegative rank through factorizations.** The nonnegative rank is at most `r` exactly
when there is a nonnegative factorization indexed by `Fin r`, and a nonnegative factorization with
any finite index type bounds it by the number of indices. -/
def NonnegRankSpec : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    (∀ r : ℕ, nonnegRank M ≤ r ↔
      ∃ (T : Matrix I (Fin r) ℝ) (U : Matrix (Fin r) J ℝ), IsNonnegFactorization M T U) ∧
    ∀ {κ : Type w} [Fintype κ] (T : Matrix I κ ℝ) (U : Matrix κ J ℝ),
      IsNonnegFactorization M T U → nonnegRank M ≤ Fintype.card κ

/-- **The LP rank through factorizations.** The LP rank is at most `r` exactly when there is an LP
factorization indexed by `Fin r`, and an LP factorization with any finite index type bounds it by
the number of indices. -/
def LPRankSpec : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    (∀ r : ℕ, lpRank M ≤ r ↔
      ∃ (T : Matrix I (Fin r) ℝ) (U : Matrix (Fin r) J ℝ) (μ : I → ℝ),
        IsLPFactorization M T U μ) ∧
    ∀ {κ : Type w} [Fintype κ] (T : Matrix I κ ℝ) (U : Matrix κ J ℝ) (μ : I → ℝ),
      IsLPFactorization M T U μ → lpRank M ≤ Fintype.card κ

/-- **LP rank and nonnegative rank differ by at most one.** -/
def LPRankBounds : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    lpRank M ≤ nonnegRank M ∧ nonnegRank M ≤ lpRank M + 1

/-- **Absorbing the shift.** Let `(T, U, μ)` be an LP factorization of `M`. If two rows of `M`
have a zero entry each and add up to a positive constant `c`, then
`T i k + μ i * (T i₁ k + T i₂ k) / c` and `U` form a nonnegative factorization of `M`, of the
same size. -/
def AbsorbShift : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype κ] (M : Matrix I J ℝ) (T : Matrix I κ ℝ)
    (U : Matrix κ J ℝ) (μ : I → ℝ), IsLPFactorization M T U μ →
    ∀ (i₁ i₂ : I) (c : ℝ), 0 < c → (∀ j, M i₁ j + M i₂ j = c) → (∃ j, M i₁ j = 0) →
      (∃ j, M i₂ j = 0) →
      IsNonnegFactorization M (fun i k => T i k + μ i * ((T i₁ k + T i₂ k) / c)) U

/-- **Submatrices.** Neither rank increases when rows and columns are selected, and possibly
repeated, by arbitrary maps. -/
def RankSubmatrix : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} (M : Matrix I J ℝ) (f : I' → I)
    (g : J' → J),
    nonnegRank (M.submatrix f g) ≤ nonnegRank M ∧ lpRank (M.submatrix f g) ≤ lpRank M

/-! ### LP formulations of a matrix -/

/-- **From a formulation to a factorization.** In an LP formulation of `M`, the rows of `M` are
nonnegative combinations of the constraints plus nonnegative constants: with the slacks
`s k (p j)` of the points as right factor, `M` has an LP factorization. -/
def FormulationFactorization : Prop :=
  ∀ {I : Type u} {J : Type v} {F : Type w} {κ : Type x} [AddCommGroup F] [Module ℝ F]
    [Fintype κ] (M : Matrix I J ℝ) (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) (p : J → F)
    (w : I → F →ᵃ[ℝ] ℝ),
    IsLPFormulation M L s p w →
      ∃ (T : Matrix I κ ℝ) (μ : I → ℝ), IsLPFactorization M T (fun k j => s k (p j)) μ

/-- **From a factorization to a formulation.** An LP factorization `M = T U + μ 𝟙ᵀ` is an LP
formulation of `M` over the nonnegative orthant of `κ → ℝ`: the points are the columns of `U`,
and the function of row `i` is `x ↦ ∑ k, T i k * x k + μ i`. -/
def FactorizationFormulation : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype κ] (M : Matrix I J ℝ) (T : Matrix I κ ℝ)
    (U : Matrix κ J ℝ) (μ : I → ℝ),
    IsLPFactorization M T U μ →
      IsLPFormulation M ⊤ coord (fun j k => U k j) (fun i => affineForm (T i) (μ i))

/-- **Formulation complexity.** The LP rank of `M` is at most `r` if and only if `M` has an LP
formulation with `r` inequalities in some `ℝ^d`. -/
def FormulationComplexity : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ) (r : ℕ),
    lpRank M ≤ r ↔ ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
      (s : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (p : J → Fin d → ℝ)
      (w : I → (Fin d → ℝ) →ᵃ[ℝ] ℝ), IsLPFormulation M L s p w

/-! ### Extensions -/

/-- **The extension complexity through extensions.** The extension complexity is at most `r`
exactly when there is an extension with `r` inequalities in some `ℝ^d`, and an extension in any
finite-dimensional space with finitely many inequalities bounds it by their number. -/
def XcSpec : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (P : Set E),
    (∀ r : ℕ, xc P ≤ r ↔ HasExtension P r) ∧
    ∀ {F : Type v} {κ : Type w} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
      [Fintype κ] (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) (π : F →ᵃ[ℝ] E),
      IsExtension P L s π → xc P ≤ Fintype.card κ

/-- **From an extension to a factorization.** If the set `K` has an extension with inequalities
indexed by `κ`, contains the points `v j`, and the affine functions `h i` are nonnegative on it,
then the slack matrix has an LP factorization indexed by `κ`. -/
def ExtensionFactorization : Prop :=
  ∀ {E : Type u} {F : Type v} {I : Type w} {J : Type x} {κ : Type y} [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] [Fintype κ] (K : Set E)
    (L : AffineSubspace ℝ F) (s : κ → F →ᵃ[ℝ] ℝ) (π : F →ᵃ[ℝ] E) (h : I → E →ᵃ[ℝ] ℝ)
    (v : J → E),
    IsExtension K L s π → (∀ j, v j ∈ K) → (∀ i, ∀ x ∈ K, 0 ≤ h i x) →
      ∃ (T : Matrix I κ ℝ) (U : Matrix κ J ℝ) (μ : I → ℝ),
        IsLPFactorization (slackMatrix h v) T U μ

/-- **From a factorization to an extension.** An LP factorization `(T, U, μ)` of the slack matrix
of the points `v j` and the functions `h i` defines the set `factorRelaxation h T μ`. It contains
all `v j`, all `h i` are nonnegative on it, and it has an extension with one inequality for each
index of the factorization. -/
def FactorizationExtension : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} {κ : Type x} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype κ] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E) (T : Matrix I κ ℝ)
    (U : Matrix κ J ℝ) (μ : I → ℝ),
    IsLPFactorization (slackMatrix h v) T U μ →
      (∀ j, v j ∈ factorRelaxation h T μ) ∧ (∀ x ∈ factorRelaxation h T μ, ∀ i, 0 ≤ h i x) ∧
        HasExtension (factorRelaxation h T μ) (Fintype.card κ)

/-- **The factorization theorem for pairs.** For points `v j` and affine functions `h i` in a
finite-dimensional space, the extension complexity of the pair formed by the convex hull of the
points and the set `{x | ∀ i, 0 ≤ h i x}` is the LP rank of the slack matrix. -/
def SandwichTheorem : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    xcPair (convexHull ℝ (Set.range v)) {x | ∀ i, 0 ≤ h i x} = lpRank (slackMatrix h v)

/-- **The lower bound from a slack matrix, with the LP rank.** If the set `K` contains the points
`v j` and the affine functions `h i` are nonnegative on it, then the LP rank of the slack matrix
is at most the extension complexity of `K`. -/
def SlackLowerBoundLP : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E] (K : Set E)
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    (∀ j, v j ∈ K) → (∀ i, ∀ x ∈ K, 0 ≤ h i x) → lpRank (slackMatrix h v) ≤ xc K

/-- **The lower bound from a slack matrix.** For finitely many points `v j`, two of them
distinct, and affine functions `h i` that are nonnegative at these points, the nonnegative rank
of the slack matrix is at most the extension complexity of the convex hull of the points. The
functions need not describe the convex hull. -/
def SlackLowerBound : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E] [Finite J]
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    (∀ i j, 0 ≤ h i (v j)) → (∃ j₁ j₂, v j₁ ≠ v j₂) →
      nonnegRank (slackMatrix h v) ≤ xc (convexHull ℝ (Set.range v))

/-- **Yannakakis' theorem, with the LP rank.** If the convex hull of the points `v j` is the set
`{x | ∀ i, 0 ≤ h i x}`, its extension complexity is the LP rank of the slack matrix. -/
def YannakakisLP : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x} →
      xc (convexHull ℝ (Set.range v)) = lpRank (slackMatrix h v)

/-- **Yannakakis' theorem.** If the convex hull of finitely many points `v j`, two of them
distinct, is the set `{x | ∀ i, 0 ≤ h i x}`, its extension complexity is the nonnegative rank of
the slack matrix. -/
def YannakakisPolytope : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Finite J] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x} → (∃ j₁ j₂, v j₁ ≠ v j₂) →
      xc (convexHull ℝ (Set.range v)) = nonnegRank (slackMatrix h v)

/-! ### Rules for the extension complexity -/

/-- **Affine images.** The extension complexity does not increase under affine maps. -/
def XcImage : Prop :=
  ∀ {E : Type u} {E' : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (g : E →ᵃ[ℝ] E') (P : Set E), xc (g '' P) ≤ xc P

/-- **Slices.** The extension complexity does not increase when a set is intersected with an
affine subspace. -/
def XcSlice : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (P : Set E) (A : AffineSubspace ℝ E),
    xc (P ∩ A) ≤ xc P

/-- **Halfspaces.** Intersecting with a halfspace costs at most one inequality. -/
def XcHalfspace : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (P : Set E) (g : E →ᵃ[ℝ] ℝ),
    xc (P ∩ {x | 0 ≤ g x}) ≤ xc P + 1

/-- **Products.** The extension complexity of a product is at most the sum. -/
def XcProduct : Prop :=
  ∀ {E : Type u} {E' : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (P : Set E) (Q : Set E'), xc (P ×ˢ Q) ≤ xc P + xc Q

/-- **Intersections.** The extension complexity of an intersection is at most the sum. -/
def XcIntersection : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (P Q : Set E), xc (P ∩ Q) ≤ xc P + xc Q

/-- **Polyhedra.** A polyhedron given by `m` inequalities in a finite-dimensional space has
extension complexity at most `m`. -/
def XcPolyhedron : Prop :=
  ∀ {E : Type u} {I : Type v} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Fintype I] (h : I → E →ᵃ[ℝ] ℝ), xc {x | ∀ i, 0 ≤ h i x} ≤ Fintype.card I

/-- **Convex hulls.** The convex hull of `n` points has extension complexity at most `n`. -/
def XcConvexHull : Prop :=
  ∀ {E : Type u} {J : Type v} [AddCommGroup E] [Module ℝ E] [Fintype J] (v : J → E),
    xc (convexHull ℝ (Set.range v)) ≤ Fintype.card J

/-- **Faces of a convex hull.** If the affine function `g` is nonnegative at the points `v j`,
the points of their convex hull where `g` vanishes form the convex hull of those `v j` where `g`
vanishes. -/
def ConvexHullFace : Prop :=
  ∀ {E : Type u} {J : Type v} [AddCommGroup E] [Module ℝ E] (v : J → E) (g : E →ᵃ[ℝ] ℝ),
    (∀ j, 0 ≤ g (v j)) →
      convexHull ℝ (Set.range v) ∩ {x | g x = 0} = convexHull ℝ (v '' {j | g (v j) = 0})

/-! ### The algebra of the nonnegative rank -/

/-- **Rank.** The rank of a real matrix is at most its nonnegative rank. -/
def RankLeNonnegRank : Prop :=
  ∀ {I : Type u} {J : Type v} [Fintype J] (M : Matrix I J ℝ), (M.rank : ℕ∞) ≤ nonnegRank M

/-- **Rows and columns.** An entrywise nonnegative matrix has nonnegative rank at most its number
of rows and at most its number of columns. -/
def NonnegRankLeCard : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ), (∀ i j, 0 ≤ M i j) →
    (∀ [Fintype I], nonnegRank M ≤ Fintype.card I) ∧
      (∀ [Fintype J], nonnegRank M ≤ Fintype.card J)

/-- **Transposition.** A matrix and its transpose have the same nonnegative rank. -/
def NonnegRankTranspose : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ), nonnegRank Mᵀ = nonnegRank M

/-- **Sums.** The nonnegative rank and the LP rank are subadditive. -/
def RankAdd : Prop :=
  ∀ {I : Type u} {J : Type v} (M N : Matrix I J ℝ),
    nonnegRank (M + N) ≤ nonnegRank M + nonnegRank N ∧ lpRank (M + N) ≤ lpRank M + lpRank N

/-- **Products and the nonnegative rank.** Multiplying by an entrywise nonnegative matrix, from
the left or from the right, does not increase the nonnegative rank. -/
def NonnegRankMul : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} [Fintype I] [Fintype J]
    (A : Matrix I' I ℝ) (M : Matrix I J ℝ) (B : Matrix J J' ℝ),
    (∀ i l, 0 ≤ A i l) → (∀ l j, 0 ≤ B l j) →
      nonnegRank (A * M) ≤ nonnegRank M ∧ nonnegRank (M * B) ≤ nonnegRank M

/-- **Products and the LP rank.** Multiplying from the left by an entrywise nonnegative matrix
does not increase the LP rank, and neither does multiplying from the right by an entrywise
nonnegative matrix whose columns sum to one. -/
def LPRankMul : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} [Fintype I] [Fintype J]
    (A : Matrix I' I ℝ) (M : Matrix I J ℝ) (B : Matrix J J' ℝ),
    (∀ i l, 0 ≤ A i l) → (∀ l j, 0 ≤ B l j) → (∀ j, ∑ l, B l j = 1) →
      lpRank (A * M) ≤ lpRank M ∧ lpRank (M * B) ≤ lpRank M

/-- **Kronecker products.** The nonnegative rank is submultiplicative under the Kronecker
product. -/
def NonnegRankKronecker : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} (M : Matrix I J ℝ)
    (N : Matrix I' J' ℝ), nonnegRank (M ⊗ₖ N) ≤ nonnegRank M * nonnegRank N

/-- **Hadamard products.** The nonnegative rank is submultiplicative under the entrywise
product. -/
def NonnegRankHadamard : Prop :=
  ∀ {I : Type u} {J : Type v} (M N : Matrix I J ℝ),
    nonnegRank (M ⊙ N) ≤ nonnegRank M * nonnegRank N

/-- **Scaling.** Scaling rows and columns by nonnegative numbers does not increase the
nonnegative rank. -/
def NonnegRankScale : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ) (d : I → ℝ) (e : J → ℝ),
    (∀ i, 0 ≤ d i) → (∀ j, 0 ≤ e j) →
      nonnegRank (fun i j => d i * M i j * e j : Matrix I J ℝ) ≤ nonnegRank M

/-- **Rank zero and rank one.** The nonnegative rank is zero exactly for the zero matrix, and at
most one exactly for the outer products of two nonnegative vectors. -/
def NonnegRankSmall : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    (nonnegRank M = 0 ↔ M = 0) ∧
      (nonnegRank M ≤ 1 ↔ ∃ (u : I → ℝ) (v : J → ℝ), (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧
        ∀ i j, M i j = u i * v j)

/-! ### Lower bounds on the nonnegative rank -/

/-- **The rectangle covering number through covers.** The rectangle covering number is at most
`r` exactly when there is a rectangle cover indexed by `Fin r`, and a rectangle cover with any
finite index type bounds it by the number of indices. -/
def RectangleCoverSpec : Prop :=
  ∀ {I : Type u} {J : Type v} (S : Set (I × J)),
    (∀ r : ℕ, rectangleCoverNumber S ≤ r ↔
      ∃ (A : Fin r → Set I) (B : Fin r → Set J), IsRectangleCover S A B) ∧
    ∀ {κ : Type w} [Fintype κ] (A : κ → Set I) (B : κ → Set J),
      IsRectangleCover S A B → rectangleCoverNumber S ≤ Fintype.card κ

/-- **The rectangles of a factorization.** The supports of the rank-one terms of a nonnegative
factorization form a rectangle cover of the support of the matrix. -/
def FactorizationCover : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype κ] (M : Matrix I J ℝ) (T : Matrix I κ ℝ)
    (U : Matrix κ J ℝ), IsNonnegFactorization M T U →
      IsRectangleCover (support M) (fun k => {i | 0 < T i k}) (fun k => {j | 0 < U k j})

/-- **The rectangle covering bound.** The nonnegative rank of a matrix is at least the rectangle
covering number of its support. -/
def RectangleCoverBound : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    rectangleCoverNumber (support M) ≤ nonnegRank M

/-- **The fooling set bound.** The rectangle covering number of a set of positions is at least
the number of elements of a fooling set for it. -/
def FoolingSetBound : Prop :=
  ∀ {I : Type u} {J : Type v} (S F : Set (I × J)),
    IsFoolingSet S F → F.encard ≤ rectangleCoverNumber S

/-- **The weighted covering bound.** Let `w` be nonnegative weights on the positions of a finite
matrix such that every rectangle inside `S` has weight at most `c`. If `S` has a rectangle cover
with `r` rectangles, then the weight of `S` is at most `r * c`. -/
def WeightedCoverBound : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype I] [Fintype J] [Fintype κ]
    (S : Set (I × J)) (A : κ → Set I) (B : κ → Set J) (w : I × J → ℝ) (c : ℝ),
    IsRectangleCover S A B → (∀ p, 0 ≤ w p) →
    (∀ (A : Set I) (B : Set J), A ×ˢ B ⊆ S → ∑ p, (A ×ˢ B).indicator w p ≤ c) →
      ∑ p, S.indicator w p ≤ Fintype.card κ * c

/-- **The hyperplane separation bound.** Let the finite matrix `M` have a nonnegative
factorization of size `r` and entries at most `m`. If the sums of the entries of a real matrix
`W` over all rectangles are at most `α`, then `∑ i j, W i j * M i j ≤ α * m * r`. -/
def HyperplaneSeparation : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype I] [Fintype J] [Fintype κ]
    (M : Matrix I J ℝ) (T : Matrix I κ ℝ) (U : Matrix κ J ℝ) (W : Matrix I J ℝ) (α m : ℝ),
    IsNonnegFactorization M T U → 0 ≤ m → (∀ i j, M i j ≤ m) →
    (∀ (A : Finset I) (B : Finset J), ∑ i ∈ A, ∑ j ∈ B, W i j ≤ α) →
      ∑ i, ∑ j, W i j * M i j ≤ α * m * Fintype.card κ

/-! ### Farkas' lemma for spectrahedra -/

/-- **Farkas' lemma for spectrahedra.** Let `G` be an affine map into the real matrices indexed by
a finite set and `L` an affine subspace. If the affine function `w` is nonnegative on the nonempty
spectrahedron `{x ∈ L | G x is positive semidefinite}`, then there are a positive semidefinite
matrix `T` and a constant `t₀ ≥ 0` with `w x = tr (T * G x) + t₀` for all points `x` of the
spectrahedron. No strictly feasible point is assumed. -/
def SDPFarkas : Prop :=
  ∀ {F : Type u} {κ : Type v} [AddCommGroup F] [Module ℝ F] [Fintype κ]
    (L : AffineSubspace ℝ F) (G : F →ᵃ[ℝ] Matrix κ κ ℝ) (w : F →ᵃ[ℝ] ℝ),
    (∃ x ∈ L, (G x).PosSemidef) → (∀ x ∈ L, (G x).PosSemidef → 0 ≤ w x) →
      ∃ (T : Matrix κ κ ℝ) (t₀ : ℝ), T.PosSemidef ∧ 0 ≤ t₀ ∧
        ∀ x ∈ L, (G x).PosSemidef → w x = (T * G x).trace + t₀

/-- **The trace of a product.** The trace of a product of two positive semidefinite real matrices
is nonnegative. -/
def TraceMulNonneg : Prop :=
  ∀ {κ : Type u} [Fintype κ] (A B : Matrix κ κ ℝ),
    A.PosSemidef → B.PosSemidef → 0 ≤ (A * B).trace

/-! ### PSD rank and SDP rank -/

/-- **The PSD rank through factorizations.** The PSD rank is at most `r` exactly when there is a
PSD factorization by matrices indexed by `Fin r`, and a PSD factorization by matrices with any
finite index type bounds it by the number of indices. -/
def PSDRankSpec : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    (∀ r : ℕ, psdRank M ≤ r ↔
      ∃ (A : I → Matrix (Fin r) (Fin r) ℝ) (B : J → Matrix (Fin r) (Fin r) ℝ),
        IsPSDFactorization M A B) ∧
    ∀ {κ : Type w} [Fintype κ] (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ),
      IsPSDFactorization M A B → psdRank M ≤ Fintype.card κ

/-- **The SDP rank through factorizations.** The SDP rank is at most `r` exactly when there is an
SDP factorization by matrices indexed by `Fin r`, and an SDP factorization by matrices with any
finite index type bounds it by the number of indices. -/
def SDPRankSpec : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    (∀ r : ℕ, sdpRank M ≤ r ↔
      ∃ (A : I → Matrix (Fin r) (Fin r) ℝ) (B : J → Matrix (Fin r) (Fin r) ℝ) (μ : I → ℝ),
        IsSDPFactorization M A B μ) ∧
    ∀ {κ : Type w} [Fintype κ] (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ) (μ : I → ℝ),
      IsSDPFactorization M A B μ → sdpRank M ≤ Fintype.card κ

/-- **SDP rank and PSD rank differ by at most one.** -/
def SDPRankBounds : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    sdpRank M ≤ psdRank M ∧ psdRank M ≤ sdpRank M + 1

/-- **Semidefinite and linear ranks.** The PSD rank is at most the nonnegative rank, and the SDP
rank is at most the LP rank: a nonnegative factorization is a factorization by diagonal
matrices. -/
def SemidefiniteLeLinear : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ),
    psdRank M ≤ nonnegRank M ∧ sdpRank M ≤ lpRank M

/-- **Submatrices.** Neither semidefinite rank increases when rows and columns are selected. -/
def PSDRankSubmatrix : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} (M : Matrix I J ℝ) (f : I' → I)
    (g : J' → J),
    psdRank (M.submatrix f g) ≤ psdRank M ∧ sdpRank (M.submatrix f g) ≤ sdpRank M

/-- **Absorbing the shift, semidefinite case.** Let `(A, B, μ)` be an SDP factorization of `M`.
If two rows of `M` have a zero entry each and add up to a positive constant `c`, then the matrices
`A i + (μ i / c) • (A i₁ + A i₂)` and `B` form a PSD factorization of `M`, of the same size. -/
def AbsorbShiftSDP : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype κ] (M : Matrix I J ℝ)
    (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ) (μ : I → ℝ), IsSDPFactorization M A B μ →
    ∀ (i₁ i₂ : I) (c : ℝ), 0 < c → (∀ j, M i₁ j + M i₂ j = c) → (∃ j, M i₁ j = 0) →
      (∃ j, M i₂ j = 0) →
      IsPSDFactorization M (fun i => A i + (μ i / c) • (A i₁ + A i₂)) B

/-- **Transposition.** A matrix and its transpose have the same PSD rank. -/
def PSDRankTranspose : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ), psdRank Mᵀ = psdRank M

/-- **Sums.** The PSD rank and the SDP rank are subadditive. -/
def PSDRankAdd : Prop :=
  ∀ {I : Type u} {J : Type v} (M N : Matrix I J ℝ),
    psdRank (M + N) ≤ psdRank M + psdRank N ∧ sdpRank (M + N) ≤ sdpRank M + sdpRank N

/-- **Products and the PSD rank.** Multiplying by an entrywise nonnegative matrix, from the left
or from the right, does not increase the PSD rank. -/
def PSDRankMul : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} [Fintype I] [Fintype J]
    (R : Matrix I' I ℝ) (M : Matrix I J ℝ) (C : Matrix J J' ℝ),
    (∀ i l, 0 ≤ R i l) → (∀ l j, 0 ≤ C l j) →
      psdRank (R * M) ≤ psdRank M ∧ psdRank (M * C) ≤ psdRank M

/-- **Products and the SDP rank.** Multiplying from the left by an entrywise nonnegative matrix
does not increase the SDP rank, and neither does multiplying from the right by an entrywise
nonnegative matrix whose columns sum to one. -/
def SDPRankMul : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} [Fintype I] [Fintype J]
    (R : Matrix I' I ℝ) (M : Matrix I J ℝ) (C : Matrix J J' ℝ),
    (∀ i l, 0 ≤ R i l) → (∀ l j, 0 ≤ C l j) → (∀ j, ∑ l, C l j = 1) →
      sdpRank (R * M) ≤ sdpRank M ∧ sdpRank (M * C) ≤ sdpRank M

/-- **Kronecker products.** The PSD rank is submultiplicative under the Kronecker product. -/
def PSDRankKronecker : Prop :=
  ∀ {I : Type u} {J : Type v} {I' : Type w} {J' : Type x} (M : Matrix I J ℝ)
    (N : Matrix I' J' ℝ), psdRank (M ⊗ₖ N) ≤ psdRank M * psdRank N

/-- **Hadamard products.** The PSD rank is submultiplicative under the entrywise product. -/
def PSDRankHadamard : Prop :=
  ∀ {I : Type u} {J : Type v} (M N : Matrix I J ℝ), psdRank (M ⊙ N) ≤ psdRank M * psdRank N

/-! ### SDP formulations of a matrix -/

/-- **From an SDP formulation to a factorization.** In an SDP formulation of `M`, the rows of `M`
are traces against positive semidefinite matrices plus nonnegative constants: with the matrices
`G (p j)` of the points as right factor, `M` has an SDP factorization. -/
def SDPFormulationFactorization : Prop :=
  ∀ {I : Type u} {J : Type v} {F : Type w} {κ : Type x} [AddCommGroup F] [Module ℝ F]
    [Fintype κ] (M : Matrix I J ℝ) (L : AffineSubspace ℝ F) (G : F →ᵃ[ℝ] Matrix κ κ ℝ)
    (p : J → F) (w : I → F →ᵃ[ℝ] ℝ),
    IsSDPFormulation M L G p w →
      ∃ (A : I → Matrix κ κ ℝ) (μ : I → ℝ), IsSDPFactorization M A (fun j => G (p j)) μ

/-- **From an SDP factorization to a formulation.** An SDP factorization
`M i j = tr (A i * B j) + μ i` is an SDP formulation of `M` over the cone of positive semidefinite
matrices: the points are the matrices `B j`, and the function of row `i` is
`X ↦ tr (A i * X) + μ i`. -/
def SDPFactorizationFormulation : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype κ] (M : Matrix I J ℝ)
    (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ) (μ : I → ℝ),
    IsSDPFactorization M A B μ →
      IsSDPFormulation M ⊤ (AffineMap.id ℝ (Matrix κ κ ℝ)) B (fun i => traceForm (A i) (μ i))

/-- **Formulation complexity, semidefinite case.** The SDP rank of `M` is at most `r` if and only
if `M` has an SDP formulation of size `r` in some `ℝ^d`. -/
def SDPFormulationComplexity : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ) (r : ℕ),
    sdpRank M ≤ r ↔ ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
      (G : (Fin d → ℝ) →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ) (p : J → Fin d → ℝ)
      (w : I → (Fin d → ℝ) →ᵃ[ℝ] ℝ), IsSDPFormulation M L G p w

/-! ### PSD extensions -/

/-- **The semidefinite extension complexity through extensions.** It is at most `r` exactly when
there is a PSD extension of size `r` in some `ℝ^d`, and a PSD extension in any finite-dimensional
space bounds it by its size. -/
def XcPSDSpec : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (S : Set E),
    (∀ r : ℕ, xcPSD S ≤ r ↔ HasPSDExtension S r) ∧
    ∀ {F : Type v} {κ : Type w} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
      [Fintype κ] (L : AffineSubspace ℝ F) (G : F →ᵃ[ℝ] Matrix κ κ ℝ) (π : F →ᵃ[ℝ] E),
      IsPSDExtension S L G π → xcPSD S ≤ Fintype.card κ

/-- **Linear and semidefinite extensions.** The semidefinite extension complexity is at most the
extension complexity. -/
def XcPSDLeXc : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (S : Set E), xcPSD S ≤ xc S

/-- **From a PSD extension to a factorization.** If the set `K` has a PSD extension of size `κ`,
contains the points `v j`, and the affine functions `h i` are nonnegative on it, then the slack
matrix has an SDP factorization of size `κ`. -/
def PSDExtensionFactorization : Prop :=
  ∀ {E : Type u} {F : Type v} {I : Type w} {J : Type x} {κ : Type y} [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] [Fintype κ] (K : Set E)
    (L : AffineSubspace ℝ F) (G : F →ᵃ[ℝ] Matrix κ κ ℝ) (π : F →ᵃ[ℝ] E) (h : I → E →ᵃ[ℝ] ℝ)
    (v : J → E),
    IsPSDExtension K L G π → (∀ j, v j ∈ K) → (∀ i, ∀ x ∈ K, 0 ≤ h i x) →
      ∃ (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ) (μ : I → ℝ),
        IsSDPFactorization (slackMatrix h v) A B μ

/-- **From a factorization to a PSD extension.** An SDP factorization `(A, B, μ)` of the slack
matrix of the points `v j` and the functions `h i` defines the set `psdRelaxation h A μ`. It
contains all `v j`, all `h i` are nonnegative on it, and it has a PSD extension of the size of
the factorization. -/
def PSDFactorizationExtension : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} {κ : Type x} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Fintype κ] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E)
    (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ) (μ : I → ℝ),
    IsSDPFactorization (slackMatrix h v) A B μ →
      (∀ j, v j ∈ psdRelaxation h A μ) ∧ (∀ x ∈ psdRelaxation h A μ, ∀ i, 0 ≤ h i x) ∧
        HasPSDExtension (psdRelaxation h A μ) (Fintype.card κ)

/-- **The factorization theorem for pairs, semidefinite case.** For points `v j` and affine
functions `h i` in a finite-dimensional space, the semidefinite extension complexity of the pair
formed by the convex hull of the points and the set `{x | ∀ i, 0 ≤ h i x}` is the SDP rank of the
slack matrix. -/
def PSDSandwichTheorem : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    xcPSDPair (convexHull ℝ (Set.range v)) {x | ∀ i, 0 ≤ h i x} = sdpRank (slackMatrix h v)

/-- **The lower bound from a slack matrix, with the SDP rank.** If the set `K` contains the points
`v j` and the affine functions `h i` are nonnegative on it, then the SDP rank of the slack matrix
is at most the semidefinite extension complexity of `K`. -/
def PSDSlackLowerBoundSDP : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E] (K : Set E)
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    (∀ j, v j ∈ K) → (∀ i, ∀ x ∈ K, 0 ≤ h i x) → sdpRank (slackMatrix h v) ≤ xcPSD K

/-- **The lower bound from a slack matrix, semidefinite case.** For finitely many points `v j`,
two of them distinct, and affine functions `h i` that are nonnegative at these points, the PSD
rank of the slack matrix is at most the semidefinite extension complexity of the convex hull of
the points. -/
def PSDSlackLowerBound : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E] [Finite J]
    (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    (∀ i j, 0 ≤ h i (v j)) → (∃ j₁ j₂, v j₁ ≠ v j₂) →
      psdRank (slackMatrix h v) ≤ xcPSD (convexHull ℝ (Set.range v))

/-- **Yannakakis' theorem, semidefinite case with the SDP rank.** If the convex hull of the points
`v j` is the set `{x | ∀ i, 0 ≤ h i x}`, its semidefinite extension complexity is the SDP rank of
the slack matrix. -/
def YannakakisSDP : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x} →
      xcPSD (convexHull ℝ (Set.range v)) = sdpRank (slackMatrix h v)

/-- **Yannakakis' theorem, semidefinite case.** If the convex hull of finitely many points `v j`,
two of them distinct, is the set `{x | ∀ i, 0 ≤ h i x}`, its semidefinite extension complexity is
the PSD rank of the slack matrix. -/
def YannakakisPSD : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Finite J] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x} → (∃ j₁ j₂, v j₁ ≠ v j₂) →
      xcPSD (convexHull ℝ (Set.range v)) = psdRank (slackMatrix h v)

/-- **Affine images.** The semidefinite extension complexity does not increase under affine
maps. -/
def XcPSDImage : Prop :=
  ∀ {E : Type u} {E' : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (g : E →ᵃ[ℝ] E') (S : Set E), xcPSD (g '' S) ≤ xcPSD S

/-- **Slices.** The semidefinite extension complexity does not increase when a set is intersected
with an affine subspace. -/
def XcPSDSlice : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (S : Set E) (A : AffineSubspace ℝ E),
    xcPSD (S ∩ A) ≤ xcPSD S

/-- **Products.** The semidefinite extension complexity of a product is at most the sum. -/
def XcPSDProduct : Prop :=
  ∀ {E : Type u} {E' : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (S : Set E) (S' : Set E'), xcPSD (S ×ˢ S') ≤ xcPSD S + xcPSD S'

/-- **Intersections.** The semidefinite extension complexity of an intersection is at most the
sum. -/
def XcPSDIntersection : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (S S' : Set E),
    xcPSD (S ∩ S') ≤ xcPSD S + xcPSD S'

/-! ### Problems and reductions -/

/-- **Shifts and row scaling.** Adding a nonnegative number to all entries of each row, and
multiplying each row by a nonnegative number, increase neither the LP rank nor the SDP rank. -/
def RowOperations : Prop :=
  ∀ {I : Type u} {J : Type v} (M : Matrix I J ℝ) (t : I → ℝ), (∀ i, 0 ≤ t i) →
    lpRank (fun i j => M i j + t i : Matrix I J ℝ) ≤ lpRank M ∧
    sdpRank (fun i j => M i j + t i : Matrix I J ℝ) ≤ sdpRank M ∧
    lpRank (fun i j => t i * M i j : Matrix I J ℝ) ≤ lpRank M ∧
    sdpRank (fun i j => t i * M i j : Matrix I J ℝ) ≤ sdpRank M

/-- **Affine reductions, for matrices.** Let every row of `M₁` be a nonnegative combination of
finitely many rows of `M₂` plus a nonnegative shift, and every column a convex combination of
finitely many columns: `M₁ i j = ∑ l ∈ A i, ∑ m ∈ B j, R i l * M₂ l m * C m j + t i`. Then the
LP rank and the SDP rank of `M₁` are at most those of `M₂`. For finite matrices the hypothesis
reads `M₁ = R M₂ C + t 𝟙ᵀ` with entrywise nonnegative `R`, `C`, `t` and unit column sums of
`C`. -/
def AffineReductionRank : Prop :=
  ∀ {I₁ : Type u} {J₁ : Type v} {I₂ : Type w} {J₂ : Type x} (M₁ : Matrix I₁ J₁ ℝ)
    (M₂ : Matrix I₂ J₂ ℝ) (A : I₁ → Finset I₂) (B : J₁ → Finset J₂) (R : Matrix I₁ I₂ ℝ)
    (C : Matrix J₂ J₁ ℝ) (t : I₁ → ℝ),
    (∀ i, ∀ l ∈ A i, 0 ≤ R i l) → (∀ j, ∀ m ∈ B j, 0 ≤ C m j) →
    (∀ j, ∑ m ∈ B j, C m j = 1) → (∀ i, 0 ≤ t i) →
    (∀ i j, M₁ i j = ∑ l ∈ A i, ∑ m ∈ B j, R i l * M₂ l m * C m j + t i) →
      lpRank M₁ ≤ lpRank M₂ ∧ sdpRank M₁ ≤ sdpRank M₂

/-- **Reductions with distortion, for matrices.** Let `M₁` be the entrywise product of the
submatrix of `M₂` along maps `f` and `g` with a matrix `N₁`, plus a matrix `N₂`. Then
`rank_LP M₁ ≤ rank_LP N₂ + rank_LP N₁ + rank₊ N₁ * rank_LP M₂`, and
`rank_SDP M₁ ≤ rank_SDP N₂ + rank_SDP N₁ + rank_psd N₁ * rank_SDP M₂`. -/
def ReductionRank : Prop :=
  ∀ {I₁ : Type u} {J₁ : Type v} {I₂ : Type w} {J₂ : Type x} (M₂ : Matrix I₂ J₂ ℝ)
    (f : I₁ → I₂) (g : J₁ → J₂) (N₁ N₂ : Matrix I₁ J₁ ℝ),
    lpRank ((M₂.submatrix f g) ⊙ N₁ + N₂) ≤
        lpRank N₂ + lpRank N₁ + nonnegRank N₁ * lpRank M₂ ∧
      sdpRank ((M₂.submatrix f g) ⊙ N₁ + N₂) ≤
        sdpRank N₂ + sdpRank N₁ + psdRank N₁ * sdpRank M₂

/-- **The LP formulation complexity through formulations.** For a sign `τ ≠ 0`, the LP
formulation complexity of an optimization problem is at most `r` exactly when the problem has an
LP formulation with `r` inequalities in some `ℝ^d`, and an LP formulation in any space with
finitely many inequalities bounds it by their number. -/
def FcLPSpec : Prop :=
  ∀ {Inst : Type u} {Sol : Type v} (τ : ℝ), τ ≠ 0 → ∀ (val : Inst → Sol → ℝ)
    (C Sd : Inst → ℝ),
    (∀ r : ℕ, fcLP τ val C Sd ≤ r ↔
      ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ)) (s : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
        (p : Sol → Fin d → ℝ) (w : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ),
        IsLPFormulationOf τ val C Sd L s p w) ∧
    ∀ {V : Type w} {κ : Type x} [AddCommGroup V] [Module ℝ V] [Fintype κ]
      (L : AffineSubspace ℝ V) (s : κ → V →ᵃ[ℝ] ℝ) (p : Sol → V) (w : Inst → V →ᵃ[ℝ] ℝ),
      IsLPFormulationOf τ val C Sd L s p w → fcLP τ val C Sd ≤ Fintype.card κ

/-- **The SDP formulation complexity through formulations.** For a sign `τ ≠ 0`, the SDP
formulation complexity of an optimization problem is at most `r` exactly when the problem has an
SDP formulation of size `r` in some `ℝ^d`, and an SDP formulation in any space bounds it by its
size. -/
def FcSDPSpec : Prop :=
  ∀ {Inst : Type u} {Sol : Type v} (τ : ℝ), τ ≠ 0 → ∀ (val : Inst → Sol → ℝ)
    (C Sd : Inst → ℝ),
    (∀ r : ℕ, fcSDP τ val C Sd ≤ r ↔
      ∃ (d : ℕ) (L : AffineSubspace ℝ (Fin d → ℝ))
        (G : (Fin d → ℝ) →ᵃ[ℝ] Matrix (Fin r) (Fin r) ℝ) (p : Sol → Fin d → ℝ)
        (w : Inst → (Fin d → ℝ) →ᵃ[ℝ] ℝ), IsSDPFormulationOf τ val C Sd L G p w) ∧
    ∀ {V : Type w} {κ : Type x} [AddCommGroup V] [Module ℝ V] [Fintype κ]
      (L : AffineSubspace ℝ V) (G : V →ᵃ[ℝ] Matrix κ κ ℝ) (p : Sol → V)
      (w : Inst → V →ᵃ[ℝ] ℝ),
      IsSDPFormulationOf τ val C Sd L G p w → fcSDP τ val C Sd ≤ Fintype.card κ

/-- **The factorization theorem for formulation complexity.** For a sign `τ ≠ 0`, the LP
formulation complexity of an optimization problem is the LP rank of its slack matrix, and its SDP
formulation complexity is the SDP rank of its slack matrix. -/
def ProblemFactorization : Prop :=
  ∀ {Inst : Type u} {Sol : Type v} (τ : ℝ), τ ≠ 0 → ∀ (val : Inst → Sol → ℝ)
    (C Sd : Inst → ℝ),
    fcLP τ val C Sd = lpRank (problemSlack τ val C Sd) ∧
      fcSDP τ val C Sd = sdpRank (problemSlack τ val C Sd)

/-- **Formulation complexity through an encoding.** Let the solutions of an optimization problem
be encoded as points `p s` of a finite-dimensional space and its instances as affine functions
`w f`, with `w f (p s) = val f s` for the instances that satisfy the soundness guarantee. Then
for a sign `τ ≠ 0` the LP formulation complexity is the extension complexity of the pair formed
by the convex hull of the points and the set on which all completeness guarantees hold, and the
SDP formulation complexity is the semidefinite extension complexity of this pair. -/
def ProblemEncoding : Prop :=
  ∀ {Inst : Type u} {Sol : Type v} {E : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (τ : ℝ), τ ≠ 0 → ∀ (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ)
    (p : Sol → E) (w : Inst → E →ᵃ[ℝ] ℝ),
    (∀ f, IsSoundInstance τ val Sd f → ∀ s, w f (p s) = val f s) →
      fcLP τ val C Sd =
          xcPair (convexHull ℝ (Set.range p))
            {x | ∀ f, IsSoundInstance τ val Sd f → τ * w f x ≤ τ * C f} ∧
        fcSDP τ val C Sd =
          xcPSDPair (convexHull ℝ (Set.range p))
            {x | ∀ f, IsSoundInstance τ val Sd f → τ * w f x ≤ τ * C f}

/-- **Exact formulations.** If, for an encoding as above, the completeness guarantees describe
the convex hull of the encoded solutions, then the LP formulation complexity of the problem is
the extension complexity of this convex hull, and its SDP formulation complexity is the
semidefinite extension complexity. -/
def ProblemExact : Prop :=
  ∀ {Inst : Type u} {Sol : Type v} {E : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (τ : ℝ), τ ≠ 0 → ∀ (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ)
    (p : Sol → E) (w : Inst → E →ᵃ[ℝ] ℝ),
    (∀ f, IsSoundInstance τ val Sd f → ∀ s, w f (p s) = val f s) →
    convexHull ℝ (Set.range p) =
        {x | ∀ f, IsSoundInstance τ val Sd f → τ * w f x ≤ τ * C f} →
      fcLP τ val C Sd = xc (convexHull ℝ (Set.range p)) ∧
        fcSDP τ val C Sd = xcPSD (convexHull ℝ (Set.range p))

/-- **Monotonicity in the guarantees.** For a sign `τ ≠ 0`, the formulation complexities do not
increase when `τ * C` is increased and `τ * Sd` is decreased: a weaker completeness guarantee has
to be certified, on fewer instances. -/
def GuaranteeMonotone : Prop :=
  ∀ {Inst : Type u} {Sol : Type v} (τ : ℝ), τ ≠ 0 → ∀ (val : Inst → Sol → ℝ)
    (C₁ Sd₁ C₂ Sd₂ : Inst → ℝ),
    (∀ f, τ * C₂ f ≤ τ * C₁ f) → (∀ f, τ * Sd₁ f ≤ τ * Sd₂ f) →
      fcLP τ val C₁ Sd₁ ≤ fcLP τ val C₂ Sd₂ ∧ fcSDP τ val C₁ Sd₁ ≤ fcSDP τ val C₂ Sd₂

/-- **Affine reductions.** Let two optimization problems have signs `τ₁, τ₂ ≠ 0`. For every
instance `f` of the first problem that satisfies its soundness guarantee, let the objective be a
nonnegative combination, with weights `b f g`, of the objectives of finitely many instances
`g ∈ A f` of the second problem that satisfy the second soundness guarantee, evaluated at convex
combinations, with weights `a s u`, of finitely many solutions `u ∈ B s`, plus a shift `μ f`; and
let the completeness guarantees satisfy the same relation as an inequality. Then the LP and the
SDP formulation complexity of the first problem are at most those of the second. -/
def AffineReduction : Prop :=
  ∀ {Inst₁ : Type u} {Sol₁ : Type v} {Inst₂ : Type w} {Sol₂ : Type x} (τ₁ τ₂ : ℝ),
    τ₁ ≠ 0 → τ₂ ≠ 0 → ∀ (val₁ : Inst₁ → Sol₁ → ℝ) (C₁ Sd₁ : Inst₁ → ℝ)
    (val₂ : Inst₂ → Sol₂ → ℝ) (C₂ Sd₂ : Inst₂ → ℝ) (A : Inst₁ → Finset Inst₂)
    (B : Sol₁ → Finset Sol₂) (b : Inst₁ → Inst₂ → ℝ) (a : Sol₁ → Sol₂ → ℝ) (μ : Inst₁ → ℝ),
    (∀ s, (∀ u ∈ B s, 0 ≤ a s u) ∧ ∑ u ∈ B s, a s u = 1) →
    (∀ f, IsSoundInstance τ₁ val₁ Sd₁ f →
      (∀ g ∈ A f, IsSoundInstance τ₂ val₂ Sd₂ g ∧ 0 ≤ b f g) ∧
      (∀ s, τ₁ * val₁ f s =
        ∑ g ∈ A f, ∑ u ∈ B s, b f g * a s u * (τ₂ * val₂ g u) + μ f) ∧
      ∑ g ∈ A f, b f g * (τ₂ * C₂ g) + μ f ≤ τ₁ * C₁ f) →
      fcLP τ₁ val₁ C₁ Sd₁ ≤ fcLP τ₂ val₂ C₂ Sd₂ ∧
        fcSDP τ₁ val₁ C₁ Sd₁ ≤ fcSDP τ₂ val₂ C₂ Sd₂

/-- **Reductions with distortion.** Let two optimization problems have signs `τ₁, τ₂ ≠ 0`. Let
the instances and the solutions of the first problem be mapped to those of the second, such that
every instance `f` satisfying the first soundness guarantee is mapped to an instance satisfying
the second, with
`τ₁ * (C₁ f - val₁ f s) = τ₂ * (C₂ (inst f) - val₂ (inst f) (sol s)) * N₁ f s + N₂ f s`. Then
`fc_LP 𝒫₁ ≤ rank_LP N₂ + rank_LP N₁ + rank₊ N₁ * fc_LP 𝒫₂` and
`fc_SDP 𝒫₁ ≤ rank_SDP N₂ + rank_SDP N₁ + rank_psd N₁ * fc_SDP 𝒫₂`. -/
def ProblemReduction : Prop :=
  ∀ {Inst₁ : Type u} {Sol₁ : Type v} {Inst₂ : Type w} {Sol₂ : Type x} (τ₁ τ₂ : ℝ),
    τ₁ ≠ 0 → τ₂ ≠ 0 → ∀ (val₁ : Inst₁ → Sol₁ → ℝ) (C₁ Sd₁ : Inst₁ → ℝ)
    (val₂ : Inst₂ → Sol₂ → ℝ) (C₂ Sd₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂)
    (sol : Sol₁ → Sol₂) (N₁ N₂ : Matrix Inst₁ Sol₁ ℝ),
    (∀ f, IsSoundInstance τ₁ val₁ Sd₁ f → IsSoundInstance τ₂ val₂ Sd₂ (inst f) ∧
      ∀ s, τ₁ * (C₁ f - val₁ f s) =
        τ₂ * (C₂ (inst f) - val₂ (inst f) (sol s)) * N₁ f s + N₂ f s) →
      fcLP τ₁ val₁ C₁ Sd₁ ≤ lpRank N₂ + lpRank N₁ + nonnegRank N₁ * fcLP τ₂ val₂ C₂ Sd₂ ∧
        fcSDP τ₁ val₁ C₁ Sd₁ ≤
          sdpRank N₂ + sdpRank N₁ + psdRank N₁ * fcSDP τ₂ val₂ C₂ Sd₂

/-- **Reductions by maps.** Let two optimization problems have signs `τ₁, τ₂ ≠ 0`. Let the
instances and the solutions of the first problem be mapped to those of the second, such that
every instance `f` satisfying the first soundness guarantee is mapped to an instance satisfying
the second, with
`τ₁ * (C₁ f - val₁ f s) = ρ f * (τ₂ * (C₂ (inst f) - val₂ (inst f) (sol s))) + σ f` and
`ρ f, σ f ≥ 0`. Then the LP and the SDP formulation complexity of the first problem are at most
those of the second. -/
def MapReduction : Prop :=
  ∀ {Inst₁ : Type u} {Sol₁ : Type v} {Inst₂ : Type w} {Sol₂ : Type x} (τ₁ τ₂ : ℝ),
    τ₁ ≠ 0 → τ₂ ≠ 0 → ∀ (val₁ : Inst₁ → Sol₁ → ℝ) (C₁ Sd₁ : Inst₁ → ℝ)
    (val₂ : Inst₂ → Sol₂ → ℝ) (C₂ Sd₂ : Inst₂ → ℝ) (inst : Inst₁ → Inst₂)
    (sol : Sol₁ → Sol₂) (ρ σ : Inst₁ → ℝ),
    (∀ f, IsSoundInstance τ₁ val₁ Sd₁ f →
      IsSoundInstance τ₂ val₂ Sd₂ (inst f) ∧ 0 ≤ ρ f ∧ 0 ≤ σ f ∧
      ∀ s, τ₁ * (C₁ f - val₁ f s) =
        ρ f * (τ₂ * (C₂ (inst f) - val₂ (inst f) (sol s))) + σ f) →
      fcLP τ₁ val₁ C₁ Sd₁ ≤ fcLP τ₂ val₂ C₂ Sd₂ ∧
        fcSDP τ₁ val₁ C₁ Sd₁ ≤ fcSDP τ₂ val₂ C₂ Sd₂

end Lemmata.ExtendedFormulations
