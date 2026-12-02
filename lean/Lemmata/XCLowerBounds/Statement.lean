module

public import Lemmata.XCLowerBounds.Correlation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-!
# Statements

The claims of the entry, stated as propositions about the matrix `udisjMatrix`, the polytopes
`corPolytope` and `cutPolytope` (`Correlation.lean`), the polytopes `stabPolytope` and
`tspPolytope`, quantum protocols (`Defs.lean`) and the ranks and extension complexities of the
entry `extended-formulations-core`. A lower bound `b` on a quantity `q` with values in `ℕ∞` is
stated as: every natural number below `b` is below `q`. The proofs are in `Main.lean`.
-/

namespace Lemmata.XCLowerBounds

open Lemmata.ExtendedFormulations

universe u v w x y

/-! ### The matrix and its rectangle covers -/

/-- **Sets of disjoint pairs.** Let `R` be a set of pairs of disjoint subsets of an `n`-element
set such that for any two pairs `(a, b)` and `(a', b')` of `R` the intersection `a ∩ b'` does not
have exactly one element. Then `R` has at most `2 ^ n` elements. -/
def DisjointPairsBound : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (R : Finset (Finset α × Finset α)),
    (∀ p ∈ R, Disjoint p.1 p.2) → (∀ p ∈ R, ∀ q ∈ R, (p.1 ∩ q.2).card ≠ 1) →
      R.card ≤ 2 ^ Fintype.card α

/-- **Rectangle covers of the support.** For an `n`-element set, the rectangle covering number
of the support of the matrix `M` is at least `(3/2) ^ n`. -/
def RectangleCoverUDISJ : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (k : ℕ), (k : ℝ) < (3 / 2) ^ Fintype.card α →
    (k : ℕ∞) < rectangleCoverNumber (support (udisjMatrix α))

/-- **The nonnegative rank.** For an `n`-element set, the nonnegative rank of the matrix `M` is
at least `(3/2) ^ n`. -/
def NonnegRankUDISJ : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (k : ℕ), (k : ℝ) < (3 / 2) ^ Fintype.card α →
    (k : ℕ∞) < nonnegRank (udisjMatrix α)

/-! ### The correlation polytope and the cut polytope -/

/-- **The slack of a vertex.** The slack of the vertex `b bᵀ` in the inequality
`⟨2 diag(a) - a aᵀ, x⟩ ≤ 1` is the entry of the matrix `M` at `(a, b)`. In particular the
inequalities are valid for the correlation polytope. -/
def CorSlack : Prop :=
  ∀ {α : Type u} [DecidableEq α],
    (∀ a b : Finset α,
      1 - (2 * ∑ i ∈ a, corPoint b i i - ∑ i ∈ a, ∑ j ∈ a, corPoint b i j) =
        udisjMatrix α a b) ∧
    corPolytope α ⊆ corRelaxation α

/-- **The correlation polytope.** For a set with `n ≥ 1` elements, the extension complexity of
the correlation polytope is at least `(3/2) ^ n` and at most `2 ^ n`. -/
def XcCorPolytope : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α],
    (∀ k : ℕ, (k : ℝ) < (3 / 2) ^ Fintype.card α → (k : ℕ∞) < xc (corPolytope α)) ∧
    xc (corPolytope α) ≤ 2 ^ Fintype.card α

/-- **Cut and correlation polytopes are linearly isomorphic.** Let `Option α` be the vertex set,
with one vertex more than `α`. There are linear maps `f` and `g` between the space of the cut
polytope and the space of the correlation polytope with `g ∘ f = id` that map the two polytopes
onto each other. -/
def CutCorrelation : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α],
    ∃ (f : ({e : Sym2 (Option α) // ¬e.IsDiag} → ℝ) →ₗ[ℝ] Matrix α α ℝ)
      (g : Matrix α α ℝ →ₗ[ℝ] ({e : Sym2 (Option α) // ¬e.IsDiag} → ℝ)),
      (∀ x, g (f x) = x) ∧ f '' cutPolytope (Option α) = corPolytope α ∧
        g '' corPolytope α = cutPolytope (Option α)

/-- **Cut polytopes of smaller graphs.** If the vertex set `V` embeds into `W`, the extension
complexity of the cut polytope on `V` is at most that of the cut polytope on `W`. -/
def XcCutMono : Prop :=
  ∀ {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W] (_ : V ↪ W),
    xc (cutPolytope V) ≤ xc (cutPolytope W)

/-- **The cut polytope.** The cut polytope of the complete graph on `n + 1` vertices has the
extension complexity of the correlation polytope of an `n`-element set, and for `n ≥ 2` vertices
the extension complexity of the cut polytope is at least `(3/2) ^ (n - 1)`. -/
def XcCutPolytope : Prop :=
  (∀ {α : Type u} [Fintype α] [DecidableEq α],
    xc (cutPolytope (Option α)) = xc (corPolytope α)) ∧
  ∀ {V : Type u} [Fintype V] [DecidableEq V], 2 ≤ Fintype.card V →
    ∀ k : ℕ, (k : ℝ) < (3 / 2) ^ (Fintype.card V - 1) → (k : ℕ∞) < xc (cutPolytope V)

/-! ### Stable set polytopes -/

/-- **Faces and projections.** The image under an affine map of the part of a set where an affine
function vanishes has at most the extension complexity of the set. In particular this holds for
a projection of a face. -/
def XcFaceExtension : Prop :=
  ∀ {E : Type u} {E' : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (P : Set E) (g : E →ᵃ[ℝ] ℝ) (π : E →ᵃ[ℝ] E'), xc (π '' (P ∩ {x | g x = 0})) ≤ xc P

/-- **Induced subgraphs.** If `G` is an induced subgraph of `H`, the extension complexity of the
stable set polytope of `G` is at most that of `H`. -/
def XcStabMono : Prop :=
  ∀ {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W] (G : SimpleGraph V)
    (H : SimpleGraph W) (_ : G ↪g H), xc (stabPolytope G) ≤ xc (stabPolytope H)

/-- **A face of a stable set polytope that projects onto the correlation polytope.** For every
`n` there are a graph `G` with `2 n ^ 2` vertices, an affine function `g` that is nonnegative on
the stable set polytope of `G`, and a linear map `π` that maps the face `g = 0` of the stable set
polytope onto the correlation polytope of an `n`-element set. -/
def StabFaceCor : Prop :=
  ∀ n : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (g : (V → ℝ) →ᵃ[ℝ] ℝ) (π : (V → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
    Fintype.card V = 2 * n ^ 2 ∧ (∀ x ∈ stabPolytope G, 0 ≤ g x) ∧
      π '' (stabPolytope G ∩ {x | g x = 0}) = corPolytope (Fin n)

/-- **Stable set polytopes.** For every `n ≥ 2` there is a graph with `n` vertices whose stable
set polytope has extension complexity at least `(3/2) ^ ⌊√(n/2)⌋`. -/
def XcStabPolytope : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ G : SimpleGraph (Fin n), ∀ k : ℕ,
    (k : ℝ) < (3 / 2) ^ Nat.sqrt (n / 2) → (k : ℕ∞) < xc (stabPolytope G)

/-! ### Traveling salesman polytopes -/

/-- **More vertices.** From three vertices on, the extension complexity of the traveling salesman
polytope does not decrease when vertices are added. -/
def XcTSPMono : Prop :=
  ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W], 3 ≤ Fintype.card V →
    Fintype.card V ≤ Fintype.card W → xc (tspPolytope V) ≤ xc (tspPolytope W)

/-- **A face of a traveling salesman polytope that projects onto the correlation polytope.** For
every `n ≥ 1` there are a vertex set `V` with `39 n ^ 2 - 15 n` elements, an affine function `g`
that is nonnegative on the traveling salesman polytope on `V`, and a linear map `π` that maps the
face `g = 0` of this polytope onto the correlation polytope of an `n`-element set. -/
def TSPFaceCor : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ (V : Type) (_ : Fintype V)
    (g : ({e : Sym2 V // ¬e.IsDiag} → ℝ) →ᵃ[ℝ] ℝ)
    (π : ({e : Sym2 V // ¬e.IsDiag} → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
    Fintype.card V + 15 * n = 39 * n ^ 2 ∧ (∀ x ∈ tspPolytope V, 0 ≤ g x) ∧
      π '' (tspPolytope V ∩ {x | g x = 0}) = corPolytope (Fin n)

/-- **Traveling salesman polytopes.** For `n ≥ 39` vertices, the extension complexity of the
traveling salesman polytope is at least `(3/2) ^ ⌊√(n/39)⌋`. -/
def XcTSPPolytope : Prop :=
  ∀ {V : Type u} [Fintype V], 39 ≤ Fintype.card V → ∀ k : ℕ,
    (k : ℝ) < (3 / 2) ^ Nat.sqrt (Fintype.card V / 39) → (k : ℕ∞) < xc (tspPolytope V)

/-! ### Semidefinite factorizations -/

/-- **Entrywise squares.** If the entries of `M` are the squares of the entries of a matrix with
a factorization of size `r`, then the PSD rank of `M` is at most `r`. -/
def PSDRankSquare : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Fintype κ] (M : Matrix I J ℝ) (t : I → κ → ℝ)
    (u : J → κ → ℝ),
    (∀ i j, M i j = (∑ k, t i k * u j k) ^ 2) → psdRank M ≤ Fintype.card κ

/-- **Entrywise squares of a matrix of low rank.** If the entries of `M` are the squares of the
entries of `N`, then the PSD rank of `M` is at most the rank of `N`. -/
def PSDRankSquareRank : Prop :=
  ∀ {I : Type u} {J : Type v} [Fintype J] (M N : Matrix I J ℝ),
    (∀ i j, M i j = N i j ^ 2) → psdRank M ≤ N.rank

/-- **The PSD rank of the matrix `M`** for an `n`-element set is at most `n + 1`. -/
def PSDRankUDISJ : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α], psdRank (udisjMatrix α) ≤ Fintype.card α + 1

/-- **Polytopes with a 0/1 slack matrix.** If the convex hull of the points `v j` is the set
`{x | ∀ i, 0 ≤ h i x}` and all slacks `h i (v j)` are zero or one, then the semidefinite
extension complexity of the convex hull is at most its dimension plus one. -/
def XcPSDZeroOne : Prop :=
  ∀ {E : Type u} {I : Type v} {J : Type w} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (h : I → E →ᵃ[ℝ] ℝ) (v : J → E),
    convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x} →
    (∀ i j, h i (v j) = 0 ∨ h i (v j) = 1) →
      xcPSD (convexHull ℝ (Set.range v)) ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range v)) + 1

/-- **Between the correlation polytope and its relaxation.** Every set between the correlation
polytope of an `n`-element set and its relaxation has extension complexity at least
`(3/2) ^ n - 1`, and some set between them has semidefinite extension complexity at most
`n + 1`. -/
def CorSandwich : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α],
    (∀ k : ℕ, (k : ℝ) + 1 < (3 / 2) ^ Fintype.card α →
      (k : ℕ∞) < xcPair (corPolytope α) (corRelaxation α)) ∧
    xcPSDPair (corPolytope α) (corRelaxation α) ≤ Fintype.card α + 1

/-! ### One-way quantum protocols -/

/-- **From a protocol to a factorization.** A one-way quantum protocol with messages of dimension
`r` that computes `M` in expectation gives a PSD factorization of `M` of size `r`: the states and
the expected outputs of the measurements. -/
def QuantumProtocolFactorization : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} {Θ : Type x} [Fintype κ] [DecidableEq κ] [Fintype Θ]
    (M : Matrix I J ℝ) (ρ : I → Matrix κ κ ℝ) (E : J → Θ → Matrix κ κ ℝ) (val : J → Θ → ℝ),
    IsQuantumProtocol ρ E val → ComputesInExpectation M ρ E val →
      IsPSDFactorization M ρ fun j => ∑ θ, val j θ • E j θ

/-- **From a factorization to a protocol.** A PSD factorization of size `r` of a matrix with
finitely many rows gives a one-way quantum protocol with messages of dimension `r + 1` and two
outcomes that computes the matrix in expectation. -/
def FactorizationQuantumProtocol : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Finite I] [Fintype κ] [DecidableEq κ]
    (M : Matrix I J ℝ) (A : I → Matrix κ κ ℝ) (B : J → Matrix κ κ ℝ),
    IsPSDFactorization M A B →
      ∃ (ρ : I → Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ)
        (E : J → Bool → Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ) (val : J → Bool → ℝ),
        IsQuantumProtocol ρ E val ∧ ComputesInExpectation M ρ E val

/-- **Protocols and semidefinite extensions.** Let the convex hull of finitely many points
`v j`, two of them distinct, be the set `{x | ∀ i, 0 ≤ h i x}` for finitely many affine functions
`h i`. A one-way quantum protocol with messages of dimension `r` that computes the slack matrix
in expectation bounds the semidefinite extension complexity by `r`, and if the semidefinite
extension complexity is at most `r`, there is such a protocol with messages of dimension
`r + 1`. -/
def QuantumProtocolExtension : Prop :=
  ∀ {F : Type u} {I : Type v} {J : Type w} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] [Finite I] [Finite J] (h : I → F →ᵃ[ℝ] ℝ) (v : J → F),
    convexHull ℝ (Set.range v) = {x | ∀ i, 0 ≤ h i x} → (∃ j₁ j₂, v j₁ ≠ v j₂) →
      (∀ {κ : Type x} {Θ : Type y} [Fintype κ] [DecidableEq κ] [Fintype Θ]
        (ρ : I → Matrix κ κ ℝ) (E : J → Θ → Matrix κ κ ℝ) (val : J → Θ → ℝ),
        IsQuantumProtocol ρ E val → ComputesInExpectation (slackMatrix h v) ρ E val →
          xcPSD (convexHull ℝ (Set.range v)) ≤ Fintype.card κ) ∧
      ∀ r : ℕ, xcPSD (convexHull ℝ (Set.range v)) ≤ r →
        ∃ (ρ : I → Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℝ)
          (E : J → Bool → Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℝ) (val : J → Bool → ℝ),
          IsQuantumProtocol ρ E val ∧ ComputesInExpectation (slackMatrix h v) ρ E val

/-- **Entrywise squares, as a protocol.** If the entries of a matrix `M` with finitely many rows
are the squares of the entries of a matrix with a factorization of size `r`, a one-way quantum
protocol with messages of dimension `r + 1` computes `M` in expectation. -/
def QuantumProtocolSquare : Prop :=
  ∀ {I : Type u} {J : Type v} {κ : Type w} [Finite I] [Fintype κ] [DecidableEq κ]
    (M : Matrix I J ℝ) (t : I → κ → ℝ) (u : J → κ → ℝ),
    (∀ i j, M i j = (∑ k, t i k * u j k) ^ 2) →
      ∃ (ρ : I → Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ)
        (E : J → Bool → Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ) (val : J → Bool → ℝ),
        IsQuantumProtocol ρ E val ∧ ComputesInExpectation M ρ E val

/-- **A protocol for the matrix `M`.** For an `n`-element set, a one-way quantum protocol with
messages of dimension `n + 2` computes the matrix `M` in expectation. -/
def QuantumProtocolUDISJ : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α],
    ∃ (ρ : Finset α → Matrix (Option α ⊕ Unit) (Option α ⊕ Unit) ℝ)
      (E : Finset α → Bool → Matrix (Option α ⊕ Unit) (Option α ⊕ Unit) ℝ)
      (val : Finset α → Bool → ℝ),
      IsQuantumProtocol ρ E val ∧ ComputesInExpectation (udisjMatrix α) ρ E val

end Lemmata.XCLowerBounds
