module

public import Lemmata.MatchingSymmetricSDP.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# The matching problem has no small symmetric SDP: statements

The statements of the entry, as propositions about perfect matchings, the alternating group and
the symmetric SDP formulations of the entry `extended-formulations-core`.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations Equiv

universe u v w

/-- **Even permutations between matchings.** Let `M₁` and `M₂` be perfect matchings of the
complete graph on `V` with the same edges inside a set `W` of fewer than half of the vertices.
Then an even permutation that fixes `W` pointwise maps `M₁` to `M₂`. -/
def EvenPermutation : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (W : Finset V) (μ₁ μ₂ : V → V),
    IsPerfectMatching μ₁ → IsPerfectMatching μ₂ → 2 * W.card < Fintype.card V →
    AgreeOn W μ₁ μ₂ →
      ∃ σ ∈ alternatingGroup V, (∀ w ∈ W, σ w = w) ∧ ∀ x, σ (μ₁ (σ.symm x)) = μ₂ x

/-- **Symmetric functions on matchings are juntas.** Let `n ≥ 10` and `4k ≤ n`, and let `H` be a
set of fewer than `C(n, k)` real functions on the perfect matchings of the complete graph on `n`
vertices that is invariant under the alternating group, acting by
`(g • h) M = h (g⁻¹ • M)`. Then every function of `H` depends only on the edges inside a set of
fewer than `k` vertices. -/
def MatchingJuntas : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (k : ℕ)
    (H : Set ({μ : V → V // IsPerfectMatching μ} → ℝ)),
    10 ≤ Fintype.card V → 4 * k ≤ Fintype.card V → H.Finite →
    H.ncard < (Fintype.card V).choose k →
    (∀ g : alternatingGroup V, ∀ h ∈ H, (fun M => h (g⁻¹ • M)) ∈ H) →
      ∀ h ∈ H, IsJunta k h

/-- **Sums of squares of juntas.** Let `n ≥ 10` and `4k ≤ n`, and let the perfect matching
problem on `n` vertices with the guarantee `max f + ε / 2` have a symmetric SDP formulation of
size `d` for the alternating group, with `(d + 1 choose 2) < C(n, k)`. Then for every set `U` of
odd size the slack `(|U| - 1 + ε) / 2 - |E[U] ∩ M|` is, as a function of the perfect matching
`M`, a sum of `d²` squares of linear combinations of juntas of size less than `k`, plus a
nonnegative constant. -/
def SymmetricSDPJuntas : Prop :=
  ∀ {V : Type u} {F : Type v} {κ : Type w} [Fintype V] [DecidableEq V] [AddCommGroup F]
    [Module ℝ F] [Fintype κ] [MulAction (alternatingGroup V) κ] (ε : ℝ) (k : ℕ)
    (L : AffineSubspace ℝ F) (P : F →ᵃ[ℝ] Matrix κ κ ℝ)
    (p : {μ : V → V // IsPerfectMatching μ} → F)
    (w : {U : Finset V // Odd U.card} → F →ᵃ[ℝ] ℝ) (ρ : alternatingGroup V →* (F ≃ᵃ[ℝ] F)),
    10 ≤ Fintype.card V → 4 * k ≤ Fintype.card V →
    (Fintype.card κ + 1).choose 2 < (Fintype.card V).choose k →
    IsSymmetricMatchingSDP ε L P p w ρ →
    ∀ U : Finset V, Odd U.card →
      ∃ (q : κ → κ → {μ : V → V // IsPerfectMatching μ} → ℝ) (c : ℝ), 0 ≤ c ∧
        (∀ a b, q a b ∈ Submodule.span ℝ {h | IsJunta k h}) ∧
        ∀ M : {μ : V → V // IsPerfectMatching μ},
          ((U.card : ℝ) - 1 + ε) / 2 - insideEdges M.1 U = ∑ a, ∑ b, q a b M ^ 2 + c

/-! ### The matching polynomials and derivations -/

/-- **Derivations vanish at the perfect matchings.** A polynomial with a derivation from the
matching constraints of the clique `S` is zero at every perfect matching of `S`. -/
def DerivationsVanish : Prop :=
  ∀ {V : Type u} [DecidableEq V] (S : Finset V) (d : ℕ) (μ : V → V)
    (F : MvPolynomial (Edge V) ℝ),
    IsPerfectMatchingOn S μ → F ∈ derivations S d → MvPolynomial.eval (edgeIndicator μ) F = 0

/-- **Rules for derivations.** A derivation of degree `d` is a derivation of every larger degree,
its product with a polynomial of degree at most `e` is a derivation of degree `e + d`, and its
image under a permutation of the vertices that maps the clique into itself is a derivation of
degree `d`. -/
def DerivationRules : Prop :=
  ∀ {V : Type u} [DecidableEq V] (S : Finset V) (d e : ℕ) (F q : MvPolynomial (Edge V) ℝ),
    F ∈ derivations S d →
      (d ≤ e → F ∈ derivations S e) ∧
      (q.totalDegree ≤ e → q * F ∈ derivations S (e + d)) ∧
      ∀ σ : Perm V, (∀ v ∈ S, σ v ∈ S) → permPoly σ F ∈ derivations S d

/-- **A new edge.** A derivation of degree `d` for the clique `S`, multiplied by the variable of
an edge `{a, b}` disjoint from `S`, is a derivation of degree `d + 1` for the clique
`S ∪ {a, b}`. -/
def DegreeIncrease : Prop :=
  ∀ {V : Type u} [DecidableEq V] (S : Finset V) (d : ℕ) (a b : V)
    (F : MvPolynomial (Edge V) ℝ),
    a ∉ S → b ∉ S → a ≠ b → F ∈ derivations S d →
      F * edgeVar a b ∈ derivations (insert a (insert b S)) (d + 1)

/-- **Symmetrized polynomials are constant.** For a polynomial `G` of degree at most `d` in the
variables of the clique `S`, the sum of the images of `G` under the permutations of `S` is
congruent to a constant, by a derivation of degree `d`. -/
def SymmetrizationConstant : Prop :=
  ∀ {V : Type u} [DecidableEq V] (S : Finset V) (d : ℕ) (G : MvPolynomial (Edge V) ℝ),
    G ∈ MvPolynomial.supported ℝ (edgesIn S) → G.totalDegree ≤ d →
      ∃ c : ℝ, symm S G - MvPolynomial.C c ∈ derivations S d

/-- **Low-degree derivations, for a clique.** Let `S` be a set with an even number of vertices,
and let `F` be a polynomial in the variables of the edges inside `S` that is zero at all perfect
matchings of the clique `S`. Then `F` has a derivation of degree `2 deg F - 1` from the matching
constraints of `S`. -/
def DerivationTheoremClique : Prop :=
  ∀ {V : Type u} [DecidableEq V] (S : Finset V) (F : MvPolynomial (Edge V) ℝ),
    Even S.card → F ∈ MvPolynomial.supported ℝ (edgesIn S) →
    (∀ μ, IsPerfectMatchingOn S μ → MvPolynomial.eval (edgeIndicator μ) F = 0) →
      F ∈ derivations S (2 * F.totalDegree - 1)

/-- **Low-degree derivations.** Let `V` be a set with an even number of vertices, and let `F` be
a polynomial in the edge variables that is zero at all perfect matchings of the complete graph
on `V`. Then `F` has a derivation of degree `2 deg F - 1` from the matching constraints. -/
def DerivationTheorem : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (F : MvPolynomial (Edge V) ℝ),
    Even (Fintype.card V) →
    (∀ μ : V → V, IsPerfectMatching μ → MvPolynomial.eval (edgeIndicator μ) F = 0) →
      F ∈ derivations Finset.univ (2 * F.totalDegree - 1)

end Lemmata.MatchingSymmetricSDP
