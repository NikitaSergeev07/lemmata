module

public import Lemmata.ExtendedFormulations.Main
public import Lemmata.SmallIndex.Main
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Algebra.Group.Action.Defs

@[expose] public section

/-!
# The perfect matching problem and its symmetries

The feasible solutions of the perfect matching problem are the perfect matchings of the complete
graph on `V`, the involutions of `V` without fixed points. The objective functions used here are
those of the complete graphs on the sets `U` of odd size, with the value `|E[U] ∩ M|`. The
permutations of `V` act on the perfect matchings by conjugation and on the sets by taking images,
and the alternating group acts as a subgroup.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations Equiv

variable {V : Type*}

/-- The permutations of the vertices act on the perfect matchings of the complete graph: the
matching `σ • M` has the edges `{σ u, σ v}` for the edges `{u, v}` of `M`. As a map,
`(σ • μ) v = σ (μ (σ⁻¹ v))`. -/
instance matchingAction : MulAction (Perm V) {μ : V → V // IsPerfectMatching μ} where
  smul σ M := ⟨conjMap σ M.1, M.2.conjMap σ⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The permutations of the vertices act on the sets of vertices of odd size: `σ • U` is the image
of `U` under `σ`. -/
instance oddSetAction [DecidableEq V] : MulAction (Perm V) {U : Finset V // Odd U.card} where
  smul σ U := ⟨U.1.map σ.toEmbedding, by rw [Finset.card_map]; exact U.2⟩
  one_smul U := Subtype.ext (by
    change U.1.map (Equiv.refl V).toEmbedding = U.1
    ext x
    simp)
  mul_smul σ τ U := Subtype.ext (by
    change U.1.map (σ * τ).toEmbedding = (U.1.map τ.toEmbedding).map σ.toEmbedding
    rw [Finset.map_map]
    rfl)

/-- The matchings `μ₁` and `μ₂` have **the same edges inside** `W`: every vertex of `W` that has
its partner in `W` in one of the two matchings has the same partner in both. In the notation of
the paper, `M₁ ∩ E[W] = M₂ ∩ E[W]`. -/
def AgreeOn (W : Finset V) (μ₁ μ₂ : V → V) : Prop :=
  ∀ v ∈ W, (μ₁ v ∈ W ∨ μ₂ v ∈ W) → μ₁ v = μ₂ v

/-- A function on the perfect matchings is a **junta of size less than** `k`: there is a set `W`
of fewer than `k` vertices such that the function depends only on the edges of the matching
inside `W`. -/
def IsJunta (k : ℕ) (h : {μ : V → V // IsPerfectMatching μ} → ℝ) : Prop :=
  ∃ W : Finset V, W.card < k ∧
    ∀ M₁ M₂ : {μ : V → V // IsPerfectMatching μ}, AgreeOn W M₁.1 M₂.1 → h M₁ = h M₂

variable [Fintype V] [DecidableEq V]

/-- A **symmetric SDP formulation of the perfect matching problem** with the guarantee
`max f + ε / 2`, for the alternating group of the vertices: a symmetric SDP formulation, in the
sense of the entry `extended-formulations-core`, of the problem whose solutions are the perfect
matchings of the complete graph on `V`, whose instances are the sets `U` of odd size with the
value `|E[U] ∩ M|`, with the completeness guarantee `(|U| - 1 + ε) / 2` and the soundness
guarantee `(|U| - 1) / 2`. The alternating group acts on the index set `κ` of the matrices. -/
def IsSymmetricMatchingSDP {F κ : Type*} [AddCommGroup F] [Module ℝ F] [Fintype κ]
    [MulAction (alternatingGroup V) κ] (ε : ℝ) (L : AffineSubspace ℝ F)
    (P : F →ᵃ[ℝ] Matrix κ κ ℝ) (p : {μ : V → V // IsPerfectMatching μ} → F)
    (w : {U : Finset V // Odd U.card} → F →ᵃ[ℝ] ℝ)
    (ρ : alternatingGroup V →* (F ≃ᵃ[ℝ] F)) : Prop :=
  IsSymmetricSDPFormulationOf (alternatingGroup V) 1
    (fun (U : {U : Finset V // Odd U.card}) (M : {μ : V → V // IsPerfectMatching μ}) =>
      insideEdges M.1 U.1)
    (fun U => ((U.1.card : ℝ) - 1 + ε) / 2) (fun U => ((U.1.card : ℝ) - 1) / 2) L P p w ρ

end Lemmata.MatchingSymmetricSDP
