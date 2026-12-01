module

public import Lemmata.MatchingSchemes.Proof.Formulation
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

@[expose] public section

/-!
# The perfect matching polytope

For `ε = 0` the matrix `S^{+ε}` is half the slack matrix of the perfect matching polytope with
respect to the inequalities `x(δ(U)) ≥ 1` of the odd sets. By the lower bound of the core for
slack matrices, the perfect matching polytope has exponential extension complexity: the theorem
of Rothvoß.
-/

namespace Lemmata.MatchingSchemes

open Finset Lemmata.ExtendedFormulations
open scoped Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The slack `x(δ(U)) - 1` of the inequality of the set `U`, as an affine function of the
matrix `x`: the sum of the entries `x a b` with `a ∈ U` and `b ∉ U`, minus one. -/
def cutSlack (U : Finset V) : Matrix V V ℝ →ᵃ[ℝ] ℝ :=
  (∑ a ∈ U, ∑ b ∈ Uᶜ, Matrix.entryLinearMap ℝ ℝ a b).toAffineMap -
    AffineMap.const ℝ (Matrix V V ℝ) 1

theorem cutSlack_apply (U : Finset V) (x : Matrix V V ℝ) :
    cutSlack U x = ∑ a ∈ U, ∑ b ∈ Uᶜ, x a b - 1 := by
  simp [cutSlack]

/-- The slack of the adjacency matrix of a matching is the number of crossing edges minus
one. -/
theorem cutSlack_matchingPoint (U : Finset V) (μ : V → V) :
    cutSlack U (matchingPoint μ) = (crossing μ U : ℝ) - 1 := by
  rw [cutSlack_apply]
  have h : ∀ a, ∑ b ∈ Uᶜ, matchingPoint μ a b = if μ a ∉ U then 1 else 0 := by
    intro a
    simp only [matchingPoint]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_compl]
  simp_rw [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

omit [Fintype V] in
/-- Different matchings have different adjacency matrices. -/
theorem matchingPoint_injective : Function.Injective (matchingPoint (V := V)) := by
  intro μ ν h
  funext a
  have h1 := congrFun (congrFun h a) (μ a)
  simp only [matchingPoint, ↓reduceIte] at h1
  by_contra hne
  have h2 : ¬ν a = μ a := fun h' => hne h'.symm
  simp [h2] at h1

universe u

/-- **The extension complexity of the perfect matching polytope.** There is a constant `c > 0`
such that, for all sufficiently large vertex sets with an even number `n` of elements, every
extension of the perfect matching polytope has at least `2 ^ (c n)` inequalities. -/
theorem xc_perfectMatchingPolytope_ge :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V],
      Even (Fintype.card V) → n₀ ≤ Fintype.card V →
        ∀ r : ℕ, xc (perfectMatchingPolytope V) ≤ r → (2 : ℝ) ^ (c * Fintype.card V) ≤ r := by
  obtain ⟨c, hc, n₀, h⟩ := nonnegRank_matchingSlack_ge.{u} (ε := 0) le_rfl zero_lt_one
  refine ⟨c, hc, n₀ + 1, fun V _ _ hV hn r hr => ?_⟩
  have hrank := h V hV (by omega)
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  -- there are two perfect matchings, since the rank exceeds one
  have htwo : 1 < Fintype.card {μ : V → V // IsPerfectMatching μ} := by
    by_contra hle
    push Not at hle
    have h1 := (nonnegRank_le_card (matchingSlack V 0) (matchingSlack_nonneg le_rfl)).1
    have h2 : nonnegRank (matchingSlack V 0) ≤ (1 : ℕ) := h1.trans (by exact_mod_cast hle)
    have h3 := hrank 1 h2
    have h4 : (1 : ℝ) < 2 ^ (c * (Fintype.card V : ℝ)) :=
      Real.one_lt_rpow (by norm_num) (by positivity)
    rw [Nat.cast_one] at h3
    linarith
  obtain ⟨μ₁, μ₂, hne⟩ := Fintype.one_lt_card_iff.mp htwo
  -- the slack matrix of the polytope
  have hslack := slack_lower_bound (fun U : {U : Finset V // Odd U.card} => cutSlack U.1)
    (fun μ : {μ : V → V // IsPerfectMatching μ} => matchingPoint μ.1)
    (fun U μ => by
      rw [cutSlack_matchingPoint]
      have : (1 : ℝ) ≤ crossing μ.1 U.1 := by exact_mod_cast one_le_crossing μ.2 U.2
      linarith)
    ⟨μ₁, μ₂, fun h' => hne (Subtype.ext (matchingPoint_injective h'))⟩
  have hpoly : perfectMatchingPolytope V =
      convexHull ℝ (Set.range fun μ : {μ : V → V // IsPerfectMatching μ} => matchingPoint μ.1) := by
    unfold perfectMatchingPolytope
    congr 1
    ext x
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨⟨μ, hμ⟩, rfl⟩
    · rintro ⟨μ, rfl⟩
      exact ⟨μ.1, μ.2, rfl⟩
  rw [← hpoly] at hslack
  have hscale : matchingSlack V 0 = fun μ U => (1 / 2 : ℝ) *
      (slackMatrix (fun U : {U : Finset V // Odd U.card} => cutSlack U.1)
        (fun μ : {μ : V → V // IsPerfectMatching μ} => matchingPoint μ.1))ᵀ μ U * 1 := by
    funext μ U
    simp only [matchingSlack, Matrix.transpose_apply, slackMatrix, cutSlack_matchingPoint]
    ring
  refine hrank r ?_
  rw [hscale]
  refine (nonnegRank_scale _ (fun _ => 1 / 2) (fun _ => 1) (fun _ => by norm_num)
    (fun _ => zero_le_one)).trans ?_
  rw [nonnegRank_transpose]
  exact hslack.trans hr

end Lemmata.MatchingSchemes
