module

public import Lemmata.XCLowerBounds.Proof.Cover

@[expose] public section

/-!
# The correlation polytope

The inequalities `⟨2 diag(a) - a aᵀ, x⟩ ≤ 1` are valid for the correlation polytope, and their
slack matrix with respect to the vertices `b bᵀ` is the matrix `M`. So the extension complexity
of the correlation polytope is at least the nonnegative rank of `M`.
-/

namespace Lemmata.XCLowerBounds

open Lemmata.ExtendedFormulations

variable {α : Type*} [DecidableEq α]

/-- The slack of the inequality `⟨2 diag(a) - a aᵀ, x⟩ ≤ 1`, as an affine function of the
matrix `x`: `1 - (2 ∑ i ∈ a, x i i - ∑ i ∈ a, ∑ j ∈ a, x i j)`. -/
def corSlack (a : Finset α) : Matrix α α ℝ →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (Matrix α α ℝ) 1 -
    ((2 : ℝ) • ∑ i ∈ a, Matrix.entryLinearMap ℝ ℝ i i -
      ∑ i ∈ a, ∑ j ∈ a, Matrix.entryLinearMap ℝ ℝ i j).toAffineMap

omit [DecidableEq α] in
/-- The slack function, evaluated. -/
theorem corSlack_apply (a : Finset α) (x : Matrix α α ℝ) :
    corSlack a x = 1 - (2 * ∑ i ∈ a, x i i - ∑ i ∈ a, ∑ j ∈ a, x i j) := by
  simp [corSlack, LinearMap.sum_apply]

/-- The relaxation of the correlation polytope is the set where all slacks are nonnegative. -/
theorem corRelaxation_eq : corRelaxation α = {x | ∀ a, 0 ≤ corSlack a x} := by
  ext x
  simp only [corRelaxation, Set.mem_ofPred_eq, corSlack_apply, sub_nonneg]

/-- The number of elements of `a ∩ b`, as a sum over `a`. -/
theorem sum_ite_mem_eq_card_inter (a b : Finset α) :
    ∑ i ∈ a, (if i ∈ b then (1 : ℝ) else 0) = ((a ∩ b).card : ℝ) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_mem_eq_inter]

/-- **The slack of a vertex.** The slack of the vertex `b bᵀ` in the inequality of the set `a`
is the entry `(1 - |a ∩ b|)²` of the matrix `M`. -/
theorem corSlack_corPoint (a b : Finset α) : corSlack a (corPoint b) = udisjMatrix α a b := by
  rw [corSlack_apply]
  have h1 : ∑ i ∈ a, corPoint b i i = ((a ∩ b).card : ℝ) := by
    rw [← sum_ite_mem_eq_card_inter]
    exact Finset.sum_congr rfl fun i _ => by simp [corPoint]
  have h2 : ∑ i ∈ a, ∑ j ∈ a, corPoint b i j = ((a ∩ b).card : ℝ) * ((a ∩ b).card : ℝ) := by
    rw [← sum_ite_mem_eq_card_inter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ b <;> by_cases hj : j ∈ b <;> simp [corPoint, hi, hj]
  rw [h1, h2]
  unfold udisjMatrix
  ring

/-- The slack matrix of the inequalities of the sets `a` and the vertices `b bᵀ` is `M`. -/
theorem slackMatrix_cor : slackMatrix (corSlack (α := α)) corPoint = udisjMatrix α := by
  ext a b
  exact corSlack_corPoint a b

/-- The correlation polytope lies in its relaxation. -/
theorem corPolytope_subset_corRelaxation : corPolytope α ⊆ corRelaxation α := by
  have hconv : Convex ℝ (corRelaxation α) := by
    rw [corRelaxation_eq]
    have e : {x : Matrix α α ℝ | ∀ a, 0 ≤ corSlack a x} =
        ⋂ a, (corSlack (α := α) a) ⁻¹' Set.Ici 0 := by
      ext x
      simp
    rw [e]
    exact convex_iInter fun a => (convex_Ici 0).affine_preimage _
  refine convexHull_min ?_ hconv
  rintro _ ⟨b, rfl⟩
  rw [corRelaxation_eq]
  intro a
  rw [corSlack_corPoint]
  exact udisjMatrix_nonneg a b

/-- Two different vertices of the correlation polytope of a nonempty set. -/
theorem exists_corPoint_ne [Nonempty α] : ∃ b₁ b₂ : Finset α, corPoint b₁ ≠ corPoint b₂ := by
  obtain ⟨i⟩ := ‹Nonempty α›
  refine ⟨∅, {i}, fun h0 => ?_⟩
  have h1 := congrFun (congrFun h0 i) i
  simp [corPoint] at h1

namespace Proof

/-- **The slack of a vertex**, written out. -/
theorem cor_slack (a b : Finset α) :
    1 - (2 * ∑ i ∈ a, corPoint b i i - ∑ i ∈ a, ∑ j ∈ a, corPoint b i j) =
      udisjMatrix α a b := by
  rw [← corSlack_apply, corSlack_corPoint]

variable [Fintype α]

/-- **The correlation polytope.** For a set with `n ≥ 1` elements, the extension complexity of
the correlation polytope is at least `(3/2) ^ n`. -/
theorem xc_corPolytope [Nonempty α] (r : ℕ) (h : xc (corPolytope α) ≤ r) :
    (3 / 2 : ℝ) ^ Fintype.card α ≤ r := by
  refine nonnegRank_udisj r (le_trans ?_ h)
  rw [← slackMatrix_cor]
  refine slack_lower_bound corSlack corPoint (fun a b => ?_) exists_corPoint_ne
  rw [corSlack_corPoint]
  exact udisjMatrix_nonneg a b

/-- The correlation polytope of an `n`-element set has at most `2 ^ n` vertices. -/
theorem xc_corPolytope_le : xc (corPolytope α) ≤ 2 ^ Fintype.card α := by
  have h := xc_convexHull (corPoint (α := α))
  rw [Fintype.card_finset] at h
  exact_mod_cast h

/-- **Between the correlation polytope and its relaxation**, the linear side: the LP rank of the
matrix `M` is at least `(3/2) ^ n - 1`. -/
theorem xcPair_cor (r : ℕ) (h : xcPair (corPolytope α) (corRelaxation α) ≤ r) :
    (3 / 2 : ℝ) ^ Fintype.card α ≤ r + 1 := by
  have h1 : xcPair (corPolytope α) (corRelaxation α) = lpRank (udisjMatrix α) := by
    rw [corRelaxation_eq, corPolytope, sandwich_theorem, slackMatrix_cor]
  rw [h1] at h
  have h2 : nonnegRank (udisjMatrix α) ≤ ((r + 1 : ℕ) : ℕ∞) :=
    ((lpRank_bounds _).2).trans (by
      push_cast
      exact add_le_add_left h 1)
  have h3 := nonnegRank_udisj (r + 1) h2
  exact_mod_cast h3

end Proof

end Lemmata.XCLowerBounds
