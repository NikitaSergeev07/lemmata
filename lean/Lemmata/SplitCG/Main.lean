module

public import Lemmata.SplitCG.Values

@[expose] public section

/-!
# Splitting the conditional gradient algorithm

The product-space reformulation behind the split conditional gradient algorithm of Woodstock and
Pokutta: the geometry of the diagonal and the penalties, and the behaviour of the penalized
problems as the penalty parameter grows.
-/

namespace Lemmata.SplitCG

universe u v

-- DOCS_BEGIN_MAIN
/-- Proposition 2.1: the diagonal points of the product are the points of the intersection. -/
theorem diagonal_decomposition : DiagonalDecomposition.{u, v} := Proof.diagonal_decomposition

/-- Fact 2.2: a linear minimization oracle for the product is one call per set. -/
theorem product_lmo : ProductLMO.{u, v} := Proof.product_lmo

/-- Equation (1.5): the distance to the diagonal via the parallel-axis identity. -/
theorem diag_dist_formula : DiagDistFormula.{u, v} := Proof.diag_dist_formula

/-- Proposition 2.6: the penalty `d` vanishes exactly when the average is feasible. -/
theorem penalty_zero : PenaltyZero.{u, v} := Proof.penalty_zero

/-- Corollary 2.7: `0 ≤ d ≤ dist²_D` on the product, with the exact gap. -/
theorem penalty_bounds : PenaltyBounds.{u, v} := Proof.penalty_bounds

/-- Remark 2.8: `d` is at most the squared distance of the average to the intersection. -/
theorem penalty_order : PenaltyOrder.{u, v} := Proof.penalty_order

/-- Lemma 1.3: along a regularization path the objective increases and the regularizer
decreases. -/
theorem regularization_path : RegularizationPath.{u} := Proof.regularization_path

/-- Lemma 2.10: the penalized functions increase with `λ`. -/
theorem penalty_monotone : PenaltyMonotone.{u, v} := Proof.penalty_monotone

/-- Proposition 2.11: the penalized problem lies between the splitting and the Minkowski
problem. -/
theorem value_sandwich : ValueSandwich.{u, v} := Proof.value_sandwich

/-- Corollary 2.12: monotonicity of the penalized minimizers in `λ`. -/
theorem minimizer_monotone : MinimizerMonotone.{u, v} := Proof.minimizer_monotone

/-- Example 2.13: the penalty parameters have to tend to infinity. -/
theorem penalty_example : PenaltyExample := Proof.penalty_example

/-- Proposition 2.14 (i) and (ii): the penalties converge to the indicator of the diagonal. -/
theorem penalty_limit : PenaltyLimit.{u, v} := Proof.penalty_limit

/-- Proposition 2.15: the optimal values of the penalized problems converge. -/
theorem value_convergence : ValueConvergence.{u, v} := Proof.value_convergence

/-- Lemma 3.1: bounds on the distance to the diagonal and on the diameter of the product. -/
theorem diameter_bounds : DiameterBounds.{u, v} := Proof.diameter_bounds
-- DOCS_END_MAIN

end Lemmata.SplitCG
