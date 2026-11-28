module

public import Lemmata.BlockFW.Adaptive

@[expose] public section

/-!
# Flexible block-iterative analysis for Frank–Wolfe

Each theorem proves the statement of the result named in its docstring, in the numbering of
arXiv:2409.06931.
-/

namespace Lemmata.BlockFW

-- DOCS_BEGIN_MAIN
/-- Lemma 1.1: partial Frank–Wolfe gaps are nonnegative and bound the primal gap in their blocks. -/
theorem partial_gap_bound : PartialGapBound := Proof.partial_gap_bound'

/-- Examples 1.1 and 1.2: with componentwise line search, or componentwise short steps with the
blockwise smoothness constants, BCFW need not converge. -/
theorem componentwise_fails : ComponentwiseFails := Proof.componentwise_fails'

/-- Fact 1.2: the Huber perspective is nonnegative, even, increasing in `|x|`, decreasing in `b`,
and above the line `x - b/2`. -/
theorem huber_facts : HuberFacts := Proof.huber_facts

/-- Fact 1.2: the Huber perspective is subadditive. -/
theorem huber_subadditive : HuberSubadditive := Proof.huber_subadditive

/-- Lemma 1.2: the quadratic bound on the Huber perspective. -/
theorem max_quad : MaxQuad := Proof.max_quad'

/-- Lemma 1.3: the Huber recursion and its `O(1/t)` solution. -/
theorem huber_recursion : HuberRecursion := Proof.huber_recursion'

/-- Lemma 2.1: for convex objectives, the decrease over a window of `K` iterations is at least
`ρ(f(x_t) - f(x⋆) + A_t, ∑_{k=1}^K M_{t+k} D²)`. -/
theorem convex_progress : ConvexProgress := Proof.convex_progress

/-- Corollary 2.2: short-step BCFW converges at the rate `O(K L D²/n)` after `nK` iterations for
convex objectives. -/
theorem short_step_convex_rate : ShortStepConvexRate := Proof.short_step_convex_rate

/-- Remark 2.1: the adaptive estimates stay below `max(η^t M_0, τL)`. -/
theorem adaptive_estimate_bound : AdaptiveEstimateBound := Proof.adaptive_estimate_bound

/-- Theorem 2.2: adaptive BCFW converges at the rate `O(KτLD²/n)` for convex objectives, without
knowing `L`. -/
theorem adaptive_rate : AdaptiveRate := Proof.adaptive_rate

/-- Lemma 3.1: short steps decrease the objective by at least half the linear progress. -/
theorem short_step_descent : ShortStepDescent := Proof.short_step_descent

/-- Lemma 3.2: the decrease over a window of `K` iterations is at least
`ρ(G_I(x_t) + A_t, KLD²)/2`. -/
theorem batch_progress : BatchProgress := Proof.batch_progress

/-- Theorem 3.1: for nonconvex objectives the average Frank–Wolfe gap at the iterates `x_{pK}`,
`p < n`, is `O(1/√n)`. -/
theorem nonconvex_rate : NonconvexRate := Proof.nonconvex_rate
-- DOCS_END_MAIN

end Lemmata.BlockFW
