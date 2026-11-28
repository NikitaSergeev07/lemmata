module

public import Lemmata.BlockFW.Examples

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
-- DOCS_END_MAIN

end Lemmata.BlockFW
